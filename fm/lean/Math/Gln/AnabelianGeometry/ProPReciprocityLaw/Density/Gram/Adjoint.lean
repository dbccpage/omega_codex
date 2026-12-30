import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density.Gram
open Module Submodule
open scoped Matrix Kronecker

variable {k G W : Type} [Field k] [Group G] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {r : ℕ}

theorem exists_basis {ι : Type} {v : ι → W} (top : span k (Set.range v) = ⊤) (hr : finrank k W = r) :
    ∃ (x : Fin r → ι) (b : Basis (Fin r) k W), ∀ i, b i = v (x i) := by
  obtain ⟨_, x, -, e, independent⟩ := exists_linearIndependent' k v
  let b := Basis.mk independent (e.trans top).ge
  let i := b.indexEquiv (finBasisOfFinrankEq k W hr)
  exact ⟨x ∘ i.symm, b.reindex i, by simp [b]⟩

theorem hasGram_of_span_eq_top (ρ : G →* End k W) {N : Set G} (top : span k (ρ '' N) = ⊤) :
    HasGram (fun γ => LinearMap.trace k W (ρ γ)) (finrank k W) N := by
  rw [Set.image_eq_range] at top
  obtain ⟨x, b, hb⟩ := exists_basis top ((finrank_linearMap k k W W).trans (sq _).symm)
  let B : LinearMap.BilinForm k (End k W) := (LinearMap.mul k _).compr₂ (LinearMap.trace k W)
  have : B.SeparatingLeft := fun T h => LinearMap.ext fun w =>
    (forall_dual_apply_eq_zero_iff k _).1 fun f => by
      have e : T * f.smulRight w = f.smulRight (T w) := by ext; simp
      simpa [B, e] using h (f.smulRight w)
  refine ⟨fun i => x i, fun i => (x i).2, ?_⟩
  convert (LinearMap.separatingLeft_iff_det_ne_zero b).1 this using 2
  ext i j
  simp [B, hb]

variable (k r) in
def traceless : Submodule k (Matrix (Fin r) (Fin r) k) := LinearMap.ker (Matrix.traceLinearMap _ k k)

@[simp] theorem mem_traceless {a : Matrix (Fin r) (Fin r) k} : a ∈ traceless k r ↔ a.trace = 0 := Iff.rfl

variable (ρ : G →* Matrix (Fin r) (Fin r) k)

def adjointAction : G →* End k (traceless k r) where
  toFun γ := (LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹)).restrict fun a h => by
    simpa [Matrix.trace_mul_cycle (ρ γ), ← map_mul] using h
  map_one' := LinearMap.ext fun a => Subtype.ext (by simp)
  map_mul' γ δ := LinearMap.ext fun a => Subtype.ext (by simp [mul_assoc])

@[simp] theorem coe_adjointAction (γ : G) (a : traceless k r) :
    (adjointAction ρ γ a).1 = ρ γ * a.1 * ρ γ⁻¹ := rfl

variable [CharZero k] [NeZero r]

theorem finrank_traceless : finrank k (traceless k r) = r ^ 2 - 1 := by
  refine Nat.eq_sub_of_add_eq ((Dual.finrank_ker_add_one_of_ne_zero fun h => NeZero.ne r ?_).trans ?_)
  · simpa using LinearMap.congr_fun h 1
  · simp [finrank_matrix, sq]

theorem exists_splitting :
    ∃ (Ψ : End k (traceless k r) →ₗ[k] Matrix (Fin r × Fin r) (Fin r × Fin r) k)
      (e : Matrix (Fin r × Fin r) (Fin r × Fin r) k), e.trace = 1 ∧
      (∀ T, (Ψ T).trace = LinearMap.trace k _ T) ∧ ∀ γ, (ρ γ)ᵀ ⊗ₖ ρ γ⁻¹ = Ψ (adjointAction ρ γ) + e := by
  let b := Matrix.stdBasis k (Fin r) (Fin r)
  let s : End k (Matrix (Fin r) (Fin r) k) := (Matrix.traceLinearMap _ k k).smulRight ((r : k)⁻¹ • 1)
  let π := (1 - s).codRestrict (traceless k r) fun a => by simp [s, NeZero.ne r]
  have trace (T) : (LinearMap.toMatrix b b T)ᵀ.trace = LinearMap.trace k _ T :=
    (LinearMap.trace_eq_matrix_trace k b T).symm
  refine ⟨⟨⟨fun T => (LinearMap.toMatrix b b ((traceless k r).subtype ∘ₗ T ∘ₗ π))ᵀ, ?_⟩, ?_⟩,
    (LinearMap.toMatrix b b s)ᵀ, (trace _).trans ?_, fun T => (trace _).trans ?_, fun γ => ?_⟩
  · simp [LinearMap.add_comp, LinearMap.comp_add]
  · simp [LinearMap.smul_comp, LinearMap.comp_smul]
  · simp [s, NeZero.ne r]
  · rw [LinearMap.trace_comp_comm']
    congr 1
    exact LinearMap.ext fun a => congrArg T (Subtype.ext (by simp [π, s, mem_traceless.1 a.2]))
  have e : (traceless k r).subtype ∘ₗ adjointAction ρ γ ∘ₗ π + s = .mulLeftRight k (ρ γ, ρ γ⁻¹) :=
    LinearMap.ext fun a => by simp [π, s, mul_sub, sub_mul, ← map_mul]
  rw [LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.transpose_add, ← map_add, e]
  ext ⟨i, j⟩ ⟨m, n⟩
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [b, Matrix.stdBasis, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem hasGram_adjoint {N : Set G} {S : Set (Matrix (Fin r) (Fin r) k)}
    (hS : ∀ a ∈ S, ∃ z : k, ∃ γ ∈ N, a = z • (ρ γ)ᵀ)
    (big : (r ^ 2 - 1) ^ 2 + 1 ≤ finrank k (span k ((fun a => a ⊗ₖ a.adjugateᵀ) '' S))) :
    HasGram (adjoint fun γ => (ρ γ).trace) (r ^ 2 - 1) N := by
  obtain ⟨Ψ, e, he, trace, split⟩ := exists_splitting ρ
  have character : (adjoint fun γ => (ρ γ).trace) = fun γ => LinearMap.trace k _ (adjointAction ρ γ) :=
    funext fun γ => sub_eq_of_eq_add <| by
      simpa [Matrix.trace_kronecker, he, trace] using congrArg Matrix.trace (split γ)
  have le : span k ((fun a => a ⊗ₖ a.adjugateᵀ) '' S) ≤
      (span k (adjointAction ρ '' N)).map Ψ ⊔ span k {e} := span_le.2 <| by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, γ, hγ, rfl⟩ := hS a ha
    have adj : (ρ γ).adjugate = (ρ γ).det • ρ γ⁻¹ := by
      simpa [mul_assoc, ← map_mul] using congrArg (· * ρ γ⁻¹) (ρ γ).adjugate_mul
    simp only [Matrix.adjugate_smul, ← Matrix.adjugate_transpose, adj, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, split]
    exact smul_mem _ _ (add_mem_sup (mem_map_of_mem (subset_span ⟨γ, hγ, rfl⟩)) (mem_span_singleton_self e))
  have bound := big.trans ((finrank_mono le).trans (finrank_add_le_finrank_add_finrank _ _))
  rw [finrank_span_singleton (by rintro rfl; simp at he), add_le_add_iff_right] at bound
  rw [character, ← finrank_traceless (k := k)]
  refine hasGram_of_span_eq_top _ (eq_top_of_finrank_eq ((finrank_le _).antisymm ?_))
  rw [finrank_linearMap, finrank_traceless, ← sq]
  exact bound.trans (finrank_map_le _ _)

end MainClauses.AnabelianReciprocity.ProP.Density.Gram
