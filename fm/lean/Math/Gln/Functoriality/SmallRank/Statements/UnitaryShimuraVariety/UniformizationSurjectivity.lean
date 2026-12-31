import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticeBasis
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.AdelicLemmas
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
def UniformisationSurjectivity.TripleLattice (c : UnitaryAlgebraSetting) (τ : c.Tri) : Submodule ℤ c.B where
  carrier := {y | c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) ∈ c.D.Λ}
  zero_mem' := by simp [TensorProduct.tmul_zero]
  add_mem' := fun {a b} ha hb => by
    have := c.D.Λ.add_mem ha hb
    simpa [TensorProduct.tmul_add, mul_add] using this
  smul_mem' := fun n y hy => by
    have h : ∀ y : c.D.V, y ∈ c.D.Λ → n • y ∈ c.D.Λ := fun y hy => by
      induction n using Int.induction_on with
      | zero => simpa using c.D.Λ.zero_mem
      | succ i ih => rw [add_smul, one_smul]; exact c.D.Λ.add_mem ih hy
      | pred i ih => rw [sub_smul, one_smul]; exact c.D.Λ.sub_mem ih hy
    have e : (τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y)) = n • ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) := by
      rw [TensorProduct.tmul_smul, mul_smul_comm]
    change c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y))) ∈ c.D.Λ
    rw [e, map_zsmul]
    exact h _ hy
def ExistsCMTypeSplitting : Prop := ∀ (c : UnitaryAlgebraSetting) (τ : c.Tri), ∃ (S : UniformisationSurjectivity.Sys c.k c.B c.D.N) (w₀ : S.W),
  S.ph w₀ = c.I.φ.comp (algebraMap c.k Qb) ∧ S.ps w₀ = c.I.ψ ∧
  (∀ w, S.ph w (c.D.τ c.D.a : c.k) = S.ph w₀ (c.D.τ c.D.a : c.k)) ∧
  S.Pt w₀ (τ.β : c.B) τ.v c.b.ξ ∧ Module.finrank ℝ S.H = 2 * c.D.g
def LatticeFGAndDense : Prop := ∀ (c : UnitaryAlgebraSetting) (τ : c.Tri), (UniformisationSurjectivity.TripleLattice c τ).FG ∧ (∀ y : c.B, ∃ n : ℕ, 0 < n ∧ n • y ∈ UniformisationSurjectivity.TripleLattice c τ) ∧
  ∀ z : Ad c.k ⊗[c.k] c.B, ∃ y : c.B, c.b.eV.symm (z - (τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) ∈ c.D.Λ
def FormScaledByRational : Prop := ∀ (c : UnitaryAlgebraSetting) (τ : c.Tri) (e : ℝ), e ≠ 0 → ∃ (q : ℚ) (u : RatModInt ≃+ RatModInt), 0 < q * e ∧ ∀ y y' : c.B,
  c.D.ψ (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))) (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y'))) =
    u ((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) : RatModInt)
def RosatiOfAdjointForm : Prop := ∀ (g : ℕ) (X : AbS ℂ g) (Γ : Submodule ℤ (Fin g → ℂ)) (e : _) (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e)
  (s : ℝ) (M : X.A.Modules) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (O : Type) [Ring O] [StarRing O]
  (i : O →+* End X) (T : O → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (s = 1 ∨ s = -1) → Inv M → UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e M E →
  (∀ b, Un.Ind h h (T b) (End.h (i b))) → (∀ b z w, E (T b z) w = E z (T (star b) w)) → Ros X i M
end UnitaryShimuraModels
end
end
section
open NumberField Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UsS
theorem cc {k : Type} [Field k] (φ : k →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ :=
  RingHom.ext fun x => by simp
theorem trace_pair {k : Type} [Field k] [NumberField k] (p : (k →+* ℂ) → Prop) [DecidablePred p]
    (hp : ∀ φ, p (ComplexEmbedding.conjugate φ) ↔ ¬ p φ) (t : k) :
    ((Algebra.trace ℚ k t : ℚ) : ℝ) = ∑ w : {φ // p φ}, 2 * (w.1 t).re := by
  have h1 : ((Algebra.trace ℚ k t : ℚ) : ℂ) = ∑ φ : k →+* ℂ, φ t := by
    have h := trace_eq_sum_embeddings (K := ℚ) (L := k) ℂ (x := t)
    rw [eq_ratCast] at h
    rw [h]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom k ℂ).symm _ _ fun σ => rfl
  let e : {φ // p φ} ≃ {φ // ¬ p φ} :=
    { toFun := fun w => ⟨ComplexEmbedding.conjugate w.1, fun c => (hp _).1 c w.2⟩
      invFun := fun w => ⟨ComplexEmbedding.conjugate w.1, (hp _).2 w.2⟩
      left_inv := fun w => Subtype.ext (cc _)
      right_inv := fun w => Subtype.ext (cc _) }
  have h2 : ∑ φ : k →+* ℂ, φ t = ∑ w : {φ // p φ}, (w.1 t + conj (w.1 t)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_add_distrib]
    congr 1
    refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
    rfl
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.re_sum] at h3
  simp only [Complex.ratCast_re] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [two_mul]
theorem lat_rank {O V : Type} [AddCommGroup O] [Module.Free ℤ O] [Module.Finite ℤ O] [AddCommGroup V] [Module ℚ V]
    (f : O →+ V) (hf : Function.Injective f) (hs : ∀ b : V, ∃ (n : ℕ) (o : O), 0 < n ∧ n • b = f o) :
    Module.finrank ℤ O = Module.finrank ℚ V := by
  let b := Module.finBasis ℤ O
  have li : LinearIndependent ℤ (f ∘ b) :=
    b.linearIndependent.map' f.toIntLinearMap (LinearMap.ker_eq_bot.2 hf)
  have li' : LinearIndependent ℚ (f ∘ b) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 li
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (f ∘ b)) := fun x _ => by
    obtain ⟨n, o, hn, e⟩ := hs x
    have h1 : f o ∈ Submodule.span ℚ (Set.range (f ∘ b)) := by
      rw [← b.sum_repr o, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_zsmul]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i) : (f ∘ b) i ∈ Submodule.span ℚ _) _
    have h2 : x = (n : ℚ)⁻¹ • f o := by
      rw [← e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  rw [Module.finrank_eq_card_basis (Module.Basis.mk li' sp)]
  simp
theorem pair_iff {k : Type} [Field k] [NumberField k] [IsCMField k] (φ₀ : k →+* ℂ) (α α' : k) (t m : ℤ)
    (h1 : α + α' = t) (h2 : α * α' = m) (hs : star α = α') (hne : α ≠ α') (φ : k →+* ℂ) :
    (ComplexEmbedding.conjugate φ α = φ₀ α) ↔ ¬ (φ α = φ₀ α) := by
  have cj : ∀ ρ : k →+* ℂ, conj (ρ α) = ρ α' := fun ρ => by
    rw [← hs]; exact (IsCMField.complexEmbedding_complexConj k ρ α).symm
  have hr : φ α = φ₀ α ∨ φ α = φ₀ α' := by
    have e1 : φ₀ α + φ₀ α' = t := by rw [← map_add, h1]; simp
    have e2 : φ₀ α * φ₀ α' = m := by rw [← map_mul, h2]; simp
    have e3 : φ α + φ α' = t := by rw [← map_add, h1]; simp
    have e4 : φ α * φ α' = m := by rw [← map_mul, h2]; simp
    have : (φ α - φ₀ α) * (φ α - φ₀ α') = 0 := by
      have : φ α' = t - φ α := by rw [← e3]; ring
      rw [this] at e4
      have : φ₀ α' = t - φ₀ α := by rw [← e1]; ring
      rw [this] at e2 ⊢
      linear_combination e2 - e4
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hn : φ₀ α ≠ φ₀ α' := fun c => hne (φ₀.injective c)
  rw [ComplexEmbedding.conjugate_coe_eq, cj]
  constructor
  · intro c d
    have e := cj φ
    rw [d, cj φ₀, c] at e
    exact hn e.symm
  · intro c
    have h := hr.resolve_left c
    rw [← cj φ, h, ← cj φ₀]
    simp
theorem card_pair {k : Type} [Field k] [NumberField k] (p : (k →+* ℂ) → Prop) [DecidablePred p]
    (hp : ∀ φ, p (ComplexEmbedding.conjugate φ) ↔ ¬ p φ) :
    Module.finrank ℚ k = 2 * Fintype.card {φ // p φ} := by
  have h := trace_pair p hp 1
  have e : Algebra.trace ℚ k (1 : k) = (Module.finrank ℚ k : ℚ) := by
    rw [← map_one (algebraMap ℚ k), Algebra.trace_algebraMap]; simp
  rw [e] at h
  simp only [map_one, Complex.one_re, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have : ((Module.finrank ℚ k : ℕ) : ℝ) = ((2 * Fintype.card {φ // p φ} : ℕ) : ℝ) := by
    push_cast; push_cast at h; linarith
  exact_mod_cast this
end UnitaryShimuraModels.UsS
end
end
section
open NumberField Matrix
open scoped ComplexConjugate ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UsS
open CharactersWithLocalConditions
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] {N : ℕ}
open Classical in
def mkSys (φ₀ : k →+* ℂ) (ψ₀ : B →+* Matrix (Fin N) (Fin N) ℂ) (α : k) (h₀ : UnitarySimilitudeShimura.IsArch φ₀ ψ₀)
    (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, UnitarySimilitudeShimura.IsArch φ ψ)
    (hp : ∀ φ : k →+* ℂ, (ComplexEmbedding.conjugate φ α = φ₀ α) ↔ ¬ (φ α = φ₀ α)) : UniformisationSurjectivity.Sys k B N where
  W := {φ : k →+* ℂ // φ α = φ₀ α}
  ph w := w.1
  ps w := if w.1 = φ₀ then ψ₀ else (hd w.1).choose
  sc w a := by
    by_cases c : w.1 = φ₀
    · simp only [c, if_true]; exact h₀.1 a
    · simp only [c, if_false]; exact (hd w.1).choose_spec.1 a
  st w b := by
    by_cases c : w.1 = φ₀
    · simp only [c, if_true]; exact h₀.2 b
    · simp only [c, if_false]; exact (hd w.1).choose_spec.2 b
  trc := trace_pair _ hp
theorem exists_sys (φ₀ : k →+* ℂ) (ψ₀ : B →+* Matrix (Fin N) (Fin N) ℂ) (α : k) (h₀ : UnitarySimilitudeShimura.IsArch φ₀ ψ₀)
    (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, UnitarySimilitudeShimura.IsArch φ ψ)
    (hp : ∀ φ : k →+* ℂ, (ComplexEmbedding.conjugate φ α = φ₀ α) ↔ ¬ (φ α = φ₀ α))
    (ξ : k) (hξ : star ξ = -ξ) (hξ0 : ξ ≠ 0)
    (sg : ∀ φ : k →+* ℂ, φ α = φ₀ α → φ ≠ φ₀ → (φ ξ).im * (φ₀ ξ).im < 0)
    (β : B) (v : Fin N → ℂ) (herm : star β = β)
    (line : 0 < (star v ⬝ᵥ (ψ₀ β *ᵥ v)).re)
    (perp : ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (ψ₀ β *ᵥ y) = 0 → (star y ⬝ᵥ (ψ₀ β *ᵥ y)).re < 0)
    (defn : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
      InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → (ψ β).PosDef)
    (g : ℕ) (hg : Module.finrank ℚ k * N ^ 2 = 2 * g) :
    ∃ (S : UniformisationSurjectivity.Sys k B N) (w₀ : S.W), S.ph w₀ = φ₀ ∧ S.ps w₀ = ψ₀ ∧ (∀ w, S.ph w α = S.ph w₀ α) ∧
      S.Pt w₀ β v ξ ∧ Module.finrank ℝ S.H = 2 * g := by
  classical
  let S : UniformisationSurjectivity.Sys k B N := mkSys φ₀ ψ₀ α h₀ hd hp
  let w₀ : S.W := ⟨φ₀, rfl⟩
  have e2 : S.ps w₀ = ψ₀ := if_pos rfl
  have arch : ∀ w, UnitarySimilitudeShimura.IsArch (S.ph w) (S.ps w) := fun w => ⟨S.sc w, S.st w⟩
  have im0 : ∀ ρ : k →+* ℂ, (ρ ξ).re = 0 := fun ρ => by
    have h : conj (ρ ξ) = -ρ ξ := by
      rw [← map_neg, ← hξ]; exact (IsCMField.complexEmbedding_complexConj k ρ ξ).symm
    have := congrArg Complex.re h
    simp only [Complex.conj_re, Complex.neg_re] at this
    linarith
  refine ⟨S, w₀, rfl, e2, fun w => w.2, ?_, ?_⟩
  · refine ⟨herm, ?_, ?_, ?_, ?_, fun w => im0 _, ?_⟩
    · rw [e2]; exact line
    · rw [e2]; exact perp
    · intro w hw y hy
      have hne : InfinitePlace.mk (S.ph w) ≠ InfinitePlace.mk φ₀ := fun c => by
        rcases InfinitePlace.mk_eq_iff.1 c with c | c
        · exact hw (Subtype.ext c)
        · exact (hp w.1).1 (by rw [show ComplexEmbedding.conjugate w.1 = φ₀ from c]) w.2
      exact (Complex.pos_iff.1 ((defn _ _ (arch w) hne).dotProduct_mulVec_pos hy)).1
    · intro w hw
      exact sg w.1 w.2 fun c => hw (Subtype.ext c)
    · intro c
      exact hξ0 (φ₀.injective (by rw [map_zero]; exact Complex.ext (im0 _) c))
  · have hc := card_pair (fun φ : k →+* ℂ => φ α = φ₀ α) hp
    have : Module.finrank ℝ S.H = Fintype.card S.W * (N * N * 2) := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix, Complex.finrank_real_complex]
    have h3 : Fintype.card S.W = Fintype.card {φ : k →+* ℂ // φ α = φ₀ α} := Fintype.card_congr (Equiv.refl _)
    rw [this, h3, ← hg, hc]
    ring
end UnitaryShimuraModels.UsS
namespace UnitaryShimuraModels
open CharactersWithLocalConditions UsS
theorem existsCMTypeSplitting_holds₂ : ExistsCMTypeSplitting := fun c τ => by
  set α : c.k := ((c.D.τ c.D.a : 𝓞 c.k) : c.k) with hα
  set α' : c.k := ((c.D.τ c.D.a' : 𝓞 c.k) : c.k) with hα'
  have sa : star (c.D.a : c.D.O) = ((c.D.a' : c.D.Z) : c.D.O) := by
    have h := c.D.a_tr
    have e : ((c.D.a' : c.D.Z) : c.D.O) = (c.D.t₀ : c.D.O) - c.D.a := by simp [Dat.a']
    rw [e]
    exact eq_sub_of_add_eq' h
  have h1 : α + α' = (c.D.t₀ : c.k) := by
    have : c.D.a + c.D.a' = (c.D.t₀ : c.D.Z) := by simp [Dat.a']
    have := congrArg (fun z => ((c.D.τ z : 𝓞 c.k) : c.k)) this
    simpa [hα, hα'] using this
  have h2 : α * α' = (c.D.m₀ : c.k) := by
    have : c.D.a * c.D.a' = (c.D.m₀ : c.D.Z) := Subtype.ext (by
      have h := c.D.a_mul_star
      rw [sa] at h
      simpa using h)
    have := congrArg (fun z => ((c.D.τ z : 𝓞 c.k) : c.k)) this
    simpa [hα, hα'] using this
  have hs : star α = α' := by
    apply (algebraMap c.k c.B).injective
    rw [algebraMap_star_comm, hα, hα', ← c.b.orderEmbedding_center, ← c.b.orderEmbedding_center, ← c.b.orderEquiv_star, sa]
  have hne : α ≠ α' := fun e => c.D.a_ne (RingOfIntegers.coe_injective (by
    simpa [hα, hα', Dat.a'] using e))
  have hg : Module.finrank ℚ c.k * c.D.N ^ 2 = 2 * c.D.g := by
    have : CharZero c.B := charZero_of_injective_algebraMap (algebraMap c.k c.B).injective
    have h3 : Module.finrank ℤ c.D.O = Module.finrank ℚ c.B :=
      lat_rank (AddMonoidHom.mk' (fun o => (c.b.eO o).unop) fun a b => by simp)
        (fun a b e => c.b.integersEquivInjective (MulOpposite.unop_injective e)) c.b.orderEmbedding_span
    rw [← c.dat.dim, ← c.D.rk, h3]
    exact Module.finrank_mul_finrank ℚ c.k c.B
  obtain ⟨S, w₀, e1, e2, e3, e4, e5⟩ := exists_sys (k := c.k) (B := c.B) (N := c.D.N)
    (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ α c.I.arch
    (fun φ => by
      obtain ⟨ψ, h⟩ := c.dat.definite φ
      exact ⟨ψ, h⟩)
    (pair_iff _ α α' c.D.t₀ c.D.m₀ h1 h2 hs hne) c.b.ξ c.b.ξ_star c.b.ξ_ne
    (fun φ h h' => c.b.ξ_sign φ h h') (τ.β : c.B) τ.v τ.herm τ.line τ.perp τ.defn c.D.g hg
  exact ⟨S, w₀, e1, e2, e3, e4, e5⟩
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable (c : UnitaryAlgebraSetting)
theorem cz : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
theorem phi_star (a : c.k) : (c.I.φ.comp (algebraMap c.k Qb)) (star a) = conj ((c.I.φ.comp (algebraMap c.k Qb)) a) := by
  have hN : 0 < c.D.N := by have := c.one_lt; omega
  have e : star (algebraMap c.k c.B a) = algebraMap c.k c.B (star a) := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
  have := c.I.arch.2 (algebraMap c.k c.B a)
  rw [e, c.I.arch.1, c.I.arch.1] at this
  have := congrFun (congrFun this ⟨0, hN⟩) ⟨0, hN⟩
  simpa [Matrix.scalar_apply, conjTranspose_apply] using this
theorem a_star : (c.D.τ c.D.a' : c.k) = star (c.D.τ c.D.a : c.k) := by
  apply FaithfulSMul.algebraMap_injective c.k c.B
  have e1 : ((c.D.a' : c.D.Z) : c.D.O) = star (c.D.a : c.D.O) := by
    have := c.D.a_tr
    simp only [Dat.a']
    push_cast
    rw [← this]; abel
  have h1 := c.b.orderEmbedding_center c.D.a'
  have h2 := c.b.orderEmbedding_center c.D.a
  have h3 := c.b.orderEquiv_star (c.D.a : c.D.O)
  rw [e1, h3, h2] at h1
  rw [← h1, Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one (A := c.B) (star _), ]
theorem alpha_conj : sC c.k c.I.φ (c.D.τ c.D.a') = conj (sC c.k c.I.φ (c.D.τ c.D.a)) := by
  have := phi_star c (c.D.τ c.D.a : c.k)
  rw [← a_star] at this
  exact this
theorem alpha_im : (sC c.k c.I.φ (c.D.τ c.D.a)).im ≠ 0 := fun e => by
  have e1 := alpha_conj c
  rw [Complex.conj_eq_iff_im.2 e] at e1
  have h2 : (c.D.τ c.D.a' : c.k) = (c.D.τ c.D.a : c.k) := (c.I.φ.comp (algebraMap c.k Qb)).injective e1
  exact c.D.a_ne (RingOfIntegers.coe_injective h2).symm
theorem rkB [CharZero c.B] : Module.finrank ℚ c.B = 2 * c.D.g := by
  have hf : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
  let f : c.D.O →+ c.B := { toFun := fun o => (c.b.eO o).unop, map_zero' := by simp, map_add' := by simp }
  have hfi : Function.Injective f := fun a b h => c.b.integersEquivInjective (MulOpposite.unop_injective h)
  let L : Submodule ℤ c.B := LinearMap.range f.toIntLinearMap
  have hfg : L.FG := by
    rw [show L = Submodule.map f.toIntLinearMap ⊤ from LinearMap.range_eq_map _]
    exact (Module.Finite.fg_top).map _
  have ht : ∀ y : c.B, ∃ n : ℕ, 0 < n ∧ n • y ∈ L := fun y => by
    obtain ⟨n, o, hn, h⟩ := c.b.orderEmbedding_span y
    exact ⟨n, hn, ⟨o, h.symm⟩⟩
  have h1 := (lat_basis L hfg ht).1
  have h2 : Module.finrank ℤ L = Module.finrank ℤ c.D.O :=
    (LinearMap.finrank_range_of_inj (f := f.toIntLinearMap) hfi)
  rw [← h1, h2, c.D.rk]
variable {c}
structure Cx (τ : c.Tri) where
  j : c.B →+ (Fin c.D.g → ℂ)
  T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  q : ℚ
  u : RatModInt ≃+ RatModInt
  κ : (Fin c.D.N → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)
  lat : UnitarySimilitudeShimura.IsLat Γ
  rf : UnitarySimilitudeShimura.RForm Γ E
  mem : ∀ y, j y ∈ Γ ↔ y ∈ TripleLattice c τ
  all : ∀ z ∈ Γ, ∃ y, j y = z
  FormEqTrace : ∀ y y', E (j y) (j y') = (q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ)
  ActionEquivariant : ∀ b y, T b (j y) = j (y * (c.b.eO b).unop)
  FormAdjoint : ∀ b z w, E (T b z) w = E z (T (star b) w)
  form : ∀ y y' : c.B,
    c.D.ψ (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))) (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y'))) =
      u ((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) : RatModInt)
  κinj : Function.Injective κ
  κeq : ∀ y, T (c.D.a : c.D.O) (j y) - sC c.k c.I.φ (c.D.τ c.D.a') • j y =
    κ (star τ.v ᵥ* (c.I.ψ τ.β * c.I.ψ y))
  ker : ∀ z, T (c.D.a : c.D.O) z = sC c.k c.I.φ (c.D.τ c.D.a) • z ↔ z ∈ LinearMap.range κ
  cen : ∀ (z : c.D.Z) x, x ∈ LinearMap.range κ → T (z : c.D.O) x = sC c.k c.I.φ (c.D.τ z) • x
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {c : UnitaryAlgebraSetting} {τ : c.Tri}
section
variable {S : Sys c.k c.B c.D.N} {w₀ : S.W} {ι : S.H ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
  (hι : ∀ h, ι (S.J w₀ (τ.β : c.B) τ.v h) = I • ι h)
def RightMulRingHom : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ) :=
  RingHom.mk' { toFun := fun b => Tc hι (c.b.eO b).unop
                map_one' := LinearMap.ext fun z => by
                  simp [Tc, Sys.T_one]
                map_mul' := fun a b => LinearMap.ext fun z => by
                  simp [Tc, Sys.T_mul] }
    fun a b => LinearMap.ext fun z => by
      simp [Tc, Sys.T_add]
theorem rightMulRingHom_apply (b : c.D.O) (Y : S.H) : RightMulRingHom hι b (ι Y) = ι (S.T (c.b.eO b).unop Y) := complexRightMul_apply hι _ Y
theorem rightMulRingHom_cen (z : c.D.Z) (Y : S.H) : RightMulRingHom hι (z : c.D.O) (ι Y) = ι (S.T (algebraMap c.k c.B (c.D.τ z : c.k)) Y) := by
  rw [rightMulRingHom_apply, c.b.orderEmbedding_center]
end
theorem nonempty_complexData (sy : ExistsCMTypeSplitting) (la : LatticeFGAndDense) (fo : FormScaledByRational) (τ : c.Tri) : Nonempty (Cx τ) := by
  have := cz c
  have hd := c.dat.dim
  have hc := c.dat.central
  have hfq : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
  obtain ⟨S, w₀, hph, hps, hal, hPt, hrk⟩ := sy c τ
  obtain ⟨ι, hι⟩ := exists_linearEquiv_complexStructure (S.J w₀ (τ.β : c.B) τ.v) hPt.J_sq c.D.g hrk
  set e := (S.ph w₀ c.b.ξ).im with he
  obtain ⟨q, u, hq, hf⟩ := fo c τ e hPt.ne
  obtain ⟨hfg, ht, hdn⟩ := la c τ
  have hdim := rkB c
  obtain ⟨-, u₀, hu₀⟩ := lat_basis (TripleLattice c τ) hfg ht
  let j : c.B →+ (Fin c.D.g → ℂ) := (ι.toLinearMap.toAddMonoidHom).comp S.rho
  have hjv : ∀ y, j y = ι (S.rho y) := fun _ => rfl
  have hNp : 0 < c.D.N := by have := c.one_lt; omega
  have hne : Nonempty (Fin c.D.N) := ⟨⟨0, hNp⟩⟩
  have hjI : Function.Injective j := fun a b h => by
    have h1 : S.rho a = S.rho b := ι.injective h
    have h2 : S.ps w₀ a = S.ps w₀ b := congrFun h1 w₀
    exact RingHom.injective (S.ps w₀) h2
  let Γ : Submodule ℤ (Fin c.D.g → ℂ) := (TripleLattice c τ).map j.toIntLinearMap
  have hmem : ∀ y, j y ∈ Γ ↔ y ∈ TripleLattice c τ := fun y => by
    constructor
    · rintro ⟨l, hl, e1⟩
      have : l = y := hjI e1
      exact this ▸ hl
    · exact fun h => ⟨y, h, rfl⟩
  have lat : UnitarySimilitudeShimura.IsLat Γ := by
    let f : Fin (Module.finrank ℚ c.B) → (Fin c.D.g → ℂ) := fun l => j (u₀ l)
    have hLI : LinearIndependent ℝ f :=
      (S.rho_indep hd u₀).map' ι.toLinearMap (LinearEquiv.ker ι)
    have hcard : Fintype.card (Fin (Module.finrank ℚ c.B)) = Module.finrank ℝ (Fin c.D.g → ℂ) := by
      rw [Fintype.card_fin, hdim, ← hrk, ι.finrank_eq]
    have hnz : Nonempty (Fin (Module.finrank ℚ c.B)) := ⟨⟨0, by have := c.D.g_pos; omega⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hLI hcard
    refine ⟨b.reindex (finCongr hdim), ?_⟩
    rw [Module.Basis.range_reindex, coe_basisOfLinearIndependentOfCardEqFinrank]
    change Submodule.map _ _ = _
    rw [← hu₀, Submodule.map_span, ← Set.range_comp]
    rfl
  let E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ :=
    (q : ℝ) • (S.RealTwistedTraceForm c.b.ξ (τ.β : c.B)).compl₁₂ ι.symm.toLinearMap ι.symm.toLinearMap
  have hE : ∀ z w, E z w = (q : ℝ) * S.RealTwistedTraceForm c.b.ξ (τ.β : c.B) (ι.symm z) (ι.symm w) := fun _ _ => rfl
  have hEj : ∀ y y', E (j y) (j y') = (q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) := fun y y' => by
    rw [hE, hjv, hjv, ι.symm_apply_apply, ι.symm_apply_apply, S.Ef_rho_rho_eq_trB hd]
    push_cast; rfl
  have hJ : ∀ z, ι.symm (I • z) = S.J w₀ (τ.β : c.B) τ.v (ι.symm z) := fun z => by
    rw [LinearEquiv.symm_apply_eq, hι, ι.apply_symm_apply]
  have rf : UnitarySimilitudeShimura.RForm Γ E := by
    refine ⟨⟨fun v => ?_, fun v w => ?_, fun a ha b hb => ?_⟩, fun v hv => ?_⟩
    · rw [hE, hPt.Ef_self_eq_zero, mul_zero]
    · rw [hE, hE, hJ, hJ, hPt.Ef_J_invariant]
    · obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', rfl⟩ := hb
      have h0 := (c.D.perf _).1 hy _ hy'
      have h1 := hf y y'
      rw [h0] at h1
      have h2 : (((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ)) : RatModInt) = 0 :=
        u.injective (by rw [← h1, map_zero])
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
      refine ⟨n, ?_⟩
      change E (j y) (j y') = _
      rw [hEj, ← hn]; simp
    · have h1 := hPt.im_mul_Ef_J_self_pos (ι.symm v) (fun c' => hv (by simpa using congrArg ι c'))
      rw [hE, hJ]
      set F := S.RealTwistedTraceForm c.b.ξ (τ.β : c.B) (S.J w₀ (τ.β : c.B) τ.v (ι.symm v)) (ι.symm v)
      have h2 : 0 < (q : ℝ) * e * (e * F) := mul_pos hq h1
      have h3 : 0 < e * e := mul_self_pos.2 hPt.ne
      have h4 : (q : ℝ) * e * (e * F) = (e * e) * ((q : ℝ) * F) := by ring
      rw [h4] at h2
      exact (mul_pos_iff_of_pos_left h3).1 h2
  set a : c.k := (c.D.τ c.D.a : c.k) with ha
  set α := sC c.k c.I.φ (c.D.τ c.D.a) with hα
  have hsc : ∀ x : 𝓞 c.k, S.ph w₀ (x : c.k) = sC c.k c.I.φ x := fun x => by rw [hph]; rfl
  have hal' : ∀ w, S.ph w a = α := fun w => by rw [hal w, hsc]
  have him := alpha_im c
  have hne2 : α - conj α ≠ 0 := fun e0 => him (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 e0).symm)
  set c₀ : ℂ := (α - conj α) * (bf (S.ps w₀ (τ.β : c.B)) τ.v τ.v)⁻¹ with hc₀
  have hc0 : c₀ ≠ 0 := mul_ne_zero hne2 (inv_ne_zero hPt.v0)
  let κ : (Fin c.D.N → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ) := c₀ • hPt.kap hι
  have hκ : ∀ r, κ r = c₀ • hPt.kap hι r := fun _ => rfl
  have hT : RightMulRingHom hι (c.D.a : c.D.O) = Tc hι (algebraMap c.k c.B a) := by
    change Tc hι _ = _
    rw [c.b.orderEmbedding_center]
  have hrange : ∀ z, z ∈ LinearMap.range κ ↔ z ∈ LinearMap.range (hPt.kap hι) := fun z => by
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨c₀ • r, by rw [map_smul, hκ]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨c₀⁻¹ • r, by rw [hκ, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  refine ⟨⟨j, RightMulRingHom hι, Γ, E, q, u, κ, lat, rf, hmem, ?_, ?_, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · exact hEj
  · intro b y
    rw [hjv, hjv, rightMulRingHom_apply, S.T_rho]
  · intro b z w
    obtain ⟨Y, rfl⟩ := ι.surjective z
    obtain ⟨Y', rfl⟩ := ι.surjective w
    rw [rightMulRingHom_apply, rightMulRingHom_apply, hE, hE, ι.symm_apply_apply, ι.symm_apply_apply, ι.symm_apply_apply,
      ι.symm_apply_apply, Sys.Ef_T_adjoint_star, c.b.orderEquiv_star]
  · intro r r' h
    exact hPt.kap_inj hι (smul_right_injective _ hc0 h)
  · intro y
    rw [hT, alpha_conj c, hjv, hPt.complexRightMul_rho_sub hι hal' y, hκ, ← hps]
  · intro z
    rw [hT, hrange]
    exact hPt.ker_iff hι hal' him z
  · intro z x hx
    obtain ⟨r, rfl⟩ := (hrange x).1 hx
    have hz : RightMulRingHom hι (z : c.D.O) = Tc hι (algebraMap c.k c.B (c.D.τ z : c.k)) := by
      change Tc hι _ = _
      rw [c.b.orderEmbedding_center]
    rw [hz, hPt.Tc_algebraMap_kap_eq_smul hι hal', hsc]
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
open AbS
variable {c : UnitaryAlgebraSetting} {τ : c.Tri} (C : Cx τ)
variable (τ) in
def th : c.B →+ c.D.V where
  toFun y := c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))
  map_zero' := by simp [TensorProduct.tmul_zero]
  map_add' a b := by simp [TensorProduct.tmul_add, mul_add]
theorem th_mem (y : c.B) : th τ y ∈ c.D.Λ ↔ y ∈ TripleLattice c τ := Iff.rfl
theorem th_lin (b : c.D.O) (y : c.B) : th τ (y * (c.b.eO b).unop) = b • th τ y := by
  apply c.b.eV.injective
  rw [c.b.eV_lin]
  simp only [th, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
theorem lt_stable {y : c.B} (hy : y ∈ TripleLattice c τ) (b : c.D.O) : y * (c.b.eO b).unop ∈ TripleLattice c τ := by
  rw [← th_mem, th_lin]
  exact c.D.Λ.smul_mem b hy
theorem T_mem (b : c.D.O) {z} (hz : z ∈ C.Γ) : C.T b z ∈ C.Γ := by
  obtain ⟨y, rfl⟩ := C.all z hz
  rw [C.ActionEquivariant, C.mem]
  exact lt_stable ((C.mem y).1 hz) b
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem hom_uniq {T : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} {u v : Hom X X} (hu : Un.Ind h h T u)
    (hv : Un.Ind h h T v) : u = v :=
  HeckeRelationCalculus.ptDet rigid_holds₂ u v fun x _ _ _ => by
    obtain ⟨z, rfl⟩ := Un.pt_surj h x
    rw [hu z, hv z]
theorem exists_i : ∃ i : c.D.O →+* End X, ∀ b, Un.Ind h h (C.T b) (End.h (i b)) := by
  choose φ hφ using fun b => Un.ex_hom h h (C.T b) (fun z hz => T_mem C b hz)
  have h1 : φ 1 = Hom.id X := hom_uniq C h (hφ 1) fun z => by
    rw [map_one]
    exact Subtype.ext (Category.comp_id _)
  have h2 : ∀ a b, φ (a * b) = Hom.comp (φ a) (φ b) := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.comp_app, hφ b, hφ a, map_mul]; rfl
  have h3 : ∀ a b, φ (a + b) = φ a + φ b := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.add_app, hφ a, hφ b, map_add, LinearMap.add_apply, map_add]
  exact ⟨RingHom.mk' { toFun := φ, map_one' := h1, map_mul' := h2 } h3, hφ⟩
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation Complex
noncomputable section
namespace UnitaryShimuraModels.UniformizationSameClass
open AbS Lvc RosatiCalculusLemmas
section gen
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
def pi1 (X : AbS R g) : Hom (RosatiCalculusLemmas.sq X) X := ⟨⟨pullback.fst X.f X.f, rfl⟩, fun t x y =>
  (RelativeGroupLaw.prodFstPt_mul X.L X.L t x y)⟩
def pi2 (X : AbS R g) : Hom (RosatiCalculusLemmas.sq X) X := ⟨⟨pullback.snd X.f X.f, pullback.condition.symm⟩, fun t x y =>
  (RelativeGroupLaw.prodSndPt_mul X.L X.L t x y)⟩
def lin (α β : End X) : Hom (RosatiCalculusLemmas.sq X) X := Hom.comp (End.h α) (pi1 X) + Hom.comp (End.h β) (pi2 X)
theorem app_lin (α β : End X) {T : SmallScheme₄} (t : T ⟶ Sp R) (z : (RosatiCalculusLemmas.sq X).Pt t) :
    Hom.app (lin α β) t z = α • Hom.app (pi1 X) t z + β • Hom.app (pi2 X) t z := by
  rw [lin, Hom.add_app, Hom.comp_app, Hom.comp_app]; rfl
abbrev Bd (M : X.A.Modules) (a a' : End X) : (RosatiCalculusLemmas.sq X).A.Modules :=
  pb (Hom.m (lin 1 a)) M ⊗ (pb (Hom.m (lin a' 0)) M ⊗ pb (Hom.m (lin 0 1)) M)
abbrev SecondSquareBundle (M : X.A.Modules) (a a' : End X) : (RosatiCalculusLemmas.sq X).A.Modules :=
  pb (Hom.m (lin a' 1)) M ⊗ (pb (Hom.m (lin 1 0)) M ⊗ pb (Hom.m (lin 0 a)) M)
variable {M : X.A.Modules}
theorem invertible_pullback_triple_tensor (h : Inv M) (φ ψ χ : Hom (RosatiCalculusLemmas.sq X) X) :
    Inv (pb (Hom.m φ) M ⊗ (pb (Hom.m ψ) M ⊗ pb (Hom.m χ) M)) :=
  (h.pullback _).tensor_monoidalV2 ((h.pullback _).tensor_monoidalV2 (h.pullback _))
theorem ev3 {T : SmallScheme₄} (s : T ⟶ Sp R) {t : T ⟶ Sp R} (h : Inv M) (φ ψ χ : Hom (RosatiCalculusLemmas.sq X) X) (z : (RosatiCalculusLemmas.sq X).Pt t)
    (h' : Inv (pb (Hom.m φ) M ⊗ (pb (Hom.m ψ) M ⊗ pb (Hom.m χ) M))) :
    ev s h' z = ev s h (Hom.app φ t z) + (ev s h (Hom.app ψ t z) + ev s h (Hom.app χ t z)) := by
  have e : ∀ φ : Hom (RosatiCalculusLemmas.sq X) X, ev s (h.pullback (Hom.m φ)) z = ev s h (Hom.app φ t z) :=
    fun φ => ev_pullback s h _ _ z (Hom.app φ t z) rfl
  rw [ev_tensor s (h.pullback _) ((h.pullback _).tensor_monoidalV2 (h.pullback _)) h' z,
    ev_tensor s (h.pullback _) (h.pullback _) _ z, e φ, e ψ, e χ]
theorem lam_of_sameCl (h : Inv M) (a a' : End X) (sc : SameCl (RosatiCalculusLemmas.sq X) (Bd M a a') (SecondSquareBundle M a a')) :
    Lam (t0 X) h (p1 X) (a • p2 X) = Lam (t0 X) h (a' • p1 X) (p2 X) := by
  let u : (RosatiCalculusLemmas.sq X).Pt (t0 X) := prodPairPt (p1 X) (0 : X.Pt (t0 X))
  let v : (RosatiCalculusLemmas.sq X).Pt (t0 X) := prodPairPt (0 : X.Pt (t0 X)) (p2 X)
  let w : (RosatiCalculusLemmas.sq X).Pt (t0 X) := prodPairPt (p1 X) (p2 X)
  have huv : u + v = w := by
    refine (RelativeGroupLaw.prodPairPt_mul_prodPairPt X.L X.L _ _ _ _ _).trans ?_
    rw [show X.L.mul _ (p1 X) (0 : X.Pt (t0 X)) = p1 X from add_zero (p1 X),
      show X.L.mul _ (0 : X.Pt (t0 X)) (p2 X) = p2 X from zero_add (p2 X)]
  have u1 : Hom.app (pi1 X) _ u = p1 X := Subtype.ext (pullback.lift_fst _ _ _)
  have u2 : Hom.app (pi2 X) _ u = 0 := Subtype.ext (pullback.lift_snd _ _ _)
  have v1 : Hom.app (pi1 X) _ v = 0 := Subtype.ext (pullback.lift_fst _ _ _)
  have v2 : Hom.app (pi2 X) _ v = p2 X := Subtype.ext (pullback.lift_snd _ _ _)
  have w1 : Hom.app (pi1 X) _ w = p1 X := Subtype.ext (pullback.lift_fst _ _ _)
  have w2 : Hom.app (pi2 X) _ w = p2 X := Subtype.ext (pullback.lift_snd _ _ _)
  have := same_pts (X := RosatiCalculusLemmas.sq X) (t0 X) (w0 _) (invertible_pullback_triple_tensor h _ _ _) (invertible_pullback_triple_tensor h _ _ _) sc u v
  unfold Lam at this ⊢
  rw [huv] at this
  simp only [ev3 (t0 X) h, app_lin, u1, u2, v1, v2, w1, w2, one_smul, zero_smul, smul_zero, add_zero,
    zero_add] at this
  rw [← sub_eq_zero] at this ⊢
  refine Eq.trans ?_ this
  abel
end gen
end UnitaryShimuraModels.UniformizationSameClass
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.RiemannForm Complex
noncomputable section
namespace UnitaryShimuraModels.UniformizationSameClass
open AbS Lvc RosatiCalculusLemmas
variable {g g' : ℕ} {X : AbS ℂ g} {Γ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Γ.toAddSubgroup)}
theorem W_mul {Y : AbS ℂ g'} {P Q : Y.A.Modules} (hP : Inv P) (hQ : Inv Q) {n : ℕ} (hn : 0 < n) {x y : Y.P ℂ}
    (hx : n • x = 0) (hy : n • y = 0) {c d : ℂ} (h1 : W Y P n x y c) (h2 : W Y Q n x y d) :
    W Y (P ⊗ Q) n x y (c * d) :=
  isLevelPairingValue_mul_of_iso_tensor ℂ Y.f Y.L Y.comm Y.bundle P hP Q hQ _ ⟨Iso.refl _⟩ n
    (Nat.cast_ne_zero.2 hn.ne') _ _ (tors hx) (tors hy) _ _ h1 h2
theorem ind_one (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) : Un.Ind h h LinearMap.id (End.h (1 : End X)) :=
  fun z => one_smul (End X) (Un.pt h z)
theorem ind_zero (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) : Un.Ind h h 0 (End.h (0 : End X)) :=
  fun z => (zero_smul (End X) (Un.pt h z)).trans (by simp)
def val (s : ℝ) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (n : ℕ) (a b : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (s * E a b / n : ℝ))
theorem W_lin (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) {s : ℝ} {M : X.A.Modules} {E} (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e M E)
    {α β : End X} {Tα Tβ} (iα : Un.Ind h h Tα (End.h α)) (iβ : Un.Ind h h Tβ (End.h β)) {n : ℕ} (hn : 0 < n)
    {x y : (RosatiCalculusLemmas.sq X).P ℂ} (hx : n • x = 0) {a₁ a₂ b₁ b₂} (ha₁ : a₁ ∈ Γ) (ha₂ : a₂ ∈ Γ) (hb₁ : b₁ ∈ Γ) (hb₂ : b₂ ∈ Γ)
    (x₁ : Hom.app (pi1 X) _ x = Un.pt h ((n : ℂ)⁻¹ • a₁)) (x₂ : Hom.app (pi2 X) _ x = Un.pt h ((n : ℂ)⁻¹ • a₂))
    (y₁ : Hom.app (pi1 X) _ y = Un.pt h ((n : ℂ)⁻¹ • b₁)) (y₂ : Hom.app (pi2 X) _ y = Un.pt h ((n : ℂ)⁻¹ • b₂)) :
    W (RosatiCalculusLemmas.sq X) (pb (Hom.m (lin α β)) M) n x y (val s E n (Tα a₁ + Tβ a₂) (Tα b₁ + Tβ b₂)) := by
  have key : ∀ {z : (RosatiCalculusLemmas.sq X).P ℂ} {c₁ c₂}, Hom.app (pi1 X) _ z = Un.pt h ((n : ℂ)⁻¹ • c₁) →
      Hom.app (pi2 X) _ z = Un.pt h ((n : ℂ)⁻¹ • c₂) →
      Hom.app (lin α β) _ z = Un.pt h ((n : ℂ)⁻¹ • (Tα c₁ + Tβ c₂)) := fun z₁ z₂ => by
    rw [app_lin, z₁, z₂, smul_add, map_add, ← Tα.map_smul, ← Tβ.map_smul, ← iα, ← iβ]
    rfl
  refine W.pb _ hx ?_
  rw [key x₁ x₂, key y₁ y₂]
  exact Un.pair_W h p hn (add_mem (iα.mem ha₁) (iβ.mem ha₂)) (add_mem (iα.mem hb₁) (iβ.mem hb₂))
theorem val_mul_three_eq (s : ℝ) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (n : ℕ) {a a' b b' c c' d d' f f' k k' : Fin g → ℂ}
    (H : E a a' + (E b b' + E c c') = E d d' + (E f f' + E k k')) :
    val s E n a a' * (val s E n b b' * val s E n c c') = val s E n d d' * (val s E n f f' * val s E n k k') := by
  unfold val
  simp only [← Complex.exp_add]
  congr 1
  have : E a a' = E d d' + (E f f' + E k k') - (E b b' + E c c') := by linarith
  rw [this]; push_cast; ring
theorem sameCl_sq (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) {s : ℝ} {M : X.A.Modules} {E} (hM : Inv M)
    (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e M E) {a a' : End X} {T T'} (ia : Un.Ind h h T (End.h a))
    (ia' : Un.Ind h h T' (End.h a')) (adj : ∀ z w, E (T z) w = E z (T' w))
    (adj' : ∀ z w, E (T' z) w = E z (T w)) : SameCl (RosatiCalculusLemmas.sq X) (Bd M a a') (SecondSquareBundle M a a') := by
  refine Un.cl_of_W (invertible_pullback_triple_tensor hM _ _ _) (invertible_pullback_triple_tensor hM _ _ _) fun n x y hn hx hy => ?_
  have tor : ∀ {z : (RosatiCalculusLemmas.sq X).P ℂ} (φ : Hom (RosatiCalculusLemmas.sq X) X), n • z = 0 → n • Hom.app φ _ z = 0 := fun φ hz => by
    rw [← map_nsmul, hz, map_zero]
  obtain ⟨a₁, ha₁, x₁⟩ := Un.tors_pt h hn (tor (pi1 X) hx)
  obtain ⟨a₂, ha₂, x₂⟩ := Un.tors_pt h hn (tor (pi2 X) hx)
  obtain ⟨b₁, hb₁, y₁⟩ := Un.tors_pt h hn (tor (pi1 X) hy)
  obtain ⟨b₂, hb₂, y₂⟩ := Un.tors_pt h hn (tor (pi2 X) hy)
  have L := fun {α β : End X} {Tα Tβ} (iα : Un.Ind h h Tα (End.h α)) (iβ : Un.Ind h h Tβ (End.h β)) =>
    W_lin h p iα iβ hn hx ha₁ ha₂ hb₁ hb₂ x₁ x₂ y₁ y₂
  have i1 := ind_one h
  have i0 := ind_zero h
  have hp := fun φ : Hom (RosatiCalculusLemmas.sq X) X => hM.pullback (Hom.m φ)
  have mul3 : ∀ {φ ψ χ : Hom (RosatiCalculusLemmas.sq X) X} {c d f}, W (RosatiCalculusLemmas.sq X) (pb (Hom.m φ) M) n x y c →
      W (RosatiCalculusLemmas.sq X) (pb (Hom.m ψ) M) n x y d → W (RosatiCalculusLemmas.sq X) (pb (Hom.m χ) M) n x y f →
      W (RosatiCalculusLemmas.sq X) (pb (Hom.m φ) M ⊗ (pb (Hom.m ψ) M ⊗ pb (Hom.m χ) M)) n x y (c * (d * f)) :=
    fun w₁ w₂ w₃ => W_mul (hp _) ((hp _).tensor_monoidalV2 (hp _)) hn hx hy w₁ (W_mul (hp _) (hp _) hn hx hy w₂ w₃)
  let I₀ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := LinearMap.id
  let Z₀ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := 0
  refine ⟨_, ?_, mul3 (L i1 ia) (L ia' i0) (L i0 i1), ?_⟩
  · simp [val, Complex.exp_ne_zero]
  · rw [val_mul_three_eq s E n (d := T' a₁ + I₀ a₂) (d' := T' b₁ + I₀ b₂)
      (f := I₀ a₁ + Z₀ a₂)
      (f' := I₀ b₁ + Z₀ b₂)
      (k := Z₀ a₁ + T a₂) (k' := Z₀ b₁ + T b₂)]
    · exact mul3 (L ia' i1) (L i1 i0) (L i0 ia)
    · simp only [I₀, Z₀, LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add, map_add, LinearMap.add_apply,
        adj a₂ b₁, adj' a₁ b₂]
      ring
end UnitaryShimuraModels.UniformizationSameClass
open UnitaryShimuraModels.UniformizationSameClass UnitaryShimuraModels.AbS in
theorem UnitaryShimuraModels.rosatiOfAdjointForm_holds : UnitaryShimuraModels.RosatiOfAdjointForm := by
  intro g X Γ e h s M E O _ _ i T _ hM p hI adj
  refine (UnitaryShimuraModels.RosatiCalculusLemmas.rosati_iff_mumfordClass i hM).2 fun b => lam_of_sameCl hM (i b) (i (star b)) ?_
  refine sameCl_sq h hM p (hI b) (hI (star b)) (adj b) fun z w => ?_
  rw [adj (star b) z w, star_star]
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.ProfiniteIntegerUnits
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem lat_fg (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (L : Submodule ℤ B) (h : ∀ y ∈ L, (x⁻¹).val * (1 ⊗ₜ[k] y) ∈ Un.Bd.ComapAdelicLattice b) : L.FG := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((Un.Bd.isCompact_comapAdelicLattice b).image (continuous_const_mul x.val))
  refine fg_of_nsmul_mem_adelicBasisLattice e M hM L fun y hy => hs _ ⟨_, h y hy, ?_⟩
  change x.val * ((x⁻¹).val * _) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem lat_dense (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (z : Ad k ⊗[k] B) :
    ∃ y : B, z - (x⁻¹).val * (1 ⊗ₜ[k] y) ∈ Un.Bd.ComapAdelicLattice b := by
  have hc : Continuous fun w : Ad k ⊗[k] B => z - (x⁻¹).val * w :=
    continuous_const.sub (continuous_const_mul _)
  obtain ⟨y, hy⟩ := (dense_B (E := k) (B := B)).exists_mem_open ((Un.Bd.isOpen_comapAdelicLattice b).preimage hc)
    ⟨x.val * z, by
      change z - (x⁻¹).val * (x.val * z) ∈ (Un.Bd.ComapAdelicLattice b : Set _)
      rw [← mul_assoc, Units.inv_mul, one_mul, sub_self]
      exact zero_mem _⟩
  exact ⟨y, hy⟩
end UnitaryShimuraModels.ProfiniteIntegerUnits
namespace UnitaryShimuraModels
theorem latticeFGAndDense_holds₂ : LatticeFGAndDense := fun c τ => by
  refine ⟨ProfiniteIntegerUnits.lat_fg c.b τ.x _ fun y hy => hy, fun y => ?_, fun z => ProfiniteIntegerUnits.lat_dense c.b τ.x z⟩
  obtain ⟨n, hn, h⟩ := c.D.tors (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)))
  refine ⟨n, hn, ?_⟩
  change c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y))) ∈ c.D.Λ
  rwa [TensorProduct.tmul_smul, mul_smul_comm, map_nsmul]
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
open AbS
theorem exists_zeta (u : RatModInt ≃+ RatModInt) (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ ζ : Multiplicative RatModInt →* ℂˣ,
    Function.Injective ζ ∧ ∀ r : ℚ, ((ζ (Multiplicative.ofAdd (u (r : RatModInt))) : ℂˣ) : ℂ) =
      exp (2 * Real.pi * I * ((s * r : ℝ) : ℂ)) := by
  have hsi : ∀ r : ℚ, (∃ n : ℤ, (s * r : ℝ) = n) ↔ ∃ n : ℤ, r = n := fun r => by
    rcases hs with rfl | rfl
    · simp only [one_mul]
      exact ⟨fun ⟨n, h⟩ => ⟨n, by exact_mod_cast h⟩, fun ⟨n, h⟩ => ⟨n, by rw [h]; simp⟩⟩
    · constructor
      · rintro ⟨n, h⟩
        exact ⟨-n, by have : (r : ℝ) = ((-n : ℤ) : ℝ) := by push_cast; linarith
                      exact_mod_cast this⟩
      · rintro ⟨n, rfl⟩
        exact ⟨-n, by push_cast; ring⟩
  have hex : ∀ r : ℚ, exp (2 * Real.pi * I * ((s * r : ℝ) : ℂ)) = 1 ↔ ∃ n : ℤ, r = n := fun r => by
    rw [Complex.exp_eq_one_iff, ← hsi]
    constructor
    · rintro ⟨n, h⟩
      refine ⟨n, ?_⟩
      have : ((s * r : ℝ) : ℂ) = n := by
        have h2 := Complex.two_pi_I_ne_zero
        apply mul_left_cancel₀ h2
        rw [h]; ring
      exact_mod_cast this
    · rintro ⟨n, h⟩
      refine ⟨n, ?_⟩
      rw [h]; push_cast; ring
  let f : ℚ →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun r => Additive.ofMul (Units.mk0 (exp (2 * Real.pi * I * ((s * r : ℝ) : ℂ))) (Complex.exp_ne_zero _)))
    fun a b => by
      rw [← ofMul_mul]
      congr 1
      ext
      simp only [Units.val_mk0, Units.val_mul, ← Complex.exp_add]
      congr 1
      push_cast; ring
  have hk : AddSubgroup.zmultiples (1 : ℚ) ≤ f.ker := by
    rintro _ ⟨n, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Additive.toMul.injective
    ext
    simpa [f] using (hex (n • (1 : ℚ))).2 ⟨n, by simp⟩
  let F₀ : RatModInt →+ Additive ℂˣ := QuotientAddGroup.lift _ f hk
  have hF₀ : ∀ r : ℚ, ((Additive.toMul (F₀ (r : RatModInt)) : ℂˣ) : ℂ) = exp (2 * Real.pi * I * ((s * r : ℝ) : ℂ)) :=
    fun r => rfl
  let F : RatModInt →+ Additive ℂˣ := F₀.comp u.symm.toAddMonoidHom
  let ζ : Multiplicative RatModInt →* ℂˣ :=
    { toFun := fun x => Additive.toMul (F (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  refine ⟨ζ, ?_, fun r => ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (u.symm (Multiplicative.toAdd x))
    have h1 : ((Additive.toMul (F₀ (r : RatModInt)) : ℂˣ) : ℂ) = 1 := by
      have : F₀ (r : RatModInt) = F (Multiplicative.toAdd x) := by
        change F₀ _ = F₀ _
        exact congrArg F₀ hr
      rw [this]
      have h2 : ζ x = Additive.toMul (F (Multiplicative.toAdd x)) := rfl
      rw [← h2, hx]; rfl
    rw [hF₀, hex] at h1
    obtain ⟨n, hn⟩ := h1
    have h3 : ((r : ℚ) : RatModInt) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨n, by rw [hn]; simp⟩
    have h4 : u.symm (Multiplicative.toAdd x) = 0 := by
      have e : (QuotientAddGroup.mk r : RatModInt) = ((r : ℚ) : RatModInt) := rfl
      rw [← hr, e, h3]
    have h5 : Multiplicative.toAdd x = 0 := u.symm.injective (by rw [h4, map_zero])
    exact Multiplicative.toAdd.injective h5
  · have : ζ (Multiplicative.ofAdd (u (r : RatModInt))) = Additive.toMul (F₀ (r : RatModInt)) := by
      change Additive.toMul (F₀ (u.symm (u (r : RatModInt)))) = _
      rw [AddEquiv.symm_apply_apply]
    rw [this]
    exact hF₀ r
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
open AbS
variable {c : UnitaryAlgebraSetting} {τ : c.Tri} (C : Cx τ)
theorem den (y : c.D.V) : ∃ yB : c.B, y - th τ yB ∈ c.D.Λ := by
  obtain ⟨yB, h⟩ := (latticeFGAndDense_holds₂ c τ).2.2 (c.b.eV y)
  refine ⟨yB, ?_⟩
  rw [map_sub, AddEquiv.symm_apply_apply] at h
  exact h
theorem psi_val {y y' : c.D.V} {yB yB' : c.B} (m : ℕ) (h1 : y - th τ yB ∈ c.D.Λ) (h2 : y' - th τ yB' ∈ c.D.Λ)
    (hy : m • y ∈ c.D.Λ) (hy' : m • y' ∈ c.D.Λ) :
    c.D.ψ (m • y) y' = C.u (((m : ℚ) * (C.q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star yB * (τ.β : c.B) * yB')) : ℚ) : ℚ) : RatModInt) := by
  obtain ⟨l, rfl⟩ : ∃ l, y = th τ yB + l := ⟨y - th τ yB, by abel⟩
  obtain ⟨l', rfl⟩ : ∃ l', y' = th τ yB' + l' := ⟨y' - th τ yB', by abel⟩
  have h1' : l ∈ c.D.Λ := by simpa using h1
  have h2' : l' ∈ c.D.Λ := by simpa using h2
  have a1 : c.D.ψ (m • (th τ yB + l)) l' = 0 := (c.D.perf _).1 hy _ h2'
  have a2 : m • th τ yB' ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hy' (Submodule.smul_of_tower_mem _ m h2')
    rwa [smul_add, add_sub_cancel_right] at this
  have a3 : c.D.ψ l (m • th τ yB') = 0 := (c.D.perf _).1 h1' _ a2
  have a4 : m • c.D.ψ l (th τ yB') = 0 := by rw [← map_nsmul]; exact a3
  rw [map_add, a1, add_zero, smul_add, map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply,
    map_nsmul, AddMonoidHom.nsmul_apply, a4, add_zero]
  have := C.form yB yB'
  change c.D.ψ (th τ yB) (th τ yB') = _ at this
  rw [this, ← map_nsmul]
  congr 1
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem pt_eq_zero_iff_mem_lattice₂ {y : c.B} : Un.pt h (C.j y) = 0 ↔ y ∈ TripleLattice c τ := by
  rw [Un.pt_zero, C.mem]
theorem exists_eta : ∃ η : c.D.V →+ X.P ℂ, ∀ y yB, y - th τ yB ∈ c.D.Λ → η y = Un.pt h (C.j yB) := by
  choose lf hlf using den (τ := τ)
  have key : ∀ yB yB', th τ yB - th τ yB' ∈ c.D.Λ → Un.pt h (C.j yB) = Un.pt h (C.j yB') := fun a b hab => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, pt_eq_zero_iff_mem_lattice₂, ← th_mem, map_sub]
    exact hab
  refine ⟨AddMonoidHom.mk' (fun y => Un.pt h (C.j (lf y))) fun a b => ?_, fun y yB hy => key _ _ ?_⟩
  · rw [← map_add, ← map_add]
    refine key _ _ ?_
    have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hlf a) (hlf b)) (hlf (a + b))
    convert this using 1
    simp only [map_add]; abel
  · have := c.D.Λ.sub_mem hy (hlf y)
    convert this using 1
    abel
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
open AbS
variable {c : UnitaryAlgebraSetting} {τ : c.Tri} (C : Cx τ)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem exists_mark (i : c.D.O →+* End X) (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b))) {M : X.A.Modules}
    (hp : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg X.f X.L C.Γ e M C.E) :
    ∃ μ : Mark c.D X i M 1, ∀ y, μ.η (th τ y) = Un.pt h (C.j y) := by
  have := cz c
  obtain ⟨η, hη⟩ := exists_eta C h
  obtain ⟨ζ, ζi, hζ⟩ := exists_zeta C.u c.sg c.hsg
  have hj0 : ∀ y, η (th τ y) = Un.pt h (C.j y) := fun y => hη _ y (by simp [c.D.Λ.zero_mem])
  refine ⟨⟨η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ζ, ζi, fun m y y' hm hy hy' => ?_⟩, hj0⟩
  · obtain ⟨yB, hB⟩ := den (τ := τ) y
    have h1 : b • y - th τ (yB * (c.b.eO b).unop) ∈ c.D.Λ := by
      rw [th_lin, ← smul_sub]
      exact c.D.Λ.smul_mem b hB
    rw [hη _ _ h1, hη _ _ hB, orderActionOnPoints, hi b, C.ActionEquivariant]
  · obtain ⟨yB, hB⟩ := den (τ := τ) y
    rw [hη _ _ hB, pt_eq_zero_iff_mem_lattice₂ C h, ← th_mem]
    constructor
    · intro hh
      have := c.D.Λ.add_mem hB hh
      simpa using this
    · intro hh
      have := c.D.Λ.sub_mem hh hB
      simpa using this
  · obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hn hx
    obtain ⟨l, rfl⟩ := C.all a ha
    refine ⟨th τ ((n : ℚ)⁻¹ • l), ?_⟩
    rw [hj0]
    congr 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : l = n • ((n : ℚ)⁻¹ • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    nth_rw 2 [e1]
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · rw [one_mul] 
    obtain ⟨yB, hB⟩ := den (τ := τ) y
    obtain ⟨yB', hB'⟩ := den (τ := τ) y'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have mem : ∀ {y : c.D.V} {yB : c.B}, y - th τ yB ∈ c.D.Λ → m • y ∈ c.D.Λ → C.j (m • yB) ∈ C.Γ := fun {y yB} h1 h2 => by
      rw [C.mem, ← th_mem, map_nsmul]
      have := c.D.Λ.sub_mem h2 (Submodule.smul_of_tower_mem _ m h1)
      rwa [smul_sub, sub_sub_cancel] at this
    have pe : ∀ yB : c.B, (m : ℂ)⁻¹ • C.j (m • yB) = C.j yB := fun yB => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm', one_smul]
    have W := Un.pair_W h hp hm (mem hB hy) (mem hB' hy')
    rw [pe, pe] at W
    rw [hη _ _ hB, hη _ _ hB', psi_val C m hB hB' hy hy', hζ]
    have e2 : C.E (C.j (m • yB)) (C.j (m • yB')) = (m : ℝ) * (m : ℝ) * C.E (C.j yB) (C.j yB') := by
      have s1 : ∀ y : c.B, C.j (m • y) = (m : ℝ) • C.j y := fun y => by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      simp only [s1, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have e3 : c.sg * C.E (C.j (m • yB)) (C.j (m • yB')) / (m : ℝ) = c.sg *
        (((m : ℚ) * (C.q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star yB * (τ.β : c.B) * yB')) : ℚ) : ℚ) : ℝ) := by
      rw [e2, C.FormEqTrace]
      push_cast
      field_simp
    rw [e3] at W
    exact W
end UnitaryShimuraModels.UniformisationSurjectivity
end
end
