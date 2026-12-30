import Gln.ArtinConjecture.AllFields.Chains.Kunneth
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.EquivariantRecursion
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch Shuffle KunnethModels Models
variable {R Γ Γ' I J A B M N T : Type} [CommRing R] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B}

theorem exists_alexanderWhitney_eilenbergZilber (v : Φ.Valid) (w : Ψ.Valid) : ∃ f : Module.End R (Φ.Ch ⊗[R] Ψ.Ch), Htpy R 0 f id ∧ ∀ s t, ∀ a ∈ Φ.sub s, ∀ b ∈ Ψ.sub t,
    f (Φ.of s a ⊗ₜ Ψ.of t b) = ez (AlexanderWhitney fun t u => Φ.of (t.map Prod.fst) a ⊗ₜ[R] Ψ.of (u.map Prod.snd) b) s t := by
  have c := (chain_alexanderWhitney I J).comp (chain_eilenbergZilber I J)
  have u := univ_pair v w
  obtain ⟨f, g, -⟩ := c.exists v w u u
  refine ⟨f, c.htpy v w u f g, ?_⟩
  rintro (_ | ⟨x, s⟩) (_ | ⟨y, t⟩) a ha b hb; iterate 3 simp
  refine (g (⟨x, s⟩, ⟨y, t⟩) a ha b hb).trans ?_
  simp only [map_eilenbergZilber₂]
  refine eilenbergZilber_congr₂ fun r ne _ _ _ => ?_
  obtain ⟨z, r, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [b₁, ev_of, map_alexanderWhitney₂, ev_b₂ (fun s t => Φ.of s a ⊗ₜ[R] Ψ.of t b) (by simp) (by simp)]; rfl

variable {q : ℕ} [AddCommGroup M] [Module (Cyc R q) M] [DifferentialGrading M] [AddCommGroup N] [Module (Cyc R q) N] [DifferentialGrading N]

def times (up : Φ.Ch →ₛₗ[algebraMap R (Cyc R q)] M) (ω : Fix R q N) : Φ.Ch →ₗ[R] Fix R q (M ⊗[Cyc R q] N) where
  toFun x k := up (Φ.scale (fun i => (-1) ^ (k * i.natAbs)) x) ⊗ₜ ω k
  map_add' _ _ := by simp only [map_add, TensorProduct.add_tmul]; rfl
  map_smul' _ _ := by simp only [map_smulₛₗ]; rfl

variable {up : Φ.Ch →ₛₗ[algebraMap R (Cyc R q)] M} {ω : Fix R q N}

theorem times_at {i : ℕ} {x} (m : x ∈ DifferentialGrading.X i) (k) : times up ω x k = ((-1 : ℤ) ^ k) ^ i • (up x ⊗ₜ[Cyc R q] ω k) := by
  have : Φ.scale (fun i => (-1) ^ (k * i.natAbs)) x = ((-1 : ℤ) ^ k) ^ i • x := by rw [Sys.scale_apply _ m, ← Int.cast_smul_eq_zsmul R]; simp [pow_mul]
  exact (congrArg (up · ⊗ₜ[Cyc R q] ω k) this).trans (by simp only [map_zsmul]; rfl)

theorem isHom_times (v : Φ.Valid) (hM : IsDifferentialGraded (Cyc R q) M) (hN : IsDifferentialGraded (Cyc R q) N) (h : IsHom 0 up) {e} (m : ω ∈ DifferentialGrading.X e) (c : d ω = 0) :
    IsHom e (times up ω) := by
  refine ⟨fun i x hx => mem_iff.2 fun k => tmul_mem (h.deg (n := i) ?_) (mem_iff.1 m k) (by omega),
    KunnethModels.ind v.isDifferentialGraded₂ (fun i x hx => ext fun k => ?_) (by simp +contextual)⟩
  · rw [Sys.scale_apply _ hx]; exact v.isDifferentialGraded₂.smul_mem _ hx
  have u : up x ∈ DifferentialGrading.X i := by simpa using h.deg hx
  have e : times up ω (d x) k = ((-1 : ℤ) ^ k) ^ (i + 1) • (up (d x) ⊗ₜ[Cyc R q] ω k) := by
    rcases i with _ | i
    · have : d x = 0 := Sys.mem_of_deg (S := ⊥) d (fun s a m l => by
        obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 (show s.length = 1 by omega); simp [v.d_of m, ArtinSoluble.Z.K.cob_cons]) hx
      simp [this]
    · rw [times_at (i := i) (by simpa using v.isDifferentialGraded₂.d_mem hx)]; rcases neg_one_pow_eq_or ℤ k with a | a <;> simp [pow_succ, a]
  have z : up x ⊗ₜ[Cyc R q] d ω k = 0 := by simp [c]
  rw [e]
  rcases k with _ | k
  · rw [d_zero] at z ⊢; simp [times_at hx, d_tmul hM hN u, z, h.comm]
  · simp only [d_succ, TensorProduct.tmul_add, TensorProduct.tmul_smul] at z
    simp only [d_succ, times_at hx, map_zsmul, d_tmul hM hN u, h.comm]
    rw [smul_comm (per R q k), eq_neg_of_add_eq_zero_right z]
    rcases neg_one_pow_eq_or ℤ k with a | a <;> rcases neg_one_pow_eq_or ℤ i with b | b <;> simp [pow_succ, a, b] <;> abel

end ArtinAllFields.Zeta.AmalgamCycle
