import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section

theorem keep_pow {K L : Type} [Field K] [Field L] [Algebra K L] (g : L ≃ₐ[K] L) (P : ValuationSubring L)
    (hg : ∀ z : L, z ∈ P ↔ g z ∈ P) (e : ℕ) : ∀ z : L, z ∈ P ↔ (g ^ e) z ∈ P := by
  induction e with
  | zero => intro z; rw [pow_zero, AlgEquiv.one_apply]
  | succ e ih => intro z; rw [pow_succ, AlgEquiv.mul_apply, hg z, ih]

theorem keep_conj {K L : Type} [Field K] [Field L] [Algebra K L] (w w' g : L ≃ₐ[K] L)
    (O O' P : ValuationSubring L) (hw : ∀ z : L, z ∈ O ↔ w z ∈ P) (hw' : ∀ z : L, z ∈ O' ↔ w' z ∈ P)
    (hg : ∀ z : L, z ∈ P ↔ g z ∈ P) : ∀ z : L, z ∈ O ↔ (w'⁻¹ * g * w) z ∈ O' := by
  intro z
  rw [hw z, hw' _, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  exact hg _

variable {k : Type} [Field k] [CharZero k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {L : Type} [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L] [Algebra M L] [IsScalarTower (RatFunc k) M L] [IsScalarTower k M L]

theorem exists_place_comap_eq₄ (W : Place k M) : ∃ Wt : Place k L, Wt.1.comap (algebraMap M L) = W.1 := by
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := L) W.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · rw [IsScalarTower.algebraMap_apply k M L, ← ValuationSubring.mem_comap, hO]
    exact W.2.1 c
  · apply W.2.2
    rw [← hO, h]
    ext x
    simp [ValuationSubring.mem_comap]

theorem liesOver_up (W : Place k M) (Wt : Place k L) (h : Wt.1.comap (algebraMap M L) = W.1) (d : k)
    (hW : LiesOver W (X - C d)) : LiesOver Wt (X - C d) := by
  have key : ∀ m : M, algebraMap M L m ∈ Wt.1 ↔ m ∈ W.1 := fun m => by
    rw [← ValuationSubring.mem_comap, h]
  unfold LiesOver at hW ⊢
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hW ⊢
  rw [IsScalarTower.algebraMap_apply (RatFunc k) M L]
  rcases hW with h0 | hinv
  · left; rw [h0, map_zero]
  · right; rw [← map_inv₀, key]; exact hinv

theorem conj_ex [IsGalois (RatFunc k) L] (Wt P : Place k L) (d : k) (h1 : LiesOver Wt (X - C d))
    (h2 : LiesOver P (X - C d)) : ∃ w : L ≃ₐ[RatFunc k] L, ∀ z : L, z ∈ Wt.1 ↔ w z ∈ P.1 := by
  have hc := comap_eq_of_liesOver (monic_X_sub_C d) (irreducible_X_sub_C d) h1 h2
  exact AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois Wt.1 P.1 (fun x => by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hc])

theorem place_eq_of (W W' : Place k M) (Wt Wt' : Place k L) (hc : Wt.1.comap (algebraMap M L) = W.1)
    (hc' : Wt'.1.comap (algebraMap M L) = W'.1) (σ : L ≃ₐ[M] L) (h : ∀ z : L, z ∈ Wt.1 ↔ σ z ∈ Wt'.1) :
    W = W' := by
  apply Subtype.ext
  ext m
  rw [← hc, ← hc', ValuationSubring.mem_comap, ValuationSubring.mem_comap, h, AlgEquiv.commutes]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
