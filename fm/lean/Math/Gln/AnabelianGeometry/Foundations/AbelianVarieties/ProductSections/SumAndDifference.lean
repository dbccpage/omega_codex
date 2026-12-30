import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem rg_external_product (T T' : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {d g : T.M → Ω}
    {d' g' : T'.M → Ω} (hR : T.IsRationalPeriodicFunction L d g) (hR' : T'.IsRationalPeriodicFunction L d' g') :
    (T.prod T').IsRationalPeriodicFunction L (fun X : T.M × T'.M => d X.1 * d' X.2)
      (fun X : T.M × T'.M => g X.1 * g' X.2) := by
  refine ⟨fun X hX => ⟨?_, ?_, ?_⟩, fun s X hs hX => ?_⟩
  · have h1 : d X.1 ≠ 0 := left_ne_zero_of_mul hX
    have h2 : d' X.2 ≠ 0 := right_ne_zero_of_mul hX
    have m1 := (hR.1 X.1 h1).1
    have m2 := (hR'.1 X.2 h2).1
    have e1 : L ⊔ T.fl X.1 ≤ L ⊔ (T.prod T').fl X :=
      sup_le_sup_left (le_sup_left : T.fl X.1 ≤ T.fl X.1 ⊔ T'.fl X.2) L
    have e2 : L ⊔ T'.fl X.2 ≤ L ⊔ (T.prod T').fl X :=
      sup_le_sup_left (le_sup_right : T'.fl X.2 ≤ T.fl X.1 ⊔ T'.fl X.2) L
    exact mul_mem (e1 m1) (e2 m2)
  · intro y hy
    have hy' := AddSubgroup.mem_prod.1 hy
    have h1 : d X.1 ≠ 0 := left_ne_zero_of_mul hX
    have h2 : d' X.2 ≠ 0 := right_ne_zero_of_mul hX
    show g (X.1 + y.1) * g' (X.2 + y.2) = g X.1 * g' X.2
    rw [(hR.1 X.1 h1).2.1 y.1 hy'.1, (hR'.1 X.2 h2).2.1 y.2 hy'.2]
  · intro σ hσ
    have h1 : d X.1 ≠ 0 := left_ne_zero_of_mul hX
    have h2 : d' X.2 ≠ 0 := right_ne_zero_of_mul hX
    show g (σ • X.1) * g' (σ • X.2) = σ (g X.1 * g' X.2)
    rw [(hR.1 X.1 h1).2.2 σ hσ, (hR'.1 X.2 h2).2.2 σ hσ, map_mul]
  · have h1 : d (T.red s X.1) ≠ 0 := left_ne_zero_of_mul hX
    have h2 : d' (T'.red s X.2) ≠ 0 := right_ne_zero_of_mul hX
    exact ThetaVarietyData.specializesTo_mul₄ (hR.2 s X.1 hs h1) (hR'.2 s X.2 hs h2)


theorem rg_comp_of_commute_reduction (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {d g : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g)
    (φ : T.M × T.M →+ T.M) (hfl : ∀ X : T.M × T.M, T.fl (φ X) ≤ T.fl X.1 ⊔ T.fl X.2)
    (hΛ : ∀ y : T.M × T.M, y.1 ∈ T.Λ → y.2 ∈ T.Λ → φ y ∈ T.Λ)
    (hφσ : ∀ (σ : Ω ≃ₐ[K] Ω) (X : T.M × T.M), φ (σ • X.1, σ • X.2) = σ • φ X)
    (hred : ∀ (s : Sp Ω) (X : T.M × T.M), φ (T.red s X.1, T.red s X.2) = T.red s (φ X)) :
    (T.prod T).IsRationalPeriodicFunction L (fun X : T.M × T.M => d (φ X)) (fun X : T.M × T.M => g (φ X)) := by
  refine ⟨fun X hX => ⟨?_, ?_, ?_⟩, fun s X hs hX => ?_⟩
  · exact sup_le_sup_left (hfl X) L (hR.1 (φ X) hX).1
  · intro y hy
    have hy' := AddSubgroup.mem_prod.1 hy
    have e : φ ((X.1 + y.1, X.2 + y.2) : T.M × T.M) = φ (X.1, X.2) + φ (y.1, y.2) := by
      rw [← map_add]; rfl
    show g (φ (X.1 + y.1, X.2 + y.2)) = g (φ (X.1, X.2))
    rw [e]; exact (hR.1 (φ X) hX).2.1 _ (hΛ (y.1, y.2) hy'.1 hy'.2)
  · intro σ hσ
    show g (φ (σ • X.1, σ • X.2)) = σ (g (φ X))
    rw [hφσ σ X]; exact (hR.1 (φ X) hX).2.2 σ hσ
  · have e : φ ((T.prod T).red s X) = T.red s (φ X) := hred s X
    have hX' : d (T.red s (φ X)) ≠ 0 := by
      have h0 : d (φ ((T.prod T).red s X)) ≠ 0 := hX
      rwa [e] at h0
    show s.SpecializesTo₂ (g (φ X)) (g (φ ((T.prod T).red s X)))
    rw [e]
    exact hR.2 s (φ X) hs hX'

def SumHom₂ (M : Type) [AddCommGroup M] : M × M →+ M := AddMonoidHom.coprod (AddMonoidHom.id M) (AddMonoidHom.id M)

def DifferenceHom (M : Type) [AddCommGroup M] : M × M →+ M := AddMonoidHom.coprod (AddMonoidHom.id M) (-AddMonoidHom.id M)

theorem sumHom₂_apply (M : Type) [AddCommGroup M] (X : M × M) : SumHom₂ M X = X.1 + X.2 := by
  simp [SumHom₂]

theorem differenceHom_apply₂ (M : Type) [AddCommGroup M] (X : M × M) : DifferenceHom M X = X.1 - X.2 := by
  simp [DifferenceHom, sub_eq_add_neg]

end PadicSections.G.ZarhinThetaJacobians
