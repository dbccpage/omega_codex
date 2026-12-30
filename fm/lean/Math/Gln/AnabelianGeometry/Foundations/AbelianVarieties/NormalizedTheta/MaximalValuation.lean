import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.PeriodShift

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace MaximalExistence

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem max_exists {p : ℕ} (hp : p.Prime) [IsAlgClosed Ω] {T : ThetaVarietyData K Ω}
    (o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (hcx : ∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2))
    (hQ : ∀ (a : ℕ) (X b : T.M) (q q' : Ω), IsNormalisingRoot p T X q → IsNormalisingRoot p T b q' → a • b ∈ T.Λ →
      IsNormalisingRoot p T (a • X + b) (q ^ (a ^ 2) * q' * T.χx (a • b) X))
    (w : ValuationSubring Ω) {m : ℕ} (hm : ¬ p ∣ m) [Finite (T.TorsionQuotient m)] :
    ∃ (Z0 : T.M) (q0 : Ω), Z0 ∈ T.TorsionPreimageSubgroup m ∧ IsNormalisingRoot p T Z0 q0 ∧ ∀ (Z : T.M) (q : Ω), Z ∈ T.TorsionPreimageSubgroup m →
      IsNormalisingRoot p T Z q → w.valuation (T.ϑ Z / q) ≤ w.valuation (T.ϑ Z0 / q0) := by
  have hr : ∀ z : T.TorsionQuotient m, ∃ R : T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk R : T.TorsionQuotient m) = z :=
    fun z => QuotientAddGroup.mk_surjective z
  choose r hr using hr
  have hq : ∀ z, ∃ q, IsNormalisingRoot p T (r z : T.M) q := fun z => LatticeCharacterShift.exists_isNormalisingRoot hm (r z).2
  choose q hq using hq
  haveI : Nonempty (T.TorsionQuotient m) := ⟨0⟩
  obtain ⟨z0, hz0⟩ := Finite.exists_max (fun z => w.valuation (T.ϑ (r z) / q z))
  refine ⟨r z0, q z0, (r z0).2, hq z0, fun Z qZ hZ hqZ =>
    le_trans (le_of_eq ?_) (hz0 (QuotientAddGroup.mk ⟨Z, hZ⟩))⟩
  set z := (QuotientAddGroup.mk ⟨Z, hZ⟩ : T.TorsionQuotient m)
  have h1 : -(⟨Z, hZ⟩ : T.TorsionPreimageSubgroup m) + r z ∈ T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup m) := by
    rw [← QuotientAddGroup.eq, hr z]
  rw [AddSubgroup.mem_addSubgroupOf] at h1
  have hy : -Z + (r z : T.M) ∈ T.Λ := h1
  obtain ⟨hs1, hs2⟩ := LatticeCharacterShift.shift hp o1 hQ hy hqZ
  have e : Z + (-Z + (r z : T.M)) = r z := by abel
  rw [e] at hs1 hs2
  have hv := LatticeCharacterShift.val_q_eq hcx w hs1 (hq z)
  show w.valuation (T.ϑ Z / qZ) = w.valuation (T.ϑ (r z) / q z)
  rw [← hs2, map_div₀, map_div₀, hv]

end MaximalExistence

end PadicSections.G.ZarhinThetaJacobians
