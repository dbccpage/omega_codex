import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.LocalFactorBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem placeCount_eq_zero (Sd : Finset (RamanujanSelberg.Pl k)) (v : (places k).V) (hv : v ∉ Sd.image vOf) : cv Sd v = 0 := by
  unfold cv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu huS
  apply hv
  rw [Finset.mem_image]
  refine ⟨u, huS, (vOf_eq_iff u v).2 ?_⟩
  simpa [above] using hu

theorem prod_residueCard_pow_placeCount (Sd : Finset (RamanujanSelberg.Pl k)) (W : Finset (places k).V) (hW : Sd.image vOf ⊆ W) (c : ℤ) :
    ∏ v ∈ W, RamanujanSelberg.q v.1 ^ (c * cv Sd v) = ∏ u ∈ Sd, RamanujanSelberg.q u ^ c := by
  rw [prod_regroup Sd c]
  symm
  apply Finset.prod_subset hW
  intro v _ hv
  have h0 := placeCount_eq_zero Sd v hv
  unfold cv at h0
  rw [h0]; simp

theorem prod_t (t : ValuationSlice k) (W : Finset (places k).V) (hW : t.support ⊆ W) :
    ∏ v ∈ W, RamanujanSelberg.q v.1 ^ t v = t.Q := by
  unfold ValuationSlice.Q Finsupp.prod
  symm
  apply Finset.prod_subset hW
  intro v _ hv
  show RamanujanSelberg.q v.1 ^ t v = 1
  rw [Finsupp.notMem_support_iff.1 hv, zpow_zero]

theorem prod_y (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (t : ValuationSlice k) (W : Finset (places k).V) (hW1 : t.support ⊆ W)
    (hW2 : Sd.image vOf ⊆ W) :
    ∏ v ∈ W, RamanujanSelberg.q v.1 ^ yv' Sd e n r t v =
      t.Q * (∏ u ∈ Sd, RamanujanSelberg.q u ^ e) ^ (-((r : ℤ) * ((2 * n + 1 - r : ℕ) : ℤ))) := by
  have e1 : ∀ v ∈ W, RamanujanSelberg.q v.1 ^ yv' Sd e n r t v =
      RamanujanSelberg.q v.1 ^ t v * RamanujanSelberg.q v.1 ^ ((-((e : ℤ) * r * ((2 * n + 1 - r : ℕ) : ℤ))) * cv Sd v) := by
    intro v _
    rw [← zpow_add₀ (q_pos' v.1).ne']
    unfold yv'; congr 1; ring
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, prod_t t W hW1, prod_residueCard_pow_placeCount Sd W hW2]
  congr 1
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← zpow_natCast, ← _root_.zpow_mul]
  congr 1; ring

theorem prod_e (Sd : Finset (RamanujanSelberg.Pl k)) (e r : ℕ) (W : Finset (places k).V) (hW2 : Sd.image vOf ⊆ W) :
    ∏ v ∈ W, RamanujanSelberg.q v.1 ^ ((2 : ℤ) * ((e : ℤ) * r ^ 2 * cv Sd v)) = (∏ u ∈ Sd, RamanujanSelberg.q u ^ e) ^ (2 * r ^ 2) := by
  have e1 : ∀ v ∈ W, RamanujanSelberg.q v.1 ^ ((2 : ℤ) * ((e : ℤ) * r ^ 2 * cv Sd v)) =
      RamanujanSelberg.q v.1 ^ ((2 * (e : ℤ) * r ^ 2) * cv Sd v) := by
    intro v _; congr 1; ring
  rw [Finset.prod_congr rfl e1, prod_residueCard_pow_placeCount Sd W hW2, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← pow_mul, ← zpow_natCast]
  congr 1; push_cast; ring

end ArtinGaloisProofs.SliceLevelBound
