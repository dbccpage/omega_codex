import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.Existence
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace DegreeOnePlaceSum₂

open PadicSections.B PadicSections.V PadicSections.G.PolarDivisorUniqueness PlaceRestriction₂ RamificationValuationTransfer

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

theorem val_pull (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunifE : ∀ W : HPlace k E, ∃ t : E, IsUnif W t)
    (hdivF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {ι : Type} {a : ι → F}
    {D : HDiv k F} {D' : HDiv k E} (hD : PDt a D) (hD' : PDt (fun i => algebraMap F E (a i)) D')
    (W : HPlace k E) (P : HPlace k F) (e : ℕ) (he : LiesOverWithRamificationIndex W P e) :
    D' W = (e : ℤ) * D P := by
  obtain ⟨t, ht⟩ := hunifF P
  obtain ⟨s, hs⟩ := hunifE W
  have hram := he.2 t s ht hs
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by simp [h0])
  have key : ∀ j (n : ℤ), P.1.valuation (a j) = P.1.valuation t ^ n →
      W.1.valuation (algebraMap F E (a j)) = W.1.valuation s ^ ((e : ℤ) * n) := by
    intro j n h
    have h1 := val_transfer (E := E) (a := a j) (b := t ^ n) he.1 (zpow_ne_zero n ht0) (by rw [map_zpow₀]; exact h)
    rw [h1, map_zpow₀, map_zpow₀, hram, ← zpow_natCast, ← zpow_mul]
  obtain ⟨-, i, hi⟩ := hD P t ht
  have h2 := (hD' W s hs).1 i
  simp only at h2
  rw [key i _ hi] at h2
  have b1 := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ W hs _ _).1 h2
  obtain ⟨-, j, hj⟩ := hD' W s hs
  have haj : a j ≠ 0 := by
    intro h0
    simp only [h0, map_zero] at hj
    exact zpow_ne_zero _ (Voc_unif_ne_zero W hs) hj.symm
  obtain ⟨Dj, hDj⟩ := hdivF _ haj
  have hj' := key j _ (hDj P t ht)
  simp only at hj
  rw [hj'] at hj
  have b2 := exp_inj hs hj
  have b3 := ge_div hD j hDj P t ht
  have b4 : (e : ℤ) * -(D P) ≤ (e : ℤ) * Dj P := mul_le_mul_of_nonneg_left b3 (Nat.cast_nonneg e)
  nlinarith

theorem deg_one_sum {K L : Type} [Field K] [Field L] [Algebra K L] (hdeg : ∀ V : HPlace K L, V.deg = 1)
    (D : HDiv K L) : D.deg = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp only [hdeg, Nat.cast_one, mul_one]
