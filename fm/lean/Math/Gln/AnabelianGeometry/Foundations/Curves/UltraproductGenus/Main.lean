import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LinearDependence
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.FunctionFieldCriterion

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

set_option synthInstance.maxHeartbeats 400000 in
theorem deg_divLim (h1 : PlaceDegreeOne) [IsAlgClosed (UP U k)]
    {S : IntermediateField (UP U k) (UP U L)} (hff : IsFunField (UP U k) S)
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) {r : ℕ}
    (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) :
    HDiv.deg (divLim pl P n) = ∑ j, n j := by
  unfold divLim
  rw [RiemannRochSpaceMul.deg_sum_single]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 _ _ inferInstance hff (pl (P j))]
  simp

set_option synthInstance.maxHeartbeats 400000 in
theorem ultralimit_funField_genus_of_riemannRoch {g : ℤ} (h1 : PlaceDegreeOne) (h2 : RiemannRochUpperBound) (hrr : RiemannRochDegreeGeTwoGenusSubOne)
    (hpt : FunFieldHasPlace₂) (hpole : BoundedDegreeMemRiemannRochSpace) [IsAlgClosed (UP U k)]
    (hs : Std (k := k) (L := L) g) {S : IntermediateField (UP U k) (UP U L)}
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S)
    (h3 : A3 S pl) (h4 : A4 S pl) : A2 S g := by
  let Pt : ∀ i, B.HPlace (k i) (L i) := fun i => Classical.choice (hpt _ _ (hs i).1 (hs i).2.1)
  have hm : g + 1 ≤ ((g.toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  obtain ⟨t, ht, htr⟩ := ultralimit_exists_transcendental hs h1 h2 h4 Pt (g.toNat + 1) hm
  have hff : IsFunField (UP U k) S := by
    refine isFunField_of_linearIndependent_card_le htr (g.toNat + 1) fun s hli => ?_
    by_contra hlt
    have hlt' : g.toNat + 1 < Fintype.card s := by simpa using hlt
    obtain ⟨M, hM⟩ := dependent_mul_pow_over_constants hs h1 h2 hpole hS h4 Pt (g.toNat + 1) (by omega) t ht
      (fun i : s => (i : S)) hlt'
    exact not_linearIndependent_adjoin_of_mul_pow htr _ M hM hli
  refine ⟨hff, fun D => ?_, ?_⟩
  · obtain ⟨r, P, n, rfl⟩ := exists_divLim_eq h3.2.1 D
    obtain ⟨hfin, d, hd, hdi, -⟩ := finrank_divLim hs h1 h2 h4 P n
    refine ⟨hfin, ?_⟩
    obtain ⟨i, hi⟩ := hdi.exists
    have hg := ((hs i).2.2.1 (divAt P n i)).2
    rw [deg_divAt hs h1, hi] at hg
    rw [deg_divLim h1 hff, hd]
    exact hg
  · let e : ℕ := (2 * g - 1).toNat
    obtain ⟨-, d, hd, hdi, -⟩ := finrank_divLim hs h1 h2 h4 (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ))
    refine ⟨divLim pl (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)), ?_⟩
    obtain ⟨i, hi⟩ := hdi.exists
    have hdeg := deg_divAt hs h1 (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)) i
    have hrri := hrr _ _ (hs i).1 (hs i).2.1 g (hs i).2.2 (divAt (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)) i)
      (by rw [hdeg]; simp [e]; omega)
    rw [hdeg, hi] at hrri
    rw [deg_divLim h1 hff, hd, hrri]

end UltralimitFunctionField
end G
end PadicSections
