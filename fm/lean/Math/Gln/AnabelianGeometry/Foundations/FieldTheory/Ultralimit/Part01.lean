import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedElements
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PoleBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

set_option synthInstance.maxHeartbeats 400000 in
theorem ultralimit_funField_genus_of_stdAE {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g)
    {S : IntermediateField (UP U k) (UP U L)}
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S)
    (h3 : A3 S pl) (h4 : A4 S pl) : A2 S g := by
  have h1 : PlaceDegreeOne := placeDegreeOne_holds
  have h2 : RiemannRochUpperBound := riemannRochUpperBound_holds
  have hrr : RiemannRochDegreeGeTwoGenusSubOne := riemannRochLargeDegree_holds
  have hpt : FunFieldHasPlace₂ := funFieldHasPlace_holds₂
  have hpole : BoundedDegreeMemRiemannRochSpace := boundedDegreeMemRiemannRochSpace_holds
  have : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hs.1 i).1)
  let Pt : ∀ i, B.HPlace (k i) (L i) := fun i => Classical.choice (hpt _ _ (hs.1 i).1 (hs.1 i).2)
  have hm : g + 1 ≤ ((g.toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  obtain ⟨t, ht, htr⟩ := limitDivisorAE_exists_transcendental hs h1 h2 h4 Pt (g.toNat + 1) hm
  have hff : IsFunField (UP U k) S := by
    refine isFunField_of_linearIndependent_card_le htr (g.toNat + 1) fun s hli => ?_
    by_contra hlt
    have hlt' : g.toNat + 1 < Fintype.card s := by simpa using hlt
    obtain ⟨M, hM⟩ := dependent_over_constant_powers_ae hs h1 h2 hpole hS h4 Pt (g.toNat + 1) (by omega) t ht
      (fun i : s => (i : S)) hlt'
    exact not_linearIndependent_adjoin_of_mul_pow htr _ M hM hli
  refine ⟨hff, fun D => ?_, ?_⟩
  · obtain ⟨r, P, n, rfl⟩ := exists_divLim_eq h3.2.1 D
    obtain ⟨hfin, d, hd, hdi, -⟩ := finrank_divLim_of_eventualGenus hs h1 h2 h4 P n
    refine ⟨hfin, ?_⟩
    obtain ⟨i, hi, hgi⟩ := (hdi.and hs.2).exists
    have hg := (hgi.1 (divAt P n i)).2
    rw [deg_divAt_of_eventualGenus hs h1, hi] at hg
    rw [deg_divLim h1 hff, hd]
    exact hg
  · let e : ℕ := (2 * g - 1).toNat
    obtain ⟨-, d, hd, hdi, -⟩ :=
      finrank_divLim_of_eventualGenus hs h1 h2 h4 (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ))
    refine ⟨divLim pl (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)), ?_⟩
    obtain ⟨i, hi, hgi⟩ := (hdi.and hs.2).exists
    have hdeg := deg_divAt_of_eventualGenus hs h1 (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)) i
    have hrri := hrr _ _ (hs.1 i).1 (hs.1 i).2 g hgi
      (divAt (fun _ : Fin 1 => Pt) (fun _ => (e : ℤ)) i) (by rw [hdeg]; simp [e]; omega)
    rw [hdeg, hi] at hrri
    rw [deg_divLim h1 hff, hd, hrri]

theorem ultralimit_funField_genus_ae (U : Ultrafilter ℕ) (g : ℤ) : EventualGenusLimitFunctionField (k := k) (L := L) U g :=
  fun hs S hS pl h3 h4 => ultralimit_funField_genus_of_stdAE hs hS pl h3 h4

end UltralimitFunctionField
end G
end PadicSections
