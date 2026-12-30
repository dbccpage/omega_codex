import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.LiftToDiscRing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

section Aux
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem nonneg_of_valuation_eq_unif_zpow_of_mem {V : HPlace K F} {t s : F} (ht : IsUnif V t) {n : ℤ}
    (hs : V.1.valuation s = V.1.valuation t ^ n) (hsV : s ∈ V.1) : 0 ≤ n := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have h1 : V.1.valuation s ≤ 1 := (V.1.valuation_le_one_iff s).2 hsV
  rw [hs, ← zpow_zero (V.1.valuation t)] at h1
  exact ((zpow_right_strictAnti₀ h0 ht.1).le_iff_ge).1 h1

theorem exists_divisor_mem_riemannRochSpace_of_regular (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hDv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) (W : HPlace K F) {s : F}
    (hs : s ∈ W.1) : ∃ D0 : HDiv K F, D0 W = 0 ∧ ∀ X : HDiv K F, (∀ V, D0 V ≤ X V) → s ∈ LSp X := by
  by_cases hs0 : s = 0
  · exact ⟨0, rfl, fun X _ => hs0 ▸ (LSp X).zero_mem⟩
  obtain ⟨Ds, hDs⟩ := hDv s hs0
  refine ⟨PadicSections.O.DivisorPolePart₂ Ds, ?_, ?_⟩
  · obtain ⟨tW, htW⟩ := hU W
    have hn := nonneg_of_valuation_eq_unif_zpow_of_mem htW (hDs W tW htW) hs
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply]
    omega
  · intro X hX
    apply Submodule.subset_span
    intro V t ht
    have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
    rw [hDs V t ht]
    have hle : -(X V) ≤ Ds V := by
      have := hX V
      simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply] at this
      omega
    exact (zpow_right_strictAnti₀ h0 ht.1).antitone hle

theorem deg_oneG (hD : ∀ V : HPlace K F, V.deg = 1) (X : HDiv K F) :
    X.deg = X.sum fun _ n => n := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [hD V]; simp

end Aux

theorem discLiftingDivisorExists_of_placeReductionSurjective (hS : PlaceReductionSurjective) (hR : RiemannRochAlgClosed.{0}) : DiscLiftingDivisorExists := by
  classical
  intro E _ O F _ _ Fb _ _ hC hP G hG h W s hs
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨-, hUb, hDvb, -, hInfb, hdegb, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨D0, hD0W, hD0⟩ := exists_divisor_mem_riemannRochSpace_of_regular hUb hDvb W hs
  obtain ⟨W', hW'⟩ : ∃ W' : HPlace (IsLocalRing.ResidueField O) Fb, W' ≠ W := by
    have := hInfb; exact exists_ne W
  let m : ℕ := (2 * G.genus - 1 - D0.deg).toNat
  let Db : HDiv (IsLocalRing.ResidueField O) Fb := D0 + Finsupp.single W' (m : ℤ)
  have hDbW : Db W = 0 := by
    simp [Db, hD0W, hW']
  have hsL : s ∈ LSp Db := hD0 Db fun V => by
    simp only [Db, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hdegDb : Db.deg = D0.deg + m := by
    rw [deg_oneG hdegb, deg_oneG hdegb D0]
    simp only [Db]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have norms_le_uniformBound : 2 * G.genus - 1 ≤ Db.deg := by
    rw [hdegDb]; have := Int.self_le_toNat (2 * G.genus - 1 - D0.deg); omega
  let σ : HPlace (IsLocalRing.ResidueField O) Fb → HPlace E F := fun X =>
    Classical.choose (hS E O F Fb hC hP G hG h X)
  have hσ : ∀ X, ∃ hV : (σ X).deg = 1, G.redPt2 h (σ X) hV = X := fun X =>
    Classical.choose_spec (hS E O F Fb hC hP G hG h X)
  let D : HDiv E F := Finsupp.mapDomain σ Db
  have hred : ∀ X : HDiv (IsLocalRing.ResidueField O) Fb, G.redDiv2 h (Finsupp.mapDomain σ X) = X := by
    intro X
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb]
    | single a n =>
      obtain ⟨hV, hr⟩ := hσ a
      rw [Finsupp.mapDomain_single]
      unfold GoodRed.redDiv2
      rw [Finsupp.liftAddHom_apply_single, dif_pos hV, Finsupp.singleAddHom_apply, hr]
  have hdegD : D.deg = Db.deg := by
    unfold HDiv.deg
    simp only [D]
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    exact Finsupp.sum_congr fun X _ => by rw [hdegF, hdegb]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro V hV
    have hV' := Finsupp.mapDomain_support hV
    rw [Finset.mem_image] at hV'
    obtain ⟨X, hX, rfl⟩ := hV'
    obtain ⟨hd, hr⟩ := hσ X
    refine ⟨hd, ?_⟩
    rw [hr]
    rintro rfl
    exact (Finsupp.mem_support_iff.1 hX) hDbW
  · rw [hred]; exact hsL
  · have e1 := PadicSections.K.finrank_LSp_of_large_degree CBaseT_base hR G.fun_F G.genus_F D (by rw [hdegD]; exact norms_le_uniformBound)
    have e2 := PadicSections.K.finrank_LSp_of_large_degree CBaseT_base hR G.isFunField_reduction G.isGenus_reduction (G.redDiv2 h D)
      (by simp only [D]; rw [hred]; exact norms_le_uniformBound)
    simp only [D] at e1 e2 ⊢
    rw [hred] at e2 ⊢
    rw [hdegD] at e1
    omega

end Z
end G
end PadicSections
