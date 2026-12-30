import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.AdmissibleReductions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem isDivOf_unique_of_uniformizer {K L : Type} [Field K] [Field L] [Algebra K L]
    (hu : ∀ V : HPlace K L, ∃ t, IsUnif V t) {f : L} {Y Y' : HDiv K L} (h : IsDivOf K L f Y)
    (h' : IsDivOf K L f Y') : Y = Y' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (h V t ht).symm.trans (h' V t ht)
  have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht (Y V) (Y' V)).1 (le_of_eq e)
  have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht (Y' V) (Y V)).1 (le_of_eq e.symm)
  omega

section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem sum_over_disc_eq_order_red (hM2 : M2) (hCn : ModelConstantsStatement) {x : F} {X : HDiv Ω F} (hx : IsPrincipalDivisorOf x X) {i : Fin M.n}
    {W : HPlace κ (M.Fb i)} (hg : M.Gd ⟨i, W⟩) {e : Ω} (he : M.red i (algebraMap Ω F e * x) ≠ 0)
    {Y : HDiv κ (M.Fb i)} (hY : IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F e * x)) Y) :
    (X.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) = Y W := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hbF : ∀ i, _ := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hM := hM2 l Ω κ F b M
  have hx0 : x ≠ 0 := hx.1
  have hc : ∀ j, ∃ c : Ω, M.red j (algebraMap Ω F c * x) ≠ 0 ∧ (j = i → c = e) := by
    intro j
    by_cases hj : j = i
    · subst hj; exact ⟨e, he, fun _ => rfl⟩
    · obtain ⟨c, hcv⟩ := LtL_holds M j x hx0
      refine ⟨c, ?_, fun h => absurd h hj⟩
      have hm : algebraMap Ω F c * x ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 hcv.le
      rw [reduction_eq_residueMap M j hm]; exact (residueMap_ne_zero_iff₂ M j _).2 hcv
  choose c hcne hc1 using hc
  have hE' : ∀ j, ∃ E', IsDivOf κ (M.Fb j) (M.red j (algebraMap Ω F (c j) * x)) E' :=
    fun j => (hbF j).2.2.1 _ (hcne j)
  choose E' hE' using hE'
  have hcn := hCn l Ω κ F b M x X c E' ⟨i, W⟩ hx (fun j => ⟨hcne j, hE' j⟩)
  have hYe : E' i = Y := by
    have h1 := hE' i
    rw [hc1 i rfl] at h1
    exact isDivOf_unique_of_uniformizer (hbF i).2.1 h1 hY
  rw [hcn, ← hYe]
  rw [Finset.sum_eq_single i]
  · have e1 : ((E' i).sum fun W' m => if M.SameChartValues ⟨i, W⟩ ⟨i, W'⟩ then m else 0) =
        (E' i).sum fun W' m => if W = W' then m else 0 := by
      refine Finsupp.sum_congr (fun W' _ => ?_)
      by_cases hW : W = W'
      · subst hW; rw [if_pos (hM.1.refl _), if_pos rfl]
      · rw [if_neg hW, if_neg]
        intro hs
        apply hW
        have := hg.1 _ hs
        exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
    rw [e1, Finsupp.sum_ite_self_eq]
  · intro j _ hj
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero (fun W' _ => ?_)
    rw [if_neg]
    intro hs
    exact hj (congrArg Sigma.fst (hg.1 _ hs))
  · simp

theorem componentDegree_eq_neg_sum_bad (hM2 : M2) (hCn : ModelConstantsStatement) {x : F} {X : HDiv Ω F} (hx : IsPrincipalDivisorOf x X) (hXon : M.IsSupportedOverGoodPoints X)
    (i : Fin M.n) {e : Ω} (he : M.red i (algebraMap Ω F e * x) ≠ 0) {Y : HDiv κ (M.Fb i)}
    (hY : IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F e * x)) Y) (Ei : Finset (HPlace κ (M.Fb i)))
    (hEi : ∀ W, W ∈ Ei ↔ ¬ M.Gd ⟨i, W⟩) : M.dg X i = -∑ W ∈ Ei, Y W := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, hu, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hY0 : Y.deg = 0 := hDP κ (M.Fb i) (M.rd i).1 Y ⟨_, he, hY⟩
  have hYs : Y.deg = ∑ W ∈ Y.support, Y W := by
    unfold HDiv.deg; rw [Finsupp.sum]; simp [hdeg]
  have hsplit := Finset.sum_filter_add_sum_filter_not Y.support (fun W => M.Gd ⟨i, W⟩) (fun W => Y W)
  have hbad : ∑ W ∈ Y.support.filter (fun W => ¬ M.Gd ⟨i, W⟩), Y W = ∑ W ∈ Ei, Y W := by
    rw [← Finset.sum_filter_of_ne (s := Ei) (p := fun W => W ∈ Y.support)
      (fun W _ h => Finsupp.mem_support_iff.2 h)]
    congr 1
    ext W
    simp only [Finset.mem_filter, hEi]
    tauto
  have hsub : ∀ Q ∈ X.support, ({W : HPlace κ (M.Fb i) | M.PlaceReducesTo₂ Q ⟨i, W⟩}).Subsingleton := by
    intro Q hQ W1 h1 W2 h2
    obtain ⟨w0, hw0, hQ0⟩ := hXon Q hQ
    have e1 := eq_of_over_of_good M hM2 hw0 hQ0 h1
    have e2 := eq_of_over_of_good M hM2 hw0 hQ0 h2
    exact eq_of_heq (Sigma.mk.inj_iff.1 (e1.trans e2.symm)).2
  set T : Finset (HPlace κ (M.Fb i)) :=
    X.support.attach.biUnion (fun Q => (hsub Q.1 Q.2).finite.toFinset) with hT
  have hmemT : ∀ W, W ∈ T ↔ ∃ Q ∈ X.support, M.PlaceReducesTo₂ Q ⟨i, W⟩ := by
    intro W
    simp only [hT, Finset.mem_biUnion, Finset.mem_attach, true_and, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Subtype.exists]
    tauto
  have hTg : ∀ W ∈ T, M.Gd ⟨i, W⟩ := by
    intro W hW
    obtain ⟨Q, hQ, hov⟩ := (hmemT W).1 hW
    obtain ⟨w0, hw0, hQ0⟩ := hXon Q hQ
    rw [eq_of_over_of_good M hM2 hw0 hQ0 hov]; exact hw0
  have hdg : M.dg X i = ∑ W ∈ T, Y W := by
    have h1 : ∀ Q ∈ X.support, (if ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then X Q else 0) =
        ∑ W ∈ T, if M.PlaceReducesTo₂ Q ⟨i, W⟩ then X Q else 0 := by
      intro Q hQ
      by_cases hex : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩
      · obtain ⟨W0, hW0⟩ := hex
        rw [if_pos ⟨W0, hW0⟩, Finset.sum_eq_single_of_mem W0 ((hmemT W0).2 ⟨Q, hQ, hW0⟩)]
        · rw [if_pos hW0]
        · intro W _ hne; rw [if_neg]; intro hov; exact hne (hsub Q hQ hov hW0)
      · rw [if_neg hex]; symm
        refine Finset.sum_eq_zero (fun W _ => ?_)
        rw [if_neg]; exact fun hov => hex ⟨W, hov⟩
    unfold GaussModel.dg
    rw [Finsupp.sum, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun W hW => ?_)
    rw [← sum_over_disc_eq_order_red M hM2 hCn hx (hTg W hW) he hY, Finsupp.sum]
  have hTG : ∑ W ∈ T, Y W = ∑ W ∈ Y.support.filter (fun W => M.Gd ⟨i, W⟩), Y W := by
    have hA : ∑ W ∈ T, Y W = ∑ W ∈ T ∪ Y.support.filter (fun W => M.Gd ⟨i, W⟩), Y W := by
      apply Finset.sum_subset Finset.subset_union_left
      intro W hW hWT
      rcases Finset.mem_union.1 hW with h | h
      · exact absurd h hWT
      · have hg := (Finset.mem_filter.1 h).2
        rw [← sum_over_disc_eq_order_red M hM2 hCn hx hg he hY, Finsupp.sum]
        refine Finset.sum_eq_zero (fun Q hQ => ?_)
        rw [if_neg]; intro hov; exact hWT ((hmemT W).2 ⟨Q, hQ, hov⟩)
    have hB : ∑ W ∈ Y.support.filter (fun W => M.Gd ⟨i, W⟩), Y W =
        ∑ W ∈ T ∪ Y.support.filter (fun W => M.Gd ⟨i, W⟩), Y W := by
      apply Finset.sum_subset Finset.subset_union_right
      intro W hW hWn
      rcases Finset.mem_union.1 hW with h | h
      · by_contra hne
        exact hWn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hTg W h⟩)
      · exact absurd h hWn
    rw [hA, hB]
  rw [hdg, hTG, ← hbad]
  linarith

theorem sum_componentDegree_eq_deg (hM2 : M2) {X : HDiv Ω F} (hXon : M.IsSupportedOverGoodPoints X)
    (hdegF : ∀ V : HPlace Ω F, V.deg = 1) : ∑ i, M.dg X i = X.deg := by
  unfold GaussModel.dg HDiv.deg
  simp only [Finsupp.sum, hdegF, Nat.cast_one, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Q hQ => ?_)
  obtain ⟨w0, hw0, hQ0⟩ := hXon Q hQ
  rw [Finset.sum_eq_single w0.1]
  · rw [if_pos ⟨w0.2, hQ0⟩]
  · intro j _ hj
    rw [if_neg]
    rintro ⟨W, hW⟩
    exact hj (congrArg Sigma.fst (eq_of_over_of_good M hM2 hw0 hQ0 hW))
  · simp
end D
end PadicSections.G.LocalCurveModels
