import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.MultidegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.ReducedFunctions
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem sum_ite_same_eq_of_good (h2 : M2) {w : M.SpecialFibrePlace} (hg : M.Gd w) (E' : ∀ i, HDiv κ (M.Fb i)) :
    (∑ i, (E' i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0) = E' w.1 w.2 := by
  obtain ⟨i0, W0⟩ := w
  have hSm : ∀ i W, M.SameChartValues ⟨i0, W0⟩ ⟨i, W⟩ ↔ (⟨i, W⟩ : M.SpecialFibrePlace) = ⟨i0, W0⟩ := by
    intro i W
    constructor
    · intro h; exact hg.1 _ h
    · intro h; rw [h]; exact (h2 l Ω κ F b M).1.refl _
  rw [Finset.sum_eq_single i0]
  · have : ∀ W, M.SameChartValues ⟨i0, W0⟩ ⟨i0, W⟩ ↔ W = W0 := by
      intro W
      rw [hSm]
      constructor
      · intro h; exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
      · intro h; rw [h]
    simp only [this]
    exact Finsupp.sum_ite_self_eq' _ _
  · intro i _ hi
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro W _
    show (if _ then _ else _) = _
    rw [if_neg]
    intro h
    exact hi (congrArg Sigma.fst ((hSm i W).1 h))
  · intro h; exact absurd (Finset.mem_univ _) h

variable {M}

theorem sum_over_good_place_eq (h2 : M2) (hCn : ModelConstantsStatement) {a : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf a E)
    {E' : ∀ i, HDiv κ (M.Fb i)} (hE' : ∀ i, IsPrincipalDivisorOf (M.red i a) (E' i)) {D : HDiv Ω F}
    {Db : ∀ i, HDiv κ (M.Fb i)} (hDb : ∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)
    {w : M.SpecialFibrePlace} (hg : M.Gd w) :
    ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = E' w.1 w.2 + Db w.1 w.2 := by
  have hc := hCn l Ω κ F b M a E (fun _ => 1) E' w hE (fun i => by simpa only [map_one, one_mul] using hE' i)
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp), hc,
    sum_ite_same_eq_of_good M h2 hg, hDb]

theorem sum_over_bad_place_eq_zero (h2 : M2) (hCn : ModelConstantsStatement) {a : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf a E)
    {E' : ∀ i, HDiv κ (M.Fb i)} (hE' : ∀ i, IsPrincipalDivisorOf (M.red i a) (E' i)) {D : HDiv Ω F} (hD : M.IsSupportedOverGoodPoints D)
    {Db : ∀ i, HDiv κ (M.Fb i)} (hDb : ∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)
    {w : M.SpecialFibrePlace} (hg : ¬ M.Gd w) (hw : ∀ w' : M.SpecialFibrePlace, ¬ M.Gd w' → E' w'.1 w'.2 + Db w'.1 w'.2 = 0) :
    ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = 0 := by
  have hM := h2 l Ω κ F b M
  have hc := hCn l Ω κ F b M a E (fun _ => 1) E' w hE (fun i => by simpa only [map_one, one_mul] using hE' i)
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp), hc,
    sum_over_bad_place_eq_zero₂ M h2 hD hg, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro W _
  show (if _ then _ else _) = _
  split_ifs with h
  · have hb : ¬ M.Gd ⟨i, W⟩ := fun hg' => hg ((hg'.1 w (hM.1.symm h)).symm ▸ hg')
    have e1 := hw ⟨i, W⟩ hb
    have e2 : Db i W = 0 := by rw [hDb]; exact sum_over_bad_place_eq_zero₂ M h2 hD hb
    simp only at e1
    omega
  · rfl

theorem apply_eq_zero_of_sum_over_eq_zero {Z : HDiv Ω F} (hpos : 0 ≤ Z) {w : M.SpecialFibrePlace}
    (hs : (Z.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = 0) {Q : HPlace Ω F} (hQ : M.PlaceReducesTo₂ Q w) : Z Q = 0 := by
  by_cases hQs : Q ∈ Z.support
  · unfold Finsupp.sum at hs
    have hnn : ∀ Q' ∈ Z.support, 0 ≤ (if M.PlaceReducesTo₂ Q' w then Z Q' else 0) := by
      intro Q' _
      split_ifs
      · exact Finsupp.le_def.1 hpos Q'
      · exact le_rfl
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs Q hQs
    rwa [if_pos hQ] at this
  · exact Finsupp.notMem_support_iff.1 hQs

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem support_add_over_good_place (h2 : M2) (hCn : ModelConstantsStatement) {a : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf a E)
    {E' : ∀ i, HDiv κ (M.Fb i)} (hE' : ∀ i, IsPrincipalDivisorOf (M.red i a) (E' i)) {D : HDiv Ω F} (hD : M.IsSupportedOverGoodPoints D)
    {Db : ∀ i, HDiv κ (M.Fb i)} (hDb : ∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)
    (hpos : 0 ≤ E + D) (hbad : ∀ w' : M.SpecialFibrePlace, ¬ M.Gd w' → E' w'.1 w'.2 + Db w'.1 w'.2 = 0) :
    ∀ Q ∈ (E + D).support, ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w := by
  intro Q hQ
  obtain ⟨w, hw⟩ := (h2 l Ω κ F b M).2.1 Q
  by_cases hg : M.Gd w
  · exact ⟨w, hg, hw⟩
  · exact absurd (apply_eq_zero_of_sum_over_eq_zero hpos (sum_over_bad_place_eq_zero h2 hCn hE hE' hD hDb hg hbad) hw)
      (Finsupp.mem_support_iff.1 hQ)

theorem multidegree_add_eq_deg_reduction (h2 : M2) (hCn : ModelConstantsStatement) {a : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf a E)
    {E' : ∀ i, HDiv κ (M.Fb i)} (hE' : ∀ i, IsPrincipalDivisorOf (M.red i a) (E' i)) {D : HDiv Ω F} (hD : M.IsSupportedOverGoodPoints D)
    {Db : ∀ i, HDiv κ (M.Fb i)} (hDb : ∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)
    (hpos : 0 ≤ E + D) (hbad : ∀ w' : M.SpecialFibrePlace, ¬ M.Gd w' → E' w'.1 w'.2 + Db w'.1 w'.2 = 0) (i : Fin M.n) :
    M.dg (E + D) i = HDiv.deg (E' i + Db i) := by
  have hk : IsAlgClosed κ := b.ok.1.2.1
  have hdeg : ∀ W : HPlace κ (M.Fb i), W.deg = 1 := fun W => PadicSections.G.place_deg_eq_one_of_isAlgClosed₂ (M.rd i).1 W
  have hZg := support_add_over_good_place h2 hCn hE hE' hD hDb hpos hbad
  set Z := E + D with hZ
  set T := (E' i + Db i).support with hTdef
  have hT : ∀ W ∈ T, M.Gd ⟨i, W⟩ := by
    intro W hW
    by_contra hb
    have := hbad ⟨i, W⟩ hb
    exact (Finsupp.mem_support_iff.1 hW) (by rw [Finsupp.add_apply]; exact this)
  have hdegT : HDiv.deg (E' i + Db i) = ∑ W ∈ T, (E' i + Db i) W := by
    unfold HDiv.deg Finsupp.sum
    apply Finset.sum_congr rfl
    intro W _
    simp only [hdeg, Nat.cast_one, mul_one]
  have hgood : ∀ W, M.Gd ⟨i, W⟩ → (E' i + Db i) W = ∑ Q ∈ Z.support, if M.PlaceReducesTo₂ Q ⟨i, W⟩ then Z Q else 0 := by
    intro W hW
    have := sum_over_good_place_eq h2 hCn hE hE' hDb hW
    dsimp only at this
    rw [Finsupp.add_apply, ← this]
    rfl
  rw [hdegT, Finset.sum_congr rfl (fun W hW => hgood W (hT W hW)), Finset.sum_comm]
  unfold GaussModel.dg Finsupp.sum
  apply Finset.sum_congr rfl
  intro Q hQ
  dsimp only
  obtain ⟨w, hg, hw⟩ := hZg Q hQ
  by_cases hex : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩
  · obtain ⟨W0, hW0⟩ := hex
    rw [if_pos ⟨W0, hW0⟩]
    have heq : (⟨i, W0⟩ : M.SpecialFibrePlace) = w := good_place_unique_of_over M h2 hg hw hW0
    have hg0 : M.Gd ⟨i, W0⟩ := heq ▸ hg
    have hZQ : 0 < Z Q := lt_of_le_of_ne (Finsupp.le_def.1 hpos Q)
      (fun h => (Finsupp.mem_support_iff.1 hQ) h.symm)
    have hW0T : W0 ∈ T := by
      rw [Finsupp.mem_support_iff, hgood W0 hg0]
      have hnn : ∀ Q' ∈ Z.support, 0 ≤ (if M.PlaceReducesTo₂ Q' ⟨i, W0⟩ then Z Q' else 0) := by
        intro Q' _
        split_ifs
        · exact Finsupp.le_def.1 hpos Q'
        · exact le_rfl
      have h1 := Finset.single_le_sum hnn hQ
      rw [if_pos hW0] at h1
      omega
    rw [Finset.sum_eq_single W0]
    · rw [if_pos hW0]
    · intro W _ hW
      rw [if_neg]
      intro h
      exact hW (eq_of_heq (Sigma.mk.inj_iff.1 (good_place_unique_of_over M h2 hg0 hW0 h)).2)
    · intro h; exact absurd hW0T h
  · rw [if_neg hex]
    symm
    apply Finset.sum_eq_zero
    intro W _
    rw [if_neg (fun h => hex ⟨W, h⟩)]

end
end PadicSections.G.LocalCurveModels.X
