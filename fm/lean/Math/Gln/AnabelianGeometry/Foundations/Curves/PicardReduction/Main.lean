import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.Part06
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.Lifting
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem sum_dg_eq_deg (h2 : M2) (D : HDiv Ω F) (hD : M.IsSupportedOverGoodPoints D) : ∑ i, M.dg D i = D.deg := by
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hd : ∀ Q : HPlace Ω F, Q.deg = 1 := fun Q => PadicSections.G.place_deg_eq_one_of_isAlgClosed₂ M.ff.1 Q
  have e1 : D.deg = ∑ Q ∈ D.support, D Q := by
    unfold HDiv.deg Finsupp.sum
    apply Finset.sum_congr rfl
    intro Q _
    simp [hd]
  rw [e1]
  unfold GaussModel.dg Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨w, hg, hw⟩ := hD Q hQ
  have : ∀ i, (if ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then D Q else 0) = if i = w.1 then D Q else 0 := fun i =>
    if_congr (exists_over_component_iff M h2 hg hw i) rfl rfl
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

theorem multidegree_single_of_good (h2 : M2) {Q : HPlace Ω F} {w : M.SpecialFibrePlace} (hg : M.Gd w) (hw : M.PlaceReducesTo₂ Q w) (m : ℤ)
    (i : Fin M.n) : M.dg (Finsupp.single Q m) i = if i = w.1 then m else 0 := by
  rw [multidegree_single]
  exact if_congr (exists_over_component_iff M h2 hg hw i) rfl rfl

theorem multidegree_sum {ι : Type} (s : Finset ι) (f : ι → HDiv Ω F) (i : Fin M.n) :
    M.dg (∑ j ∈ s, f j) i = ∑ j ∈ s, M.dg (f j) i := by
  simp only [dg_eq_liftAddHom, map_sum]

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem Pm_le_Pm_of_model_le (hND : NoDefect₂) (h2 : M2) (hCn : ModelConstantsStatement) (h3 : M3) (h4 : M4) (h7 : M7) (M N : GaussModel b F)
    (hSt : LargerModelsNewPartsGenusZero M) (hLe : M.ValuationRangeLe N) : N.SameComponentClasses ≤ M.SameComponentClasses := by
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hk : IsAlgClosed κ := b.ok.1.2.1
  have hN2 := h2 l Ω κ F b N
  have hfin := (h3 l Ω κ F b N).1
  have hSm := hN2.1
  obtain ⟨hEq, hgen0, hflow⟩ := hSt N hLe
  obtain ⟨p, t, gΩ, g', hp, hgΩ, hg', hcard, htg⟩ := hEq
  intro x hx
  obtain ⟨D', hD'on, hD'dg, rfl⟩ := (mem_Pm_iff_exists_multidegree_zero N h2 x).1 hx
  haveI : Fact p.Prime := ⟨hp⟩
  let old : Fin N.n → Prop := fun i => N.V i ∈ Set.range M.V
  have hst : ∀ s : N.SpecialFibrePlace → ZMod l, N.IsFlow₂ s → (∀ w : N.SpecialFibrePlace, old w.1 → s w = 0) → s = 0 := by
    intro s hs h0
    exact hflow l s hs (fun w hw => by
      obtain ⟨w0, -, hV, -⟩ := hw
      exact h0 w ⟨w0.1, hV⟩)
  have hinfF := (PadicSections.V.CBaseT_base Ω F N.ff.1).2.2.2.2.1
  have hinfK : ∀ i, Infinite (HPlace κ (N.Fb i)) := fun i => (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.2.2.2.1
  obtain ⟨Qa⟩ : Nonempty (HPlace Ω F) := inferInstance
  have hn : 0 < N.n := by
    obtain ⟨w, -⟩ := hN2.2.1 Qa
    exact Fin.pos w.1
  have hX : ∀ i, ∃ X : Set (HPlace κ (N.Fb i)), X.Finite ∧ X.Nonempty ∧ (∀ W, ¬ N.Gd ⟨i, W⟩ → W ∈ X) ∧
      (old i → ∃ j, M.V j = N.V i ∧ ∀ W ∉ X, N.Gd ⟨i, W⟩ ∧ ∃ W', M.Gd ⟨j, W'⟩ ∧
        ∀ Q, N.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q ⟨j, W'⟩) := by
    intro i
    obtain ⟨W1⟩ : Nonempty (HPlace κ (N.Fb i)) := by have := hinfK i; infer_instance
    have hbfin : {W : HPlace κ (N.Fb i) | ¬ N.Gd ⟨i, W⟩}.Finite :=
      Set.Finite.preimage (f := fun W : HPlace κ (N.Fb i) => (⟨i, W⟩ : N.SpecialFibrePlace))
        (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) hfin
    by_cases hi : old i
    · obtain ⟨j, hj⟩ := hi
      have hc : (N.V i).comap (AlgHom.id Ω F).toRingHom = M.V j := by
        rw [hj]; ext x; exact Iff.rfl
      obtain ⟨q', -, hev⟩ := (h7 l Ω κ F b N F M (AlgHom.id Ω F) i).2 j hc
      have hfX := Filter.eventually_cofinite.1 hev
      refine ⟨_ ∪ {W1}, hfX.union (Set.finite_singleton W1), ⟨W1, Or.inr rfl⟩, fun W hW => Or.inl ?_,
        fun _ => ⟨j, hj, fun W hW => ?_⟩⟩
      · rintro ⟨W', -, hg, -⟩
        exact hW hg
      · have hP : ¬ ¬ _ := fun h => hW (Or.inl h)
        rw [not_not] at hP
        obtain ⟨W', -, hg, hg', hov⟩ := hP
        exact ⟨hg, W', hg', fun Q hQ => hov Q Q hQ (by ext x; exact Iff.rfl)⟩
    · exact ⟨_ ∪ {W1}, hbfin.union (Set.finite_singleton W1), ⟨W1, Or.inr rfl⟩, fun W hW => Or.inl hW,
        fun h => absurd h hi⟩
  choose X hXf hXn hXb hXold using hX
  have hW0 : ∀ i, ∃ W : HPlace κ (N.Fb i), W ∉ X i := fun i => by
    haveI := hinfK i
    exact (hXf i).infinite_compl.nonempty
  choose W0 hW0 using hW0
  have hQ0 : ∀ i, ∃ Q, N.PlaceReducesTo₂ Q ⟨i, W0 i⟩ := fun i => (hN2.2.2 ⟨i, W0 i⟩).1
  choose Q0 hQ0 using hQ0
  have hg'nn : ∀ i, 0 ≤ g' i := fun i => genus_nonneg_of_isFunField₂ (N.rd i).1 (hg' i)
  have hgΩnn : 0 ≤ gΩ := genus_nonneg_of_isFunField₂ N.ff.1 hgΩ
  let gn : Fin N.n → ℕ := fun i => (g' i).toNat
  have hgn : ∀ i, IsGenus κ (N.Fb i) (gn i) := fun i => by
    simp only [gn]; rw [Int.toNat_of_nonneg (hg'nn i)]; exact hg' i
  have hgΩn : IsGenus Ω F (gΩ.toNat : ℕ) := by rw [Int.toNat_of_nonneg hgΩnn]; exact hgΩ
  let K : ℕ := 2 * (∑ i, gn i) + ∑ i, (hXf i).toFinset.card + 2 * gΩ.toNat + 1
  let D0 : HDiv Ω F := ∑ i, if old i then Finsupp.single (Q0 i) (K : ℤ) else 0
  have hD0s : ∀ Q ∈ D0.support, ∃ i, old i ∧ Q = Q0 i := by
    intro Q hQ
    have h1 := Finsupp.support_finset_sum hQ
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    by_cases ho : old i
    · rw [if_pos ho] at hi
      exact ⟨i, ho, Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
    · rw [if_neg ho] at hi
      simp at hi
  have hgoodX : ∀ i, old i → ∀ W ∉ X i, N.Gd ⟨i, W⟩ := fun i hi W hW => by
    obtain ⟨j, -, h⟩ := hXold i hi
    exact (h W hW).1
  have hD0on : N.IsSupportedOverGoodPoints D0 := by
    intro Q hQ
    obtain ⟨i, ho, rfl⟩ := hD0s Q hQ
    exact ⟨⟨i, W0 i⟩, hgoodX i ho _ (hW0 i), hQ0 i⟩
  have hdg0 : ∀ i, N.dg D0 i = if old i then (K : ℤ) else 0 := by
    intro i
    rw [multidegree_sum]
    rw [Finset.sum_eq_single i]
    · by_cases ho : old i
      · rw [if_pos ho, if_pos ho, multidegree_single_of_good N h2 (hgoodX i ho _ (hW0 i)) (hQ0 i)]
        exact if_pos rfl
      · rw [if_neg ho, if_neg ho, multidegree_zero]
    · intro j _ hji
      by_cases ho : old j
      · rw [if_pos ho, multidegree_single_of_good N h2 (hgoodX j ho _ (hW0 j)) (hQ0 j)]
        exact if_neg (fun h => hji h.symm)
      · rw [if_neg ho, multidegree_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  set D := D' + D0 with hDdef
  have hDon : N.IsSupportedOverGoodPoints D := supportedOn_add N hD'on hD0on
  obtain ⟨Db, ⟨-, hDb⟩, hDbdeg⟩ := exists_reduction_deg_eq_multidegree N h2 D hDon
  have hdegDb : ∀ i, (Db i).deg = if old i then (K : ℤ) else 0 := by
    intro i
    rw [hDbdeg, multidegree_add, hD'dg, hdg0, zero_add]
  have hDb0 : ∀ i W, ¬ N.Gd ⟨i, W⟩ → Db i W = 0 := by
    intro i W hW
    rw [hDb]
    exact sum_over_bad_place_eq_zero₂ N h2 hDon hW
  have hsg : ∀ i, (gn i : ℤ) ≤ ∑ j, (gn j : ℤ) := fun i =>
    Finset.single_le_sum (f := fun j => (gn j : ℤ)) (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  have hsc : ∀ i, ((hXf i).toFinset.card : ℤ) ≤ ∑ j, ((hXf j).toFinset.card : ℤ) := fun i =>
    Finset.single_le_sum (f := fun j => ((hXf j).toFinset.card : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
  have hsgn : 0 ≤ ∑ j, (gn j : ℤ) := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hscn : 0 ≤ ∑ j, ((hXf j).toFinset.card : ℤ) := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hold' : ∀ i, old i → 2 * (gn i : ℤ) - 1 ≤ (Db i).deg - (hXf i).toFinset.card := by
    intro i hi
    rw [hdegDb, if_pos hi]
    have := hsg i
    have := hsc i
    simp only [K]
    push_cast
    omega
  have hnew : ∀ i, ¬ old i → IsGenus κ (N.Fb i) 0 ∧ (Db i).deg = 0 := fun i hi =>
    ⟨hgen0 i hi, by rw [hdegDb, if_neg hi]⟩
  obtain ⟨⟨g, hgR, hg0, hgord⟩, hsurj⟩ :=
    exists_tuple_Val_add N hfin hSm old hst Db hDb0 X hXf hXb hXn gn hgn hold' hnew
  have hfdb : ∀ i, FiniteDimensional κ (LSp (Db i)) := fun i => ((hgn i).1 (Db i)).1
  have hrk := finrank_add_card_badPlaces_le N hfin hSm Db hDb0 hfdb hsurj
  have hcnt := flow_rank_add_card_eq_card_badPlaces_add_one N hfin hSm (h4 l Ω κ F b N) hn p t hcard
  have hfdD : FiniteDimensional Ω (LSp D) := (hgΩn.1 D).1
  have hgn0 : ∀ i, ¬ old i → gn i = 0 := fun i hi => by
    have := isGenus_unique₄ (hgn i) (hgen0 i hi)
    omega
  have hdimi : ∀ i, (Module.finrank κ (LSp (Db i)) : ℤ) = (Db i).deg + 1 - gn i := by
    intro i
    apply PadicSections.K.riemann_roch_large_degree κ (N.Fb i) (N.rd i).1 (gn i) (hgn i) (Db i)
    by_cases hi : old i
    · rw [hdegDb, if_pos hi]
      have := hsg i
      simp only [K]
      push_cast
      omega
    · rw [hdegDb, if_neg hi, hgn0 i hi]
      norm_num
  obtain ⟨Mw, -⟩ := (h2 l Ω κ F b M).2.1 Qa
  obtain ⟨iold, hiold⟩ := hLe ⟨Mw.1, rfl⟩
  have hiold' : old iold := ⟨Mw.1, hiold.symm⟩
  have hdegD : D.deg = ∑ i, (Db i).deg := by
    rw [← sum_dg_eq_deg N h2 D hDon]
    exact Finset.sum_congr rfl (fun i _ => (hDbdeg i).symm)
  have hdegK : (K : ℤ) ≤ D.deg := by
    rw [hdegD]
    simp only [hdegDb]
    exact le_trans (le_of_eq (if_pos hiold').symm)
      (Finset.single_le_sum (f := fun i => if old i then (K : ℤ) else 0) (fun i _ => by split_ifs <;> omega)
        (Finset.mem_univ iold))
  have hdimD : (Module.finrank Ω (LSp D) : ℤ) = D.deg + 1 - gΩ.toNat := by
    apply PadicSections.K.riemann_roch_large_degree Ω F N.ff.1 _ hgΩn D
    simp only [K] at hdegK
    push_cast at hdegK
    omega
  have hfdR : FiniteDimensional κ (GluedRiemannRochSpace N Db) := by
    let φ : GluedRiemannRochSpace N Db →ₗ[κ] (∀ i, LSp (Db i)) :=
      { toFun := fun f i => ⟨f.1 i, f.2.1 i⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective φ (fun f f' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  have hrkle : Module.finrank κ (GluedRiemannRochSpace N Db) ≤ Module.finrank Ω (LSp D) := by
    have hsum1 : ∑ i, (Module.finrank κ (LSp (Db i)) : ℤ) = D.deg + N.n - ∑ i, (gn i : ℤ) := by
      rw [Finset.sum_congr rfl (fun i _ => hdimi i), hdegD]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ i, (gn i : ℤ) = ∑ i, g' i := Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hg'nn i))
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hrk
    rw [Fintype.card_eq_nat_card] at hcnt
    have hgΩe : (gΩ.toNat : ℤ) = gΩ := Int.toNat_of_nonneg hgΩnn
    zify at hrk hcnt ⊢
    omega
  obtain ⟨a, haL, haV, hared⟩ :=
    riemannRochSpaceReductionLifting_of_noDefect hND h2 hCn l Ω κ F b N D Db hDon hDb hfdD hfdR hrkle g hgR
  obtain ⟨-, huΩ, hdivΩ, -⟩ := PadicSections.V.CBaseT_base Ω F N.ff.1
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0 ⟨0, hn⟩
    rw [← hared, red_zero_eq_zero₃]
  obtain ⟨E, hE⟩ := hdivΩ a ha0
  have hE' : ∀ i, ∃ E' : HDiv κ (N.Fb i), IsDivOf κ (N.Fb i) (g i) E' := fun i =>
    (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.2.1 (g i) (hg0 i)
  choose E' hE' using hE'
  have hEv : IsPrincipalDivisorOf a E := ⟨ha0, hE⟩
  have hE'v : ∀ i, IsPrincipalDivisorOf (N.red i a) (E' i) := fun i => by rw [hared]; exact ⟨hg0 i, hE' i⟩
  have hpos : 0 ≤ E + D := (mem_riemannRochSpace_iff_nonneg huΩ hE).1 (mem_riemannRochSpace_iff_inL₃.1 haL)
  have hord : ∀ i W, (¬ old i ∨ W ∈ X i) → E' i W + Db i W = 0 := fun i W h => hgord i W h (E' i) (hE' i)
  have hbad : ∀ w : N.SpecialFibrePlace, ¬ N.Gd w → E' w.1 w.2 + Db w.1 w.2 = 0 := by
    intro w hw
    by_cases ho : old w.1
    · exact hord _ _ (Or.inr (hXb _ _ hw))
    · exact hord _ _ (Or.inl ho)
  have hZg := support_add_over_good_place h2 hCn hEv hE'v hDon hDb hpos hbad
  have hZgood : ∀ Q ∈ (E + D).support, ∃ i W, old i ∧ W ∉ X i ∧ N.PlaceReducesTo₂ Q ⟨i, W⟩ := by
    intro Q hQ
    obtain ⟨w, hg, hw⟩ := hZg Q hQ
    by_contra hcon
    push Not at hcon
    have h0 : E' w.1 w.2 + Db w.1 w.2 = 0 := by
      by_cases ho : old w.1
      · exact hord _ _ (Or.inr (by by_contra h; exact hcon w.1 w.2 ho h hw))
      · exact hord _ _ (Or.inl ho)
    have h1 := sum_over_good_place_eq h2 hCn hEv hE'v hDb hg
    rw [h0] at h1
    exact (Finsupp.mem_support_iff.1 hQ) (apply_eq_zero_of_sum_over_eq_zero hpos h1 hw)
  set Y := E + D - D0 with hY
  have hYs : ∀ Q ∈ Y.support, ∃ i W, old i ∧ W ∉ X i ∧ N.PlaceReducesTo₂ Q ⟨i, W⟩ := by
    intro Q hQ
    rcases Finset.mem_union.1 (Finsupp.support_sub hQ) with h | h
    · exact hZgood Q h
    · obtain ⟨i, ho, rfl⟩ := hD0s Q h
      exact ⟨i, W0 i, ho, hW0 i, hQ0 i⟩
  have htr : ∀ Q ∈ Y.support, ∃ i W j W', N.Gd ⟨i, W⟩ ∧ N.PlaceReducesTo₂ Q ⟨i, W⟩ ∧ M.V j = N.V i ∧
      M.Gd ⟨j, W'⟩ ∧ M.PlaceReducesTo₂ Q ⟨j, W'⟩ := by
    intro Q hQ
    obtain ⟨i, W, ho, hWX, hov⟩ := hYs Q hQ
    obtain ⟨j, hj, h⟩ := hXold i ho
    obtain ⟨hg, W', hg', hov'⟩ := h W hWX
    exact ⟨i, W, j, W', hg, hov, hj, hg', hov' Q hov⟩
  have hYon : M.IsSupportedOverGoodPoints Y := by
    intro Q hQ
    obtain ⟨i, W, j, W', -, -, -, hg', hov'⟩ := htr Q hQ
    exact ⟨⟨j, W'⟩, hg', hov'⟩
  have hYdg : ∀ j0, M.dg Y j0 = 0 := by
    intro j0
    obtain ⟨i0, hi0⟩ := hLe ⟨j0, rfl⟩
    have hold0 : old i0 := ⟨j0, hi0.symm⟩
    have e1 : M.dg Y j0 = N.dg Y i0 := by
      unfold GaussModel.dg Finsupp.sum
      apply Finset.sum_congr rfl
      intro Q hQ
      obtain ⟨i, W, j, W', hg, hov, hj, hg', hov'⟩ := htr Q hQ
      apply if_congr _ rfl rfl
      rw [exists_over_component_iff M h2 hg' hov' j0, exists_over_component_iff N h2 hg hov i0]
      constructor
      · intro h
        apply N.ff.2.2.1
        rw [hi0, h]
        exact hj
      · intro h
        apply M.ff.2.2.1
        rw [← hi0, h]
        exact hj.symm
    rw [e1, hY, multidegree_sub, multidegree_add_eq_deg_reduction h2 hCn hEv hE'v hDon hDb hpos hbad, hdg0, if_pos hold0,
      divisor_deg_add₄, PadicSections.K.deg_principal_eq_zero κ (N.Fb i0) (N.rd i0).1 (E' i0) ⟨g i0, hg0 i0, hE' i0⟩, hdegDb,
      if_pos hold0]
    ring
  have hmk : (QuotientAddGroup.mk D' : Pic Ω F) = QuotientAddGroup.mk Y := by
    have hEp : (QuotientAddGroup.mk E : Pic Ω F) = 0 := (QuotientAddGroup.eq_zero_iff E).2 ⟨a, ha0, hE⟩
    rw [hY, hDdef, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hEp]
    abel
  rw [hmk]
  exact mk_mem_Pm_of_dg_eq_zero M h2 Y hYon hYdg

end

theorem OnB_of (hND : NoDefect₂) (h2 : M2) (hCn : ModelConstantsStatement) (h3 : M3) (h4 : M4) (h7 : M7) : PadicSections.G.LocalCurveModels.X.OnB := by
  intro l _ Ω κ F _ _ _ _ b M
  exact ⟨mem_Pm_iff_exists_multidegree_zero M h2, fun E hE => exists_reduction_deg_eq_multidegree M h2 E hE,
    fun hSt M' hLe => Pm_le_Pm_of_model_le hND h2 hCn h3 h4 h7 M M' hSt hLe⟩

end PadicSections.G.LocalCurveModels.X
