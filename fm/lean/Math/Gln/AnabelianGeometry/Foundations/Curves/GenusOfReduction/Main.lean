import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.FlowCount
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem isGenus_unique₄ {K L : Type} [Field K] [Field L] [Algebra K L] {g1 g2 : ℤ}
    (h1 : IsGenus K L g1) (h2 : IsGenus K L g2) : g1 = g2 := by
  obtain ⟨D1, e1⟩ := h1.2
  obtain ⟨D2, e2⟩ := h2.2
  have a1 := (h2.1 D1).2
  have a2 := (h1.1 D2).2
  omega

theorem genus_nonneg_of_isFunField₂ {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (hF : IsFunField K L) {g : ℤ} (h : IsGenus K L g) : 0 ≤ g := by
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base K L hF
  rw [isGenus_unique₄ h hg0]
  exact Int.natCast_nonneg _

section T
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem finsupp_sum_sum_single_one (Sx : ∀ i, Finset (HPlace κ (M.Fb i))) (Q : ∀ i, HPlace κ (M.Fb i) → HPlace Ω F)
    (g : HPlace Ω F → ℤ → ℤ) (h0 : ∀ Q, g Q 0 = 0) (hadd : ∀ Q m1 m2, g Q (m1 + m2) = g Q m1 + g Q m2) :
    (∑ i, ∑ W ∈ Sx i, Finsupp.single (Q i W) (1 : ℤ)).sum g = ∑ i, ∑ W ∈ Sx i, g (Q i W) 1 := by
  rw [← Finsupp.sum_finset_sum_index h0 hadd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finsupp.sum_finset_sum_index h0 hadd]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  exact Finsupp.sum_single_index (h0 _)

theorem deg_sum_sum_single_eq_sum_card (hdegF : ∀ V : HPlace Ω F, V.deg = 1) (Sx : ∀ i, Finset (HPlace κ (M.Fb i)))
    (Q : ∀ i, HPlace κ (M.Fb i) → HPlace Ω F) :
    HDiv.deg (∑ i, ∑ W ∈ Sx i, Finsupp.single (Q i W) (1 : ℤ)) = ∑ i, ((Sx i).card : ℤ) := by
  have e0 : ∀ D' : HDiv Ω F, D'.deg = PadicSections.B.degHom Ω F D' := fun _ => rfl
  rw [e0, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  simp only [← e0, RiemannRochSpaceMul.deg_single, hdegF]
  simp
end T
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

theorem Ge_of (hND : PadicSections.G.LocalCurveModels.NoDefect₂) (hM2 : PadicSections.G.LocalCurveModels.M2) (hM3 : PadicSections.G.LocalCurveModels.M3) (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement) (hFL : PadicSections.G.LocalCurveModels.GraphFlowStatement) : PadicSections.G.LocalCurveModels.X.BoundedDegreeModelStatementA := by
  intro l _ Ω κ F _ _ _ _ b M p t g g' hp hg hg' ht
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hgnn : 0 ≤ g := genus_nonneg_of_isFunField₂ M.ff.1 hg
  have hg'nn : ∀ i, 0 ≤ g' i := fun i => genus_nonneg_of_isFunField₂ (M.rd i).1 (hg' i)
  rcases Nat.eq_zero_or_pos M.n with hn | hn
  · haveI : IsEmpty M.SpecialFibrePlace := ⟨fun w => absurd w.1.2 (by omega)⟩
    have h1 : Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 inferInstance
    have ht0 : t = 0 := by
      rw [ht] at h1
      by_contra h
      have := Nat.one_lt_pow h hp.one_lt
      omega
    subst ht0
    have hs0 : ∑ i, g' i = 0 := Finset.sum_eq_zero (fun i _ => absurd i.2 (by omega))
    rw [hs0]
    simpa using hgnn
  have hM := hM2 l Ω κ F b M
  have hSm := hM.1
  have hfin := (hM3 l Ω κ F b M).1
  obtain ⟨-, huF, -, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hbF := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hfi : ∀ i, ({W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}).Finite :=
    fun i => hfin.preimage sigma_mk_injective.injOn
  set Ei : ∀ i, Finset (HPlace κ (M.Fb i)) := fun i => (hfi i).toFinset with hEidef
  have hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩ := fun i W => by simp [hEidef]
  have hinf : ∀ i, {W : HPlace κ (M.Fb i) | M.Gd ⟨i, W⟩}.Infinite := by
    intro i
    haveI : Infinite (HPlace κ (M.Fb i)) := (hbF i).2.2.2.2.1
    have := Set.infinite_univ.diff (hfi i)
    convert this using 1
    ext W; simp
  set N : Fin M.n → ℕ := fun i => (Ei i).card + 2 * (g' i).toNat with hN
  have hS : ∀ i, ∃ S : Finset (HPlace κ (M.Fb i)), ↑S ⊆ {W | M.Gd ⟨i, W⟩} ∧ S.card = N i :=
    fun i => (hinf i).exists_subset_card_eq (N i)
  choose S hSg hScard using hS
  have hQ : ∀ i (W : HPlace κ (M.Fb i)), ∃ Q : HPlace Ω F, M.PlaceReducesTo₂ Q ⟨i, W⟩ :=
    fun i W => (hM.2.2 ⟨i, W⟩).1
  choose Q hQ using hQ
  set D : HDiv Ω F := ∑ i, ∑ W ∈ S i, Finsupp.single (Q i W) 1 with hD
  set Db : ∀ i, HDiv κ (M.Fb i) := fun i => ∑ W ∈ S i, Finsupp.single W 1 with hDbdef
  have hDon : M.IsSupportedOverGoodPoints D := by
    intro Q' hQ'
    by_contra hno
    push Not at hno
    apply Finsupp.mem_support_iff.1 hQ'
    rw [hD, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero (fun W hW => ?_)
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hno ⟨i, W⟩ (hSg i hW) (hQ i W)
  have hDb : ∀ i W, Db i W = D.sum fun Q' m => if M.PlaceReducesTo₂ Q' ⟨i, W⟩ then m else 0 := by
    intro i W
    rw [hD, finsupp_sum_sum_single_one M S Q _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
    rw [hDbdef]
    beta_reduce
    rw [RiemannRochSpaceDimensionCount.sum_single_apply, Finset.sum_eq_single i]
    · have e : ∀ W' ∈ S i, (if M.PlaceReducesTo₂ (Q i W') ⟨i, W⟩ then (1 : ℤ) else 0) = if W' = W then 1 else 0 := by
        intro W' hW'
        by_cases h : W' = W
        · subst h; rw [if_pos (hQ i W'), if_pos rfl]
        · rw [if_neg h, if_neg]
          intro hov
          apply h
          have := eq_of_over_of_good M hM2 (hSg i hW') (hQ i W') hov
          exact (sigma_mk_injective this).symm
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    · intro j _ hj
      refine Finset.sum_eq_zero (fun W' hW' => ?_)
      rw [if_neg]
      intro h
      have := eq_of_over_of_good M hM2 (hSg j hW') (hQ j W') h
      exact hj (congrArg Sigma.fst this).symm
    · simp
  have hDb0 : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0 := by
    intro i W hW
    rw [hDbdef]
    beta_reduce
    rw [RiemannRochSpaceDimensionCount.sum_single_apply, if_neg]
    intro hWS
    exact hW (hSg i hWS)
  have hfdD := (hg.1 D).1
  obtain ⟨e, he, hind⟩ := PadicSections.G.LocalCurveModels.X.weightedOrthonormalBasis_of_noDefect hND l Ω κ F b M (fun _ => 1) (LSp D)
    (fun _ => one_ne_zero) hfdD
  simp only [one_smul] at he hind
  have hcore : ∀ s, (fun i => M.red i (e s)) ∈ GluedRiemannRochSpace M Db :=
    fun s => red_mem_gluedRiemannRochSpace M hM2 hCn D hDon Db hDb (e s) (he s).1 (he s).2
  obtain ⟨hfinR, hdim⟩ := finrank_gluedRiemannRochSpace_le M Db hfin hSm hDb0 Ei hEi (fun i => ((hg' i).1 _).1)
    (fun i => ((hg' i).1 _).1)
  have hliR : LinearIndependent κ (fun s => (⟨_, hcore s⟩ : GluedRiemannRochSpace M Db)) :=
    LinearIndependent.of_comp (GluedRiemannRochSpace M Db).subtype hind
  have hlD : Module.finrank Ω (LSp D) ≤ Module.finrank κ (GluedRiemannRochSpace M Db) := by
    simpa using hliR.fintype_card_le_finrank
  have hRR : ∀ i, (Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) : ℤ) =
      (N i : ℤ) - (Ei i).card + 1 - g' i := by
    intro i
    have hgi : IsGenus κ (M.Fb i) (((g' i).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hg'nn i)]; exact hg' i
    have hdeg : (Db i - ∑ W ∈ Ei i, Finsupp.single W 1).deg = (N i : ℤ) - (Ei i).card := by
      rw [divisor_deg_sub₄, hDbdef]
      beta_reduce
      rw [RiemannRochSpaceDimensionCount.deg_sum (hbF i).2.2.2.2.2.1, RiemannRochSpaceDimensionCount.deg_sum (hbF i).2.2.2.2.2.1, hScard]
    have h2 := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) (M.rd i).1 _ hgi (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)
      (by rw [hdeg, hN]; push_cast; rw [Int.toNat_of_nonneg (hg'nn i)]; omega)
    rw [h2, hdeg, Int.toNat_of_nonneg (hg'nn i)]
  have hdegD : D.deg = ∑ i, (N i : ℤ) := by
    rw [hD, deg_sum_sum_single_eq_sum_card M hdegF S Q]
    simp [hScard]
  have hlow := (hg.1 D).2
  haveI : Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w} := hfin.fintype
  haveI : Fintype (Quotient (BadPlaceSetoid₂ M hSm)) := Fintype.ofFinite _
  have hcnt := flow_rank_add_card_classes_add_components M hM4 hFL hSm p t hp hn ht
  have hcardE : Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} = ∑ i, (Ei i).card := by
    rw [← Nat.card_eq_fintype_card]
    have eqv : {w : M.SpecialFibrePlace | ¬ M.Gd w} ≃ Σ i, {W // W ∈ Ei i} :=
      { toFun := fun w => ⟨w.1.1, ⟨w.1.2, (hEi _ _).2 w.2⟩⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hEi _ _).1 x.2.2⟩
        left_inv := fun w => rfl
        right_inv := fun x => rfl }
    rw [Nat.card_congr eqv, Nat.card_sigma]
    simp [Nat.card_eq_fintype_card]
  have hsumRR : (∑ i, (Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) : ℤ)) =
      ∑ i, (N i : ℤ) - ∑ i, ((Ei i).card : ℤ) + M.n - ∑ i, g' i := by
    rw [Finset.sum_congr rfl (fun i _ => hRR i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card] at hdim
  have hcE : ((Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} : ℕ) : ℤ) = ∑ i, ((Ei i).card : ℤ) := by
    rw [hcardE]; push_cast; rfl
  have hdimZ : (Module.finrank κ (GluedRiemannRochSpace M Db) : ℤ) ≤
      ∑ i, (Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) : ℤ) +
        Fintype.card (Quotient (BadPlaceSetoid₂ M hSm)) := by exact_mod_cast hdim
  have hcntZ : (t : ℤ) + Fintype.card (Quotient (BadPlaceSetoid₂ M hSm)) + M.n =
      Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} + 1 := by exact_mod_cast hcnt
  have hlDZ : (Module.finrank Ω (LSp D) : ℤ) ≤ Module.finrank κ (GluedRiemannRochSpace M Db) := by exact_mod_cast hlD
  rw [hdegD] at hlow
  linarith
end PadicSections.G.LocalCurveModels.X
