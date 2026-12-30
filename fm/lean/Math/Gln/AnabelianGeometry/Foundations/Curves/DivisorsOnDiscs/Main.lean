import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.ValuesOverBadPoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem OnA_of (hND : PadicSections.G.LocalCurveModels.NoDefect₂) (hM2 : PadicSections.G.LocalCurveModels.M2) (hM3 : PadicSections.G.LocalCurveModels.M3) (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement) (hFL : PadicSections.G.LocalCurveModels.GraphFlowStatement) : PadicSections.G.LocalCurveModels.X.OnA := by
  intro l _ Ω κ F _ _ _ _ b M h E s N hEq hN hh hEon hOr hdiv
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hM := hM2 l Ω κ F b M
  have hSm := hM.1
  have hfin := (hM3 l Ω κ F b M).1
  obtain ⟨-, huF, hdivF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hbF := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hfi : ∀ i, ({W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}).Finite :=
    fun i => hfin.preimage sigma_mk_injective.injOn
  set Ei : ∀ i, Finset (HPlace κ (M.Fb i)) := fun i => (hfi i).toFinset with hEidef
  have hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩ := fun i W => by simp [hEidef]
  have hc : ∀ i, ∃ c : Ω, (M.V i).valuation (algebraMap Ω F (c ^ N) * h) = 1 := by
    intro i
    obtain ⟨d, hd⟩ := LtL_holds M i h hh.1
    obtain ⟨c, hcd⟩ := IsAlgClosed.exists_pow_nat_eq d hN
    exact ⟨c, by rw [hcd]; exact hd⟩
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := by
    intro j h0; have := hc j; rw [h0, zero_pow hN.ne', map_zero, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hH0 : ∀ i, M.red i (algebraMap Ω F (c i ^ N) * h) ≠ 0 := fun i => by
    have hm := ((M.V i).valuation_le_one_iff _).1 (hc i).le
    rw [reduction_eq_residueMap M i hm]; exact (residueMap_ne_zero_iff₂ M i _).2 (hc i)
  choose c' Es hEsd hsEs using hOr
  have hEs : ∀ i, IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F (c i ^ N) * h)) (Es i) :=
    fun i => isDivOf_red_scaled M (hEsd i) (hc i)
  set σ : M.SpecialFibrePlace → ℤ := fun w => s w / N with hσdef
  have hsσ : ∀ w, ¬ M.Gd w → s w = N * σ w := fun w hw => (Int.mul_ediv_cancel' (hdiv w hw)).symm
  have hEsσ : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → Es w.1 w.2 = N * σ w := fun w hw =>
    (hsEs w.1 w.2).symm.trans (hsσ w hw)
  have hdgE : ∀ i, M.dg E i = -(N * ∑ W ∈ Ei i, σ ⟨i, W⟩) := fun i => by
    rw [componentDegree_eq_neg_sum_bad M hM2 hCn hh hEon i (hH0 i) (hEs i) (Ei i) (hEi i), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun W hW => hEsσ ⟨i, W⟩ ((hEi i W).1 hW))
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hdegE : E.deg = 0 := hDP Ω F M.ff.1 E ⟨h, hh.1, hh.2⟩
  have hSs : ∑ i, ∑ W ∈ Ei i, σ ⟨i, W⟩ = 0 := by
    have h1 := sum_componentDegree_eq_deg M hM2 hEon hdegF
    rw [hdegE] at h1
    simp only [hdgE] at h1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_eq_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by exact_mod_cast hN.ne')
    · exact h2
  by_cases hB : ¬ ∃ w : M.SpecialFibrePlace, ¬ M.Gd w
  · refine ⟨1, 0, ⟨one_ne_zero, fun V t _ => by simp⟩, fun Q hQ => by simp at hQ, fun i => ?_⟩
    have he : Ei i = ∅ := by
      ext W; simp only [Finset.notMem_empty, iff_false]; intro hW
      exact hB ⟨⟨i, W⟩, (hEi i W).1 hW⟩
    rw [hdgE i, he, Finset.sum_empty, mul_zero, neg_zero]
    simp [GaussModel.dg]
  push Not at hB
  obtain ⟨w00, hw00⟩ := hB
  have hn : 0 < M.n := lt_of_le_of_lt (Nat.zero_le _) w00.1.2
  obtain ⟨p, t, g, g', hp, hg, hg', ht, hgeq⟩ := hEq
  have hg'nn : ∀ i, 0 ≤ g' i := fun i => genus_nonneg_of_isFunField₂ (M.rd i).1 (hg' i)
  have hinf : ∀ i, {W : HPlace κ (M.Fb i) | M.Gd ⟨i, W⟩}.Infinite := by
    intro i
    haveI : Infinite (HPlace κ (M.Fb i)) := (hbF i).2.2.2.2.1
    have := Set.infinite_univ.diff (hfi i)
    convert this using 1
    ext W; simp
  set Nn : Fin M.n → ℕ := fun i => (Ei i).card + 2 * (g' i).toNat +
    ∑ W ∈ Ei i, (σ ⟨i, W⟩).natAbs with hNn
  have hS : ∀ i, ∃ S : Finset (HPlace κ (M.Fb i)), ↑S ⊆ {W | M.Gd ⟨i, W⟩} ∧ S.card = Nn i :=
    fun i => (hinf i).exists_subset_card_eq (Nn i)
  choose S hSg hScard using hS
  have hQ : ∀ i (W : HPlace κ (M.Fb i)), ∃ Q : HPlace Ω F, M.PlaceReducesTo₂ Q ⟨i, W⟩ :=
    fun i W => (hM.2.2 ⟨i, W⟩).1
  choose Q hQ using hQ
  set D : HDiv Ω F := ∑ i, ∑ W ∈ S i, Finsupp.single (Q i W) 1 with hD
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
  have hDbar : ∀ i W, (∑ W' ∈ S i, Finsupp.single W' (1 : ℤ)) W =
      D.sum fun Q' m => if M.PlaceReducesTo₂ Q' ⟨i, W⟩ then m else 0 := by
    intro i W
    rw [hD, finsupp_sum_sum_single_one M S Q _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
    beta_reduce
    rw [RiemannRochSpaceDimensionCount.sum_single_apply, Finset.sum_eq_single i]
    · have e : ∀ W' ∈ S i, (if M.PlaceReducesTo₂ (Q i W') ⟨i, W⟩ then (1 : ℤ) else 0) =
          if W' = W then 1 else 0 := by
        intro W' hW'
        by_cases h' : W' = W
        · subst h'; rw [if_pos (hQ i W'), if_pos rfl]
        · rw [if_neg h', if_neg]
          intro hov
          apply h'
          have := eq_of_over_of_good M hM2 (hSg i hW') (hQ i W') hov
          exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    · intro j _ hj
      refine Finset.sum_eq_zero (fun W' hW' => ?_)
      rw [if_neg]
      intro h'
      have := eq_of_over_of_good M hM2 (hSg j hW') (hQ j W') h'
      exact hj (congrArg Sigma.fst this).symm
    · simp
  set Db : ∀ i, HDiv κ (M.Fb i) := fun i => ∑ W ∈ S i, Finsupp.single W 1 -
    ∑ W ∈ Ei i, Finsupp.single W (σ ⟨i, W⟩) with hDbdef
  have hDb : ∀ i W, Db i W = (D.sum fun Q' m => if M.PlaceReducesTo₂ Q' ⟨i, W⟩ then m else 0) -
      if M.Gd ⟨i, W⟩ then 0 else σ ⟨i, W⟩ := by
    intro i W
    rw [hDbdef]
    beta_reduce
    rw [Finsupp.coe_sub, Pi.sub_apply, hDbar, Finsupp.finset_sum_apply]
    congr 1
    simp only [Finsupp.single_apply]
    by_cases hg0 : M.Gd ⟨i, W⟩
    · rw [if_pos hg0]
      refine Finset.sum_eq_zero (fun W' hW' => ?_)
      rw [if_neg]
      rintro rfl
      exact (hEi i W').1 hW' hg0
    · rw [if_neg hg0, Finset.sum_ite_eq', if_pos ((hEi i W).2 hg0)]
  have hfdD := (hg.1 D).1
  obtain ⟨e, he, hind⟩ := PadicSections.G.LocalCurveModels.X.weightedOrthonormalBasis_of_noDefect hND l Ω κ F b M c (LSp D) hc0 hfdD
  simp only [Algebra.smul_def] at he hind
  choose lamf hlamf using fun (k : κ) => b.ok.2.1 k
  set a : (Fin (Module.finrank Ω (LSp D)) → κ) → F := fun μ => ∑ s, algebraMap Ω F (lamf (μ s) : Ω) * e s with ha_def
  have haL : ∀ μ, a μ ∈ LSp D := fun μ => Submodule.sum_mem _ (fun s _ => by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (he s).1)
  have haA : ∀ μ i, algebraMap Ω F (c i) * a μ ∈ M.V i ∧ M.red i (algebraMap Ω F (c i) * a μ) =
      ∑ s, algebraMap κ (M.Fb i) (μ s) * M.red i (algebraMap Ω F (c i) * e s) := by
    intro μ i
    have e1 : algebraMap Ω F (c i) * a μ =
        ∑ s, algebraMap Ω F (lamf (μ s) : Ω) * (algebraMap Ω F (c i) * e s) := by
      rw [ha_def]; simp only; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    obtain ⟨h1, h2⟩ := red_sum_smul_eq_sum M i (fun s => algebraMap Ω F (c i) * e s)
      (fun s => (he s).2 i) (fun s => lamf (μ s))
    rw [e1]; refine ⟨h1, ?_⟩; rw [h2]; simp only [hlamf]
  set ρ : Fin (Module.finrank Ω (LSp D)) → (∀ i, M.Fb i) := fun s i => M.red i (algebraMap Ω F (c i) * e s) with hρ
  set Λ := Fintype.linearCombination κ ρ with hΛdef
  have hΛ : ∀ μ, Λ μ = fun i => M.red i (algebraMap Ω F (c i) * a μ) := by
    intro μ; funext i
    rw [hΛdef, Fintype.linearCombination_apply, (haA μ i).2, Finset.sum_apply]
    simp [Algebra.smul_def, hρ]
  have hΛmem : ∀ μ i, Λ μ i ∈ LSp (Db i) := fun μ i => by
    rw [hΛ]
    exact red_smul_mem_riemannRoch M hM2 hCn hDon hEon hh N hN c hc σ Es hEs hEsσ Db hDb (haL μ)
      (fun i => (haA μ i).1) i
  have hπ : ∀ w : M.SpecialFibrePlace, ∃ π : M.Fb w.1, IsUnif w.2 π := fun w => (hbF w.1).2.1 w.2
  choose π hπ using hπ
  have hπ0 : ∀ w, π w ≠ 0 := fun w h0 => valuation_ne_zero_of_isUnif₄ (hπ w) (by rw [h0, map_zero])
  set τ0 : ∀ w : M.SpecialFibrePlace, M.Fb w.1 := fun w => (π w ^ σ w)⁻¹ with hτ0
  have hτ00 : ∀ w, τ0 w ≠ 0 := fun w => inv_ne_zero (zpow_ne_zero _ (hπ0 w))
  have hunifeq : ∀ (w : M.SpecialFibrePlace) (π' : M.Fb w.1), IsUnif w.2 π' →
      w.2.1.valuation π' = w.2.1.valuation (π w) :=
    fun w π' h' => le_antisymm ((hπ w).2 _ h'.1) (h'.2 _ (hπ w).1)
  have hvτ0 : ∀ w, w.2.1.valuation (τ0 w) = w.2.1.valuation (π w) ^ (-σ w) := fun w => by
    rw [hτ0]; simp only; rw [map_inv₀, map_zpow₀, zpow_neg]
  have hex : ∀ μ (w : M.SpecialFibrePlace), ¬ M.Gd w → ∃ p, Val w.2 (Λ μ w.1 * τ0 w) p := by
    intro μ w hw
    apply PadicSections.V.exists_value_of_deg_eq_one w.2 ((hbF w.1).2.2.2.2.2.1 w.2)
    have h1 := mem_riemannRochSpace_iff_inL₃.1 (hΛmem μ w.1) w.2 (π w) (hπ w)
    rw [hDb, if_neg hw, sum_over_bad_place_eq_zero₂ M hM2 hDon hw, zero_sub, neg_neg] at h1
    rw [map_mul, hvτ0]
    calc _ ≤ w.2.1.valuation (π w) ^ σ w * w.2.1.valuation (π w) ^ (-σ w) := by gcongr
      _ = 1 := by rw [← zpow_add₀ (valuation_ne_zero_of_isUnif₄ (hπ w)), add_neg_cancel, zpow_zero]
  haveI : Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w} := hfin.fintype
  let ℓ : {w : M.SpecialFibrePlace | ¬ M.Gd w} → (Fin (Module.finrank Ω (LSp D)) → κ) →ₗ[κ] κ := fun e0 =>
    { toFun := fun μ => ValueAtPlace₃ e0.1.2 (Λ μ e0.1.1 * τ0 e0.1)
      map_add' := fun μ μ' => by
        obtain ⟨p1, h1⟩ := hex μ e0.1 e0.2
        obtain ⟨p2, h2⟩ := hex μ' e0.1 e0.2
        have e2 : Λ (μ + μ') e0.1.1 * τ0 e0.1 = Λ μ e0.1.1 * τ0 e0.1 + Λ μ' e0.1.1 * τ0 e0.1 := by
          rw [map_add, Pi.add_apply, add_mul]
        rw [e2, valueAtPlace_eq_of_val (val_add_val h1 h2), valueAtPlace_eq_of_val h1, valueAtPlace_eq_of_val h2]
      map_smul' := fun k μ => by
        obtain ⟨p1, h1⟩ := hex μ e0.1 e0.2
        have e2 : Λ (k • μ) e0.1.1 * τ0 e0.1 = k • (Λ μ e0.1.1 * τ0 e0.1) := by
          rw [map_smul, Pi.smul_apply, smul_mul_assoc]
        rw [e2, valueAtPlace_eq_of_val (val_smul_const₂ k h1), valueAtPlace_eq_of_val h1]
        rfl }
  have hℓ : ∀ e0 μ, Val e0.1.2 (Λ μ e0.1.1 * τ0 e0.1) (ℓ e0 μ) := fun e0 μ => by
    obtain ⟨p1, h1⟩ := hex μ e0.1 e0.2
    show Val _ _ (ValueAtPlace₃ _ _)
    rw [valueAtPlace_eq_of_val h1]; exact h1
  have hlam : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∃ q : κ, q ≠ 0 ∧
      Val w.2 (M.red w.1 (algebraMap Ω F (c w.1 ^ N) * h) * τ0 w ^ N) q := by
    intro w hw
    have hv1 : w.2.1.valuation (M.red w.1 (algebraMap Ω F (c w.1 ^ N) * h) * τ0 w ^ N) = 1 := by
      rw [map_mul, (w.2.1.valuation).map_pow (τ0 w) N, hvτ0, (hEs w.1) w.2 (π w) (hπ w), hEsσ w hw, ← zpow_natCast,
        ← zpow_mul, ← zpow_add₀ (valuation_ne_zero_of_isUnif₄ (hπ w)),
        show (N : ℤ) * σ w + -σ w * N = 0 by ring, zpow_zero]
    obtain ⟨q, hq⟩ := PadicSections.V.exists_value_of_deg_eq_one w.2 ((hbF w.1).2.2.2.2.2.1 w.2) hv1.le
    refine ⟨q, fun h0 => ?_, hq⟩
    subst h0
    have hq' := (val_iff_valuation_sub_lt_one).1 hq
    rw [map_zero, sub_zero, hv1] at hq'
    exact lt_irrefl _ hq'
  choose! lam hlam0 hlamV using hlam
  have key : ∀ μ μ' (e0 e1 : {w : M.SpecialFibrePlace | ¬ M.Gd w}), M.SameChartValues e0.1 e1.1 →
      ℓ e0 μ * ℓ e0 μ' ^ (N - 1) * (lam e0.1)⁻¹ = ℓ e1 μ * ℓ e1 μ' ^ (N - 1) * (lam e1.1)⁻¹ := by
    intro μ μ' e0 e1 hs
    obtain ⟨c1, hc1⟩ := val_red_mul_pow_mul_inv M hM2 hDon hEon hh huF N hN c hc (haL μ) (haL μ')
      (fun i => (haA μ i).1) (fun i => (haA μ' i).1) e0.2
    have hv : ∀ e2 : {w : M.SpecialFibrePlace | ¬ M.Gd w}, M.SameChartValues e0.1 e2.1 →
        ℓ e2 μ * ℓ e2 μ' ^ (N - 1) * (lam e2.1)⁻¹ = c1 := by
      intro e2 hs2
      have h1 := hc1 e2.1 hs2
      have h2 := val_mul_pow_mul_inv N hN (hτ00 e2.1) (hℓ e2 μ) (hℓ e2 μ') (hlamV e2.1 e2.2)
        (hlam0 e2.1 e2.2)
      simp only [hΛ] at h2
      exact val_unique_value h2 h1
    rw [hv e0 (hSm.refl _), hv e1 hs]
  let st := BadPlaceSetoid₂ M hSm
  set Z : Set (Quotient st) := {q | ∀ μ (e0 : {w : M.SpecialFibrePlace | ¬ M.Gd w}), Quotient.mk st e0 = q →
    ℓ e0 μ = 0} with hZ
  have hZc : ∀ q, q ∉ Z → ∃ μ, ∃ e0 : {w : M.SpecialFibrePlace | ¬ M.Gd w}, Quotient.mk st e0 = q ∧ ℓ e0 μ ≠ 0 := by
    intro q hq
    simp only [hZ, Set.mem_ofPred_eq] at hq
    push Not at hq
    obtain ⟨μ, e0, h1, h2⟩ := hq
    exact ⟨μ, e0, h1, h2⟩
  haveI : Nonempty {w : M.SpecialFibrePlace | ¬ M.Gd w} := ⟨⟨w00, hw00⟩⟩
  choose! μq e0q he0q hℓq using hZc
  have hall : ∀ e1 : {w : M.SpecialFibrePlace | ¬ M.Gd w}, Quotient.mk st e1 ∉ Z →
      ℓ e1 (μq (Quotient.mk st e1)) ≠ 0 := by
    intro e1 hq h0
    have hs : M.SameChartValues (e0q (Quotient.mk st e1)).1 e1.1 := Quotient.exact (he0q _ hq)
    have hk := key (μq (Quotient.mk st e1)) (μq (Quotient.mk st e1)) (e0q (Quotient.mk st e1)) e1 hs
    rw [h0, zero_mul, zero_mul] at hk
    have h1 := hℓq _ hq
    have h2 := hlam0 (e0q (Quotient.mk st e1)).1 (e0q (Quotient.mk st e1)).2
    exact (mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h1)) (inv_ne_zero h2)) hk
  set τ : ∀ w : M.SpecialFibrePlace, M.Fb w.1 := fun w => if hw : ¬ M.Gd w then
    (if Quotient.mk st ⟨w, hw⟩ ∉ Z then
      τ0 w * algebraMap κ (M.Fb w.1) (ℓ ⟨w, hw⟩ (μq (Quotient.mk st ⟨w, hw⟩)))⁻¹ else τ0 w)
    else τ0 w with hτdef
  have hτv : ∀ w : M.SpecialFibrePlace, w.2.1.valuation (τ w) = w.2.1.valuation (τ0 w) := by
    intro w
    by_cases h1 : ¬ M.Gd w
    · by_cases h2 : Quotient.mk st ⟨w, h1⟩ ∉ Z
      · have e1 : τ w = τ0 w * algebraMap κ (M.Fb w.1) (ℓ ⟨w, h1⟩ (μq (Quotient.mk st ⟨w, h1⟩)))⁻¹ := by
          rw [hτdef]; simp only [dif_pos h1, if_pos h2]
        rw [e1, map_mul, valuation_algebraMap_const_eq_one₉ w.2 (inv_ne_zero (hall ⟨w, h1⟩ h2)), mul_one]
      · have e1 : τ w = τ0 w := by rw [hτdef]; simp only [dif_pos h1, if_neg h2]
        rw [e1]
    · have e1 : τ w = τ0 w := by rw [hτdef]; simp only [dif_neg h1]
      rw [e1]
  have hτ : ∀ (w : M.SpecialFibrePlace) (π' : M.Fb w.1), ¬ M.Gd w → IsUnif w.2 π' →
      w.2.1.valuation (τ w) = w.2.1.valuation π' ^ (Db w.1 w.2) := by
    intro w π' hw h'
    rw [hτv, hvτ0, hunifeq w π' h', hDb, if_neg hw, sum_over_bad_place_eq_zero₂ M hM2 hDon hw, zero_sub]
  have hval : ∀ μ (w : M.SpecialFibrePlace) (hw : ¬ M.Gd w), Val w.2 (Λ μ w.1 * τ w)
      (if Quotient.mk st ⟨w, hw⟩ ∉ Z then
        ℓ ⟨w, hw⟩ μ * (ℓ ⟨w, hw⟩ (μq (Quotient.mk st ⟨w, hw⟩)))⁻¹ else ℓ ⟨w, hw⟩ μ) := by
    intro μ w hw
    have h0 := hℓ ⟨w, hw⟩ μ
    by_cases hq : Quotient.mk st ⟨w, hw⟩ ∉ Z
    · have e1 : τ w = τ0 w * algebraMap κ (M.Fb w.1) (ℓ ⟨w, hw⟩ (μq (Quotient.mk st ⟨w, hw⟩)))⁻¹ := by
        rw [hτdef]; simp only [dif_pos hw, if_pos hq]
      rw [if_pos hq, e1, ← mul_assoc, mul_comm _ (algebraMap κ _ _), ← Algebra.smul_def,
        mul_comm (ℓ _ μ)]
      exact val_smul_const₂ _ h0
    · have e1 : τ w = τ0 w := by rw [hτdef]; simp only [dif_pos hw, if_neg hq]
      rw [if_neg hq, e1]
      exact h0
  have hmem : ∀ μ, Λ μ ∈ TwistedGluedSpace M Db τ hSm Z := by
    intro μ
    refine ⟨hΛmem μ, fun w hw => ⟨_, hval μ w hw⟩, fun w w' hw hw' hs => ?_, fun w hw hz => ?_⟩
    · rw [valueAtPlace_eq_of_val (hval μ w hw), valueAtPlace_eq_of_val (hval μ w' hw')]
      have hq : Quotient.mk st (⟨w', hw'⟩ : {w : M.SpecialFibrePlace | ¬ M.Gd w}) = Quotient.mk st ⟨w, hw⟩ :=
        (Quotient.sound hs).symm
      rw [hq]
      by_cases hZq : Quotient.mk st (⟨w, hw⟩ : {w : M.SpecialFibrePlace | ¬ M.Gd w}) ∉ Z
      · rw [if_pos hZq, if_pos hZq]
        have k1 := key μ (μq (Quotient.mk st ⟨w, hw⟩)) ⟨w, hw⟩ ⟨w', hw'⟩ hs
        have k2 := key (μq (Quotient.mk st ⟨w, hw⟩)) (μq (Quotient.mk st ⟨w, hw⟩)) ⟨w, hw⟩ ⟨w', hw'⟩ hs
        have a1 := hall ⟨w, hw⟩ hZq
        have a2 := hall ⟨w', hw'⟩ (by rw [hq]; exact hZq)
        rw [hq] at a2
        have l1 := hlam0 w hw
        have l2 := hlam0 w' hw'
        dsimp only at k1 k2
        set A := ℓ ⟨w, hw⟩ μ
        set B := ℓ ⟨w, hw⟩ (μq (Quotient.mk st ⟨w, hw⟩))
        set A' := ℓ ⟨w', hw'⟩ μ
        set B' := ℓ ⟨w', hw'⟩ (μq (Quotient.mk st ⟨w, hw⟩))
        have r1 : A * B⁻¹ = (A * B ^ (N - 1) * (lam w)⁻¹) / (B * B ^ (N - 1) * (lam w)⁻¹) := by
          field_simp
        have r2 : A' * B'⁻¹ = (A' * B' ^ (N - 1) * (lam w')⁻¹) / (B' * B' ^ (N - 1) * (lam w')⁻¹) := by
          field_simp
        rw [r1, r2, k1, k2]
      · rw [if_neg hZq, if_neg hZq]
        have hz0 := not_not.1 hZq
        rw [hz0 μ ⟨w, hw⟩ rfl, hz0 μ ⟨w', hw'⟩ hq]
    · rw [valueAtPlace_eq_of_val (hval μ w hw), if_neg (not_not.2 hz)]
      exact hz μ ⟨w, hw⟩ rfl
  obtain ⟨hfinR, hdim⟩ := finrank_twistedGluedSpace_le M Db τ hSm Z hfin hτ Ei hEi
    (fun i => ((hg' i).1 _).1) (fun i => ((hg' i).1 _).1)
  have hmR : Module.finrank Ω (LSp D) ≤ Module.finrank κ (TwistedGluedSpace M Db τ hSm Z) := by
    have h1 : LinearMap.range Λ ≤ TwistedGluedSpace M Db τ hSm Z := by
      rintro _ ⟨μ, rfl⟩; exact hmem μ
    have h2 : Module.finrank κ (LinearMap.range Λ) = Module.finrank Ω (LSp D) := by
      rw [hΛdef, Fintype.range_linearCombination, finrank_span_eq_card hind, Fintype.card_fin]
    rw [← h2]
    exact Submodule.finrank_mono h1
  have hdegS : ∀ i, HDiv.deg (∑ W ∈ Ei i, Finsupp.single W (σ ⟨i, W⟩)) = ∑ W ∈ Ei i, σ ⟨i, W⟩ := by
    intro i
    have e0 : ∀ D' : HDiv κ (M.Fb i), D'.deg = PadicSections.B.degHom κ (M.Fb i) D' := fun _ => rfl
    rw [e0, map_sum]
    simp only [← e0, RiemannRochSpaceMul.deg_single, (hbF i).2.2.2.2.2.1, Nat.cast_one, mul_one]
  have hRR : ∀ i, (Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) : ℤ) =
      (Nn i : ℤ) - ∑ W ∈ Ei i, σ ⟨i, W⟩ - (Ei i).card + 1 - g' i := by
    intro i
    have hgi : IsGenus κ (M.Fb i) (((g' i).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hg'nn i)]; exact hg' i
    have hdeg : (Db i - ∑ W ∈ Ei i, Finsupp.single W 1).deg =
        (Nn i : ℤ) - ∑ W ∈ Ei i, σ ⟨i, W⟩ - (Ei i).card := by
      rw [divisor_deg_sub₄, hDbdef]
      beta_reduce
      rw [divisor_deg_sub₄, hdegS, RiemannRochSpaceDimensionCount.deg_sum (hbF i).2.2.2.2.2.1,
        RiemannRochSpaceDimensionCount.deg_sum (hbF i).2.2.2.2.2.1, hScard]
    have hσle : ∑ W ∈ Ei i, σ ⟨i, W⟩ ≤ ∑ W ∈ Ei i, |σ ⟨i, W⟩| :=
      Finset.sum_le_sum (fun W _ => le_abs_self _)
    have hσle' : ∑ W ∈ Ei i, σ ⟨i, W⟩ ≤ ∑ W ∈ Ei i, ((σ ⟨i, W⟩).natAbs : ℤ) :=
      Finset.sum_le_sum (fun W _ => Int.le_natAbs)
    have h2 := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) (M.rd i).1 _ hgi (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)
      (by rw [hdeg, hNn]; push_cast; rw [Int.toNat_of_nonneg (hg'nn i)]; linarith)
    rw [h2, hdeg, Int.toNat_of_nonneg (hg'nn i)]
  have hdegD : D.deg = ∑ i, (Nn i : ℤ) := by
    rw [hD, deg_sum_sum_single_eq_sum_card M hdegF S Q]
    simp [hScard]
  have hlow := (hg.1 D).2
  haveI : Fintype (Quotient st) := Fintype.ofFinite _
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
      ∑ i, (Nn i : ℤ) - ∑ i, ∑ W ∈ Ei i, σ ⟨i, W⟩ - ∑ i, ((Ei i).card : ℤ) + M.n - ∑ i, g' i := by
    rw [Finset.sum_congr rfl (fun i _ => hRR i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcE : ((Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} : ℕ) : ℤ) = ∑ i, ((Ei i).card : ℤ) := by
    rw [hcardE]; push_cast; rfl
  have hcntZ : (t : ℤ) + Fintype.card (Quotient st) + M.n =
      Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} + 1 := by exact_mod_cast hcnt
  have hdimZ : (Module.finrank κ (TwistedGluedSpace M Db τ hSm Z) : ℤ) ≤
      ∑ i, (Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) : ℤ) +
        Nat.card {q // q ∉ Z} := by exact_mod_cast hdim
  have hmRZ : (Module.finrank Ω (LSp D) : ℤ) ≤ Module.finrank κ (TwistedGluedSpace M Db τ hSm Z) := by
    exact_mod_cast hmR
  rw [hdegD] at hlow
  have hZe : Z = ∅ := by
    by_contra hne
    obtain ⟨q0, hq0⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hlt : Nat.card {q // q ∉ Z} < Fintype.card (Quotient st) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (p := fun q => q ∉ Z) (x := q0) (by simpa using hq0)
    have hltZ : (Nat.card {q // q ∉ Z} : ℤ) + 1 ≤ Fintype.card (Quotient st) := by exact_mod_cast hlt
    linarith
  have hnz : ∀ e1 : {w : M.SpecialFibrePlace | ¬ M.Gd w}, ∃ μ, ℓ e1 μ ≠ 0 :=
    fun e1 => ⟨μq (Quotient.mk st e1), hall e1 (by rw [hZe]; exact Set.notMem_empty _)⟩
  obtain ⟨μs, hμs⟩ := exists_forall_linearForm_ne_zero ℓ Finset.univ (fun k _ => hnz k)
  have hfx : ∀ e1 : {w : M.SpecialFibrePlace | ¬ M.Gd w}, Λ μs e1.1.1 ≠ 0 := by
    intro e1 h0
    apply hμs e1 (Finset.mem_univ _)
    show ValueAtPlace₃ _ _ = 0
    rw [h0, zero_mul, valueAtPlace_eq_of_val (val_zero_zero _)]
  have hx0 : a μs ≠ 0 := by
    intro h0
    apply hfx ⟨w00, hw00⟩
    rw [hΛ]
    show M.red w00.1 (algebraMap Ω F (c w00.1) * a μs) = 0
    rw [h0, mul_zero]
    exact red_zero_eq_zero₃ M _
  obtain ⟨E', hE'⟩ := hdivF (a μs) hx0
  have hOn' : M.IsSupportedOverGoodPoints E' := by
    intro Q hQ
    obtain ⟨w, hw⟩ := hM.2.1 Q
    by_cases hg0 : M.Gd w
    · exact ⟨w, hg0, hw⟩
    exfalso
    obtain ⟨c0, hc0v, hc0Q⟩ := val_pow_div_over_bad_point M hM2 hDon hEon hh huF N hN c hc (haL μs)
      (fun i => (haA μs i).1) hg0
    have hv1 := hc0v w (hSm.refl _)
    have hv2 := val_mul_pow_mul_inv N hN (hτ00 w) (hℓ ⟨w, hg0⟩ μs) (hℓ ⟨w, hg0⟩ μs) (hlamV w hg0)
      (hlam0 w hg0)
    simp only [hΛ] at hv2
    have hyp373 := val_unique_value hv2 hv1
    have hl0 := hμs ⟨w, hg0⟩ (Finset.mem_univ _)
    have hyp375 : c0 ≠ 0 := by
      rw [← hyp373]
      exact mul_ne_zero (mul_ne_zero hl0 (pow_ne_zero _ hl0)) (inv_ne_zero (hlam0 w hg0))
    obtain ⟨c', hc'1, hc'2⟩ := hc0Q Q hw
    have hc'ne : (c' : Ω) ≠ 0 := by
      intro h0
      apply hyp375
      rw [← hc'2, show c' = 0 from Subtype.ext h0, map_zero]
    have hu := valuation_eq_one_of_val_ne_zero₂ hc'1 hc'ne
    obtain ⟨τQ, hτQ⟩ := huF Q
    have hvh : Q.1.valuation h = 1 := by
      have := hh.2 Q τQ hτQ
      rw [divisor_apply_eq_zero_of_over_bad M hM2 hEon hg0 hw, zpow_zero] at this
      exact this
    rw [map_mul, map_inv₀, hvh, inv_one, mul_one, map_pow] at hu
    have hva : Q.1.valuation (a μs) = 1 := by
      apply le_antisymm
      · exact (pow_le_pow_iff_left₀ zero_le' zero_le' hN.ne').1 (by rw [hu, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le' zero_le' hN.ne').1 (by rw [hu, one_pow])
    have h1 := hE' Q τQ hτQ
    rw [hva] at h1
    have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hτQ (E' Q) 0).1 (by rw [zpow_zero, ← h1])
    have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hτQ 0 (E' Q)).1 (by rw [zpow_zero, ← h1])
    exact (Finsupp.mem_support_iff.1 hQ) (by omega)
  refine ⟨a μs, E', ⟨hx0, hE'⟩, hOn', fun i => ?_⟩
  rw [hdgE i]
  by_cases hEi0 : Ei i = ∅
  · obtain ⟨e2, he2⟩ := LtL_holds M i (a μs) hx0
    have hm2 : algebraMap Ω F e2 * a μs ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 he2.le
    have hne2 : M.red i (algebraMap Ω F e2 * a μs) ≠ 0 := by
      rw [reduction_eq_residueMap M i hm2]; exact (residueMap_ne_zero_iff₂ M i _).2 he2
    obtain ⟨Y, hY⟩ := (hbF i).2.2.1 _ hne2
    rw [componentDegree_eq_neg_sum_bad M hM2 hCn ⟨hx0, hE'⟩ hOn' i hne2 hY (Ei i) (hEi i), hEi0]
    simp
  · obtain ⟨W0, hW0⟩ := Finset.nonempty_iff_ne_empty.2 hEi0
    have hf0 : M.red i (algebraMap Ω F (c i) * a μs) ≠ 0 := by
      have := hfx ⟨⟨i, W0⟩, (hEi i W0).1 hW0⟩
      rw [hΛ] at this
      exact this
    obtain ⟨Y, hY⟩ := (hbF i).2.2.1 _ hf0
    rw [componentDegree_eq_neg_sum_bad M hM2 hCn ⟨hx0, hE'⟩ hOn' i hf0 hY (Ei i) (hEi i)]
    have hYσ : ∀ W ∈ Ei i, Y W = σ ⟨i, W⟩ := by
      intro W hW
      have hw : ¬ M.Gd ⟨i, W⟩ := (hEi i W).1 hW
      have hl := hℓ ⟨⟨i, W⟩, hw⟩ μs
      have hne := hμs ⟨⟨i, W⟩, hw⟩ (Finset.mem_univ _)
      have hu := valuation_eq_one_of_val_ne_zero₂ hl hne
      rw [map_mul, hvτ0] at hu
      simp only [hΛ] at hu
      have hπW : IsUnif W (π ⟨i, W⟩) := hπ ⟨i, W⟩
      have hne0 : W.1.valuation (π ⟨i, W⟩) ≠ 0 := valuation_ne_zero_of_isUnif₄ hπW
      have h1 := hY W (π ⟨i, W⟩) hπW
      rw [h1, ← zpow_add₀ hne0] at hu
      have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπW (Y W + -σ ⟨i, W⟩) 0).1 (by rw [zpow_zero, hu])
      have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπW 0 (Y W + -σ ⟨i, W⟩)).1 (by rw [zpow_zero, hu])
      omega
    rw [Finset.sum_congr rfl hYσ]
    ring
end PadicSections.G.LocalCurveModels.X
