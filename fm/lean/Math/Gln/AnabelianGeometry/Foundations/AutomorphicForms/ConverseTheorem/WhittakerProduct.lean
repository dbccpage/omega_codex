import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TwoSides
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.BiinvariantSets
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.LatticeFourierTransform
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerProduct
open B2 WhittakerUnfolding
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}

theorem whittakerProperty (kl : LocalAlgebraFacts) (zt : LocalZetaHeckeIdentity) {x : P ka K} {π : Kˣ} (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring x.1 π) {ψ : AddChar K Om} (fr : Lo.Fr x.1 π ψ) {r : Om} {A : Multiset Om}
    (hr : r ^ 2 = Nat.card (Lo.κ x.1)) (hA : A.card = k + 1) (h0 : 0 ∉ A) : ∃ W : GL (Fin (k + 1)) K → Om, Lo.IsLeftWhittakerEquivariant ψ W ∧ Lo.IsRightIntegralInvariant₄ x.1 W ∧ W 1 = 1 ∧
      ∀ n g, Lo.Zn x.1 π n W g = r ^ (k * n) * FunctionFieldLFunctionRoots.hC A n * W g := by
  obtain ⟨s, hs⟩ := (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ hA h0).exists
  have r0 : r ≠ 0 := by
    have := fr.1; have := fr.2.2.2.1
    rintro rfl
    exact (Nat.cast_ne_zero.2 (Nat.card_pos (α := Lo.κ x.1)).ne') (by rw [← hr]; simp : ((Nat.card (Lo.κ x.1) : ℕ) : Om) = 0)
  choose n a h hh hn e using fun g => (kl.1 K x.1 π Om ψ (k + 1) fr g).1
  let W : GL (Fin (k + 1)) K → Om := fun g => ψ (Lo.sd (n g)) * (r ^ (-dl (a g)) * s (a g))
  have key : ∀ g m b, ∀ u ∈ Lo.IntegralGeneralLinearSubgroup x.1 (k + 1), Lo.Up m → g = m * Lo.pw π b * u → W g = ψ (Lo.sd m) * (r ^ (-dl b) * s b) := fun g m b u hu' hm e' => by
    have e1 : Lo.pw π b = m⁻¹ * n g * Lo.pw π (a g) * (h g * u⁻¹) := by
      rw [show m⁻¹ * n g * Lo.pw π (a g) * (h g * u⁻¹) = m⁻¹ * (n g * Lo.pw π (a g) * h g) * u⁻¹ by group, ← e g, e']; group
    have up := up_mul (up_inv hm) (hn g)
    have hk := mul_mem (hh g) (inv_mem hu')
    obtain rfl := hu.torus up hk e1
    by_cases hd : SymmetricFunctionAlgebra.Dom (a g)
    · have e2 : m⁻¹ * n g = Lo.pw π (a g) * (h g * u⁻¹)⁻¹ * Lo.pw π (-a g) := by
        rw [← pw_inv_eq_pw_neg, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact e1.symm
      have : ψ (Lo.sd (m⁻¹ * n g)) = 1 := fr.2.2.2.2.1 _ (sum_mem fun i _ => by
        rw [e2, pw_mul_mul_pw_apply]
        exact mul_mem ((hu.zpow _).2 (by have := hd (Fin.castSucc_lt_succ (i := i)).le; simp only [Pi.neg_apply]; omega)) ((mem_Kg_iff_integral_and_inv_integral.1 hk).2 _ _))
      simp only [W]
      rw [show n g = m * (m⁻¹ * n g) by group, sd_mul hm up, AddChar.map_add_eq_mul, this, mul_one]
    · simp only [W, hs.2.1 _ hd, mul_zero]
  have lw : Lo.IsLeftWhittakerEquivariant ψ W := fun m g hm => by
    rw [key (m * g) (m * n g) (a g) _ (hh g) (up_mul hm (hn g)) (by conv_lhs => rw [e g]
                                                                    group), sd_mul hm (hn g), AddChar.map_add_eq_mul, mul_assoc]
  have rk : Lo.IsRightIntegralInvariant₄ x.1 W := fun g u hu' => key (g * u) _ (a g) _ (mul_mem (hh g) hu') (hn g) (by conv_lhs => rw [e g]
                                                                                                                       group)
  have pv : ∀ b, W (Lo.pw π b) = r ^ (-dl b) * s b := fun b => by
    rw [key _ 1 b 1 (one_mem _) up_one (by simp), sd_one, AddChar.map_zero_eq_one, one_mul]
  refine ⟨W, lw, rk, by rw [← uniformizerDiagonal_zero₂ (π := π), pv]; simp [dl, hs.1], (zt K x.1 π Om ψ (k + 1) fr W A r rk hA hr).1.2 fun j g => ?_⟩
  have lw' : Lo.IsLeftWhittakerEquivariant ψ (Lo.LocalHeckeOperator₄ x.1 π j W) := fun m g hm => by
    simp only [Lo.LocalHeckeOperator₄, mul_finsum, finsum_eq_if, mul_ite, mul_zero, mul_assoc, lw m _ hm]
  have rk' : Lo.IsRightIntegralInvariant₄ x.1 (Lo.LocalHeckeOperator₄ x.1 π j W) := HeckeRootBoundMain.ZQ_right_invariant (HeckeRootBoundMain.QT_biinvariant π j) rk
  rw [e g, rk' _ _ (hh g), rk _ _ (hh g), lw' _ _ (hn g), lw _ _ (hn g), mul_left_comm]
  congr 1
  generalize a g = b
  by_cases hd : SymmetricFunctionAlgebra.Dom b
  · rw [(kl.2.2.1 K x.1 π Om ψ k fr W lw rk b).2 hd, pv, show ∀ p q u v : Om, p * q * (u * v) = p * u * (q * v) by intros; ring, ← hs.2.2 b hd j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [pv, ← Finset.mem_powersetCard_univ.1 hI, ← hr, ← pow_mul, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ r0, ← zpow_add₀ r0, modulus_exponent_add]
    have := dl_indicator_add_eq_two_mul_card I
    congr 2; push_cast at *; omega
  · rw [(kl.2.2.1 K x.1 π Om ψ k fr _ lw' rk' b).1 hd, pv, hs.2.1 _ hd]; simp

theorem ad_set {g : Fam ka K k} (h : IsAdelicFamily g) : ∃ U : Finset (P ka K), ∀ V ∉ U, g V ∈ Kx k V :=
  ⟨h.toFinset, fun _ e => by_contra fun c => e ((Set.Finite.mem_toFinset h).2 c)⟩
variable {F : AdditiveCharacterFrame ka K Om}
theorem ps_prod (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hF : F.IsAdmissibleAdditiveCharacterFrame) (a : P ka K → K) (U : Finset (P ka K)) (h : ∀ V ∉ U, a V ∈ V.1 ∧ K0 F V = 0) :
    F.ψ (F.om a) = ∏ V ∈ U, F.ps V (a V) := by
  have E : GodementJacquetCoefficient.HeckeEigenvalueFrame F.gen (K0 F) F.om F.ψ F.pi := ⟨kf, kl, hF.1, hF.2.1⟩
  have : F.om (a - ∑ V ∈ U, Pi.single V (a V)) = 0 := E.om_eq_zero_of_forall_dv fun V => by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    split_ifs with e
    · rw [sub_self]; exact GodementJacquetCoefficient.uniformizerPowDvd_zero _
    · rw [sub_zero, (h V e).2, neg_zero]; exact GodementJacquetCoefficient.dv0.2 (h V e).1
  rw [map_sub, sub_eq_zero] at this
  rw [this, map_sum]
  clear this h
  induction U using Finset.induction_on with
  | empty => simp
  | insert V s hV ih => rw [Finset.sum_insert hV, Finset.prod_insert hV, AddChar.map_add_eq_mul, ih]; rfl
end WhittakerProduct
open B2 WhittakerUnfolding WhittakerProduct
theorem w12_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → MultivariableSenOperator := by
  intro kf kl ka K Om _ _ _ _ F k hF _ w hw
  let t : Fam ka K (k + 1) := fun V => Lo.pw (F.pi V) fun i => (i : ℕ) * F.D V
  have : ∀ V : P ka K, ∃ W : GL (Fin (k + 1)) K → Om, (V ∈ F.T → W = fun _ => 1) ∧ Lo.IsRightIntegralInvariant₄ V.1 W ∧ W (t V) = 1 ∧ (V ∉ F.T → (∀ n g, Lo.Up n → W (n * g) = F.ps V (Lo.sd n) * W g) ∧
      ∀ n g, Lo.Zn V.1 (F.pi V) n W g = F.sq ^ (k * V.deg * n) * FunctionFieldLFunctionRoots.hC (w V) n * W g) := fun V => by
    by_cases hV : V ∈ F.T
    · exact ⟨_, fun _ => rfl, fun _ _ _ => rfl, rfl, fun e => (e hV).elim⟩
    obtain ⟨q, ψ, fr, e⟩ := frame hF (kG1 kf) V
    obtain ⟨W, a, b, c, d⟩ := whittakerProperty kl (kZT kf) (unV hF V) fr q (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2
    refine ⟨fun g => W ((t V)⁻¹ * g), fun e => (hV e).elim, fun g u hu => by simp only [← mul_assoc, b _ u hu], by simp [c], fun _ => ⟨fun n g hn => ?_, fun n g => ?_⟩⟩
    · have e1 : (t V)⁻¹ = Lo.pw (F.pi V) fun i => (i : ℕ) * (-F.D V) + 0 := by rw [pw_inv_eq_pw_neg]; congr 1; funext i; simp
      beta_reduce
      rw [show (t V)⁻¹ * (n * g) = (t V)⁻¹ * n * (t V)⁻¹⁻¹ * ((t V)⁻¹ * g) by group, a _ _ (by rw [e1, pw_inv_eq_pw_neg]; exact up_conj _ hn), e, K0_eq F (ne_and_notMem_of_notMem_places hV).2]
      congr 2
      rw [e1, sd_conj, _root_.zpow_neg]; field_simp
    · have := d n ((t V)⁻¹ * g)
      rw [← pow_mul, show V.deg * (k * n) = k * V.deg * n by ring] at this
      simpa only [Lo.Zn, mul_assoc] using this
  choose W w1 w2 w3 w4 using this
  have fin : ∀ (g : Fam ka K (k + 1)) (U : Finset (P ka K)), (∀ V ∉ U, g V ∈ Kx _ V ∧ F.D V = 0) → ∏ᶠ V, W V (g V) = ∏ V ∈ U, W V (g V) := fun g U h =>
    finprod_eq_prod_of_mulSupport_subset _ fun V hV => by
      by_contra e
      refine hV ?_
      have : t V = 1 := by simp only [t, (h V e).2, mul_zero]; exact uniformizerDiagonal_zero₂
      have := w2 V (t V) _ (h V e).1
      rwa [w3, ‹t V = 1›, one_mul] at this
  refine ⟨fun g => ∏ᶠ V, W V (g V), fun g => finprod_congr fun V => ?_, fun n g hn hg => ?_, fun g h _ hh => finprod_congr fun V => w2 V _ _ (hh V).1, fun V hV => ⟨(weightsAdmissible hw hV).1, fun n π hπ g hg => ?_⟩, finprod_eq_one_of_forall_eq_one w3⟩
  · unfold off; split_ifs with e; exacts [by rw [w1 V e], rfl]
  · obtain ⟨U1, u1⟩ := ad_set hn.1
    obtain ⟨U2, u2⟩ := ad_set hg
    let U := U1 ∪ U2 ∪ F.D.support ∪ (K0 F).support
    have hU : ∀ V ∉ U, n V ∈ Kx _ V ∧ g V ∈ Kx _ V ∧ F.D V = 0 ∧ K0 F V = 0 := fun V hV => by simp [U] at hV; exact ⟨u1 V hV.1, u2 V hV.2.1, hV.2.2⟩
    beta_reduce
    rw [fin (n * g) U fun V hV => ⟨mul_mem (hU V hV).1 (hU V hV).2.1, (hU V hV).2.2.1⟩, fin _ U fun V hV => ⟨(hU V hV).2.1, (hU V hV).2.2.1⟩, psN,
      ps_prod kf kl hF _ U fun V hV => ⟨sum_mem fun i _ => (mem_Kg_iff_integral_and_inv_integral.1 (by unfold off; split_ifs; exacts [one_mem _, (hU V hV).1])).1 _ _, (hU V hV).2.2.2⟩, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun V _ => ?_
    change _ = F.ps V (Lo.sd (off F n V)) * _
    unfold off; split_ifs with e
    · simp [w1 V e, sd_one, ps_zero]
    · exact (w4 V e).1 _ _ (hn.2 V)
  · obtain ⟨U2, u2⟩ := ad_set hg
    let U := (U2 ∪ F.D.support).erase V
    have e : ∀ c, ∏ᶠ V', W V' ((g * Pi.mulSingle V c : Fam ka K _) V') = (∏ V' ∈ U, W V' (g V')) * W V (g V * c) := fun c => by
      rw [fin _ (insert V U) fun V' h => by simp [U] at h; simpa [h.1] using ⟨u2 _ (h.2).1, (h.2).2⟩, Finset.prod_insert (by simp [U]), mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun V' h => by simp [(Finset.mem_erase.1 h).1]
      · simp
    have e1 := e 1
    simp only [Pi.mulSingle_one, mul_one] at e1
    simp only [e, e1]
    rw [unif_eq hπ (hF.2.1 V), mul_left_comm, Nat.add_sub_cancel, ← (w4 V hV).2]
    simp only [Lo.Zn, Lo.Len, Lo.Int, mul_finsum]
    exact finsum_congr fun c => by simp only [finsum_eq_if, mul_ite, mul_zero]; rfl
end PadicSections.G.FunctionFieldLanglands.Cv
