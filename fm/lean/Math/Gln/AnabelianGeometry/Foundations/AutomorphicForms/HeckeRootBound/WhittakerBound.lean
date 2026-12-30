import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerDecay
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.CompleteSymmetricNonzero
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2 ComplexOrder
theorem degreeClassIntegral_eq_const_mul {N : B.HDiv ka K} {d : ℤ} {f f' : Fam ka K k → Om} (c : Om) (h : ∀ g, IsAdelicFamily g → IsDeg g d → f g = c * f' g) : DegreeClassIntegral N d f = c * DegreeClassIntegral N d f' := by
  unfold DegreeClassIntegral
  rw [mul_finsum]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with hx
  · rw [h _ hx.1 hx.2, mul_div_assoc]
  · simp
theorem conj_sq {s : ℂ} {n : ℕ} (h : s ^ 2 = n) : (starRingEnd ℂ) s = s := by
  have : (s - Real.sqrt n) * (s + Real.sqrt n) = 0 := by
    have : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    linear_combination h - this
  rcases mul_eq_zero.1 this with e | e
  · rw [sub_eq_zero.1 e]; exact Complex.conj_ofReal _
  · rw [eq_neg_of_add_eq_zero_left e, map_neg, Complex.conj_ofReal]
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka ℂ} {pi : P ka K → Kˣ} {sq : ℂ}
theorem WhittakerTranslateFrame.sq_ne (E : WhittakerTranslateFrame gen K0 om ψ pi sq) : sq ≠ 0 := by
  have := E.fr.1
  have h : 0 < Nat.card ka := Nat.card_pos
  intro e
  have h1 := E.sq
  rw [e, zero_pow two_ne_zero] at h1
  exact h.ne (by exact_mod_cast h1)
theorem WhittakerTranslateFrame.map_conj_satake_eq_map_inv (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S} {A : Sat ka K ℂ} (hS : S.Nonempty) (hc : Cusp k sq (sS S) A) {V} (hV : V ∉ S) : (A V).map (starRingEnd ℂ) = (A V).map (·⁻¹) := by
  obtain ⟨_, -, h⟩ := (E.p.r0 ka K ℂ gen K0 om ψ k E.fr sq S A E.sq hS hc).2
  exact (h V hV).2.2.2 (RingHom.id ℂ)
theorem WhittakerTranslateFrame.bdd (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {N} {φ : Fam ka K (k + 1) → ℂ} (h1 : IsCuspFormWithoutCentralCharacter N φ) {V A} (hN : N V = 0) (hA : EigAt sq φ V A) (h0 : 0 ∉ A)
    (hc : A.map (starRingEnd ℂ) = A.map (·⁻¹)) : ∃ C : ℝ, ∀ d, ‖DegreeClassIntegral N d (φ * (starRingEnd ℂ ∘ φ))‖ ≤ C := by
  have cj := E.p.cj ka K ℂ gen K0 om ψ k E.fr ℂ (starRingEnd ℂ) N φ φ
  have h2 := cj.2.2.2.2 sq V A hA
  rw [conj_sq E.sq, hc] at h2
  obtain ⟨n, hn, hn'⟩ := hC_ne (A.map (·⁻¹)) (by simpa using h0) (by intro e; have := h2.1; rw [e] at this; simp at this)
  have per : Function.Periodic (fun d => DegreeClassIntegral N d ((starRingEnd ℂ ∘ φ) * φ)) ((n : ℤ) * V.deg) := by
    intro d
    have := (((E.p.tw ka K ℂ gen K0 om ψ (k + 1) E.fr sq N φ _ V A E.sq (au_top_of_isC0_of_adelic_cst E.cst h1) hN hA).2.2.1 _ (E.un V)).2 n d (cj.1 h1) h0).2
    rw [degreeClassIntegral_eq_const_mul (f' := (starRingEnd ℂ ∘ φ) * φ) _ (fun g hg _ => by
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc]; exact congrArg (· * φ g) (h2.2 n _ (E.un V) g hg))] at this
    exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ E.sq_ne) hn') this).symm
  have hp : (0 : ℤ) < (n : ℤ) * V.deg := by have := E.deg V; positivity
  obtain ⟨C, hC⟩ := ((Set.finite_Ico (0 : ℤ) ((n : ℤ) * V.deg)).image fun d => ‖DegreeClassIntegral N d ((starRingEnd ℂ ∘ φ) * φ)‖).bddAbove
  refine ⟨C, fun d => ?_⟩
  obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ hp d
  rw [mul_comm, e]
  exact hC ⟨y, hy, rfl⟩

def IntegralVectorIndicator₂ (y : PlaceIndexedVector ka K (Fin k)) : ℂ := if InV 0 y then 1 else 0
theorem inV_zero_iff_integral (hπ : ∀ V, B.IsUnif V (pi V : K)) (y : PlaceIndexedVector ka K (Fin k)) : InV 0 y ↔ ∀ i V, y i V ∈ V.1 := by
  refine forall_congr' fun i => forall_congr' fun V => ?_
  rw [← ValuationSubring.valuation_le_one_iff]
  exact ⟨fun h => by simpa using h _ (hπ V), fun h t _ => by simpa using h⟩
theorem exists_ft_ph : ∃ Φ', B2.FT om ψ gen (IntegralVectorIndicator₂ (k := k)) Φ' := by
  refine ⟨_, 0, 0, {0}, le_rfl, fun y hy => ?_, fun y u hu => ?_, fun y hy i => ?_, fun y hy => ?_, fun _ _ => rfl⟩
  · by_contra e; simp [IntegralVectorIndicator₂, e] at hy
  · have : InV 0 (y + u) ↔ InV 0 y := forall_congr' fun i => Submodule.add_mem_iff_left _ (hu i)
    simp [IntegralVectorIndicator₂, this]
  · rw [Finset.mem_singleton.1 hy]; exact zero_mem _
  · exact ⟨0, ⟨by simp, by simpa using hy⟩, fun r hr => Finset.mem_singleton.1 hr.1⟩
theorem Ph_rv_mul_of_mem_Kx (hπ : ∀ V, B.IsUnif V (pi V : K)) (y : Fin k → K) (g h : Fam ka K k) (hh : ∀ V, h V ∈ Kx k V) : IntegralVectorIndicator₂ (rv y (g * h)) = IntegralVectorIndicator₂ (rv y g) := by
  have a : ∀ g h : Fam ka K k, (∀ V, h V ∈ Kx k V) → InV 0 (rv y g) → InV 0 (rv y (g * h)) := by
    intro g h hh e
    rw [inV_zero_iff_integral hπ] at e ⊢
    intro i V
    have := (red_vecMul _ _ (fun i => e i V) (int_K (hh V))).1 i
    simpa [rv] using this
  have : InV 0 (rv y (g * h)) ↔ InV 0 (rv y g) := ⟨fun e => by simpa using a _ h⁻¹ (fun V => inv_mem (hh V)) e, a g h hh⟩
  simp [IntegralVectorIndicator₂, this]
theorem finite_cosets_out_mem_of_relIndex_ne_zero₂ {G : Type} [Group G] {J J' : Subgroup G} (h : J.relIndex J' ≠ 0) : {c : G ⧸ J | Quotient.out c ∈ (J' : Set G)}.Finite := by
  have : Finite (J' ⧸ J.subgroupOf J') := Nat.finite_of_card_ne_zero h
  refine (Set.finite_range fun q : J' ⧸ J.subgroupOf J' => ((Quotient.out q : J') : G ⧸ J)).subset fun c hc => ⟨QuotientGroup.mk ⟨_, hc⟩, ?_⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf J') ⟨_, hc⟩
  simp only [hu, Subgroup.coe_mul]
  rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.1 u.2), QuotientGroup.out_eq']
theorem WhittakerTranslateFrame.sa_ge (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {N : B.HDiv ka K} (hN : 0 ≤ N) (d : ℤ) (F : Fam ka K (k + 1) → ℂ) (h0 : ∀ g, 0 ≤ F g) (h1 : ∀ g h, IsInPrincipalCongruenceLevel N h → F (g * h) = F g)
    (h2 : {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ F (tp pi a * h) ≠ 0}.Finite) (X : Finset (Fin (k + 1) → B.HDiv ka K)) (hX : ∀ a ∈ X, hd a (k + 1) = d) :
    ∑ a ∈ X, (Nat.card ka : ℂ) ^ de a * F (tp pi a) ≤ TorusDivisorSum pi N d F := by
  have g0 := (E.p.g0 ka K ℂ gen K0 om ψ (k + 1) E.fr).2.2
  have hf := finite_cosets_out_mem_of_relIndex_ne_zero₂ (g0 N hN).2.1
  have e : ∀ g, DoubleCosetMass.hk (AdelicCongruenceSubgroup _ N) (AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K)) F g = ∑ c ∈ hf.toFinset, F (g * Quotient.out c) := fun g => finsum_mem_eq_finite_toFinset_sum _ hf
  have q0 : ∀ n : ℤ, (0 : ℂ) ≤ (Nat.card ka : ℂ) ^ n := fun n => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, Complex.zero_le_real]; positivity
  have a1 : ∀ g, F g ≤ DoubleCosetMass.hk (AdelicCongruenceSubgroup _ N) (AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K)) F g := by
    intro g
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (AdelicCongruenceSubgroup (k + 1) N) 1
    have hu' := ((g0 N hN).1 _).1 u.2
    rw [e]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => h0 _) (a := QuotientGroup.mk 1) ?_)
    · rw [hu, one_mul, h1 _ _ hu']
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hu, one_mul]
      exact ((g0 0 le_rfl).1 _).2 fun V => cong_mono (E.un V) (hN V) (hu' V)
  rw [TorusDivisorSum, finsum_cond_eq_sum_of_cond_iff _ (t := X ∪ h2.toFinset)]
  · exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (a1 _) (q0 _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun a _ _ => mul_nonneg (q0 _) ((h0 _).trans (a1 _)))
  · intro a ha
    rw [Finset.mem_union, Set.Finite.mem_toFinset]
    refine ⟨fun h => Or.inr ⟨h, ?_⟩, fun h => h.elim (hX a) fun h => h.1⟩
    rw [e] at ha
    obtain ⟨c, hc, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
    exact ⟨_, ((g0 0 le_rfl).1 _).1 (hf.mem_toFinset.1 hc), hc'⟩

theorem WhittakerTranslateFrame.w_bound (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {N} {φ W : Fam ka K (k + 1) → ℂ} (h1 : IsCuspFormWithoutCentralCharacter N φ) (hW : IsWhittakerFunction₂ om ψ φ W)
    (hb : ∃ C : ℝ, ∀ d, ‖DegreeClassIntegral N d (φ * (starRingEnd ℂ ∘ φ))‖ ≤ C) : ∃ (C : ℝ) (d₀ : ℤ), ∀ d, d₀ ≤ d → ∀ X : Finset (Fin (k + 1) → B.HDiv ka K),
      (∀ a ∈ X, hd a (k + 1) = d ∧ 0 ≤ a (Fin.last k)) → ∑ a ∈ X, (Nat.card ka : ℝ) ^ de a * ‖W (tp pi a)‖ ^ 2 ≤ C * (Nat.card ka : ℝ) ^ d := by
  have := E.fr.1
  have hq : (1 : ℝ) ≤ Nat.card ka := by exact_mod_cast Nat.card_pos
  obtain ⟨C, hC⟩ := hb
  obtain ⟨Φ', hΦ⟩ := exists_ft_ph (om := om) (ψ := ψ) (gen := gen) (k := k + 1)
  have hA : ∀ y : Fin (k + 1) → K, IsLeftRightInvariantOfLevel ⊥ N fun g => IntegralVectorIndicator₂ (rv y g) := fun y => ⟨h1.1, fun g _ γ hγ h hh => by
    rw [Subgroup.mem_bot.1 hγ, show (FunctionFieldLanglands.cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul]; exact Ph_rv_mul_of_mem_Kx E.un y g h fun V => (hh V).1⟩
  have cj := E.p.cj ka K ℂ gen K0 om ψ k E.fr ℂ (starRingEnd ℂ) N φ W
  have hW' := cj.2.2.1 hW
  have eψ : (starRingEnd ℂ).toMonoidHom.compAddChar ψ = ψ⁻¹ := by
    ext a; rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]; rfl
  rw [eψ] at hW'
  have wK : ∀ g h, IsInPrincipalCongruenceLevel N h → W (g * h) = W g := by
    intro g h hh
    have a := (E.p.wu ka K ℂ gen K0 om ψ k E.fr _ _ φ φ hW).2.2 h (isAdelicFamily_of_KN hh)
    have b : IsWhittakerFunction₂ om ψ φ fun g => W (g * h) := ⟨a.1, a.2.1, fun g hg => ⟨(a.2.2 g hg).1, (h1.2.2.1 g h hg hh).symm.trans (a.2.2 g hg).2⟩⟩
    exact congrFun ((E.p.fo ka K ℂ gen K0 om ψ k E.fr N φ h1).unique b hW) g
  obtain ⟨c, hc, ue⟩ := E.p.ue ka K ℂ gen K0 om ψ k E.fr
  obtain ⟨d₀, th⟩ := E.p.th ka K ℂ gen K0 om ψ k E.fr N _ _ hΦ hA
  refine ⟨(‖Φ' 0‖ + 1) * C / c, max d₀ 0, fun d hd X hX => ?_⟩
  obtain ⟨u1, u2⟩ := ue pi N d φ W _ _ _ _ E.un h1 (cj.1 h1) hW hW' hΦ hA
  have s := E.sa_ge h1.1 d _ (fun g => ?_) (fun g h hh => ?_) u1 X fun a ha => (hX a ha).1
  · rw [degreeClassIntegral_eq_const_mul (f' := φ * (starRingEnd ℂ ∘ φ)) ((Nat.card ka : ℂ) ^ d * Φ' 0 - IntegralVectorIndicator₂ 0) (fun g hg hd' => by
      by_cases e : φ g = 0
      · simp [e]
      · rw [Pi.mul_apply, (th d g φ h1 hg hd' e).1 (le_of_max_le_left hd), mul_comm])] at u2
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have n1 := congrArg norm u2
    rw [norm_mul, norm_mul, Complex.norm_ratCast, abs_of_pos hc'] at n1
    have q1 : (1 : ℝ) ≤ (Nat.card ka : ℝ) ^ d := one_le_zpow₀ hq (le_of_max_le_right hd)
    have n2 : ‖(Nat.card ka : ℂ) ^ d * Φ' 0 - IntegralVectorIndicator₂ (0 : PlaceIndexedVector ka K (Fin (k + 1)))‖ ≤ (‖Φ' 0‖ + 1) * (Nat.card ka : ℝ) ^ d := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖IntegralVectorIndicator₂ (0 : PlaceIndexedVector ka K (Fin (k + 1)))‖ ≤ 1 := by unfold IntegralVectorIndicator₂; split_ifs <;> simp
      rw [norm_mul, norm_zpow, Complex.norm_natCast]; linarith
    have n3 := mul_le_mul n2 (hC d) (norm_nonneg _) (by positivity)
    rw [n1] at n3
    refine le_trans (le_of_eq ?_) (((Complex.le_def.1 s).1.trans (Complex.re_le_norm _)).trans ?_)
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : IntegralVectorIndicator₂ (rv (Pi.single (Fin.last k) 1) (tp pi a)) = 1 := by
        refine if_pos ((inV_zero_iff_integral E.un _).2 fun i V => ?_)
        have v0 : 0 < V.1.valuation (pi V) := by simp [zero_lt_iff]
        simp only [rv, tp, Lo.pw, single_one_vecMul, row, diagonal_apply]
        split_ifs
        · rw [← ValuationSubring.valuation_le_one_iff, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ v0 (E.un V).1]
          exact (hX a ha).2 V
        · exact zero_mem _
      simp only [Pi.mul_apply, Function.comp, this, mul_one, Complex.mul_conj']
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc']; linarith
  · simp only [Pi.mul_apply, Function.comp, Complex.mul_conj']
    refine mul_nonneg (by exact_mod_cast sq_nonneg ‖W g‖) ?_
    unfold IntegralVectorIndicator₂; split_ifs <;> simp
  · simp only [Pi.mul_apply, Function.comp, wK g h hh, Ph_rv_mul_of_mem_Kx E.un _ g h fun V => (hh V).1]
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
