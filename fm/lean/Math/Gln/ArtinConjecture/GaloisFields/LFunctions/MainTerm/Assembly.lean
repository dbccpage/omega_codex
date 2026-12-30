import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MatchedResidues
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchedResidueSum
theorem bound_sum {ι : Type} {α : ι → Type} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j))
    (F Mn d : ∀ j, α j → ℂ) (w : ∀ j, α j → ℝ) (q : ι → ℂ) (E Lh : ℂ) (δ B : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ j, ‖q j‖ ≤ 1)
    (hF : ∀ j, Integrable (fun t => F j t * d j t) (μ j)) (hM : ∀ j, Integrable (fun t => Mn j t * d j t) (μ j))
    (hd : ∀ j t, ‖d j t‖ ≤ 1)
    (hE : HasSum (fun j => q j * ∫ t, F j t * d j t ∂μ j) E)
    (hL : HasSum (fun j => q j * ∫ t, Mn j t * d j t ∂μ j) Lh)
    (hb : ∀ j t, ‖F j t - Mn j t‖ ≤ δ * w j t)
    (hw : ∑' j, ∫⁻ t, ENNReal.ofReal (w j t) ∂μ j ≤ ENNReal.ofReal B) :
    ‖E - Lh‖ ≤ max (δ * B) 0 := by
  set Rs : ι → ℂ := fun j => q j * ∫ t, (F j t - Mn j t) * d j t ∂μ j with hRs
  have hS : HasSum Rs (E - Lh) := by
    refine (hE.sub hL).congr_fun ?_
    intro j
    simp only [hRs]
    rw [← mul_sub, ← integral_sub (hF j) (hM j)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    ring
  set hj : ι → ENNReal := fun j => ENNReal.ofReal δ * ∫⁻ t, ENNReal.ofReal (w j t) ∂μ j with hhj
  have htot : ∑' j, hj j ≤ ENNReal.ofReal δ * ENNReal.ofReal B := by
    simp only [hhj]
    rw [ENNReal.tsum_mul_left]
    gcongr
  have hfin : ∑' j, hj j ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) htot
  have hjfin : ∀ j, hj j ≠ ⊤ := fun j => ne_top_of_le_ne_top hfin (ENNReal.le_tsum j)
  have hRb : ∀ j, ‖Rs j‖ ≤ (hj j).toReal := by
    intro j
    simp only [hRs]
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hq j)) ?_
    refine le_trans (norm_integral_le_lintegral_norm _) (ENNReal.toReal_mono (hjfin j) ?_)
    simp only [hhj]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [← ENNReal.ofReal_mul hδ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hd j t)) (hb j t)
  have hsum : Summable fun j => (hj j).toReal := ENNReal.summable_toReal hfin
  have hsR : Summable fun j => ‖Rs j‖ := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hRb hsum
  rw [← hS.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm hsR) (le_trans (hsR.tsum_le_tsum hRb hsum) ?_)
  rw [← ENNReal.tsum_toReal_eq hjfin]
  refine le_trans (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) htot) ?_
  rw [← ENNReal.ofReal_mul hδ, ENNReal.toReal_ofReal']

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def compPermMeasurableEquiv {m : ℕ} (e : Equiv.Perm (Fin m)) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) where
  toFun t := t ∘ e
  invFun t := t ∘ e.symm
  left_inv t := by funext a; simp
  right_inv t := by funext a; simp
  measurable_toFun := CompatibilityTheory.measurable_pi_lambda _ fun a => measurable_pi_apply _
  measurable_invFun := CompatibilityTheory.measurable_pi_lambda _ fun a => measurable_pi_apply _

theorem perm_int {m : ℕ} (Ω : ConfigurationMeasure k) (π π' : Fin m → Form k) (e : Equiv.Perm (Fin m)) (he : ∀ a, π' (e a) = π a)
    (F : (Fin m → ℝ) → ℂ) :
    (Integrable (fun t => F (t ∘ e) * Ω.d π' t) (Ω.ν π') ↔ Integrable (fun t => F t * Ω.d π t) (Ω.ν π)) ∧
    ∫ t, F (t ∘ e) * Ω.d π' t ∂Ω.ν π' = ∫ t, F t * Ω.d π t ∂Ω.ν π := by
  have hπ : π = π' ∘ e := funext fun a => (he a).symm
  subst hπ
  obtain ⟨hν, hd⟩ := Ω.sym m π' e
  have hν' : Ω.ν (π' ∘ e) = (Ω.ν π').map (compPermMeasurableEquiv e) := hν
  have hfun : (fun t => F t * Ω.d (π' ∘ e) t) ∘ (compPermMeasurableEquiv e) = fun t => F (t ∘ e) * Ω.d π' t := by
    funext t
    show F (t ∘ e) * Ω.d (π' ∘ e) (t ∘ e) = _
    rw [hd t]
  refine ⟨?_, ?_⟩
  · rw [hν', integrable_map_equiv, hfun]
  · rw [hν', integral_map_equiv]
    exact congrArg (fun g => ∫ t, g t ∂Ω.ν π') hfun.symm

theorem mem_matchings_iff {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (e : Fin m ≃ Fin m') :
    e ∈ FormMatchings π π' ↔ ∀ a, π' (e a) = π a := by
  simp only [FormMatchings, Finset.mem_filter, Finset.mem_univ, true_and]

def orb (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r m : ℕ} (hm : m < r + 1 + 1) (π : Fin m → (base T).Form)
    (h : ∑ a, (base T).rank (π a) = r + 1) (e : Equiv.Perm (Fin m)) : Cf (base T) (r + 1) :=
  ⟨⟨m, hm⟩, π ∘ e.symm, (Equiv.sum_comp e.symm (fun a => (base T).rank (π a))).trans h⟩

theorem hasSum_inv_factorial_mul_integral (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r : ℕ} (Ω : ConfigurationMeasure k) (c : Cf (base T) (r + 1))
    (F : (Fin c.1 → ℝ) → ℂ) (hI : Integrable (fun t => F t * Ω.d c.2.1 t) (Ω.ν c.2.1)) :
    (∀ c' : Cf (base T) (r + 1),
      Integrable (fun t => (∑ e ∈ FormMatchings c.2.1 c'.2.1, F (t ∘ e)) * Ω.d c'.2.1 t) (Ω.ν c'.2.1)) ∧
    HasSum (fun c' : Cf (base T) (r + 1) => ((c'.1.val.factorial : ℂ))⁻¹ *
      ∫ t, (∑ e ∈ FormMatchings c.2.1 c'.2.1, F (t ∘ e)) * Ω.d c'.2.1 t ∂Ω.ν c'.2.1) (∫ t, F t * Ω.d c.2.1 t ∂Ω.ν c.2.1) := by
  rcases c with ⟨⟨m, hm⟩, π, h⟩
  simp only at F hI ⊢
  set Lv := ∫ t, F t * Ω.d π t ∂Ω.ν π with hLv
  have hterm : ∀ c' : Cf (base T) (r + 1), ∀ e ∈ FormMatchings π c'.2.1,
      Integrable (fun t => F (t ∘ e) * Ω.d c'.2.1 t) (Ω.ν c'.2.1) ∧
      ∫ t, F (t ∘ e) * Ω.d c'.2.1 t ∂Ω.ν c'.2.1 = Lv := by
    rintro ⟨⟨m', hm'⟩, π', h'⟩ e he
    simp only [FormMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hmm : m = m' := by simpa using Fintype.card_congr e
    subst hmm
    have := perm_int Ω π π' e he F
    exact ⟨this.1.2 hI, this.2⟩
  have hInt : ∀ c' : Cf (base T) (r + 1),
      Integrable (fun t => (∑ e ∈ FormMatchings π c'.2.1, F (t ∘ e)) * Ω.d c'.2.1 t) (Ω.ν c'.2.1) := by
    intro c'
    have hs := integrable_finsetSum (FormMatchings π c'.2.1) fun e he => (hterm c' e he).1
    refine hs.congr (Eventually.of_forall fun t => ?_)
    simp only [Finset.sum_mul]
  refine ⟨hInt, ?_⟩
  have hval : ∀ c' : Cf (base T) (r + 1), ∫ t, (∑ e ∈ FormMatchings π c'.2.1, F (t ∘ e)) * Ω.d c'.2.1 t ∂Ω.ν c'.2.1 =
      ((FormMatchings π c'.2.1).card : ℂ) * Lv := by
    intro c'
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun e he => (hterm c' e he).1, Finset.sum_congr rfl fun e he => (hterm c' e he).2]
    simp
  simp only [hval]
  set S := (Finset.univ : Finset (Equiv.Perm (Fin m))).image (orb T hm π h) with hS
  have hout : ∀ c' ∉ S, ((c'.1.val.factorial : ℂ))⁻¹ * (((FormMatchings π c'.2.1).card : ℂ) * Lv) = 0 := by
    rintro ⟨⟨m', hm'⟩, π', h'⟩ hc
    have : FormMatchings π π' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      apply hc
      simp only [FormMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hmm : m = m' := by simpa using Fintype.card_congr e
      subst hmm
      rw [hS, Finset.mem_image]
      refine ⟨e, Finset.mem_univ _, ?_⟩
      have hf : π ∘ e.symm = π' := funext fun a => by
        have := he (e.symm a)
        simp only [Equiv.apply_symm_apply] at this
        exact this.symm
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hf))
    simp [this]
  have horb : ∀ e e₀ : Equiv.Perm (Fin m), orb T hm π h e = orb T hm π h e₀ ↔ π ∘ e.symm = π ∘ e₀.symm := by
    intro e e₀
    constructor
    · intro hq
      have h2 := (Sigma.mk.inj_iff.mp hq).2
      exact congrArg Subtype.val (eq_of_heq h2)
    · intro hf
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hf))
  have hb : ∀ b ∈ S, ((b.1.val.factorial : ℂ))⁻¹ * (((FormMatchings π b.2.1).card : ℂ) * Lv) =
      ((m.factorial : ℂ))⁻¹ * ((((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
        fun e => orb T hm π h e = b).card : ℂ) * Lv) := by
    intro b hbS
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.1 hbS
    have hmem : ∀ e : Equiv.Perm (Fin m), (∀ a, π (e₀.symm (e a)) = π a) ↔ π ∘ e.symm = π ∘ e₀.symm := by
      intro e
      constructor
      · intro he
        funext b
        have := he (e.symm b)
        simp only [Equiv.apply_symm_apply] at this
        exact this.symm
      · intro hf a
        have := congrFun hf (e a)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
        exact this.symm
    have hc : (FormMatchings π (orb T hm π h e₀).2.1).card = ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
        fun e => orb T hm π h e = orb T hm π h e₀).card := by
      refine Finset.card_bij (fun e _ => (e : Equiv.Perm (Fin m))) ?_ ?_ ?_
      · intro e he
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (horb e e₀).2 ((hmem e).1 ?_)⟩
        exact (mem_matchings_iff _ _ _).1 he
      · intro a _ b _ hab
        exact hab
      · intro e he
        refine ⟨e, (mem_matchings_iff _ _ _).2 ?_, rfl⟩
        exact (hmem e).2 ((horb e e₀).1 (Finset.mem_filter.1 he).2)
    rw [hc]
    rfl
  have hfin : HasSum (fun c' : Cf (base T) (r + 1) => ((c'.1.val.factorial : ℂ))⁻¹ * (((FormMatchings π c'.2.1).card : ℂ) * Lv))
      (∑ b ∈ S, ((b.1.val.factorial : ℂ))⁻¹ * (((FormMatchings π b.2.1).card : ℂ) * Lv)) := hasSum_sum_of_ne_finset_zero hout
  convert hfin using 1
  rw [Finset.sum_congr rfl hb, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  field_simp

theorem matchedResiduesSumEq_of (hI : LeftSideIntegrable) : MatchedResiduesSumEq := by
  intro hA R r hr hP
  have h := hI hA R r hr hP
  intro k _ _ k' L K _ _ hS T gc hk η hη C
  obtain ⟨n₀, h⟩ := h k k' L K hS T gc hk η hη C
  refine ⟨n₀, fun n hn O => ?_⟩
  obtain ⟨M₁, h⟩ := h n hn O
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, h⟩ := h M₀ hM₀
  refine ⟨g₀, fun Tw hN hg hne G hsp hL M Ω hM1 hM2 hL74 c x => ?_⟩
  exact hasSum_inv_factorial_mul_integral T Ω c (LeftSideIntegrand T Tw n gc c.2.1 M x) (h Tw hN hg hne G hsp hL M Ω hM1 hM2 hL74 c x)

theorem pMain_of (hm : TestPolynomialLengthBound) (he : TermEqMatchedResidues) (hb : MatchedResiduesSumEq) : TestPolynomialMainTerm := by
  intro hA R r hr hP
  have h1 := hm hA R r hr hP
  have h2 := he hA R r hr hP
  have h3 := hb hA R r hr hP
  intro k _ _ k' L K _ _ hS T gc hk η hη C
  obtain ⟨n₁, h1⟩ := h1 k k' L K hS T gc hk η hη C
  obtain ⟨n₂, h2⟩ := h2 k k' L K hS T gc hk η hη C
  obtain ⟨n₃, h3⟩ := h3 k k' L K hS T gc hk η hη C
  refine ⟨max n₁ (max n₂ n₃), fun n hn O => ?_⟩
  obtain ⟨M₁, h1⟩ := h1 n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M₂, h2⟩ := h2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) O
  obtain ⟨M₃, h3⟩ := h3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) O
  refine ⟨max M₁ (max M₂ M₃), fun M₀ hM₀ => ?_⟩
  obtain ⟨g₁, h1⟩ := h1 M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨g₂, h2⟩ := h2 M₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀)
  obtain ⟨g₃, h3⟩ := h3 M₀ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀)
  refine ⟨max g₁ (max g₂ g₃), fun Tw hN hg hne G hsp hL M Ω hM1 hM2 hL74 c x => ?_⟩
  have e1 := h1 Tw hN (le_trans (le_max_left _ _) hg) hne G hsp hL M Ω hM1 hM2 hL74 c x
  obtain ⟨δ, hδ0, hδ, hbd⟩ :=
    h2 Tw hN (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg) hne G hsp hL M Ω hM1 hM2 hL74 c x
  obtain ⟨hMi, hMs⟩ :=
    h3 Tw hN (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg) hne G hsp hL M Ω hM1 hM2 hL74 c x
  obtain ⟨hL1, K₁, hK₁⟩ := hL74
  have key : ∀ i, ‖G.E i (r + 1) (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) - Lhs T Tw n gc c.2.1 M Ω x‖ ≤
      max (δ i * (K₁ * (W0 T Tw n gc).X i ^ (O - ((r + 1 : ℕ) : ℝ) * M) * (W0 T Tw n gc).T i ^ (C * M))) 0 := by
    intro i
    obtain ⟨hI, hH⟩ := hL1 i _ _ (e1 i)
    exact ArtinGaloisProofs.MatchedResidueSum.bound_sum (fun c' : Cf (base T) (r + 1) => Ω.ν c'.2.1)
      (fun c' t => (∏ a, eps Tw i (c'.2.1 a) (line M t a)) *
        ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 (line M t))
      (fun c' t => MatchedResidueSum₂ T Tw n gc c.2.1 c'.2.1 M x t) (fun c' t => Ω.d c'.2.1 t)
      (fun c' t => Cc c'.2.1 t ^ (η * M) * ∏ a, ‖eps Tw i (c'.2.1 a) (line M t a)‖)
      (fun c' => ((c'.1.val.factorial : ℂ))⁻¹) _ _ (δ i) _ (hδ0 i)
      (fun c' => by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))
      (fun c' => (hI c').mul_bdd (Ω.fin _ _).2.1.aestronglyMeasurable
        (Eventually.of_forall fun t => (Ω.fin _ _).2.2 t))
      hMi (fun c' t => (Ω.fin _ _).2.2 t) hH hMs (fun c' t => hbd i c' t) (hK₁ i)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) key ?_
  have h0 : Tendsto (fun i => K₁ * (δ i * (W0 T Tw n gc).X i ^ (O - ((r + 1 : ℕ) : ℝ) * M) *
      (W0 T Tw n gc).T i ^ (C * M))) (GrowingLevelFilter Tw) (𝓝 0) := by
    simpa using hδ.const_mul K₁
  have h0' := h0.max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_self] at h0'
  refine h0'.congr fun i => ?_
  congr 1
  ring
theorem pMain_of' (hm : TestPolynomialLengthBound) (he : TermEqMatchedResidues) (hI : LeftSideIntegrable) : TestPolynomialMainTerm := pMain_of hm he (matchedResiduesSumEq_of hI)
end ArtinGaloisProofs.MatchedResidueSum
