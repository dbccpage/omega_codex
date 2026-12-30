import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Glue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

theorem ord_of_ord_of_ord {P₁ P₂ P : ∀ (B : Base) (_ : Consts) (_ _ : ℝ), TowerWithFamilies B → ℕ → Prop}
    (h₁ : LabelledConfigurationBounds.Ord P₁) (h₂ : LabelledConfigurationBounds.Ord P₂)
    (h : ∀ B c e₁ e₂ (W : TowerWithFamilies B) nB, W.Ax c → P₁ B c e₁ e₂ W nB → P₂ B c e₁ e₂ W nB → P B c e₁ e₂ W nB) :
    LabelledConfigurationBounds.Ord P := by
  intro c
  obtain ⟨a, ha⟩ := h₁ c
  obtain ⟨b, hb⟩ := h₂ c
  refine ⟨max a b, fun e₁ he₁ => ?_⟩
  obtain ⟨a', ha'⟩ := ha e₁ (le_trans (le_max_left _ _) he₁)
  obtain ⟨b', hb'⟩ := hb e₁ (le_trans (le_max_right _ _) he₁)
  refine ⟨max a' b', fun e₂ he₂ => ?_⟩
  obtain ⟨n, hn⟩ := ha' e₂ (le_trans (le_max_left _ _) he₂)
  obtain ⟨n', hn'⟩ := hb' e₂ (le_trans (le_max_right _ _) he₂)
  exact ⟨max n n', fun B W hN hW nB => h _ _ _ _ _ _ hW (hn B W (le_trans (le_max_left _ _) hN) hW nB)
    (hn' B W (le_trans (le_max_right _ _) hN) hW nB)⟩

theorem ll_mono {B : Base} {W : TowerWithFamilies B} {P Q : W.Fam → ℝ → Prop} (hP : W.EventuallyWithUniformConstant P)
    (h : ∀ i K, 0 < K → P i K → Q i K) : W.EventuallyWithUniformConstant Q := by
  obtain ⟨K, T₀, hK, hP⟩ := hP
  exact ⟨K, T₀, hK, fun i hi => h i K hK (hP i hi)⟩

theorem ll2 {B : Base} {W : TowerWithFamilies B} {P₁ P₂ Q : W.Fam → ℝ → Prop} (h₁ : W.EventuallyWithUniformConstant P₁) (h₂ : W.EventuallyWithUniformConstant P₂)
    (h : ∀ i K₁ K₂, 0 < K₁ → 0 < K₂ → P₁ i K₁ → P₂ i K₂ → Q i (K₁ + K₂)) : W.EventuallyWithUniformConstant Q := by
  obtain ⟨K₁, T₁, hK₁, h₁⟩ := h₁
  obtain ⟨K₂, T₂, hK₂, h₂⟩ := h₂
  exact ⟨K₁ + K₂, max T₁ T₂, add_pos hK₁ hK₂, fun i hi =>
    h i _ _ hK₁ hK₂ (h₁ i (le_trans (le_max_left _ _) hi)) (h₂ i (le_trans (le_max_right _ _) hi))⟩

theorem keep : ArtinGalois.MeanValueTheory.Keep := by
  intro hC hA hB B c W hW
  refine ⟨ll_mono (hC B c W hW) fun i K _ h => h.1, fun m => ?_⟩
  obtain ⟨K, T₁, hK, h₁⟩ := hA B c W hW m
  obtain ⟨K', T₂, -, h₂⟩ := hB B c W hW
  refine ⟨K, max T₁ T₂, hK, fun i hi M hM Φ b hp hb hd => ?_⟩
  have := h₂ i (le_trans (le_max_right _ _) hi) M hM (fun l => Φ (l.flatMap kindPointMembers))
    fun l l' hl => hp _ _ (hl.flatMap_right kindPointMembers)
  rw [← this]
  exact h₁ i (le_trans (le_max_left _ _) hi) M hM Φ b hp hb hd

theorem expand : ArtinGalois.MeanValueTheory.Expand := fun hA hB => by
  refine ord_of_ord_of_ord hA hB fun B c e₁ e₂ W nB _ h₁ h₂ => ?_
  obtain ⟨K, T₁, hK, h₁⟩ := h₁
  obtain ⟨K', T₂, -, h₂⟩ := h₂
  refine ⟨K, max T₁ T₂, hK, fun i hi M hM a₀ n r med lg hl => ?_⟩
  beta_reduce
  rw [← h₂ i (le_trans (le_max_right _ _) hi) M hM a₀ n r med lg hl]
  exact h₁ i (le_trans (le_max_left _ _) hi) M hM a₀ n r med lg hl

theorem idle : ArtinGalois.MeanValueTheory.InactivePieceReduction := fun hA hB hC => by
  have hBC : LabelledConfigurationBounds.Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
      ∀ m ≤ c.R, ∀ (d : Dg m r n) a, d.Valid → d.IsInactiveVertex a →
        ‖MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) 0‖ ≤ K := by
    refine ord_of_ord_of_ord hB hC fun B c e₁ e₂ W nB _ h₁ h₂ => ll2 h₁ h₂ ?_
    intro i K₁ K₂ _ _ h₁ h₂ M hM a₀ n r med lg hl m hm d a hd ha
    have e₁' := h₁ M hM a₀ n r med lg hl m hm d a hd ha
    have e₂' := h₂ M hM a₀ n r med lg hl m hm d a hd ha
    exact le_trans (norm_le_norm_sub_add _ _) (add_le_add e₁' e₂')
  refine ord_of_ord_of_ord hA hBC fun B c e₁ e₂ W nB _ h₁ h₂ => ?_
  obtain ⟨K', T₁, -, h₁⟩ := h₁
  obtain ⟨K, T₂, hK, h₂⟩ := h₂
  refine ⟨K, max T₁ T₂, hK, fun i hi M hM a₀ n r med lg hl m hm d hd ha => ?_⟩
  obtain ⟨a, ha⟩ := ha
  rw [h₁ i (le_trans (le_max_left _ _) hi) M hM a₀ n r med lg hl m hm d hd]
  exact h₂ i (le_trans (le_max_right _ _) hi) M hM a₀ n r med lg hl m hm d a hd ha

theorem lone : ArtinGalois.MeanValueTheory.LoneGroupReduction := fun hA hB => by
  refine ord_of_ord_of_ord hA hB fun B c e₁ e₂ W nB _ h₁ h₂ => ?_
  obtain ⟨K', T₁, -, h₁⟩ := h₁
  obtain ⟨K, T₂, hK, h₂⟩ := h₂
  refine ⟨K, max T₁ T₂, hK, fun i hi M hM a₀ n r med lg hl m hm d l hd hL => ?_⟩
  rw [h₁ i (le_trans (le_max_left _ _) hi) M hM a₀ n r med lg hl m hm d l hd hL, sub_add_cancel_left, norm_neg]
  exact h₂ i (le_trans (le_max_right _ _) hi) M hM a₀ n r med lg hl m hm d l hd hL

theorem core7 : ArtinGalois.MeanValueTheory.LabelledConfigurationReduction := by
  intro hK hComb hE hI hL hR
  suffices h : LabelledConfigurationBounds.Ord fun _ c e₁ e₂ W nB => W.EventuallyUpToEpsilonPower fun i K => ∀ a₀ med (r : ℕ) (lg : Fin r → _ → ℂ),
      LabelledConfigurationBounds.Legs W c i nB e₁ a₀ med lg → ‖main W c i e₂ (· ≤ c.R) a₀ med lg‖ ≤ K from fun c => h c
  refine ord_of_ord_of_ord (ord_of_ord_of_ord hE hI (P := fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
      ‖main W c i e₂ (· ≤ c.R) a₀ (List.ofFn med) lg - ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ))⁻¹ *
        ∑ᶠ (d : Dg m r n) (_ : d.Valid), (-1) ^ d.s.card * term W c i e₁ e₂ M a₀ med lg d‖ ≤ K ∧
      ∀ m ≤ c.R, ∀ d : Dg m r n, d.Valid → (∃ a, d.IsInactiveVertex a) → ‖term W c i e₁ e₂ M a₀ med lg d‖ ≤ K)
    fun B c e₁ e₂ W nB _ h₁ h₂ => ll2 h₁ h₂ fun i K₁ K₂ p₁ p₂ h₁ h₂ M hM a₀ n r med lg hl =>
      ⟨le_trans (h₁ M hM a₀ n r med lg hl) (by linarith),
        fun m hm d hd ha => le_trans (h₂ M hM a₀ n r med lg hl m hm d hd ha) (by linarith)⟩)
    (ord_of_ord_of_ord hL hR (P := fun _ c e₁ e₂ W nB => W.EventuallyUpToEpsilonPower fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
      (∀ m ≤ c.R, ∀ (d : Dg m r n) l, d.Valid → d.LoneTrue l →
        ‖term W c i e₁ e₂ M a₀ med lg d - term W c i e₁ e₂ M a₀ med lg (d.flip l)‖ ≤ K) ∧
      ∀ m ≤ c.R, ∀ d : Dg m r n, d.Valid → d.Rest → ‖term W c i e₁ e₂ M a₀ med lg d‖ ≤ K)
    fun B c e₁ e₂ W nB hW h₁ h₂ ε hε => ll2 h₁ (h₂ ε hε) fun i K₁ K₂ p₁ p₂ h₁ h₂ M hM a₀ n r med lg hl => by
      have hT : (1 : ℝ) ≤ W.T i ^ ε := Real.one_le_rpow (by linarith [hW.T1 i]) hε.le
      exact ⟨fun m hm d l hd hl' => le_trans (h₁ M hM a₀ n r med lg hl m hm d l hd hl') (by nlinarith),
        fun m hm d hd ha => le_trans (h₂ M hM a₀ n r med lg hl m hm d hd ha) (by nlinarith)⟩)
    ?_
  intro B c e₁ e₂ W nB hW hEI hLR ε hε
  obtain ⟨K₁, T₁, hK₁, hEI⟩ := hEI
  obtain ⟨K₂, T₂, hK₂, hLR⟩ := hLR ε hε
  obtain ⟨K₀, T₃, -, hM⟩ := (hK B c W hW).1
  choose KC hKC using hComb
  let S : ℝ := ∑ x ∈ (Finset.range (c.R + 1)) ×ˢ (Finset.range (2 * c.A + 1) ×ˢ Finset.range (nB + 1)), |KC x.1 x.2.1 x.2.2|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K₁ + (c.R + 1) * S * (K₁ + K₂) + 1, max T₁ (max T₂ T₃), by positivity, fun i hi a₀ med r lg hl => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨M, hM⟩ := hM i hi.2.2
  have hl' : LabelledConfigurationBounds.Legs W c i nB e₁ a₀ (List.ofFn med.get) lg := by rw [List.ofFn_get]; exact hl
  obtain ⟨hE', hI'⟩ := hEI i hi.1 M hM a₀ _ r med.get lg hl'
  obtain ⟨hL', hR'⟩ := hLR i hi.2.1 M hM a₀ _ r med.get lg hl'
  rw [List.ofFn_get] at hE'
  have hT : (1 : ℝ) ≤ W.T i ^ ε := Real.one_le_rpow (by linarith [hW.T1 i]) hε.le
  set b : ℝ := (K₁ + K₂) * W.T i ^ ε with hb
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ m ∈ Finset.range (c.R + 1), ‖((m.factorial : ℂ))⁻¹ *
      ∑ᶠ (d : Dg m r med.length) (_ : d.Valid), (-1) ^ d.s.card * term W c i e₁ e₂ M a₀ med.get lg d‖ ≤ S * b := by
    intro m hm
    have hm' : m ≤ c.R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left (hKC m r med.length _ b hb0
      (fun d hd ha => le_trans (hI' m hm' d hd ha) (by rw [hb]; nlinarith))
      (fun d l hd ha => le_trans (hL' m hm' d l hd ha) (by rw [hb]; nlinarith))
      (fun d hd ha => le_trans (hR' m hm' d hd ha) (by rw [hb]; nlinarith))) (by positivity)) ?_
    have hmem : (m, r, med.length) ∈ (Finset.range (c.R + 1)) ×ˢ (Finset.range (2 * c.A + 1) ×ˢ Finset.range (nB + 1)) := by
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, Nat.lt_succ_iff.mpr hl.1, Nat.lt_succ_iff.mpr hl.2.1⟩
    have h1 : |KC m r med.length| ≤ S :=
      Finset.single_le_sum (f := fun x : ℕ × ℕ × ℕ => |KC x.1 x.2.1 x.2.2|) (fun _ _ => abs_nonneg _) hmem
    have h2 : ((m.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos)
    calc ((m.factorial : ℝ))⁻¹ * (KC m r med.length * b) ≤ ((m.factorial : ℝ))⁻¹ * (S * b) := by
          have := le_trans (le_abs_self _) h1
          gcongr
      _ ≤ S * b := mul_le_of_le_one_left (by positivity) h2
  have hsum := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  refine le_trans (le_trans (norm_le_norm_sub_add _ _) (add_le_add hE' hsum)) ?_
  rw [hb]
  have : K₁ ≤ (K₁ + 1) * W.T i ^ ε := by nlinarith
  linarith

theorem card_int {θ T : ℝ} (hT : 1 ≤ T) (J : Finset ℤ) (hJ : ∀ t ∈ J, T / 2 ≤ t + θ ∧ t + θ ≤ 3 * T) :
    (J.card : ℝ) ≤ 6 * T := by
  have hsub : J ⊆ Finset.Icc ⌊T / 2 - θ⌋ ⌈3 * T - θ⌉ := by
    intro t ht
    obtain ⟨h1, h2⟩ := hJ t ht
    rw [Finset.mem_Icc]
    constructor
    · exact Int.cast_le.mp (le_trans (Int.floor_le (T / 2 - θ)) (by linarith : T / 2 - θ ≤ (t : ℝ)))
    · exact Int.cast_le.mp (le_trans (by linarith : (t : ℝ) ≤ 3 * T - θ) (Int.le_ceil _))
  have h := Finset.card_le_card hsub
  rw [Int.card_Icc] at h
  have a1 := Int.floor_le (T / 2 - θ)
  have a1' := Int.lt_floor_add_one (T / 2 - θ)
  have a2 := Int.ceil_lt_add_one (3 * T - θ)
  have a2' := Int.le_ceil (3 * T - θ)
  have hnn : 0 ≤ ⌈3 * T - θ⌉ + 1 - ⌊T / 2 - θ⌋ := by
    have : ((0 : ℤ) : ℝ) ≤ ((⌈3 * T - θ⌉ + 1 - ⌊T / 2 - θ⌋ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h' : (J.card : ℤ) ≤ ⌈3 * T - θ⌉ + 1 - ⌊T / 2 - θ⌋ := by omega
  have h'' : (J.card : ℝ) ≤ ((⌈3 * T - θ⌉ + 1 - ⌊T / 2 - θ⌋ : ℤ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  linarith

theorem l92 : ArtinGalois.MeanValueTheory.GridMeanEstimateReduction := by
  intro hb hc B c Y p hA hY hp
  obtain ⟨a₂, ha₂⟩ := hb B c Y p hA hY hp
  obtain ⟨b₂, hb₂⟩ := hc B c Y p hA hY hp
  refine ⟨max a₂ b₂, fun e₂ he₂ => ?_⟩
  obtain ⟨a₃, ha₃⟩ := ha₂ e₂ (le_trans (le_max_left _ _) he₂)
  obtain ⟨b₃, hb₃⟩ := hb₂ e₂ (le_trans (le_max_right _ _) he₂)
  refine ⟨max a₃ b₃, fun e₃ he₃ => ?_⟩
  obtain ⟨a₄, ha₄⟩ := ha₃ e₃ (le_trans (le_max_left _ _) he₃)
  obtain ⟨b₄, hb₄⟩ := hb₃ e₃ (le_trans (le_max_right _ _) he₃)
  refine ⟨max a₄ b₄, fun e₄ he₄ => ?_⟩
  obtain ⟨ra, na, ha⟩ := ha₄ e₄ (le_trans (le_max_left _ _) he₄)
  obtain ⟨rb, nb, hb⟩ := hb₄ e₄ (le_trans (le_max_right _ _) he₄)
  refine ⟨max ra rb, max na nb, fun W hN hW ε hε => ?_⟩
  have hadm : ∀ {i : W.Fam} {r : ℕ}, r ≤ max ra rb → ∀ {vdm ψ η j},
      Adm W i Y p.natDegree (max ra rb) vdm ψ η j → Adm W i Y p.natDegree r vdm ψ η j := by
    intro i r hr vdm ψ η j ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun a => ⟨(h4 a).1, (h4 a).2.1, (h4 a).2.2.1.of_le (by exact_mod_cast hr), (h4 a).2.2.2.1,
      fun k hk => (h4 a).2.2.2.2 k (le_trans hk hr)⟩⟩
  obtain ⟨K₁, T₁, hK₁, h₁⟩ := ha W (le_trans (le_max_left _ _) hN) hW ε hε
  obtain ⟨K₂, T₂, hK₂, h₂⟩ := hb W (le_trans (le_max_right _ _) hN) hW
  refine ⟨K₁ + 36 * K₂, max T₁ T₂, by positivity, fun i hi vdm ψ η j hadj θ J g hJ hg => ?_⟩
  simp only [max_le_iff] at hi
  have hT : (2 : ℝ) ≤ W.T i := hW.T1 i
  have hT' : (1 : ℝ) ≤ W.T i ^ ε := Real.one_le_rpow (by linarith) hε.le
  have e₁ := h₁ i hi.1 vdm ψ η j (hadm (le_max_left _ _) hadj) θ J g hJ hg
  have e₂' : ∀ t ∈ J, ∀ t' ∈ J, ‖W.E i fun z => g t t' z *
      (A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (A9.ηlo W i) (A9.σ W + (t + θ : ℝ) * I) z *
        conj (A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (A9.ηlo W i) (A9.σ W + (t' + θ : ℝ) * I) z) -
      A9.LowProductTail W c i vdm ψ η j e₂ e₃ e₄ (A9.σ W + (t + θ : ℝ) * I) (A9.σ W + (t' + θ : ℝ) * I) z)‖ ≤ K₂ / W.T i := by
    intro t ht t' ht'
    refine h₂ i hi.2 vdm ψ η j (hadm (le_max_right _ _) hadj) _ _ (g t t') (by simp) (by simp) ?_ ?_
      (hg t t').1 (hg t t').2
    · have := hJ t ht
      simp [abs_le]
      constructor <;> linarith
    · have := hJ t' ht'
      simp [abs_le]
      constructor <;> linarith
  refine le_trans (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => (?_ : _ ≤ ‖W.E i fun z => g t t' z *
      A9.LowProductTail W c i vdm ψ η j e₂ e₃ e₄ (A9.σ W + (t + θ : ℝ) * I) (A9.σ W + (t' + θ : ℝ) * I) z‖ + K₂ / W.T i)) ?_
  · refine le_trans (le_of_eq ?_) (le_trans (norm_add_le _ _) (add_le_add le_rfl (e₂' t ht t' ht')))
    congr 1
    simp only [TowerWithFamilies.E, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc := card_int (by linarith) J hJ
  have h85 : W.T i ≤ W.T i ^ (8 / 5 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hd : (J.card : ℝ) * ((J.card : ℝ) * (K₂ / W.T i)) ≤ 36 * K₂ * W.T i := by
    have h0 : (J.card : ℝ) * J.card ≤ 6 * W.T i * (6 * W.T i) := mul_le_mul hc hc (by positivity) (by linarith)
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ W.T i ^ (8 / 5 : ℝ) := by positivity
  have : 36 * K₂ * W.T i ≤ 36 * K₂ * W.T i ^ ε * W.T i ^ (8 / 5 : ℝ) := by
    calc 36 * K₂ * W.T i = 36 * K₂ * 1 * W.T i := by ring
      _ ≤ _ := by gcongr
  linarith

theorem clearing_lemma_holds : ArtinGalois.MeanValueTheory.ClearingHankelReduction := by
  intro hlin ha hb B c Y p hT hY hp
  obtain ⟨W, -, hW, -⟩ := hT.2 0
  have hB := (hlin B c W hW).1
  refine hb B c.R p.natDegree Y hB hY ?_ (ha B c Y p hT hY hp)
  rcases hY with rfl | rfl
  · obtain ⟨K, hK⟩ := hW.a4.count
    have hsub : BoundedRankForms B c.R ⊆ some '' ⋃ n : ℕ, {π | B.rank π ≤ c.R ∧ B.cond π ≤ max 1 (n : ℝ)} := by
      rintro ψ ⟨π, rfl, hπ⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (B.cond π)
      exact ⟨π, Set.mem_iUnion.2 ⟨n, hπ, le_trans hn (le_max_right _ _)⟩, rfl⟩
    exact ((Set.countable_iUnion fun n => (hK _ (le_max_left _ _)).1.countable).image _).mono hsub
  · exact Set.countable_singleton none

end ArtinGaloisProofs.A6Glue

namespace ArtinGalois.MeanValueTheory
theorem keep_holds : ArtinGalois.MeanValueTheory.Keep := ArtinGaloisProofs.A6Glue.keep
theorem expand_holds : ArtinGalois.MeanValueTheory.Expand := ArtinGaloisProofs.A6Glue.expand
theorem diagramShift_holds : ArtinGalois.MeanValueTheory.InactivePieceReduction := ArtinGaloisProofs.A6Glue.idle
theorem loneGroupShift_holds : ArtinGalois.MeanValueTheory.LoneGroupReduction := ArtinGaloisProofs.A6Glue.lone
theorem core7_holds : ArtinGalois.MeanValueTheory.LabelledConfigurationReduction := ArtinGaloisProofs.A6Glue.core7
theorem gridMeanEstimateReduction_holds : ArtinGalois.MeanValueTheory.GridMeanEstimateReduction := ArtinGaloisProofs.A6Glue.l92
theorem clearingPolynomialBound_holds : ArtinGalois.MeanValueTheory.ClearingHankelReduction := ArtinGaloisProofs.A6Glue.clearing_lemma_holds
theorem join_holds : ArtinGalois.MeanValueTheory.Join := by
  rintro ⟨mono, mexp, poly, triv, mean, nu, point, cutV, e31, kc, cutInt, rectRes, vShift, schur, symm, e61, tree, comb, balance, cpt,
    torusSU, torusSp, classDeg, kernLoc, kernLin, kern, core8, grid, gallagher, spaced, shortSum, vdm, zMove, hadamard, uniform,
    clearsIndep, mass, move, e52, choiceEx, keepA, keepB, keep, l61a, l61b, l62, f63n, f63d, f63s, l63, e71, wick, exch, high,
    expandA, expandB, expand, obj535, obj536, obj537, idle, loneA, loneB, lone, rest, core7, insert', legs, p71, e72, l81, short, crude,
    tail, e91, e92, e93, l92a, l92b, l92d, l92e, l92c, l92, pick, p91, clearsLin, last, hankelEstimateOfClears_holds₂, obj563, l101, obj584⟩
  have poly := poly mono
  have triv := triv mono mexp
  have mean := mean mono poly
  have point := point poly
  have cutV := cutV mono
  have e31 := e31 mono mexp
  have cutInt := cutInt kc
  have symm := symm mono
  have e61 := e61 mono
  have T : BasicEstimatesConjunction := ⟨⟨mono, mexp, poly, triv, mean, nu, point⟩, e31, cutInt, vShift, symm, e61, cutV⟩
  have classDeg := classDeg torusSU torusSp
  have kern := kern kernLoc kernLin
  have core8 := core8 balance kern
  have shortSum := shortSum vShift
  have zMove := zMove vShift vdm
  have uniform := uniform hadamard
  have clearsIndep := clearsIndep mono
  have mass := mass T
  have move := move T rectRes
  have e52 := e52 T mass move
  have choiceEx := choiceEx T
  have keepA := keepA T rectRes choiceEx
  have keepB := keepB T choiceEx
  have keep := keep choiceEx keepA keepB
  have l61a := l61a T choiceEx
  have l61b := l61b T choiceEx
  have l62 := l62 T schur l61a l61b
  have f63n := f63n T l61a l61b
  have f63d := f63d T l61a l62 f63n
  have f63s := f63s T l62
  have l63 := l63 T l61a f63n f63d f63s
  have e71 := e71 T mass
  have wick := wick T
  have exch := exch T
  have high := high T mass move
  have expand := expand (expandA T mass keep l61a) (expandB T l61a l63)
  have idle := idle (obj535 T kc l61a l63) (obj536 T kc rectRes l61a l63) (obj537 T kc l61a l63)
  have lone := lone (loneA T kc l61a l63) (loneB T kc l61a l63)
  have rest := rest T l61a l62 l63 tree
  have core7 := core7 keep comb expand idle lone rest
  have insert' := insert' T mass e71 exch
  have legs := legs T mass wick high core7 insert'
  have p71 := p71 T e71 legs
  have e72 := e72 T p71
  have l81 := l81 T cpt classDeg core8
  have short := short T e71
  have crude := crude T e71
  have tail := tail T
  have e91 := e91 T e71 crude tail
  have e92 := e92 T e71 crude tail
  have e93 := e93 T e71 e72
  have l92a := l92a T gallagher spaced shortSum
  have l92b := l92b T e52 e71 e72 l92a
  have l92c := l92c T e71 (l92d T mass e71 exch zMove) (l92e T e71 exch zMove)
  have l92 := l92 l92b l92c
  have pick := pick T e52 e71 l81 short e93 l92
  have p91 := p91 T grid short crude e91 e92 pick
  have clearsLin := clearsLin T clearsIndep
  have last := last T clearsIndep
  have hankelEstimateOfClears_holds₂ := hankelEstimateOfClears_holds₂ T p91
  have obj563 := obj563 T uniform last
  have l101 := l101 clearsLin hankelEstimateOfClears_holds₂ obj563
  exact obj584 T clearsIndep last clearsLin hankelEstimateOfClears_holds₂ l101
end ArtinGalois.MeanValueTheory
