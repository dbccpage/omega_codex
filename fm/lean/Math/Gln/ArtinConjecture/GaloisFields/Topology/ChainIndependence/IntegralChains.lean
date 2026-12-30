import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.PrismAndLabels
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralChainIndependence
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {A : Type} [AddCommGroup A]
  (θ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)

def lval (L : X.Z → GL (Fin N) K) {d : ℕ} (σ : Fin d → X.Z) : A :=
  if Good X σ then θ (List.ofFn fun i => L (σ i)) (X.tag σ).out else 0

def prismValueOnSmallTuple (L L' : X.Z → GL (Fin N) K) {d : ℕ} (σ : Fin d → X.Z) : A :=
  if Good X σ ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ then
    prism (fun u => θ u (X.tag σ).out) (List.ofFn fun i => (L (σ i), L' (σ i))) else 0

variable {X θ} (hinv : ∀ γ t a, ∀ v ∈ X.U, θ (t.map (γ * ·)) (iK K N γ * a * v) = θ t a)
  (hns : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → θ t = 0)

include hinv hns in
theorem lval_translate_invariant {L : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) :
    lval X θ L (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = lval X θ L σ := by
  unfold lval
  by_cases hg : Good X σ
  · rw [if_pos ((good_tr X σ g).2 hg), if_pos hg]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp only [List.ofFn_zero, hns [] (ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos)]
      rfl
    · rw [tag_tr X hd, show (List.ofFn fun i => L (ArtinGalois.SmallTriangulationOrientation.tr X g σ i)) = (List.ofFn fun i => L (σ i)).map (g * ·) by
        rw [List.map_ofFn]; congr 1; funext i; exact hL.1 g (σ i) (hg.1 i)]
      exact inv_out X θ hinv g _ _
  · rw [if_neg (mt (good_tr X σ g).1 hg), if_neg hg]

include hinv in
theorem pval_translate_invariant {L L' : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (hL' : IsLabelling₂ X L') {d : ℕ} (g : GL (Fin N) K)
    (σ : Fin d → X.Z) : prismValueOnSmallTuple X θ L L' (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = prismValueOnSmallTuple X θ L L' σ := by
  unfold prismValueOnSmallTuple
  by_cases hg : Good X σ ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ
  · rw [if_pos ⟨(good_tr X σ g).2 hg.1, (small_tr X σ g).2 hg.2⟩, if_pos hg]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp [prism]
    · rw [tag_tr X hd, show (List.ofFn fun i => (L (ArtinGalois.SmallTriangulationOrientation.tr X g σ i), L' (ArtinGalois.SmallTriangulationOrientation.tr X g σ i))) =
          (List.ofFn fun i => (L (σ i), L' (σ i))).map (fun p => (g * p.1, g * p.2)) by
        rw [List.map_ofFn]; congr 1; funext i
        exact Prod.ext (hL.1 g (σ i) (hg.1.1 i)) (hL'.1 g (σ i) (hg.1.1 i))]
      exact prism_map (g * ·) _ _ (fun u => inv_out X θ hinv g u _) _
  · rw [if_neg (by rwa [good_tr, small_tr]), if_neg hg]

theorem integ_labelSimplexChain_eq_ev (L : X.Z → GL (Fin N) K) {d : ℕ} (ch : (Fin d → X.Z) →₀ ℤ) (hch : ∀ σ ∈ ch.support, Good X σ) :
    ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) θ = ev (lval X θ L) ch := by
  unfold ArtinSoluble.L.Op.integ labelSimplexChain
  rw [Finsupp.sum_sum_index (by intros; simp) (by intros; simp [add_smul])]
  show _ = Finsupp.linearCombination ℤ (lval X θ L) ch
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  simp only [lval, if_pos (hch σ hσ), Finsupp.sum_single_index, zero_smul]

variable (hcob : ArtinSoluble.Z.K.cob θ = 0)

include hinv hns hcob in
theorem chain_eq (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) {L : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) {n : ℕ}
    (ch ch' : (Fin n → X.Z) →₀ ℤ) (P : (Fin (n + 1) → X.Z) →₀ ℤ) (R : (Fin n → X.Z) →₀ ℤ)
    (hP : ∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2)
    (hR : ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ ∧
      ∀ i, X.Short (1 / 2) (σ i))
    (hid : ∀ f : (Fin n → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ) :
    ev (lval X θ L) ch = ev (lval X θ L) ch' := by
  let B : (Fin n → X.Z) →₀ ℤ := ∑ τ ∈ P.support, ∑ k : Fin (n + 1),
    Finsupp.single (fun i => τ (k.succAbove i)) (P τ * (-1) ^ k.val)
  have key : ev (lval X θ L) (ch - ch' - B - R) = 0 := by
    refine lift_zero _ _ fun a _ => ?_
    let f : (Fin n → X.Z) → ℤ := fun x => if lval X θ L x = a then 1 else 0
    have hf := hid (fun σ => (f σ : ℂ)) (fun g σ => by simp only [f, lval_translate_invariant hinv hns hL])
    apply Int.cast_injective (α := ℂ)
    show ((Finsupp.linearCombination ℤ f (ch - ch' - B - R) : ℤ) : ℂ) = ((0 : ℤ) : ℂ)
    simp only [B, map_sub, map_sum, Finsupp.linearCombination_single]
    simp only [Finsupp.linearCombination_apply,
      Finsupp.sum, smul_eq_mul, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_zero]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hf]
    ring
  have hB : ev (lval X θ L) B = 0 := by
    show Finsupp.linearCombination ℤ (lval X θ L) B = 0
    simp only [B, map_sum, Finsupp.linearCombination_single]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    obtain ⟨hc, ht⟩ := hP τ hτ
    have hG : ∀ k : Fin (n + 1), Good X (fun i => τ (k.succAbove i)) := fun k => ⟨fun i => hc _, fun i j => ht _ _⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [lval, hns [] (ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos)]
    · have htag : ∀ k : Fin (n + 1), X.tag (fun i => τ (k.succAbove i)) = X.tag τ := fun k => by
        unfold Setup.tag; rw [dif_pos hn, dif_pos (by omega)]; exact ht _ _
      simp only [lval, if_pos (hG _), htag, mul_smul, ← Finset.smul_sum]
      have h0 : ArtinSoluble.Z.K.cob (fun u => θ u (X.tag τ).out) (List.ofFn fun i => L (τ i)) = 0 := by
        rw [cob_eval, hcob]; rfl
      rw [ArtinGaloisProofs.StokesLabels.cob_ofFn] at h0
      rw [h0, smul_zero]
  have hR0 : ev (lval X θ L) R = 0 := by
    show Finsupp.linearCombination ℤ (lval X θ L) R = 0
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hR σ hσ
    have hl := hns _ (no_span X hH hS hL hL σ ⟨h1, h2⟩ h3 h4 (List.ofFn fun i => L (σ i))
      (fun γ hγ => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hγ; exact ⟨i, Or.inl rfl⟩))
    simp [lval, hl]
  rw [map_sub, map_sub, map_sub, hB, hR0, sub_zero, sub_zero, sub_eq_zero] at key
  exact key

include hinv hns hcob in
theorem label_eq (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) {L L' : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (hL' : IsLabelling₂ X L')
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (hc : c < 1 / (2 * N))
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hF : X.IsFund o c ch)
    (hsm : ∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) : ev (lval X θ L') ch = ev (lval X θ L) ch := by
  obtain ⟨hF1, hF2, -⟩ := hF
  show Finsupp.linearCombination ℤ (lval X θ L') ch = Finsupp.linearCombination ℤ (lval X θ L) ch
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card X.ι) with hn | hn
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have h0 : ∀ M : X.Z → GL (Fin N) K, lval X θ M σ = 0 := fun M => by
      have : (List.ofFn fun i => M (σ i)) = [] := List.ofFn_eq_nil_iff.2 hn
      unfold lval
      rw [this, hns [] (ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos)]
      split_ifs <;> rfl
    simp only [h0]
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  have hcyc := ArtinGaloisProofs.StokesLabels.comb_zero ch.support ch (fun σ k a => σ (e ▸ k.succAbove a)) (prismValueOnSmallTuple X θ L L')
    fun a ha => hF2 e (fun τ => if prismValueOnSmallTuple X θ L L' τ = a then 1 else 0)
      (fun g t => by
        have := pval_translate_invariant (θ := θ) hinv hL hL' g t
        unfold ArtinGalois.SmallTriangulationOrientation.tr at this
        simp only [this])
      (fun t hb => by
        suffices h : prismValueOnSmallTuple X θ L L' t = 0 by simp only [h, if_neg (Ne.symm ha)]
        unfold prismValueOnSmallTuple
        split_ifs with hg
        · obtain ⟨b, hb, v, hv0, hlat, hy⟩ := hb
          have hsh : ∀ i, X.Short (1 / 2) (t i) := by
            intro i
            have hmem : t i ∈ Finset.univ.image t := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have h2 := hb _ hmem
            have hyi := hy (t i).1 (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem)))
            rw [← h2] at hyi
            refine ⟨v, hv0, ?_, lt_of_lt_of_le (hyi.trans hc) ?_⟩
            · have h := ArtinGaloisProofs.z4trunc.inLat_smul hS (1 : GL (Fin N) K) hlat
              rw [← h2] at h
              simpa using h
            · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast X.pos
              exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          refine prism_zero _ _ fun u hu => ?_
          rw [hns u (no_span X hH hS hL hL' t hg.1 hg.2 hsh u fun γ hγ => ?_)]
          · rfl
          · rcases hu γ hγ with h | h <;> rw [List.map_ofFn] at h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
            · exact ⟨i, Or.inl rfl⟩
            · exact ⟨i, Or.inr rfl⟩
        · rfl)
  have step : ∀ σ ∈ ch.support, ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      ((-1 : ℤ) ^ k.val) • prismValueOnSmallTuple X θ L L' (fun a => σ (e ▸ k.succAbove a)) = lval X θ L' σ - lval X θ L σ := by
    intro σ hσ
    have hG : Good X σ := hF1 σ hσ
    have hk : ∀ k : Fin (Fintype.card X.ι - 1 + 1), prismValueOnSmallTuple X θ L L' (fun a => σ (e ▸ k.succAbove a)) =
        prism (fun u => θ u (X.tag σ).out) (List.ofFn fun a => (L (σ (e ▸ k.succAbove a)), L' (σ (e ▸ k.succAbove a)))) := by
      intro k
      have hg : Good X (fun a => σ (e ▸ k.succAbove a)) ∧ ArtinGalois.SmallTriangulationOrientation.Small X (fun a => σ (e ▸ k.succAbove a)) :=
        ⟨⟨fun i => hG.1 _, fun i j => hG.2 _ _⟩, fun i j v => hsm σ hσ _ _ v⟩
      simp only [prismValueOnSmallTuple, if_pos hg]
      by_cases hm : Fintype.card X.ι - 1 = 0
      · have h0 : (List.ofFn fun a => (L (σ (e ▸ k.succAbove a)), L' (σ (e ▸ k.succAbove a)))) = [] :=
          List.ofFn_eq_nil_iff.2 hm
        simp only [h0, prism]
      · have htag : X.tag (fun a => σ (e ▸ k.succAbove a)) = X.tag σ := by
          simp only [Setup.tag, dif_pos (Nat.pos_of_ne_zero hm), dif_pos hn]
          exact hG.2 _ _
        rw [htag]
    simp only [hk]
    rw [ArtinGaloisProofs.StokesLabels.cob_face _ e (prism fun u => θ u (X.tag σ).out) (fun i => (L (σ i), L' (σ i)))]
    have h := prism_id (fun u => θ u (X.tag σ).out) (List.ofFn fun i => (L (σ i), L' (σ i)))
    have h0 : ArtinSoluble.Z.K.cob (fun u => θ u (X.tag σ).out) = fun _ => 0 := funext fun s => by rw [cob_eval, hcob]; rfl
    rw [h0, prism_zero _ _ (fun _ _ => rfl), zero_add] at h
    rw [h, List.map_ofFn, List.map_ofFn]
    simp only [lval, if_pos hG, Function.comp_def]
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [step σ hσ, smul_sub]), Finset.sum_sub_distrib, sub_eq_zero] at hcyc
  exact hcyc

end ArtinGaloisProofs.IntegralChainIndependence

open ArtinGaloisProofs.IntegralChainIndependence ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble in
theorem ArtinGalois.IntegralHomologousChains.independenceOfIntegralChains_holds : ArtinGalois.IntegralHomologousChains.IndependenceOfIntegralChains := by
  unfold ArtinGalois.IntegralHomologousChains.IndependenceOfIntegralChains
  intro hZ hH K _ _ N X o c c' ch ch' L L' hS hp hp' A _ d hcob hns hinv
  obtain ⟨hc0, hc1, hF, hsm, hL⟩ := hp
  obtain ⟨hc0', hc1', hF', hsm', hL'⟩ := hp'
  rw [integ_labelSimplexChain_eq_ev L' ch' (fun σ h => hF'.1 σ h), integ_labelSimplexChain_eq_ev L ch (fun σ h => hF.1 σ h)]
  rcases le_total c' c with hle | hle
  · obtain ⟨P, R, hP, hR, hid⟩ := hZ K N X o c ch c' ch' hS hc0 hc1 hF hsm hc0' hle hF' hsm'
    rw [chain_eq hinv hns hcob hH hS hL ch ch' P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c' hc1' ch' hF' hsm'
  · obtain ⟨P, R, hP, hR, hid⟩ := hZ K N X o c' ch' c ch hS hc0' hc1' hF' hsm' hc0 hle hF hsm
    rw [chain_eq hinv hns hcob hH hS hL' ch' ch P R hP hR hid]
    exact label_eq hinv hns hcob hH hS hL hL' o c hc1 ch hF hsm
