import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermSmoothness
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ConstantTermDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
open TwistedTraceFormula.S (UB cT constantTermOnLevi MinimalConstantTermHyp BlockUnipotentMatrices₂ pw gelfandInvariantTrace eR eH raiseVan)
open TwistedTraceFormula.S.BlockUnipotentRadical TwistedTraceFormula.S.ArchimedeanLocalInduction TwistedTraceFormula.S.LeviLieAction UnitaryTraceFormula.ArchimedeanBlockInduction
section rec
def δe (r : ℝ) : (ℝ → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := φ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem kil_translate : ∀ (L : List ℂ) {φ : ℝ → ℂ}, KilledByDifferences₂ L φ → ∀ r, KilledByDifferences₂ L fun t => φ (t + r)
  | [], φ, h, r => by
    have h' : φ = 0 := h
    subst h'
    rfl
  | x :: L, φ, h, r => fun s => by
    have := kil_translate L (h s) r
    convert this using 2 with t
    rw [add_right_comm]
theorem exists_recurrence_of_kil : ∀ L : List ℂ, ∃ (k : ℕ) (Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ),
    Λ ∈ Submodule.span ℂ ((fun j : ℕ => δe j) '' Set.Iio k) ∧ ∀ φ, KilledByDifferences₂ L φ → φ k = Λ φ
  | [] => ⟨0, 0, zero_mem _, fun φ h => by
      have h' : φ = 0 := h
      subst h'
      simp⟩
  | x :: L => by
    obtain ⟨k, Λ, hΛ, h⟩ := exists_recurrence_of_kil L
    let T : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
      { toFun := fun φ t => φ (t + 1) - Complex.exp (x * ((1 : ℝ) : ℂ)) * φ t
        map_add' := fun a b => funext fun t => by simp; ring
        map_smul' := fun c a => funext fun t => by simp; ring }
    refine ⟨k + 1, Complex.exp (x * ((1 : ℝ) : ℂ)) • δe k + Λ.comp T, add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)) ?_, fun φ hφ => ?_⟩
    · clear h
      induction hΛ using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, hi, rfl⟩ := hv
        have e : (δe (i : ℕ)).comp T = δe ((i + 1 : ℕ) : ℝ) - Complex.exp (x * ((1 : ℝ) : ℂ)) • δe (i : ℕ) :=
          LinearMap.ext fun φ => by simp [δe, T]
        show (δe (i : ℕ)).comp T ∈ _
        rw [e]
        exact sub_mem (Submodule.subset_span ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.trans (Nat.lt_succ_self k), rfl⟩))
      | zero => rw [LinearMap.zero_comp]; exact zero_mem _
      | add a b _ _ ha hb => rw [LinearMap.add_comp]; exact add_mem ha hb
      | smul c a _ ha => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c ha
    · have := h (T φ) (hφ 1)
      show φ _ = Complex.exp (x * ((1 : ℝ) : ℂ)) * φ k + Λ (T φ)
      rw [← this]
      simp [T]
theorem mem_span_first_values_of_kil {Y : Type} (L : List ℂ) : ∃ k : ℕ, ∀ G : ℝ → Y → ℂ, (∀ y, KilledByDifferences₂ L fun t => G t y) →
    ∀ m : ℕ, G m ∈ Submodule.span ℂ ((fun j : ℕ => G j) '' Set.Iio k) := by
  obtain ⟨k, Λ, hΛ, h⟩ := exists_recurrence_of_kil L
  refine ⟨k, fun G hG => ?_⟩
  have st : ∀ m : ℕ, G ((m + k : ℕ) : ℝ) ∈ Submodule.span ℂ ((fun j : ℕ => G j) '' Set.Ico m (m + k)) := fun m => by
    have e : G ((m + k : ℕ) : ℝ) = fun y => Λ fun t => G (t + m) y := funext fun y => by
      rw [← h _ (kil_translate L (hG y) m), Nat.cast_add, add_comm]
    rw [e]
    clear e h
    induction hΛ using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      refine Submodule.subset_span ⟨i + m, ⟨Nat.le_add_left _ _, ?_⟩, ?_⟩
      · rw [Set.mem_Iio] at hi; omega
      · funext y; simp [δe]
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < k
    · exact Submodule.subset_span ⟨m, hm, rfl⟩
    · have := st (m - k)
      rw [Nat.sub_add_cancel (not_lt.1 hm)] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj.2
end rec
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)}
  {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} {lam : (K →+* ℂ) → Multiset ℂ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))}
  {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
section place
variable {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n))
theorem nn_c (H : MinimalConstantTermHyp J F lam l ν E) (hu1 : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) l.β, UnitaryConverseTheorem.HasLeviComponent₂ l 1 (j u)) (y u) (hu : u ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) l.β)
    (x) : constantTermOnLevi l ν E F (j u * x) y = constantTermOnLevi l ν E F x y := by
  rw [constantTermOnLevi_eq_cG, constantTermOnLevi_eq_cG, map_mul jG, ← mul_assoc]
  refine UnitaryConverseTheorem.A.same ((UnitaryConverseTheorem.A.leviElement_in_parabolic _).mul (hu1 u hu)) ?_ (cG_V (fG_rational_mul H.hyp) H.q) _
  convert UnitaryConverseTheorem.A.leviElement_in_parabolic (l := l) fun i => jH K _ (y i) using 2 with i
  · simp
  · rfl
def ConstantTermTranslateSpan₂ (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :
    Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) := Submodule.span ℂ (Set.range fun y => fun x => constantTermOnLevi l ν E F x y)
theorem mem_SS_of_mem_Dsp (hsm : ∀ a, AutomorphicRepresentationsGL.SmoothG fun g => cT ν E F (a * j g)) {v} (hv : v ∈ ConstantTermTranslateSpan₂ l ν E F) : v ∈ SmoothAlongSubmodule j := by
  refine Submodule.span_le.2 ?_ hv
  rintro _ ⟨y, rfl⟩ a
  show AutomorphicRepresentationsGL.SmoothG fun g => cT ν E F (tG (lA l y) * (a * j g))
  simpa only [mul_assoc] using hsm (tG (lA l y) * a)
theorem degreeSpan_nn (H : MinimalConstantTermHyp J F lam l ν E) (hu1 : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) l.β, UnitaryConverseTheorem.HasLeviComponent₂ l 1 (j u)) {v} (hv : v ∈ ConstantTermTranslateSpan₂ l ν E F) :
    ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) l.β, ∀ x, v (j u * x) = v x := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨y, rfl⟩ := hv; exact fun u hu x => nn_c j H hu1 y u hu x
  | zero => exact fun _ _ _ => rfl
  | add a b _ _ ha hb => exact fun u hu x => by simp [ha u hu x, hb u hu x]
  | smul c a _ ha => exact fun u hu x => by simp [ha u hu x]
theorem gelfand_eigen_of_mem_translateSpan (Eo : Fin n → Fin n → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ))
    (hl : ∀ p a b f, Eo a b (fun x => f (p * x)) = fun x => Eo a b f (p * x))
    (A : Matrix (Fin n) (Fin n) (Module.End ℂ (SmoothAlongSubmodule j))) (hA : ∀ a b (v : SmoothAlongSubmodule j), (A a b v).1 = Eo a b v.1)
    (hsm : ∀ a, AutomorphicRepresentationsGL.SmoothG fun g => cT ν E F (a * j g)) (m : ℕ) {c : ℂ}
    (hc : gelfandInvariantTrace Eo m (cT ν E F) = c • cT ν E F) {v} (hv : v ∈ ConstantTermTranslateSpan₂ l ν E F) : gelfandInvariantTrace Eo m v = c • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    exact gtr_eigen_left_translate Eo (tG (lA l y)) (hl _) m _ hc
  | zero =>
    have g0 := gtr_eigen_left_translate Eo (tG (lA l 1)) (hl _) m _ hc
    have h0 := mem_SS_of_mem_Dsp j hsm (Submodule.subset_span ⟨(1 : UnitaryConverseTheorem.L1 K l), rfl⟩ : _ ∈ ConstantTermTranslateSpan₂ l ν E F)
    simpa using gtr_eigen_smul_add (V := SmoothAlongSubmodule j) Eo A hA m (-1) h0 h0 g0 g0
  | add a b ha' hb' ha hb =>
    simpa using gtr_eigen_smul_add (V := SmoothAlongSubmodule j) Eo A hA m 1 (mem_SS_of_mem_Dsp j hsm ha') (mem_SS_of_mem_Dsp j hsm hb') ha hb
  | smul r a ha' ha =>
    have hz : gelfandInvariantTrace Eo m (0 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) = c • 0 := by
      simpa using gtr_eigen_smul_add (V := SmoothAlongSubmodule j) Eo A hA m (-1) (mem_SS_of_mem_Dsp j hsm ha') (mem_SS_of_mem_Dsp j hsm ha') ha ha
    simpa using gtr_eigen_smul_add (V := SmoothAlongSubmodule j) Eo A hA m r (mem_SS_of_mem_Dsp j hsm ha') (zero_mem (SmoothAlongSubmodule j)) ha hz
end place
variable (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
include R in
theorem killR (H : MinimalConstantTermHyp J F lam l ν E) (w : AutomorphicRepresentationsGL.RP K) (G : G0 (AutomorphicRepresentationsGL.jR w) l ν E F) (μ : Fin n → ℝ)
    (hμ : ∀ a b, l.β.blk a = l.β.blk b → μ a = μ b) :
    ∃ L, ∀ x y, KilledByDifferences₂ L fun t => constantTermOnLevi l ν E F (AutomorphicRepresentationsGL.jR w (dG ℝ fun a => t * μ a) * x) y := by
  have D := dir_R (K := K) (n := n) w
  have hsm := smooth_constantTerm₃ H.n1 D G H.q
  let φ : ConstantTermTranslateSpan₂ l ν E F →ₗ[ℂ] SmoothAlongSubmodule (AutomorphicRepresentationsGL.jR w) := Submodule.inclusion fun v hv => mem_SS_of_mem_Dsp (AutomorphicRepresentationsGL.jR w) hsm hv
  obtain ⟨L, hL⟩ := locR (β := l.β) raiseVan φ
    (fun d u hu x => degreeSpan_nn (AutomorphicRepresentationsGL.jR w) H (fun u hu => by
      simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using
        inParabolicWithLeviPart_realPlace (K := K) l w (g := fun _ => 1) (unipotentRadical_inQ l hu)) d.2 u hu x)
    (fun m d => by
      obtain ⟨c, hc⟩ := evR H.eig w m
      exact ⟨c, gelfand_eigen_of_mem_translateSpan (AutomorphicRepresentationsGL.jR w) _ (fun p a b f => lie_left _ _ p f) (of fun a b => dO _ (single a b 1))
        (fun _ _ _ => rfl) hsm m (gelfand_eigenvalue_constantTerm R H.q (good_r H.n1 H.q D) G m hc) d.2⟩) μ hμ (exists_commuting_mul_realPlace w)
  exact ⟨L, fun x y => hL ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩ x⟩
include R in
theorem exists_annihilator_constantTermOnLevi (H : MinimalConstantTermHyp J F lam l ν E) (w : AutomorphicRepresentationsGL.CP K) (G : G0 (AutomorphicRepresentationsGL.jC w) l ν E F) (μ : Fin n → ℝ)
    (hμ : ∀ a b, l.β.blk a = l.β.blk b → μ a = μ b) :
    ∃ L, ∀ x y, KilledByDifferences₂ L fun t => constantTermOnLevi l ν E F (AutomorphicRepresentationsGL.jC w (dG ℂ fun a => t * μ a) * x) y := by
  have D := dir_C (K := K) (n := n) w
  have hsm := smooth_constantTerm₃ H.n1 D G H.q
  let φ : ConstantTermTranslateSpan₂ l ν E F →ₗ[ℂ] SmoothAlongSubmodule (AutomorphicRepresentationsGL.jC w) := Submodule.inclusion fun v hv => mem_SS_of_mem_Dsp (AutomorphicRepresentationsGL.jC w) hsm hv
  obtain ⟨L, hL⟩ := exists_killedByDifferences_diagonal_complex (β := l.β) raiseVan φ
    (fun d u hu x => degreeSpan_nn (AutomorphicRepresentationsGL.jC w) H (fun u hu => by
      simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using
        inParabolicWithLeviPart_complexPlace (K := K) l w (g := fun _ => 1) (unipotentRadical_inQ l hu)) d.2 u hu x)
    (fun s hs m d => by
      obtain ⟨c, hc⟩ := evC H.eig w s hs m
      refine ⟨c, gelfand_eigen_of_mem_translateSpan (AutomorphicRepresentationsGL.jC w) _ (fun p a b f => ?_) (of fun a b => hF s _ (single a b 1))
        (fun _ _ _ => rfl) hsm m (gelfand_eigenvalue_constantTerm R H.q (good_h H.n1 H.q D s) G m hc) d.2⟩
      funext x
      simp [eH, lie_left]) μ hμ (exists_commuting_mul_complexPlace w)
  exact ⟨L, fun x y => hL ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩ x⟩
open Classical in
def ExtendByZeroOffPlaces (l : UnitaryConverseTheorem.Lev n) (τ : Fin l.β.r → ℝ) (S : Finset (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K)) :
    (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K) × Fin l.β.r → ℝ := fun p => if p.1 ∈ S then τ p.2 else 0
include R in
theorem fd (H : MinimalConstantTermHyp J F lam l ν E) (hcb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a))
    (hb : ∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M)
    (τ : Fin l.β.r → ℝ) (S : Finset (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K)) :
    ∃ B : Set (AutomorphicRepresentationsGL.GA K (Fin n)), B.Finite ∧ ∀ x (m : ℕ),
      constantTermOnLevi l ν E F (aT l ((m : ℝ) • ExtendByZeroOffPlaces l τ S) * x) ∈ Submodule.span ℂ ((fun b => constantTermOnLevi l ν E F (b * x)) '' B) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1}, Set.finite_singleton _, fun x m => Submodule.subset_span ⟨1, rfl, ?_⟩⟩
    have e : (m : ℝ) • ExtendByZeroOffPlaces (K := K) l τ ∅ = 0 := funext fun p => by simp [ExtendByZeroOffPlaces]
    rw [e, aT_zero]
  | insert w S hw ih =>
    obtain ⟨B, hBf, hB⟩ := ih
    have eT : ExtendByZeroOffPlaces l τ (insert w S) = ExtendByZeroOffPlaces l τ {w} + ExtendByZeroOffPlaces l τ S := funext fun p => by
      by_cases h : p.1 = w
      · simp [ExtendByZeroOffPlaces, h, hw]
      · simp [ExtendByZeroOffPlaces, h]
    obtain ⟨L, hL⟩ : ∃ L, ∀ x y, KilledByDifferences₂ L fun t => constantTermOnLevi l ν E F (aT l (t • ExtendByZeroOffPlaces l τ {w}) * x) y := by
      rcases w with w | w
      · obtain ⟨L, hL⟩ := killR R H w ⟨H.hum, H.hyp.smR w, H.hyp.linv, hcb, hb⟩ (fun a => τ (l.β.blk a))
          fun a b h => by rw [h]
        refine ⟨L, fun x y => ?_⟩
        convert hL x y using 5 with t
        refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) rfl
        · by_cases e : w' = w
          · subst e; rw [realPlace_embedding_apply_same]; show dG ℝ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces]
          · rw [realPlace_embedding_apply_ne _ _ e, ← dG_zero_eq_one₂]; show dG ℝ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces, e]
        · rw [UnitaryTraceFormula.ArchimedeanBlockInduction.realPlace_embedding_complex_part, Pi.one_apply, ← dG_zero_eq_one₂]; show dG ℂ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces]
      · obtain ⟨L, hL⟩ := exists_annihilator_constantTermOnLevi R H w ⟨H.hum, H.hyp.smC w, H.hyp.linv, hcb, hb⟩ (fun a => τ (l.β.blk a))
          fun a b h => by rw [h]
        refine ⟨L, fun x y => ?_⟩
        convert hL x y using 5 with t
        refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) rfl
        · rw [UnitaryTraceFormula.ArchimedeanBlockInduction.complexPlace_embedding_real_part, Pi.one_apply, ← dG_zero_eq_one₂]; show dG ℝ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces]
        · by_cases e : w' = w
          · subst e; rw [complexPlace_embedding_apply_same]; show dG ℂ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces]
          · rw [complexPlace_embedding_apply_ne _ _ e, ← dG_zero_eq_one₂]; show dG ℂ _ = _; congr 1; funext a; simp [ExtendByZeroOffPlaces, e]
    obtain ⟨k, hk⟩ := mem_span_first_values_of_kil (Y := UnitaryConverseTheorem.L1 K l) L
    refine ⟨(fun p : AutomorphicRepresentationsGL.GA K (Fin n) × ℕ => p.1 * aT l ((p.2 : ℝ) • ExtendByZeroOffPlaces l τ {w})) '' (B ×ˢ Set.Iio k),
      (hBf.prod (Set.finite_Iio k)).image _, fun x m => ?_⟩
    have := hk (fun t => constantTermOnLevi l ν E F (aT l (t • ExtendByZeroOffPlaces l τ {w}) * (aT l ((m : ℝ) • ExtendByZeroOffPlaces l τ S) * x))) (fun y => hL _ y) m
    rw [eT, smul_add, aT_add, mul_assoc]
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨i, hi, rfl⟩
    beta_reduce
    rw [← mul_assoc, ← aT_add, add_comm, aT_add, mul_assoc]
    refine Submodule.span_le.2 ?_ (hB _ m)
    rintro _ ⟨b, hb', rfl⟩
    exact Submodule.subset_span ⟨_, ⟨(b, i), ⟨hb', hi⟩, rfl⟩, by simp only [mul_assoc]⟩
end ArtinAllFieldsLemmas.ConstantTermDecay
