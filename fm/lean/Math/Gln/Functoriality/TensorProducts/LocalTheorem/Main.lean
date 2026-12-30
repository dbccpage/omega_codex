import Gln.Functoriality.TensorProducts.LocalTheorem.PaddedIntegrals
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Q
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open CyclicBaseChange.I.ComplexArchimedeanExponents (id_two id_ent)
variable {𝕜 : Type} [RCLike 𝕜] {n m d : ℕ} {C : CF 𝕜}
attribute [local irreducible] PaddedIntegralContinuation
theorem rt_add_smul (x : G 𝕜 n) (W W' : Fn 𝕜 n) (c : ℂ) : rt x (W + c • W') = rt x W + c • rt x W' := rfl
def TowerSumPairFamilies (L : LF C) (hT : TowerClosure₂) (hP : PairFamilyClosureProperties) (b : Bool) (p : Fin n → PP C) (e : Fin n → ℝ) (he : StrictAnti e) {f V}
    (h : WhittakerPairFamily₂ C b p e f V) (t : Tow C b n (List.ofFn p) (V 0)) : Submodule ℂ ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n)) where
  carrier := {φ | WhittakerPairFamily₂ C b p e φ.1 φ.2 ∧ Tow C b n (List.ofFn p) (φ.2 0)}
  add_mem' := fun {φ ψ} a c => ⟨((hP 𝕜 C L b).2 n p e _ _ he a.1).2.2.2.2 _ _ c.1, a.2.add c.2⟩
  zero_mem' := ⟨by have := ((hP 𝕜 C L b).2 n p e _ _ he h).2.2.2.1 0; simp only [zero_smul] at this; exact this, by simpa using (hT 𝕜 C L b n _ _ t).2.1 0⟩
  smul_mem' := fun c φ a => ⟨((hP 𝕜 C L b).2 n p e _ _ he a.1).2.2.2.1 c, (hT 𝕜 C L b n _ _ a.2).2.1 c⟩
theorem cl_ex {b} {p : Fin n → PP C} {W : Fn 𝕜 n} (h : IsTowerPairFamilyValue C b n (List.ofFn p) W) :
    ∃ e f V, StrictAnti e ∧ WhittakerPairFamily₂ C b p e f V ∧ V 0 = W ∧ Tow C b n (List.ofFn p) (V 0) := by
  obtain ⟨t, p', e, f, V, h1, h2, h3, rfl⟩ := h
  obtain rfl := List.ofFn_injective h1
  exact ⟨e, f, V, h2, h3, rfl, t⟩
theorem analyticOrderAt_aq_eq_aa (L : LF C) (i₀ : C.I) {T : ℝ} {M : Multiset (PP C)} (M' : Multiset (PP C)) {s₀ : ℂ} (d : ℕ)
    (hT : ∀ p ∈ M, (s₀ + p.2).im + T ≠ 0) (τ : ℝ) : analyticOrderAt (aq L i₀ T d M M' τ) s₀ = analyticOrderAt (L.aa M M') s₀ := by
  have e : aq L i₀ T d M M' τ = L.aa M M' * L.aa M ((Multiset.range d).map (qT i₀ T τ)) := funext fun s => normalisingProduct_add_right L _ _ _ s
  have z : L.aa M ((Multiset.range d).map (qT i₀ T τ)) s₀ ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 h0
    obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hq
    refine L.nzi _ _ ?_ e'
    have := hT p hp
    simpa [qT] using this
  rw [e, analyticOrderAt_mul ((differentiable_normalisingProduct L _ _).analyticAt _) ((differentiable_normalisingProduct L _ _).analyticAt _),
    ((differentiable_normalisingProduct L _ _).analyticAt _).analyticOrderAt_eq_zero.2 z, add_zero]
section
variable {L : LF C} {i₀ : C.I} {T : ℝ} {Φ : Tw 𝕜} {M M' : Multiset (PP C)} (h2 : EntireFamilyProperties) (hF : FamilyClosure) (hG : ContinuationParameterContinuity) (hE : TowerFunctionalEquationUniform) (hT : TowerClosure₂)
  {W : Fn 𝕜 (m + d + 1)} {w : Fn 𝕜 m} (tW : Tow C true _ M W) (tw : Tow C false _ M' w)
include hF hG hE hT tW tw
theorem tri {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [FirstCountableTopology Y] {x : Y → G 𝕜 (m + d + 1)} {y : Y → G 𝕜 m}
    {τ : Y → ℂ} (hx : Continuous x) (hy : Continuous y) (hτ : Continuous τ) :
    Continuous (Function.uncurry fun z => PaddedIntegralContinuation L i₀ T Φ d M M' (rt (x z) W) (rt (y z) w) (τ z)) ∧
      (∀ z, Differentiable ℂ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt (x z) W) (rt (y z) w) (τ z))) ∧ ∀ S, IsCompact S → ∃ X : ℝ, ∀ z ∈ S, ∀ s : ℂ, X < s.re →
        PaddedIntegralContinuation L i₀ T Φ d M M' (rt (x z) W) (rt (y z) w) (τ z) s =
          AdjacentRankRankinSelbergIntegral s (rt (x z) W) (pd i₀ T Φ d (τ z) (rt (y z) w)) * aq L i₀ T d M M' (τ z) s := by
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨α', a0', ww⟩ := exists_whittaker_of_tower L hT tw
  exact paddedIntegralContinuation_family hF hG hE ((hF 𝕜 C _ _ Y _ (fam_const a0 wW)).2.1 x hx) ((hF 𝕜 C _ _ Y _ (fam_const a0' ww)).2.1 y hy) hτ
    (fun z => (hT 𝕜 C L _ _ _ _ tW).2.2.1 _) fun z => (hT 𝕜 C L _ _ _ _ tw).2.2.1 _
include h2
theorem co2 (r : ℕ) (s₀ : ℂ) : Continuous fun z : G 𝕜 m × G 𝕜 (m + d + 1) => co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt z.2 W) (rt z.1 w) 0) := by
  obtain ⟨c, e, -⟩ := tri (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw (Y := G 𝕜 m × G 𝕜 (m + d + 1))
    continuous_snd continuous_fst (continuous_const (y := (0 : ℂ)))
  exact (h2.1 _ _ c e).1 r s₀
set_option maxHeartbeats 800000 in
theorem dbl {κ : Fn 𝕜 (m + d + 1)} {κ' : Fn 𝕜 m} (kc : Continuous κ) (ks : HasCompactSupport κ) (kc' : Continuous κ')
    (ks' : HasCompactSupport κ') (r : ℕ) (s₀ : ℂ) : (∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge true α (RightConvolution₅ κ W)) ∧ (∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge false α (RightConvolution₅ κ' w)) ∧
    ∃ E : ℂ → ℂ → ℂ, (∀ τ, IsEntireContinuation (AdjacentRankRankinSelbergIntegral · (RightConvolution₅ κ W) (pd i₀ T Φ d τ (RightConvolution₅ κ' w))) (aq L i₀ T d M M' τ) (E τ)) ∧
      Differentiable ℂ (fun τ => co r s₀ (E τ)) ∧ co r s₀ (E 0) =
        ∫ y, κ' y * ∫ x, κ x * co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt x W) (rt y w) 0) ∂μG 𝕜 _ ∂μG 𝕜 m := by
  obtain ⟨f1, -⟩ := family_and_tower_rightTranslate L hT hF tW
  obtain ⟨f2, -⟩ := family_and_tower_rightTranslate L hT hF tw
  obtain ⟨α, a0, wW⟩ := ((hF 𝕜 C _ _ _ _ f1).2.2.2.2 (μG 𝕜 _) κ kc ks).1
  obtain ⟨α', a0', ww⟩ := ((hF 𝕜 C _ _ _ _ f2).2.2.2.2 (μG 𝕜 _) κ' kc' ks').1
  have wW : WhittakerWithSharpGauge true α (RightConvolution₅ κ W) := wW
  have ww : WhittakerWithSharpGauge false α' (RightConvolution₅ κ' w) := ww
  refine ⟨⟨α, a0, wW⟩, ⟨α', a0', ww⟩, ?_⟩
  set ν := (μG 𝕜 m).prod (μG 𝕜 (m + d + 1)) with hν
  set K : G 𝕜 m × G 𝕜 (m + d + 1) → ℂ := fun z => κ' z.1 * κ z.2 with hK
  have Kc : Continuous K := (kc'.comp continuous_fst).mul (kc.comp continuous_snd)
  have cS := ks'.isCompact.prod ks.isCompact
  have Km : ∀ z, K z ≠ 0 → z ∈ tsupport κ' ×ˢ tsupport κ := fun z hz =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have Ks : HasCompactSupport K := HasCompactSupport.intro cS fun z hz => by_contra fun h => hz (Km z h)
  have one := fun τ : ℂ => tri (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw (Y := G 𝕜 m × G 𝕜 (m + d + 1))
    continuous_snd continuous_fst (continuous_const (y := τ))
  have av := fun τ : ℂ => (h2.1 _ _ (one τ).1 (one τ).2.1).2 ν K Kc Ks
  have ct : ∀ τ, IsEntireContinuation (AdjacentRankRankinSelbergIntegral · (RightConvolution₅ κ W) (pd i₀ T Φ d τ (RightConvolution₅ κ' w))) (aq L i₀ T d M M' τ)
      fun s => ∫ z, K z * PaddedIntegralContinuation L i₀ T Φ d M M' (rt z.2 W) (rt z.1 w) τ s ∂ν := fun τ => by
    obtain ⟨x₁, e₁⟩ := (one τ).2.2 _ cS
    have g1 : Fam true fun z : G 𝕜 m × G 𝕜 (m + d + 1) => rt z.2 W :=
      ⟨fun z => f1.ne z.2, f1.cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd), fun S hS => by
        obtain ⟨β, b0, H⟩ := f1.bd _ (hS.image continuous_snd)
        exact ⟨β, b0, fun N => (H N).imp fun B hB z hz => hB _ ⟨z, hz, rfl⟩⟩⟩
    have g2 : Fam false fun z : G 𝕜 m × G 𝕜 (m + d + 1) => rt z.1 w :=
      ⟨fun z => f2.ne z.1, f2.cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd), fun S hS => by
        obtain ⟨β, b0, H⟩ := f2.bd _ (hS.image continuous_fst)
        exact ⟨β, b0, fun N => (H N).imp fun B hB z hz => hB _ ⟨z, hz, rfl⟩⟩⟩
    obtain ⟨x₂, e₂⟩ := (dmA g1 (fam_pad (i₀ := i₀) (T := T) (Φ := Φ) hF g2 (continuous_const (y := τ)) d)).fubini_mellinTransform_integral_comm (1 / 2) ν cS
    refine ⟨(av τ).1, max x₁ x₂, fun s hs => ?_⟩
    have k := e₂ s ((le_max_right _ _).trans_lt hs) K Kc Km
    simp only [← psiA_eq_determinantMellinTransform] at k
    have e3 : AdjacentRankRankinSelbergIntegral s (RightConvolution₅ κ W) (pd i₀ T Φ d τ (RightConvolution₅ κ' w)) = ∫ z, K z * AdjacentRankRankinSelbergIntegral s (rt z.2 W) (pd i₀ T Φ d τ (rt z.1 w)) ∂ν := by
      rw [← k, psiA_eq_determinantMellinTransform]
      congr 1; funext h
      have := congrFun (avg_pad (i₀ := i₀) (T := T) (Φ := Φ) hF (μG 𝕜 m) kc' ks' f2 τ d) h
      rw [show pd i₀ T Φ d τ (RightConvolution₅ κ' w) h = _ from this, RightConvolution₅, mul_comm, ← integral_prod_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hK, rt]; ring
    show _ = AdjacentRankRankinSelbergIntegral s (RightConvolution₅ κ W) (pd i₀ T Φ d τ (RightConvolution₅ κ' w)) * _
    rw [e3, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h0 : K z = 0
    · simp [h0]
    · simp only [e₁ z (Km z h0) s ((le_max_left _ _).trans_lt hs)]; ring
  refine ⟨_, ct, h2.2.1 _ ?_ (fun τ => (ct τ).1) (fun R => ?_) r s₀, ?_⟩
  · have all := (tri (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw (Y := ℂ × (G 𝕜 m × G 𝕜 (m + d + 1)))
      (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd) continuous_fst).1
    exact cont_int (Y := ℂ × ℂ) ν Kc Ks (F := fun q z => PaddedIntegralContinuation L i₀ T Φ d M M' (rt z.2 W) (rt z.1 w) q.1 q.2)
      (all.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)))
  · have fp := fam_pad (i₀ := i₀) (T := T) (Φ := Φ) hF (fam_const (Y := ℂ) a0' ww) continuous_id d
    have D := dmA (fam_const (Y := ℂ) a0 wW) fp
    obtain ⟨x₁, -, dz, -⟩ := (zfA (fam_const (Y := ℂ) a0 wW) fp).h _ (isCompact_closedBall (0 : ℂ) R)
    obtain ⟨x₂, -, mj⟩ := D.maj (1 / 2) (isCompact_closedBall (0 : ℂ) R)
    have gq := (isExponentialTypeFamily_padded (L := L) (i₀ := i₀) (T := T) (d := d) (M := M) (M' := M') (Y := ℂ) continuous_id).1
    refine ⟨max x₁ x₂, fun s hs => ?_⟩
    obtain ⟨Mj, iM, bM⟩ := mj s.re s.re ((le_max_right _ _).trans_lt hs) le_rfl
    have d1 := hol_par (νS 𝕜 (m + d)) Metric.isOpen_ball (U := Metric.ball (0 : ℂ) R)
      (P := fun τ h => RightConvolution₅ κ W (em h) * pd i₀ T Φ d τ (RightConvolution₅ κ' w) h * ab (dt h) (s - ((1 / 2 : ℝ) : ℂ))) (fun τ => (D.c2 (1 / 2) τ s).measurable)
      (fun h => (((hol_pad hF a0' ww d h).const_mul _).mul_const _).differentiableOn) iM
      fun τ hτ => bM τ (Metric.ball_subset_closedBall hτ) s le_rfl le_rfl
    have d2 : Differentiable ℂ fun τ => aq L i₀ T d M M' τ s := by
      have e : (fun τ => aq L i₀ T d M M' τ s) = fun τ => L.aa M M' s * (M.map fun p => ((Multiset.range d).map fun j =>
          L.iL (p.1 + i₀) (s + p.2 + (qT i₀ T τ j).2)).prod).prod := funext fun τ => by
        rw [aq, PaddedCharacters, normalisingProduct_add_right]; simp only [LF.aa, Multiset.map_map, Function.comp_def, qT]
      rw [e]
      have mp : ∀ {ι : Type} (J : Multiset ι) (f : ι → ℂ → ℂ), (∀ i, Differentiable ℂ (f i)) →
          Differentiable ℂ fun τ => (J.map fun i => f i τ).prod := fun J f hf => by
        induction J using Multiset.induction_on with
        | empty => simp
        | cons i J ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hf i).mul ih
      exact (mp M _ fun p => mp _ _ fun j => (L.ent _).comp (by simp only [qT]; fun_prop)).const_mul _
    refine (d1.mul d2.differentiableOn).congr fun τ hτ => ?_
    obtain ⟨dE, x, e⟩ := ct τ
    have := id_two (F := fun s => AdjacentRankRankinSelbergIntegral s (RightConvolution₅ κ W) (pd i₀ T Φ d τ (RightConvolution₅ κ' w)) * aq L i₀ T d M M' τ s) (b := x)
      ((dz τ (Metric.ball_subset_closedBall hτ)).mul (gq.ent τ).differentiableOn) dE (fun s hs => (e s hs).symm) s
      ((le_max_left _ _).trans_lt hs)
    rw [← this, psiA_eq_determinantMellinTransform]; rfl
  · have ii : Integrable (fun y : G 𝕜 m × G 𝕜 (m + d + 1) => K y * co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt y.2 W) (rt y.1 w) 0)) ν :=
      (Kc.mul (co2 h2 hF hG hE hT tW tw r s₀)).integrable_of_hasCompactSupport Ks.mul_right
    rw [(av 0).2 r s₀, integral_prod _ ii]
    simp only [hK, mul_assoc, integral_const_mul]
end
theorem uniformLocalImplication_proof : UniformLocalImplication := by
  intro h1 h2 hG hT hE hF hP hN hL 𝕜 _ C L S A B m d p p' i₀ s₀ oA oB eA eB
  obtain ⟨T, hTT⟩ : ∃ T : ℝ, ∀ q ∈ ((List.ofFn p : List (PP C)) : Multiset (PP C)), (s₀ + q.2).im + T ≠ 0 := by
    refine ⟨1 + ∑ a, |(s₀ + (p a).2).im|, fun q hq => ?_⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hq)
    have := Finset.single_le_sum (f := fun a => |(s₀ + (p a).2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have := neg_abs_le (s₀ + (p a).2).im
    linarith
  obtain ⟨W₀, w₀, Φ, cW, cw, P₀⟩ := hL 𝕜 C L S A B m d (qT i₀ T 0) s₀ oA oB (by simp [eA]) (by simp [eB]) fun j q hq => by
    have := hTT q (by rw [← eA]; exact hq)
    simpa [qT] using this
  rw [eA] at cW
  rw [eB] at cw
  obtain ⟨e, f, V, he, pf, rfl, tV⟩ := cl_ex cW
  obtain ⟨e', f', v, he', pf', rfl, tv⟩ := cl_ex cw
  set M := ((List.ofFn p : List (PP C)) : Multiset (PP C)) with hM
  set M' := ((List.ofFn p' : List (PP C)) : Multiset (PP C)) with hM'
  obtain ⟨p₀, hp₀⟩ := exists_analyticOrderAt_aa_eq_nat L M M' s₀
  have oq : ∀ τ : ℝ, analyticOrderAt (aq L i₀ T d M M' τ) s₀ = p₀ := fun τ => (analyticOrderAt_aq_eq_aa L i₀ M' d hTT τ).trans hp₀
  have dq : ∀ τ, Differentiable ℂ (aq L i₀ T d M M' τ) := fun τ => differentiable_normalisingProduct L _ _
  obtain ⟨d₀, x₀, e₀⟩ := Ct_psiA_aq_EE (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tV tv 0
  obtain ⟨r, hr, le⟩ := h1.2.2.1 s₀ _ _ _ _ x₀ p₀ P₀ (dq 0) d₀ e₀ (by simpa using oq 0)
  have n₀ := (h1.1 _ s₀ r d₀).2 hr
  have dE : ∀ {W : Fn 𝕜 (m + d + 1)} {w : Fn 𝕜 m}, Tow C true _ M W → Tow C false _ M' w →
      Differentiable ℂ (PaddedIntegralContinuation L i₀ T Φ d M M' W w 0) := fun a b => (Ct_psiA_aq_EE hF hG hE hT a b 0).1
  have tr1 : ∀ {W : Fn 𝕜 (m + d + 1)}, Tow C true _ M W → ∀ x, Tow C true _ M (rt x W) := fun a => (hT 𝕜 C L _ _ _ _ a).2.2.1
  have tr2 : ∀ {w : Fn 𝕜 m}, Tow C false _ M' w → ∀ x, Tow C false _ M' (rt x w) := fun a => (hT 𝕜 C L _ _ _ _ a).2.2.1
  refine ⟨T, Φ, e, TowerSumPairFamilies L hT hP true p e he pf tV, fun W x => co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt x W) (v 0) 0),
    ⟨he, fun φ hφ => ⟨hφ.1, ?_⟩, fun φ hφ φ' hφ' c x => ?_, ⟨(f, V), ⟨pf, tV⟩, by simpa only [rightTranslate_one₁₅] using n₀⟩, fun D hD D0 => ?_⟩, ?_⟩
  · simpa only [Function.comp_def, rightTranslate_one₁₅] using (co2 (L := L) (i₀ := i₀) (T := T) (Φ := Φ) h2 hF hG hE hT hφ.2 tv r s₀).comp
      (Continuous.prodMk_right (1 : G 𝕜 m))
  · rw [rt_add_smul, EE_add_smul_left hF hG hE hT (tr1 hφ.2 x) (tr1 hφ'.2 x) tv]
    exact h1.2.1 _ _ c s₀ r (dE (tr1 hφ.2 x) tv) (dE (tr1 hφ'.2 x) tv)
  · obtain ⟨f₁, V₁, a, b, c⟩ := hN 𝕜 C L true _ p e D he hD D0
    exact ⟨(f₁, V₁), ⟨a, b⟩, c⟩
  rintro _ ⟨φ, hφ, κ, kc, ks, n₁, rfl⟩
  have c2 := fun {w : Fn 𝕜 m} (b : Tow C false _ M' w) => co2 (L := L) (i₀ := i₀) (T := T) (Φ := Φ) h2 hF hG hE hT hφ.2 b r s₀
  have ii : ∀ {w : Fn 𝕜 m} (b : Tow C false _ M' w) y,
      Integrable (fun x => κ x * co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt x (φ.2 0)) (rt y w) 0)) (μG 𝕜 _) := fun b y =>
    (kc.mul ((c2 b).comp (Continuous.prodMk_right y))).integrable_of_hasCompactSupport ks.mul_right
  refine ⟨e', TowerSumPairFamilies L hT hP false p' e' he' pf' tv,
    fun w y => ∫ x, κ x * co r s₀ (PaddedIntegralContinuation L i₀ T Φ d M M' (rt x (φ.2 0)) (rt y w) 0) ∂μG 𝕜 _,
    ⟨he', fun ψ hψ => ⟨hψ.1, cont_int _ kc ks (c2 hψ.2)⟩, fun ψ hψ ψ' hψ' c y => ?_,
      ⟨(f', v), ⟨pf', tv⟩, by simpa only [rightTranslate_one₁₅] using n₁⟩, fun D hD D0 => ?_⟩, ?_⟩
  · rw [← integral_const_mul, ← integral_add (ii hψ.2 y) ((ii hψ'.2 y).const_mul c)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [rt_add_smul]
    rw [EE_add_smul_right hF hG hE hT (tr1 hφ.2 x) (tr2 hψ.2 y) (tr2 hψ'.2 y),
      h1.2.1 _ _ c s₀ r (dE (tr1 hφ.2 x) (tr2 hψ.2 y)) (dE (tr1 hφ.2 x) (tr2 hψ'.2 y))]
    ring
  · obtain ⟨f₁, V₁, a, b, c⟩ := hN 𝕜 C L false _ p' e' D he' hD D0
    exact ⟨(f₁, V₁), ⟨a, b⟩, c⟩
  rintro _ ⟨ψ, hψ, κ', kc', ks', n₂, rfl⟩
  obtain ⟨w1, w2, E, ct, dh, h0⟩ := dbl (L := L) (i₀ := i₀) (T := T) (Φ := Φ) h2 hF hG hE hT hφ.2 hψ.2 kc ks kc' ks' r s₀
  refine ⟨w1, w2, _, dh, by rw [h0]; exact n₂, fun τ hτ => ?_⟩
  obtain ⟨dd, x, ee⟩ := ct τ
  obtain ⟨q, l, o⟩ := (h1.1 _ s₀ r dd).1 hτ
  exact ⟨x, _, _, p₀, q, dq τ, dd, ee, oq τ, o, by omega⟩
end FontaineMazurTheory.Z.Q
theorem FontaineMazurTheory.Z.uniformLocalImplication_holds : FontaineMazurTheory.Z.UniformLocalImplication := FontaineMazurTheory.Z.Q.uniformLocalImplication_proof
