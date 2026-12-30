import Gln.Functoriality.TensorProducts.LocalTheorem.EqualRanks
import Gln.Functoriality.TensorProducts.Statements.FunctionalEquationConstant
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Q
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
open CyclicBaseChange.I.ComplexArchimedeanExponents (id_two id_ent)
variable {𝕜 : Type} [RCLike 𝕜] {n m d : ℕ} {C : CF 𝕜} {Y : Type} [TopologicalSpace Y]
instance muH : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
theorem cont_int {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [FirstCountableTopology Y] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] {κ : X → ℂ} (kc : Continuous κ)
    (ks : HasCompactSupport κ) {F : Y → X → ℂ} (hF : Continuous (Function.uncurry F)) : Continuous fun y => ∫ x, κ x * F y x ∂ν := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨S, hS, hn⟩ := exists_compact_mem_nhds y₀
  obtain ⟨B, hB⟩ := (hS.prod ks.isCompact).exists_bound_of_continuousOn hF.continuousOn
  refine continuousAt_of_dominated (bound := fun x => ‖κ x‖ * B)
    (.of_forall fun y => (kc.mul (hF.comp (Continuous.prodMk_right y))).aestronglyMeasurable) ?_
    ((kc.integrable_of_hasCompactSupport ks).norm.mul_const B)
    (.of_forall fun x => (continuous_const.mul (hF.comp (Continuous.prodMk_left x))).continuousAt)
  filter_upwards [hn] with y hy
  refine .of_forall fun x => ?_
  by_cases h0 : κ x = 0
  · simp [h0]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (y, x) ⟨hy, subset_tsupport _ h0⟩) (norm_nonneg _)
theorem hol_par {X : Type} [MeasurableSpace X] (ν : Measure X) {U : Set ℂ} (hU : IsOpen U) {P : ℂ → X → ℂ} (Pm : ∀ τ, Measurable (P τ))
    (Pd : ∀ h, DifferentiableOn ℂ (P · h) U) {M : X → ℝ} (iM : Integrable M ν) (bM : ∀ τ ∈ U, ∀ h, ‖P τ h‖ ≤ M h) :
    DifferentiableOn ℂ (fun τ => ∫ h, P τ h ∂ν) U := by
  have := UnitaryWhittaker.ArchimedeanZetaAssembly.mellin_differentiableOn_parameter (ν := ν) (ad := fun _ => 1) (x := 0) (s := 1) (fun _ => one_pos) measurable_const hU
    (fun a b _ _ => ⟨M, by simpa using iM, by simpa using iM, bM⟩) Pm Pd (by simp)
  simpa [UnitaryWhittaker.ArchimedeanZetaAssembly.MellinIntegral₂] using this
theorem normalisingProduct_add_right (L : LF C) (M M' N : Multiset (PP C)) (s : ℂ) : L.aa M (M' + N) s = L.aa M M' s * L.aa M N s := by
  simp only [LF.aa, Multiset.map_add, Multiset.prod_add, Multiset.prod_map_mul]
def IsEntireContinuation (Z a E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∃ x : ℝ, ∀ s : ℂ, x < s.re → E s = Z s * a s
theorem IsEntireContinuation.uniq {Z a E E' : ℂ → ℂ} (h : IsEntireContinuation Z a E) (h' : IsEntireContinuation Z a E') : E = E' := by
  obtain ⟨d, x, e⟩ := h
  obtain ⟨d', x', e'⟩ := h'
  exact id_ent d d' (a := max x x') fun s hs => by rw [e s ((le_max_left _ _).trans_lt hs), e' s ((le_max_right _ _).trans_lt hs)]
theorem far_int {b b' α α'} {W : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (a0 : 0 ≤ α) (a0' : 0 ≤ α') (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) :
    ∃ x : ℝ, ∀ s : ℂ, x < s.re → Integrable (fun h => W (em h) * w h * ab (dt h) (s - 1 / 2)) (νS 𝕜 n) := by
  have D := dmA (fam_const (Y := Unit) a0 hW) (fam_const a0' hw)
  obtain ⟨x, -, H⟩ := D.maj (1 / 2) (isCompact_singleton (x := ()))
  refine ⟨x, fun s hs => ?_⟩
  obtain ⟨M, iM, bM⟩ := H s.re s.re hs le_rfl
  have := iM.mono' (D.c2 (1 / 2) () s).measurable.aestronglyMeasurable (.of_forall (bM () rfl s le_rfl le_rfl))
  simpa using this
section
variable (L : LF C) (i₀ : C.I) (T : ℝ) (Φ : Tw 𝕜) (d : ℕ) (M M' : Multiset (PP C))
abbrev pd (τ : ℂ) (w : Fn 𝕜 m) : Fn 𝕜 (m + d) := characterPadding C (qT i₀ T τ) w (fun j => Φ j) d
def PaddedCharacters (τ : ℂ) : Multiset (PP C) := M' + (Multiset.range d).map (qT i₀ T τ)
def aq (τ : ℂ) : ℂ → ℂ := L.aa M (PaddedCharacters i₀ T d M' τ)
def PaddedIntegralContinuation (W : Fn 𝕜 (m + d + 1)) (w : Fn 𝕜 m) (τ : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsEntireContinuation (AdjacentRankRankinSelbergIntegral · W (pd i₀ T Φ d τ w)) (aq L i₀ T d M M' τ))
variable {L i₀ T Φ d M M'}
theorem paddedIntegralContinuation_eq {W : Fn 𝕜 (m + d + 1)} {w : Fn 𝕜 m} {τ E} (h : IsEntireContinuation (AdjacentRankRankinSelbergIntegral · W (pd i₀ T Φ d τ w)) (aq L i₀ T d M M' τ) E) :
    PaddedIntegralContinuation L i₀ T Φ d M M' W w τ = E := (Classical.epsilon_spec ⟨E, h⟩).uniq h
theorem tow_pad {w : Fn 𝕜 m} (h : Tow C false m M' w) (τ : ℂ) : ∀ d, Tow C false (m + d) (PaddedCharacters i₀ T d M' τ) (pd i₀ T Φ d τ w)
  | 0 => by simpa [PaddedCharacters, characterPadding] using h
  | d + 1 => by
    have := Tow.cons (qT i₀ T τ d) (Φ (m + d)) (tow_pad h τ d)
    have e : PaddedCharacters i₀ T (d + 1) M' τ = qT i₀ T τ d ::ₘ PaddedCharacters i₀ T d M' τ := by
      simp only [PaddedCharacters, Multiset.range_succ, Multiset.map_cons, Multiset.add_cons]
    rw [e]; exact this
theorem isExponentialTypeFamily_padded {τ : Y → ℂ} (hτ : Continuous τ) : IsExponentialTypeFamily (fun y => aq L i₀ T d M M' (τ y)) ∧ IsExponentialTypeFamily fun y => L.bb M (PaddedCharacters i₀ T d M' (τ y)) := by
  have := GF_aa_and_GF_bb (Y := Y) L M (M'.map Sum.inl + (Multiset.range d).map Sum.inr) (Sum.elim (fun p => p.1) fun _ => i₀)
    (u := Sum.elim (fun p _ => p.2) fun j y => (qT i₀ T (τ y) j).2) (fun j => by
      cases j with
      | inl p => exact continuous_const
      | inr j => exact continuous_const.add (hτ.mul continuous_const))
  have e : ∀ y, (M'.map Sum.inl + (Multiset.range d).map Sum.inr).map (fun j : PP C ⊕ ℕ => ((Sum.elim (fun p : PP C => p.1) fun _ => i₀) j,
      (Sum.elim (fun (p : PP C) (_ : Y) => p.2) fun j y => (qT i₀ T (τ y) j).2) j y)) = PaddedCharacters i₀ T d M' (τ y) := fun y => by
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr, PaddedCharacters, Prod.mk.eta, Multiset.map_id']
    rfl
  simp only [e] at this
  exact this
variable (hF : FamilyClosure) [LocallyCompactSpace Y] [FirstCountableTopology Y]
include hF
theorem fam_pad {v : Y → Fn 𝕜 m} (hv : Fam false v) {τ : Y → ℂ} (hτ : Continuous τ) : ∀ d, Fam false fun y => pd i₀ T Φ d (τ y) (v y)
  | 0 => hv
  | d + 1 => (hF 𝕜 C _ false Y _ (fam_pad hv hτ d)).1 i₀ (fun y => (qT i₀ T (τ y) d).2) (Φ (m + d))
      (continuous_const.add (hτ.mul continuous_const))
omit [LocallyCompactSpace Y] [FirstCountableTopology Y] in
theorem hol_pad {w : Fn 𝕜 m} {α} (a0 : 0 ≤ α) (hw : WhittakerWithSharpGauge false α w) : ∀ d g, Differentiable ℂ fun τ => pd i₀ T Φ d τ w g
  | 0, g => differentiable_const _
  | d + 1, g => (hF 𝕜 C _ false ℂ _ (fam_pad hF (fam_const a0 hw) continuous_id d)).2.2.2.1 i₀ (Φ (m + d)) id
      (fun τ => (qT i₀ T τ d).2) continuous_id (by simp only [qT]; fun_prop) (hol_pad a0 hw d) g
theorem avg_pad [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {κ : Y → ℂ} (kc : Continuous κ) (ks : HasCompactSupport κ) {v : Y → Fn 𝕜 m} (hv : Fam false v) (τ : ℂ) :
    ∀ d, pd i₀ T Φ d τ (fun g => ∫ y, κ y * v y g ∂ν) = fun g => ∫ y, κ y * pd i₀ T Φ d τ (v y) g ∂ν
  | 0 => rfl
  | d + 1 => funext fun g => by
    have := ((hF 𝕜 C _ false Y _ (fam_pad (i₀ := i₀) (T := T) (Φ := Φ) hF hv (continuous_const (y := τ)) d)).2.2.2.2 ν κ kc ks).2
      i₀ (qT i₀ T τ d).2 (Φ (m + d)) g
    rw [← avg_pad ν kc ks hv τ d] at this
    exact this
variable (hG : ContinuationParameterContinuity) (hE : TowerFunctionalEquationUniform)
include hG hE
theorem paddedIntegralContinuation_family {V : Y → Fn 𝕜 (m + d + 1)} {v : Y → Fn 𝕜 m} {τ : Y → ℂ} (hV : Fam true V) (hv : Fam false v) (hτ : Continuous τ)
    (tV : ∀ y, Tow C true _ M (V y)) (tv : ∀ y, Tow C false _ M' (v y)) :
    Continuous (Function.uncurry fun y => PaddedIntegralContinuation L i₀ T Φ d M M' (V y) (v y) (τ y)) ∧
      (∀ y, Differentiable ℂ (PaddedIntegralContinuation L i₀ T Φ d M M' (V y) (v y) (τ y))) ∧ ∀ S, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re →
        PaddedIntegralContinuation L i₀ T Φ d M M' (V y) (v y) (τ y) s = AdjacentRankRankinSelbergIntegral s (V y) (pd i₀ T Φ d (τ y) (v y)) * aq L i₀ T d M M' (τ y) s := by
  obtain ⟨κ, H⟩ := hE 𝕜 C L (m + d) (M.map Prod.fst) ((PaddedCharacters i₀ T d M' 0).map Prod.fst)
  have e0 : ∀ z : ℂ, (PaddedCharacters i₀ T d M' z).map Prod.fst = (PaddedCharacters i₀ T d M' 0).map Prod.fst := fun z => by
    simp [PaddedCharacters, Multiset.map_add, Multiset.map_map, Function.comp_def, qT]
  choose x E hE' using fun y => H M _ rfl (e0 (τ y)) _ _ (tV y) (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) (tv y) (τ y) d)
  have f2 := fam_pad (i₀ := i₀) (T := T) (Φ := Φ) hF hv hτ d
  have := continuous_continuation_family hG (zfA hV f2) (zfA (hF 𝕜 C _ _ Y V hV).2.2.1 (hF 𝕜 C _ _ Y _ f2).2.2.1) (isExponentialTypeFamily_padded (L := L) (M := M) hτ).1
    ((isExponentialTypeFamily_padded hτ).2.cm κ) fun y => ⟨x y, hE' y⟩
  have e : ∀ y, PaddedIntegralContinuation L i₀ T Φ d M M' (V y) (v y) (τ y) = E y := fun y => paddedIntegralContinuation_eq ⟨(hE' y).1, x y, fun s hs => ((hE' y).2.1 s).1 hs⟩
  simp only [e]
  exact ⟨this.1, fun y => (hE' y).1, this.2⟩
variable (hT : TowerClosure₂)
include hT
omit [LocallyCompactSpace Y] [FirstCountableTopology Y] in
theorem Ct_psiA_aq_EE {W : Fn 𝕜 (m + d + 1)} {w : Fn 𝕜 m} (tW : Tow C true _ M W) (tw : Tow C false _ M' w) (τ : ℂ) :
    IsEntireContinuation (AdjacentRankRankinSelbergIntegral · W (pd i₀ T Φ d τ w)) (aq L i₀ T d M M' τ) (PaddedIntegralContinuation L i₀ T Φ d M M' W w τ) := by
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨α', a0', ww⟩ := exists_whittaker_of_tower L hT tw
  obtain ⟨-, h2, h3⟩ := paddedIntegralContinuation_family (L := L) (i₀ := i₀) (T := T) (Φ := Φ) (Y := Unit) hF hG hE (fam_const a0 wW) (fam_const a0' ww)
    (continuous_const (y := τ)) (fun _ => tW) fun _ => tw
  obtain ⟨x, hx⟩ := h3 {()} isCompact_singleton
  exact ⟨h2 (), x, hx () rfl⟩
omit [LocallyCompactSpace Y] [FirstCountableTopology Y] in
theorem EE_add_smul_left {W W' : Fn 𝕜 (m + d + 1)} {w : Fn 𝕜 m} (tW : Tow C true _ M W) (tW' : Tow C true _ M W') (tw : Tow C false _ M' w) (τ c : ℂ) :
    PaddedIntegralContinuation L i₀ T Φ d M M' (W + c • W') w τ = fun s => PaddedIntegralContinuation L i₀ T Φ d M M' W w τ s + c * PaddedIntegralContinuation L i₀ T Φ d M M' W' w τ s := by
  obtain ⟨d1, x1, e1⟩ := Ct_psiA_aq_EE (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw τ
  obtain ⟨d2, x2, e2⟩ := Ct_psiA_aq_EE (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW' tw τ
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨α', a0', wW'⟩ := exists_whittaker_of_tower L hT tW'
  obtain ⟨β, b0, ww⟩ := exists_whittaker_of_tower L hT (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) tw τ d)
  obtain ⟨x3, i1⟩ := far_int a0 b0 wW ww
  obtain ⟨x4, i2⟩ := far_int a0' b0 wW' ww
  refine paddedIntegralContinuation_eq ⟨d1.add (d2.const_mul c), max (max x1 x2) (max x3 x4), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  have : AdjacentRankRankinSelbergIntegral s (W + c • W') (pd i₀ T Φ d τ w) = AdjacentRankRankinSelbergIntegral s W (pd i₀ T Φ d τ w) + c * AdjacentRankRankinSelbergIntegral s W' (pd i₀ T Φ d τ w) := by
    simp only [AdjacentRankRankinSelbergIntegral]
    rw [← integral_const_mul, ← integral_add (i1 s hs.2.1) ((i2 s hs.2.2).const_mul c)]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [this, e1 s hs.1.1, e2 s hs.1.2]; ring
omit [LocallyCompactSpace Y] [FirstCountableTopology Y] hG hE in
theorem pad_lin (L : LF C) {w w' : Fn 𝕜 m} (tw : Tow C false _ M' w) (tw' : Tow C false _ M' w') (τ c : ℂ) :
    ∀ d, pd i₀ T Φ d τ (w + c • w') = pd i₀ T Φ d τ w + c • pd i₀ T Φ d τ w'
  | 0 => rfl
  | d + 1 => by
    obtain ⟨α, a0, h⟩ := exists_whittaker_of_tower L hT (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) tw τ d)
    obtain ⟨α', a0', h'⟩ := exists_whittaker_of_tower L hT (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) tw' τ d)
    have i1 := GaugeTorusIntegral.I_int iwasawaMeasureFormula_holds (GaugeTorusIntegral.XC_ch_re C i₀ (qT i₀ T τ d).2) h (Φ (m + d))
    have i2 := GaugeTorusIntegral.I_int iwasawaMeasureFormula_holds (GaugeTorusIntegral.XC_ch_re C i₀ (qT i₀ T τ d).2) h' (Φ (m + d))
    funext g
    show God false (C.ch i₀ (qT i₀ T τ d).2) (pd i₀ T Φ d τ (w + c • w')) (Φ (m + d)) g =
      God false (C.ch i₀ (qT i₀ T τ d).2) (pd i₀ T Φ d τ w) (Φ (m + d)) g +
        c * God false (C.ch i₀ (qT i₀ T τ d).2) (pd i₀ T Φ d τ w') (Φ (m + d)) g
    rw [pad_lin L tw tw' τ c d, GaugeTorusIntegral.godement_eq_integral, GaugeTorusIntegral.godement_eq_integral, GaugeTorusIntegral.godement_eq_integral, mul_left_comm c, ← mul_add, ← integral_const_mul c,
      ← integral_add (i1 g) ((i2 g).const_mul c)]
    congr 1
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [GaugeTorusIntegral.I, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [LocallyCompactSpace Y] [FirstCountableTopology Y] in
theorem EE_add_smul_right {W : Fn 𝕜 (m + d + 1)} {w w' : Fn 𝕜 m} (tW : Tow C true _ M W) (tw : Tow C false _ M' w) (tw' : Tow C false _ M' w') (τ c : ℂ) :
    PaddedIntegralContinuation L i₀ T Φ d M M' W (w + c • w') τ = fun s => PaddedIntegralContinuation L i₀ T Φ d M M' W w τ s + c * PaddedIntegralContinuation L i₀ T Φ d M M' W w' τ s := by
  obtain ⟨d1, x1, e1⟩ := Ct_psiA_aq_EE (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw τ
  obtain ⟨d2, x2, e2⟩ := Ct_psiA_aq_EE (L := L) (i₀ := i₀) (T := T) (Φ := Φ) hF hG hE hT tW tw' τ
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨β, b0, ww⟩ := exists_whittaker_of_tower L hT (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) tw τ d)
  obtain ⟨β', b0', ww'⟩ := exists_whittaker_of_tower L hT (tow_pad (i₀ := i₀) (T := T) (Φ := Φ) tw' τ d)
  obtain ⟨x3, i1⟩ := far_int a0 b0 wW ww
  obtain ⟨x4, i2⟩ := far_int a0 b0' wW ww'
  refine paddedIntegralContinuation_eq ⟨d1.add (d2.const_mul c), max (max x1 x2) (max x3 x4), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  have : AdjacentRankRankinSelbergIntegral s W (pd i₀ T Φ d τ (w + c • w')) = AdjacentRankRankinSelbergIntegral s W (pd i₀ T Φ d τ w) + c * AdjacentRankRankinSelbergIntegral s W (pd i₀ T Φ d τ w') := by
    simp only [AdjacentRankRankinSelbergIntegral, pad_lin hF hT L tw tw' τ c d]
    rw [← integral_const_mul, ← integral_add (i1 s hs.2.1) ((i2 s hs.2.2).const_mul c)]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [this, e1 s hs.1.1, e2 s hs.1.2]; ring
end
end FontaineMazurTheory.Z.Q
