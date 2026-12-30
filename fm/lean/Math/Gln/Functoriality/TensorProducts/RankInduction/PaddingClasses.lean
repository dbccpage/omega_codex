import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.T
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜}
def godementPadding (C : CF 𝕜) (b : Bool) (q : ℕ → PP C) {m : ℕ} (w : Fn 𝕜 m) (Φ : ∀ j, (Fin j → Fin (j + 1) → 𝕜) → ℂ) : ∀ d, Fn 𝕜 (m + d)
  | 0 => w
  | d + 1 => God b (C.ch (q d).1 (q d).2) (godementPadding C b q w Φ d) (Φ (m + d))
theorem characterPadding_eq (q : ℕ → PP C) {m : ℕ} (w : Fn 𝕜 m) (Φ : ∀ j, (Fin j → Fin (j + 1) → 𝕜) → ℂ) :
    ∀ d, characterPadding C q w Φ d = godementPadding C false q w Φ d
  | 0 => rfl
  | d + 1 => by simp only [characterPadding, godementPadding, characterPadding_eq q w Φ d]
theorem godementPadding_congr (b : Bool) (q : ℕ → PP C) {m : ℕ} (w : Fn 𝕜 m) {Φ Φ' : ∀ j, (Fin j → Fin (j + 1) → 𝕜) → ℂ} :
    ∀ d, (∀ j < m + d, Φ j = Φ' j) → godementPadding C b q w Φ d = godementPadding C b q w Φ' d
  | 0, _ => rfl
  | d + 1, h => by
    simp only [godementPadding]
    rw [godementPadding_congr b q w d fun j hj => h j (by omega), h (m + d) (by omega)]
def paddingCharacters (q : ℕ → PP C) (d : ℕ) : Multiset (PP C) := ((List.range d).map q : List (PP C))
theorem paddingCharacters_succ (q : ℕ → PP C) (d : ℕ) : paddingCharacters q (d + 1) = q d ::ₘ paddingCharacters q d := by
  simp only [paddingCharacters, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [← Multiset.coe_add, add_comm, Multiset.coe_add]; rfl
theorem tower_godementPadding {b : Bool} {q : ℕ → PP C} {m : ℕ} {M : Multiset (PP C)} {w : Fn 𝕜 m} (hw : Tow C b m M w) (Φ : Tw 𝕜) :
    ∀ d, Tow C b (m + d) (paddingCharacters q d + M) (godementPadding C b q w (fun j => Φ j) d)
  | 0 => by
    have e : paddingCharacters q 0 = 0 := by simp [paddingCharacters]
    rw [e, zero_add]; exact hw
  | d + 1 => by
    rw [paddingCharacters_succ, Multiset.cons_add]
    exact Tow.cons (q d) (Φ (m + d)) (tower_godementPadding hw Φ d)
theorem cl_len {b : Bool} {n : ℕ} {ℓ : List (PP C)} {W : Fn 𝕜 n} (h : IsTowerPairFamilyValue C b n ℓ W) : n = ℓ.length := by
  obtain ⟨-, p, d, f, V, hp, -⟩ := h
  rw [← hp, List.length_ofFn]
theorem cl_nil (L : LF C) (hP : PairFamilyClosureProperties) (b : Bool) : IsTowerPairFamilyValue C b 0 [] (fun _ => (1 : ℂ)) :=
  ⟨Tow.nil 1, Fin.elim0, Fin.elim0, fun _ _ => 1, fun _ _ => 1, rfl, fun a => a.elim0,
    (hP 𝕜 C L b).1 Fin.elim0 Fin.elim0, rfl⟩
theorem fin_cons_anti {n : ℕ} {d : Fin n → ℝ} (hd : StrictAnti d) {d₀ : ℝ} (h : ∀ a, d a < d₀) :
    StrictAnti (Fin.cons d₀ d : Fin (n + 1) → ℝ) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b => simpa using h b
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b => simpa using hd (Fin.succ_lt_succ_iff.1 hab)
theorem cl_cons (L : LF C) (hP : PairFamilyClosureProperties) {b : Bool} {n : ℕ} {ℓ : List (PP C)} {W : Fn 𝕜 n} (h : IsTowerPairFamilyValue C b n ℓ W) (p₀ : PP C)
    {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} (hΦ : HasFullRankSupport Φ) : IsTowerPairFamilyValue C b (n + 1) (p₀ :: ℓ) (God b (C.ch p₀.1 p₀.2) W Φ) := by
  obtain ⟨hT, p, d, f, V, hp, hd, hPF, hV⟩ := h
  have hlt : ∀ a, d a < 1 + ∑ a, |d a| := fun a => by
    have h1 : |d a| ≤ ∑ a, |d a| := Finset.single_le_sum (f := fun a => |d a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self (d a)
    linarith
  refine ⟨Tow.cons p₀ Φ hT, Fin.cons p₀ p, Fin.cons (1 + ∑ a, |d a|) d,
    fun τ => GodementSection (C.ch p₀.1 (p₀.2 + τ * ((1 + ∑ a, |d a| : ℝ) : ℂ))) (f τ) Φ,
    fun τ => God b (C.ch p₀.1 (p₀.2 + τ * ((1 + ∑ a, |d a| : ℝ) : ℂ))) (V τ) Φ, ?_, fin_cons_anti hd hlt,
    ((hP 𝕜 C L b).2 n p d f V hd hPF).1 p₀ _ Φ hΦ hlt, ?_⟩
  · rw [List.ofFn_succ, ← hp]; simp
  · simp only [zero_mul, add_zero, hV]
theorem ofFn_rev_map {α β : Type} {n : ℕ} (p : Fin n → α) (g : α → β) :
    List.ofFn (fun a => g (p a.rev)) = (List.ofFn p).reverse.map g := by
  simp [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map, Function.comp_def]
theorem Cl_not_til (L : LF C) (hT : TowerClosure₂) (hP : PairFamilyClosureProperties) {b : Bool} {n : ℕ} {ℓ : List (PP C)} {W : Fn 𝕜 n} (h : IsTowerPairFamilyValue C b n ℓ W) :
    IsTowerPairFamilyValue C (!b) n (ℓ.reverse.map L.du) (contragredientWhittaker W) := by
  obtain ⟨hT0, p, d, f, V, hp, hd, hPF, hV⟩ := h
  refine ⟨?_, fun a => L.du (p a.rev), fun a => -d a.rev, _, _, by rw [ofFn_rev_map, hp], ?_,
    ((hP 𝕜 C L b).2 n p d f V hd hPF).2.1, by simp [hV]⟩
  · have := (hT 𝕜 C L b n _ W hT0).2.2.2.1
    rw [Multiset.map_coe, ← Multiset.coe_reverse] at this
    rwa [List.map_reverse]
  · intro a c hac
    have := hd (Fin.rev_lt_rev.2 hac)
    simp only; linarith
theorem psiB_comm {n : ℕ} (s : ℂ) (W w : Fn 𝕜 n) (Θ : (Fin n → 𝕜) → ℂ) : EqualRankRankinSelbergIntegral s W w Θ = EqualRankRankinSelbergIntegral s w W Θ := by
  unfold EqualRankRankinSelbergIntegral; congr 1; funext h; ring
theorem pairHasPoleOrder_symm {s₀ : ℂ} {t : ℤ} {n m : ℕ} {W : Fn 𝕜 n} {w : Fn 𝕜 m} (h : PairHasPoleOrder s₀ t W w) : PairHasPoleOrder s₀ t w W := by
  cases h with
  | a W w h => exact PairHasPoleOrder.a' w W h
  | b W w Θ h =>
    have e : (fun s => EqualRankRankinSelbergIntegral s w W Θ) = fun s => EqualRankRankinSelbergIntegral s W w Θ := funext fun s => psiB_comm s w W Θ
    exact PairHasPoleOrder.b w W Θ (by rw [e]; exact h)
  | a' W w h => exact PairHasPoleOrder.a w W h
theorem pol_mono {s₀ : ℂ} {t t' : ℤ} {Z : ℂ → ℂ} (h : Pol s₀ t Z) (ht : t' ≤ t) : Pol s₀ t' Z := by
  obtain ⟨x, a, E, p, q, ha, hE, e, h1, h2, h3⟩ := h
  exact ⟨x, a, E, p, q, ha, hE, e, h1, h2, by linarith⟩
theorem pairHasPoleOrder_of_le {s₀ : ℂ} {t t' : ℤ} {n m : ℕ} {W : Fn 𝕜 n} {w : Fn 𝕜 m} (h : PairHasPoleOrder s₀ t W w) (ht : t' ≤ t) : PairHasPoleOrder s₀ t' W w := by
  cases h with
  | a W w h => exact PairHasPoleOrder.a W w (pol_mono h ht)
  | b W w Θ h => exact PairHasPoleOrder.b W w Θ (pol_mono h ht)
  | a' W w h => exact PairHasPoleOrder.a' W w (pol_mono h ht)
theorem pole_psiA_of_pairHasPoleOrder {s₀ : ℂ} {t : ℤ} {k : ℕ} {W : Fn 𝕜 (k + 1)} {w : Fn 𝕜 k} (h : PairHasPoleOrder s₀ t W w) : Pol s₀ t (AdjacentRankRankinSelbergIntegral · W w) := by
  cases h with
  | a W w h => exact h
theorem nu0 : νS 𝕜 0 univ = 1 := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 0)
  have c : ∀ t : G 𝕜 0, t = 1 := fun t => Units.ext (Subsingleton.elim _ _)
  have m : Measurable fun p : (Fin 0 → ℝ) × MaximalCompactGL 𝕜 0 => (dg p.1 : G 𝕜 0) * p.2.1 := by
    have : (fun p : (Fin 0 → ℝ) × MaximalCompactGL 𝕜 0 => (dg p.1 : G 𝕜 0) * p.2.1) = fun _ => 1 := funext fun p => c _
    rw [this]; exact measurable_const
  unfold νS
  rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := hm (MaximalCompactGL 𝕜 0)), mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp [volume_pi]
def schwartzOneRankZero : SchwartzMap (Fin 0 → 𝕜) ℂ where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k n := ⟨1, fun x => by
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero, norm_zero, norm_one, mul_one]
      exact pow_le_one₀ le_rfl zero_le_one
    · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]⟩
theorem schwartzOneRankZero_apply (x : Fin 0 → 𝕜) : schwartzOneRankZero (𝕜 := 𝕜) x = 1 := rfl
theorem psiB_rank_zero (s : ℂ) : EqualRankRankinSelbergIntegral s (fun _ : G 𝕜 0 => (1 : ℂ)) (fun _ => 1) (schwartzOneRankZero (𝕜 := 𝕜)) = 1 := by
  have c : ∀ t : G 𝕜 0, t = 1 := fun t => Units.ext (Subsingleton.elim _ _)
  have hp : IsProbabilityMeasure (νS 𝕜 0) := ⟨nu0⟩
  have e : (fun h : G 𝕜 0 => (1 : ℂ) * 1 * (schwartzOneRankZero (𝕜 := 𝕜)) (lr h) * ab (dt h) s) = fun _ => 1 := funext fun h => by
    rw [c h, schwartzOneRankZero_apply]; simp [dt, ab]
  unfold EqualRankRankinSelbergIntegral; rw [e]; simp
theorem pol_const (s₀ : ℂ) {Z : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hZ : ∀ s, Z s = c) : Pol s₀ 0 Z :=
  ⟨0, fun _ => 1, fun _ => c, 0, 0, differentiable_const _, differentiable_const _, fun s _ => by rw [hZ, mul_one],
    by rw [Nat.cast_zero]; exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero),
    by rw [Nat.cast_zero]; exact analyticOrderAt_eq_zero.2 (Or.inr hc), by simp⟩
theorem pairHasPoleOrder_rank_zero (s₀ : ℂ) : PairHasPoleOrder s₀ 0 (fun _ : G 𝕜 0 => (1 : ℂ)) (fun _ : G 𝕜 0 => (1 : ℂ)) :=
  PairHasPoleOrder.b _ _ schwartzOneRankZero (pol_const s₀ one_ne_zero fun s => psiB_rank_zero s)
end FontaineMazurTheory.Z.T
