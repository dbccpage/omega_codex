import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
namespace TowerClosure₃
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} {n : ℕ} {b : Bool} {α : ℝ}
theorem whittaker_add₃ {W W' : Fn 𝕜 n} (h : WhittakerWithSharpGauge b α W) (h' : WhittakerWithSharpGauge b α W') : WhittakerWithSharpGauge b α (W + W') :=
  ⟨h.cont.add h'.cont, fun u hu g => by
    show W _ + W' _ = _ * (W g + W' g)
    rw [h.ne u hu, h'.ne u hu]; ring, fun ε hε N => by
    obtain ⟨c, hc⟩ := h.bd ε hε N
    obtain ⟨c', hc'⟩ := h'.bd ε hε N
    exact ⟨c + c', fun g => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hc g) (hc' g))⟩⟩
theorem whittaker_smul₂ (a : ℂ) {W : Fn 𝕜 n} (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge b α (a • W) :=
  ⟨continuous_const.mul h.cont, fun u hu g => by
    show a * W _ = _ * (a * W g)
    rw [h.ne u hu]; ring, fun ε hε N => by
    obtain ⟨c, hc⟩ := h.bd ε hε N
    exact ⟨‖a‖ * c, fun g => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc g) (norm_nonneg _)⟩⟩
theorem whittaker_zero₂ : WhittakerWithSharpGauge b α (0 : Fn 𝕜 n) :=
  ⟨continuous_const, fun u hu g => by simp, fun ε hε N => ⟨0, fun g => by simp⟩⟩
theorem gg_rank_zero (β : ℝ) (N : ℕ) (g : G 𝕜 0) : gg β N g = 1 := by
  unfold gg
  rw [Finset.prod_eq_one (fun a _ => a.elim0), Finset.prod_eq_one (fun p _ => p.1.1.elim0), one_mul]
theorem whittaker_const (c : ℂ) : WhittakerWithSharpGauge b α (fun _ : G 𝕜 0 => c) :=
  ⟨continuous_const, fun u hu g => by simp [SymplecticTransfer.supA, ps], fun ε hε N => ⟨‖c‖, fun g => by rw [gg_rank_zero, mul_one]⟩⟩
theorem godement_smul (χ : 𝕜 → ℂ) (c : ℂ) (W : Fn 𝕜 n) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) :
    God b χ (c • W) Φ = c • God b χ W Φ := by
  funext g
  simp only [God, Pi.smul_apply, smul_eq_mul]
  rw [show (fun h => (∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * (c * W h⁻¹) * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) =
    fun h => c * ((∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) from funext fun h => by ring,
    integral_const_mul]
  ring
theorem godement_zero (χ : 𝕜 → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) : God b χ (0 : Fn 𝕜 n) Φ = 0 := by
  have := godement_smul (b := b) χ 0 (0 : Fn 𝕜 n) Φ
  simpa using this
theorem godement_add_of_character {χ : 𝕜 → ℂ} {ν : ℝ} {W W' : Fn 𝕜 n} (hχ : ArchimedeanWhittakerTheory.GaugeTorusIntegral.IsQuasiCharacterOfExponent χ ν) (a : WhittakerWithSharpGauge b α W) (a' : WhittakerWithSharpGauge b α W')
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : God b χ (W + W') Φ = God b χ W Φ + God b χ W' Φ := by
  funext g
  obtain ⟨c, -, hc⟩ := ArchimedeanWhittakerTheory.GaugeTorusIntegral.godement_integral_unfolding iwasawaMeasureFormula_holds 𝕜 n
  have h := hc b χ ν α W Φ g hχ a
  have h' := hc b χ ν α W' Φ g hχ a'
  rw [Pi.add_apply, (hc b χ ν α (W + W') Φ g hχ (whittaker_add₃ a a')).2, h.2, h'.2, ← mul_add, ← mul_add, ← integral_add h.1 h'.1]
  congr 3
  funext t
  simp only [Pi.add_apply]; ring
theorem tow_smul {M : Multiset (PP C)} {W : Fn 𝕜 n} (h : Tow C b n M W) (c : ℂ) : Tow C b n M (c • W) := by
  induction h generalizing c with
  | nil c' =>
    have e : (c • fun _ : G 𝕜 0 => c') = fun _ => c * c' := rfl
    rw [e]; exact Tow.nil _
  | cons p Φ h ih => rw [← godement_smul]; exact Tow.cons p Φ (ih c)
  | add h h' ih ih' => rw [smul_add]; exact Tow.add (ih c) (ih' c)
theorem tow_card {M : Multiset (PP C)} {W : Fn 𝕜 n} (h : Tow C b n M W) : M.card = n := by
  induction h with
  | nil c' => simp
  | cons p Φ h ih => simp [ih]
  | add h h' ih ih' => exact ih
theorem whittaker_of_tower {M : Multiset (PP C)} {W : Fn 𝕜 n} (h : Tow C b n M W) :
    ∀ α : ℝ, 0 ≤ α → (∀ p ∈ M, |p.2.re| ≤ α) → WhittakerWithSharpGauge b α W := by
  induction h with
  | nil c' => exact fun α _ _ => whittaker_const c'
  | cons p Φ h ih =>
    intro α hα hM
    exact ArchimedeanWhittakerTheory.kerG _ C _ _ α p.1 p.2 _ Φ (hM p (Multiset.mem_cons_self _ _))
      (ih α hα fun q hq => hM q (Multiset.mem_cons_of_mem hq))
  | add h h' ih ih' => exact fun α hα hM => whittaker_add₃ (ih α hα hM) (ih' α hα hM)
theorem tower_rightTranslate {M : Multiset (PP C)} {W : Fn 𝕜 n} (h : Tow C b n M W) (x : G 𝕜 n) : Tow C b n M (rt x W) := by
  induction h with
  | nil c' => exact Tow.nil c'
  | cons p Φ h ih =>
    obtain ⟨Φ', e⟩ := (godementTranslationProperty_holds _ C _ b p.1 p.2 _ Φ).1 x
    rw [e]; exact Tow.cons p Φ' h
  | @add n M W W' h h' ih ih' =>
    have e : rt x (W + W') = rt x W + rt x W' := rfl
    rw [e]; exact Tow.add (ih x) (ih' x)
def characterExponentBound (M : Multiset (PP C)) : ℝ := (M.map fun q => |q.2.re|).sum
theorem exponentBound_nonneg (M : Multiset (PP C)) : 0 ≤ characterExponentBound M :=
  Multiset.sum_nonneg fun x hx => by obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _
theorem abs_re_le_exponentBound {M : Multiset (PP C)} {q : PP C} (hq : q ∈ M) : |q.2.re| ≤ characterExponentBound M :=
  Multiset.single_le_sum (fun x hx => by obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _) _
    (Multiset.mem_map_of_mem _ hq)
theorem tower_involution (L : LF C) {M : Multiset (PP C)} {W : Fn 𝕜 n} (h : Tow C b n M W) :
    Tow C (!b) n (M.map L.du) (contragredientWhittaker W) := by
  induction h with
  | nil c' => rw [Multiset.map_zero]; exact Tow.nil c'
  | @cons n M W p Φ h ih =>
    have hW : WhittakerWithSharpGauge b (characterExponentBound (p ::ₘ M)) W := whittaker_of_tower h _ (exponentBound_nonneg _) fun q hq => abs_re_le_exponentBound (Multiset.mem_cons_of_mem hq)
    rw [ArchimedeanWhittakerTheory.dual _ C n b _ p.1 p.2 W Φ (abs_re_le_exponentBound (Multiset.mem_cons_self _ _)) hW, L.inv, Multiset.map_cons]
    set Φ₂ : SchwartzMatrixSpace 𝕜 n (n + 1) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) (ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform.matrixFourierSchwartz b Φ) with hΦ₂
    have e : (fun ξ => matrixFourierTransform b Φ (-ξ)) = ⇑Φ₂ := funext fun ξ => by simp [hΦ₂, ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform.matrixFourierSchwartz_coe]
    rw [e]
    exact tow_smul (Tow.cons (L.du p) Φ₂ ih) _
  | add h h' ih ih' => exact Tow.add ih ih'
theorem gt_tow (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) :
    ∀ n, Tow C b n ((Multiset.range n).map fun a => (i a, μ a)) (GodementTower C b Φ i μ n)
  | 0 => by rw [Multiset.range_zero, Multiset.map_zero]; exact Tow.nil 1
  | n + 1 => by
    rw [Multiset.range_succ, Multiset.map_cons]
    exact Tow.cons (i n, μ n) (Φ n) (gt_tow Φ i μ n)
theorem gt_congr {Φ Φ' : Tw 𝕜} {i i' : ℕ → C.I} {μ μ' : ℕ → ℂ} :
    ∀ n, (∀ a < n, Φ a = Φ' a ∧ i a = i' a ∧ μ a = μ' a) → GodementTower C b Φ i μ n = GodementTower C b Φ' i' μ' n
  | 0, _ => rfl
  | n + 1, h => by
    have e := gt_congr n fun a ha => h a (by omega)
    obtain ⟨h1, h2, h3⟩ := h n (by omega)
    simp only [GodementTower, e, h1, h2, h3]
end TowerClosure₃
open TowerClosure₃
theorem towerClosure_holds : TowerClosure₂ := fun 𝕜 _ C L b n M W h =>
  ⟨fun α hα hM => whittaker_of_tower h α hα hM, fun c => tow_smul h c, fun x => tower_rightTranslate h x, tower_involution L h, tow_card h⟩
theorem godement_add {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} {n : ℕ} {b : Bool} {α : ℝ} {i : C.I} {u : ℂ} {W W' : Fn 𝕜 n}
    (hu : |u.re| ≤ α) (a : WhittakerWithSharpGauge b α W) (a' : WhittakerWithSharpGauge b α W') (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    God b (C.ch i u) (W + W') Φ = God b (C.ch i u) W Φ + God b (C.ch i u) W' Φ :=
  godement_add_of_character (ArchimedeanWhittakerTheory.GaugeTorusIntegral.XC_ch_re C i u) a a' Φ
theorem tow_span {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} {b : Bool} {n : ℕ} {M : Multiset (PP C)} {W : Fn 𝕜 n}
    (h : Tow C b n M W) : W ∈ Submodule.span ℂ {V : Fn 𝕜 n | ∃ (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ),
      M = (Multiset.range n).map (fun a => (i a, μ a)) ∧ V = GodementTower C b Φ i μ n} := by
  induction h with
  | nil c =>
    have e : (fun _ : G 𝕜 0 => c) = c • GodementTower C b (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 := by
      funext g; simp [GodementTower]
    rw [e]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, _, _, by simp, rfl⟩)
  | @cons n M W p Φ h ih =>
    have hu : |p.2.re| ≤ characterExponentBound (p ::ₘ M) := abs_re_le_exponentBound (Multiset.mem_cons_self _ _)
    refine (Submodule.span_induction (p := fun f _ => WhittakerWithSharpGauge b (characterExponentBound (p ::ₘ M)) f ∧
      God b (C.ch p.1 p.2) f Φ ∈ Submodule.span ℂ {V : Fn 𝕜 (n + 1) | ∃ (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ),
        p ::ₘ M = (Multiset.range (n + 1)).map (fun a => (i a, μ a)) ∧ V = GodementTower C b Φ i μ (n + 1)}) (fun f hf => ?_)
      ⟨whittaker_zero₂, ?_⟩ (fun x y _ _ hx hy => ⟨whittaker_add₃ hx.1 hy.1, ?_⟩) (fun c x _ hx => ⟨whittaker_smul₂ c hx.1, ?_⟩) ih).2
    · obtain ⟨Φ', i, μ, hM, rfl⟩ := hf
      refine ⟨whittaker_of_tower (gt_tow Φ' i μ n) _ (exponentBound_nonneg _) fun q hq => abs_re_le_exponentBound (Multiset.mem_cons_of_mem (hM ▸ hq)),
        Submodule.subset_span ⟨Function.update Φ' n Φ, Function.update i n p.1, Function.update μ n p.2, ?_, ?_⟩⟩
      · rw [Multiset.range_succ, Multiset.map_cons, hM, Function.update_self, Function.update_self]
        congr 1
        refine Multiset.map_congr rfl fun a ha => ?_
        have : a ≠ n := (Multiset.mem_range.1 ha).ne
        simp [Function.update_of_ne this]
      · simp only [GodementTower, Function.update_self]
        rw [gt_congr n fun a ha => ⟨(Function.update_of_ne ha.ne _ _).symm, (Function.update_of_ne ha.ne _ _).symm,
          (Function.update_of_ne ha.ne _ _).symm⟩]
    · rw [godement_zero]; exact Submodule.zero_mem _
    · rw [godement_add hu hx.1 hy.1]; exact Submodule.add_mem _ hx.2 hy.2
    · rw [godement_smul]; exact Submodule.smul_mem _ c hx.2
  | add h h' ih ih' => exact Submodule.add_mem _ ih ih'
end FontaineMazurTheory.Z
