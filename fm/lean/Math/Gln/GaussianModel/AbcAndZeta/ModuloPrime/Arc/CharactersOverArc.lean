import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Arc.ArcRestriction
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Arc.ResidueReduction
import Gln.ForMathlib.ValuedLattice.OuterMeasure
later_mathlib

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice

noncomputable section

namespace ModP.Indicator

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  {s s' t t' : ℝ}

local notation "T" => keepArc p

section Group

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]

variable (p W Γ) in
def arcPart (s t : ℝ) : Indicator W.M.Filtration Γ :=
  OrderHom.gfp ⟨T s t, fun _ _ => keepArc_le_keepArc le_rfl le_rfl⟩

local notation "e" => arcPart p W Γ

theorem arcPart_le_keepArc : e s t ≤ T s t (e s t) := (OrderHom.map_gfp _).ge

theorem restrict_arcPart_le (φ : Δ →+ Γ) (left : s' ≤ s) (right : t ≤ t') :
    (e s t).restrict φ ≤ arcPart p W Δ s' t' :=
  OrderHom.le_gfp _
    ((restrict_mono arcPart_le_keepArc).trans (restrict_keepArc_le le_rfl left right))

theorem arcPart_mono (left : s' ≤ s) (right : t ≤ t') : e s t ≤ e s' t' := by
  simpa using restrict_arcPart_le (.id Γ) left right

theorem restrict_outerPart_le (φ : Δ →+ Γ) (U) :
    (outerPart e U).restrict φ ≤ outerPart (arcPart p W Δ) U :=
  (gc_restrict_preimage _ φ).l_limsup_le.trans
    (limsup_le_limsup (.of_forall fun _ => restrict_arcPart_le φ le_rfl le_rfl))

end Group

variable {n : ℕ} {Y Z : Indicator W.M.Filtration (ZMod (p ^ n))}

local notation "𝕃" => Indicator W.M.Filtration (ZMod (p ^ n))
local notation "e" => arcPart p W (ZMod (p ^ n))
local notation:max "p·" Y:max => restrict Y (nsmulAddMonoidHom p)

@[elab_as_elim] theorem induction_on_restrict_nsmul {Q : 𝕃 → Prop} (Y) (bot : Q ⊥)
    (step : ∀ Z, Q p·Z → Q Z) : Q Y := by
  have power (j) : Q (Y.restrict (nsmulAddMonoidHom (p ^ j))) → Q Y := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [restrict_nsmul_restrict_nsmul, ← pow_succ] using ih ∘ step _
  exact power n (by rwa [restrict_nsmul_eq_bot (pow_nsmul_eq_zero le_rfl)])

theorem le_of_le_sup_restrict_nsmul (modulo : Y ≤ Z ⊔ p·Y) : Y ≤ Z := by
  induction Y using induction_on_restrict_nsmul with
  | bot => exact bot_le
  | step Y ih =>
    have multiple : p·Y ≤ Z ⊔ p·p·Y := by grw [← Z.restrict_nsmul_le p, ← restrict_sup, ← modulo]
    grw [modulo, ih multiple, sup_idem]

theorem disjoint_of_le_keepArc (left : t < s') (right : t' < s + 1) (hY : Y ≤ T s t Y)
    (hZ : Z ≤ T s' t' Z) : Disjoint Y Z := by
  have fixed {s t} {Y : 𝕃} (hY : Y ≤ T s t Y) : p·Y ≤ T s t p·Y :=
    (restrict_mono hY).trans (restrict_keepArc_le le_rfl le_rfl le_rfl)
  have inside {Y : 𝕃} (hY : Y ≤ T s t Y) : Y ⊓ Z ≤ p·Y := by
    induction Z using induction_on_restrict_nsmul with
    | bot => simp
    | step Z ih =>
      have meet := calc Y ⊓ Z
        _ ≤ T s t (Y ⊔ Z) ⊓ T s' t' (Y ⊔ Z) :=
          inf_le_inf (by grw [← le_sup_left, ← hY]) (by grw [← le_sup_right, ← hZ])
        _ ≤ p·Y ⊔ p·Z := (keepArc_inf_keepArc_le left right).trans_eq restrict_sup
      calc Y ⊓ Z
        _ ≤ (p·Y ⊔ p·Z) ⊓ Y := le_inf meet inf_le_left
        _ = p·Y ⊔ Y ⊓ p·Z := by rw [sup_inf_assoc_of_le _ (Y.restrict_nsmul_le p), inf_comm]
        _ ≤ p·Y := sup_le le_rfl (ih (fixed hZ))
  induction Y using induction_on_restrict_nsmul with
  | bot => exact disjoint_bot_left
  | step Y ih =>
    exact disjoint_iff_inf_le.2 ((le_inf (inside hY) inf_le_right).trans (ih (fixed hY)).le_bot)

theorem val_arcPart_le (k : ℕ) (short : t < s + 2⁻¹ ^ k) : val (e s t) ≤ 2⁻¹ ^ k * mass 𝕃 := by
  induction k generalizing t with
  | zero => simpa using val_le_mass _
  | succ k ih =>
    set d : ℝ := 2⁻¹ ^ (k + 1)
    have nonneg : 0 ≤ d := by positivity
    have double : 2⁻¹ ^ k = 2 * d := by ring
    have turn : (2⁻¹ : ℝ) ^ k ≤ 1 := by bound
    obtain ⟨Z, rotated, kept⟩ : ∃ Z : 𝕃, val Z = val (e s t) ∧ Z ≤ T (s + d) (t + d) Z :=
      exists_le_keepArc_add d arcPart_le_keepArc
    have apart : Disjoint (e s t) Z :=
      disjoint_of_le_keepArc short (by linarith) arcPart_le_keepArc kept
    have inside : e s t ⊔ Z ≤ e s (t + d) := sup_le (arcPart_mono le_rfl (by linarith))
      ((OrderHom.le_gfp _ kept).trans (arcPart_mono (by linarith) le_rfl))
    have twice := calc 2 * val (e s t)
      _ = val (e s t ⊔ Z) := by
        rw [eq_sub_of_add_eq (val_sup_add_val_inf ..), apart.eq_bot, val_bot, rotated]
        ring
      _ ≤ 2 * d * mass 𝕃 := by grw [val_mono inside, ih (by linarith), double]
    linarith

theorem keepArc_le_arcPart_sup (left : s' < s) (right : t < t') : T s t Y ≤ e s' t' ⊔ p·Y := by
  have closed : IsClosed {Z | Z ≤ T s t Y ∧ T s t Y ≤ Z ⊔ p·Y} :=
    isClosed_Iic.inter (isClosed_le continuous_const (continuous_id.sup continuous_const))
  obtain ⟨Z, ⟨below, spans⟩, minimal⟩ :=
    exists_minimal_of_isClosed closed ⟨T s t Y, le_rfl, le_sup_left⟩
  have inside : Z ≤ Y := below.trans keepArc_le
  have rest : T t' (s' + 1) Z ≤ p·Y := (le_inf (keepArc_le.trans below) (by grw [inside])).trans
    (keepArc_inf_keepArc_le right (by gcongr))
  have split : Z ≤ T s' t' Z ⊔ p·Y :=
    calc Z = T s' (s' + 1) Z := (keepArc_eq_self le_rfl).symm
      _ ≤ T s' t' Z ⊔ T t' (s' + 1) Z ⊔ p·Z := keepArc_le_sup t' le_rfl
      _ ≤ _ := by grw [rest, restrict_mono inside, sup_right_idem]
  have fixed : Z ≤ T s' t' Z := minimal ⟨keepArc_le.trans below, by order⟩ keepArc_le
  exact spans.trans (sup_le_sup_right (OrderHom.le_gfp _ fixed) _)

theorem keepArc_le_outerPart_sup (left : 0 ≤ s) (right : t ≤ 1) :
    T s t Y ≤ outerPart e (Icc s t) ⊔ p·Y := by
  refine le_limsup_sup fun Z bound => ?_
  simp only [eventually_iSup] at bound
  let R (x y) := T x y Y ≤ Z ⊔ p·Y
  have near (x) (mem : x ∈ Icc s t) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨⟨u, v⟩, below : e u v ≤ Z, left : u < x, right : x < v⟩ :=
      ((bound x (by grind)).and (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)).exists
    have short {y y'} (left : u < y) (right : y' < v) : R y y' :=
      (keepArc_le_arcPart_sup left right).trans (sup_le_sup_right below _)
    filter_upwards [Ioo_mem_nhds left right] with y near
    exact ⟨short left near.2, short near.1 right⟩
  have trans (x y z) (hx : x ∈ Icc s t) (_ : y ∈ Icc s t) (hz : z ∈ Icc s t) (first : R x y)
      (second : R y z) : R x z :=
    (keepArc_le_sup y (by grind)).trans (sup_le (sup_le first second) le_sup_right)
  obtain lt | le := lt_or_ge t s
  · simp [keepArc_eq_bot lt]
  · exact isPreconnected_Icc.induction₂' R (near · · |>.filter_mono inf_le_left) trans
      (left_mem_Icc.2 le) (right_mem_Icc.2 le)

variable (p W n) in
theorem isEquidistributed_arcPart : IsEquidistributed e where
  mono := arcPart_mono
  val_le _ _ _ := val_arcPart_le _
  outerPart_univ := top_unique <| le_of_le_sup_restrict_nsmul <| by
    grw [← outerPart_mono (subset_univ _), ← keepArc_le_outerPart_sup le_rfl le_rfl,
      keepArc_eq_self (by simp)]

theorem keepArc_eq_outerPart_inf (killed : p·Y = ⊥) : T s 1 Y = outerPart e (Ici s) ⊓ Y := by
  have inside {s t} (left : 0 ≤ s) (right : t ≤ 1) : T s t Y ≤ outerPart e (Icc s t) := by
    simpa [killed] using keepArc_le_outerPart_sup left right (Y := Y)
  have high := calc T s 1 Y
    _ = T (max s 0) 1 Y := by cases le_total s 0 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart e (Ici s) := (inside (by simp) le_rfl).trans (outerPart_mono (by grind))
  have low := calc T 0 s Y
    _ = T 0 (min s 1) Y := by cases le_total s 1 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart e (Iic s) := (inside le_rfl (by simp)).trans (outerPart_mono (by grind))
  have apart : outerPart e (Iic s) ⊓ outerPart e (Ici s) = ⊥ := by
    have even := isEquidistributed_arcPart p W n
    rw [← even.outerPart_inter measurableSet_Iic measurableSet_Ici, Iic_inter_Ici, Icc_self]
    refine eq_bot_of_val_nonpos ((even.val_outerPart_le _).trans_eq ?_)
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero, mul_zero]
  have span : Y ≤ T s 1 Y ⊔ T 0 s Y := by
    simpa [keepArc_eq_self, killed, sup_comm] using keepArc_le_sup (r := 0) (t := 1) (Y := Y) s
  refine le_antisymm (le_inf high keepArc_le) ((inf_le_inf_left _ span).trans ?_)
  grw [low, inf_comm, sup_inf_assoc_of_le _ high, apart, sup_bot_eq]

end ModP.Indicator
