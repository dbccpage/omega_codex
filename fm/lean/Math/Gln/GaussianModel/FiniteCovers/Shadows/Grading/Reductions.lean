import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace FiniteCoverTheory.Shadows.Grading
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P Q : Probe L Z} {Ω : SubField L} {c : ℝ} {V : L.Div}

theorem weight_smul (n : 0 ≤ V) (p : 0 ≤ c) : weight (c • V) = ENNReal.ofReal c • weight V := by
  rw [weight, weight, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  exact withDensity_congr_ae ((order_smul n p).mono fun v e => by simp [e, ENNReal.ofReal_mul p])

variable (P) in
def deepen (p : 0 < c) : Probe L Z where
  J := c • P.J
  nonneg := (P.isDiv_self.smul p.le).nonneg
  ζ := P.ζ
  measurable := P.measurable
  part {U} m := by
    obtain ⟨V, n, e⟩ := P.part m
    refine ⟨c • V, ((Probe.isDiv_part m n e).smul p.le).nonneg, ?_⟩
    filter_upwards [e, order_smul n p.le, order_smul P.nonneg p.le] with v e a b
    by_cases h : P.ζ v ∈ U <;> simp [e, a, b, h]
  fine e := by
    obtain ⟨n, f, m, h⟩ := P.fine (div_pos e p)
    exact ⟨n, f, m, fun k => by simpa [weight_smul P.nonneg p.le, p.le] using (le_div_iff₀' p).1 (h k)⟩

theorem isDiv_of_order (e : Q.ζ = P.ζ) (p : 0 ≤ c) (o : ∀ᵐ v, order Q.J v = c * order P.J v) : Q.IsDiv V → P.IsDiv V :=
  fun ⟨n, g, C, m, b, k⟩ => ⟨n, fun z => g z * c, C * c, by fun_prop, fun z => ⟨mul_nonneg (b z).1 p, mul_le_mul_of_nonneg_right (b z).2 p⟩, by
    filter_upwards [o, k] with v o k; rw [k, o, e, mul_assoc]⟩

theorem isDiv_deepen (p : 0 < c) : (deepen P p).IsDiv V ↔ P.IsDiv V :=
  ⟨isDiv_of_order (Q := deepen P p) rfl p.le (order_smul P.nonneg p.le), isDiv_of_order (P := deepen P p) rfl (inv_pos.2 p).le
    ((order_smul P.nonneg p.le).mono fun _ e => (eq_inv_mul_iff_mul_eq₀ p.ne').2 e.symm)⟩

theorem sheaves_deepen (p : 0 < c) : (deepen P p).sheaves Ω = P.sheaves Ω := by simp only [Probe.sheaves, isDiv_deepen]

theorem over_deepen (o : P.Over Ω) (p : 0 < c) : (deepen P p).Over Ω where
  div h := o.div ((isDiv_deepen p).1 h)
  galois h q := by
    rw [sheaves_deepen] at h
    obtain ⟨g, m, e⟩ := o.galois h (mul_pos q p)
    refine ⟨fun z => g z / c, by fun_prop, ae_weight.2 ?_⟩
    filter_upwards [ae_weight.1 e, order_smul P.nonneg p.le] with v e k
    simp only [Probe.len, deepen, k] at e ⊢
    intro l; rw [← e (pos_of_mul_pos_right l p.le), mul_assoc, div_div, mul_comm _ c]

variable (P Ω c) in
def Reduced (Y : ∀ v : L.Place, (Loc v (c * order P.J v)).Sub Unit) : Prop := ∃ F, P.sheaves Ω F ∧ ∀ᵐ v ∂P.μ, Y v = imAt v _ F

namespace Reduced
variable {Y Y' : ∀ v : L.Place, (Loc v (c * order P.J v)).Sub Unit} {β : Type*} {G : β → ∀ v : L.Place, (Loc v (c * order P.J v)).Sub Unit}

theorem leaf {X : L.Sub Unit} (h : Ω X) (b : Bdl X) : Reduced P Ω c fun v => redAt v _ X :=
  ⟨_, P.sheaves_sheaf h, .of_forall fun v => (imAt_sheaf v _ b).symm⟩

protected theorem sup : Reduced P Ω c Y → Reduced P Ω c Y' → Reduced P Ω c fun v => Y v ⊔ Y' v :=
  fun ⟨F, f, e⟩ ⟨G, g, k⟩ => ⟨F ⊔ G, Class.sup _ f g, by filter_upwards [e, k] with v e k; rw [e, k, imAt_sup]⟩

protected theorem inf (p : 0 < c) : Reduced P Ω c Y → Reduced P Ω c Y' → Reduced P Ω c fun v => Y v ⊓ Y' v :=
  fun ⟨F, f, e⟩ ⟨G, g, k⟩ => ⟨F ⊓ (G ⊔ ideal (c • P.J)), Class.inf _ f (Class.sup _ g (P.isDiv_self.smul p.le).sheaves), by
    filter_upwards [e, k, P.ae_good] with v e k g
    have q := mul_pos p g.pos
    have o := g.hasOrder.smul p.le
    rw [e, k, g.regular.imAt_inf q o le_rfl F (by simp), imAt_sup, g.regular.imAt_ideal q o, twistAt_eq_bot q le_rfl, sup_bot_eq]⟩

theorem finsetSup (h : ∀ b, Reduced P Ω c (G b)) (S : Finset β) : Reduced P Ω c fun v => S.sup (G · v) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨⊥, Class.bot _, by simp⟩
  | cons b S _ ih => simpa only [sup_cons] using (h b).sup ih

theorem glue (p : 0 < c) (h : ∀ b, Reduced P Ω c (G b)) (f : SimpleFunc Z β) : Reduced P Ω c fun v => G (f (P.ζ v)) v := by
  classical
  have k (b) : Reduced P Ω c fun v => if f (P.ζ v) = b then ⊤ else ⊥ := by
    have m := (f.measurableSet_fiber b).compl
    obtain ⟨V, n, e⟩ := P.part m
    refine ⟨_, ((Probe.isDiv_part m n e).smul p.le).sheaves, ?_⟩
    filter_upwards [P.ae_of e, P.ae_of (ae_hasOrder n), P.ae_good] with v e o g
    have q := mul_pos p g.pos
    rw [g.regular.imAt_ideal q (o.smul p.le), e]
    split_ifs with j
    exacts [(twistAt_eq_top q (by simp [j])).symm, (twistAt_eq_bot q (by simp [j])).symm]
  convert finsetSup (fun b => (k b).inf p (h b)) f.range using 2 with v
  exact le_antisymm (le_sup_of_le (f.mem_range_self (P.ζ v)) (by simp)) (Finset.sup_le fun b _ => by split_ifs with j <;> simp [j])

end Reduced

theorem measure_lt_le {H η : ℝ} {f : L.Place → ℝ → ℝ} (h : HasTotalLengthLeCost H f) (P : Probe L Z) (p : 1 ≤ c) (q : 0 < η) :
    P.μ.real {v | η < f v (c * order P.J v)} ≤ H / η := by
  obtain ⟨δ, i, n, l, k⟩ := h
  have b (v) : ‖order P.J v * (δ v / order P.J v)‖ ≤ ‖δ v‖ := by
    obtain e | e := eq_or_ne (order P.J v) 0
    · simp [e]
    · rw [mul_div_cancel₀ _ e]
  have j := i.mono ((measurable_order P.J).aemeasurable.mul (i.aemeasurable.div (measurable_order P.J).aemeasurable)).aestronglyMeasurable (.of_forall b)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := P.μ) (f := fun v => δ v / order P.J v) (P.ae_of (n.mono fun v n => div_nonneg n (order_nonneg ..)))
    ((integrable_withDensity_iff_integrable_smul' (measurable_order _).ennreal_ofReal (by simp)).2
      (j.congr (.of_forall fun v => by simp [order_nonneg]))) η
  rw [integral_weight] at m
  rw [le_div_iff₀' q]
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) q.le)
    (m.trans ((integral_mono_ae j i (n.mono fun v n => (Real.le_norm_self _).trans ((b v).trans (Real.norm_of_nonneg n).le))).trans l))
  filter_upwards [P.ae_of k, P.ae_good] with v k g (l : η < _)
  have o := g.pos
  refine (le_div_iff₀' o).2 (le_trans ?_ (k g.regular (c * order P.J v) (by positivity)))
  exact mul_le_mul (le_mul_of_one_le_left o.le p) l.le q.le (by positivity)

theorem small_reduced [Integers.Large L] (h : Closure Ω) (Z : Flow) (n : ℕ) (C γ : ℝ) {ε : ℝ} (one : 1 ≤ c) (pos : 0 < ε) : ∃ δ > 0,
    ∀ (P : Probe L Z) (H) (X : ℕ → L.Sub Unit), P.Over Ω → ddeg P.J ≤ C → Reduced P Ω c H → Antitone X →
      (∀ u, Bdl (X u) ∧ ht (X u) ≤ δ) → (∀ Y, Ω Y → ∑ u ∈ range n, (rk (X u ⊓ Y) - rk (X u) * rk Y) ≤ γ) →
        P.μ.real {v | γ + ε < ∑ u ∈ range n, (rk (redAt v _ (X u) ⊓ H v) - rk (X u) * rk (H v))} ≤ ε := by
  have p := one_pos.trans_le one
  obtain ⟨δ, q, k⟩ := h.small Z n (c * C) γ pos
  refine ⟨δ, q, fun P H X o d ⟨F, f, e⟩ anti b s => le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
    (k (deepen P p) F (X ·) (over_deepen o p) (by simpa [deepen, p] using d) (by rwa [sheaves_deepen]) (fun _ _ l => anti l) (fun _ => b _)
      (by simpa only [sum_range] using s))⟩
  rw [show (deepen P p).μ = _ from weight_smul P.nonneg p.le]
  refine le_trans (measure_mono_ae ?_) (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 one))
  filter_upwards [e, P.ae_good, P.ae_of (order_smul P.nonneg p.le)] with v e g o (l : _ < _)
  have q := mul_pos p g.pos
  have k (F : L.Sheaf Unit) : (deepen P p).layerCorank 0 1 F v = 1 - rk (imAt v (c * order P.J v) F) := by
    have z : lenTo F v 0 = 0 := by simp [lenTo]
    simp [Probe.layerCorank, Probe.len, deepen, o, z, ← g.regular.rk_imAt q, q.ne']
  refine l.trans_eq ((sum_range _).trans (sum_congr rfl fun u _ => ?_))
  rw [k, k, imAt_sup, imAt_sheaf _ _ (b u).1, ← e, inf_comm]
  linarith [rk_sup_add_inf (H v) (redAt v _ (X u)), (redAt v (c * order P.J v)).rk_eq (X u)]

end FiniteCoverTheory.Shadows.Grading
