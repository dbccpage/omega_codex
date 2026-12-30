import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Diagonal
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Submodule WithZero

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (t r : L)

def dlog (f : L) : L := r * derivative k t f / f

variable {k t r}

theorem dlog_mul {f h : L} (hf : f ≠ 0) (hh : h ≠ 0) : dlog k t r (f * h) = dlog k t r f + dlog k t r h := by
  simp only [dlog, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem mul_dlog (f : L) : f * dlog k t r f = r * derivative k t f := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · exact mul_div_cancel₀ _ hf

variable [IsFunctionField k L] {v : Place k L} {s : L}

theorem exists_unit_part {V : Type} [AddCommGroup V] {ℓ : L → V}
    (hℓ : ∀ {f h}, f ≠ 0 → h ≠ 0 → ℓ (f * h) = ℓ f + ℓ h) (h0 : ℓ 0 = 0) (hs : v.ord s = 1) (f : L) :
    ∃ u, v.valuation u = 1 ∧ ℓ f - v.ord f • ℓ s = ℓ u := by
  have s0 : s ≠ 0 := v.ne_zero_of_ord_ne_zero (by simp [hs])
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨1, map_one _, by simpa [h0, v.ord_zero, eq_comm] using hℓ one_ne_zero one_ne_zero⟩
  have := map_zsmul (AddMonoidHom.mk' (fun n : ℤ => ℓ (s ^ n)) fun a b => by
    rw [zpow_add₀ s0, hℓ (zpow_ne_zero _ s0) (zpow_ne_zero _ s0)]) (-v.ord f) 1
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one, zpow_one] at this
  refine ⟨f * s ^ (-v.ord f), ?_, by rw [hℓ hf (zpow_ne_zero _ s0), this, neg_smul, sub_eq_add_neg]⟩
  rw [v.valuation_eq_exp (mul_ne_zero hf (zpow_ne_zero _ s0)), v.ord_mul hf (zpow_ne_zero _ s0), v.ord_zpow]
  simp [hs]

theorem div_mem_of_valuation_lt (hs : v.ord s = 1) {x : L} (hx : v.valuation x < 1) : x / s ∈ v.ring := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  rw [v.valuation_eq_exp h0, ← exp_zero, exp_lt_exp] at hx
  rw [← v.ord_nonneg_iff, div_eq_mul_inv, v.ord_mul h0 (v.ne_zero_of_ord_ne_zero (by simp [hs])), v.ord_inv]
  omega

variable [IsAlgClosed k] [CharZero k] (h : IsCanonicalPencil k t r)
include h

namespace IsCanonicalPencil

theorem derivative_mem (hv : t ∈ v.ring) {f : L} (hf : f ∈ v.ring) : r * derivative k t f ∈ v.ring := by
  obtain ⟨s, hs⟩ := v.exists_ord_eq_one
  rw [← derivative_mul_derivative (v.transcendental_of_ord_ne_zero (f := s) (by simp [hs])), mul_left_comm]
  exact mul_mem (v.derivative_mem hs hf) (v.valuation_le_one_iff.1 (h.valuation_derivative hv hs).le)

theorem residue (hv : t ∈ v.ring) (hs : v.ord s = 1) {b : L} (hb : b ∈ v.ring) (f : L) :
    b * dlog k t r f - algebraMap k L (v.eval b * v.ord f) * dlog k t r s ∈ v.ring := by
  obtain ⟨u, hu, e⟩ := exists_unit_part (ℓ := dlog k t r) dlog_mul (by simp [dlog]) hs f
  convert add_mem (mul_mem hb (mul_mem (h.derivative_mem hv (v.valuation_le_one_iff.1 hu.le))
    (v.valuation_le_one_iff (f := u⁻¹).1 (by simp [hu])))) (zsmul_mem (mul_mem
      (div_mem_of_valuation_lt hs ((v.eval_eq_iff hb).1 rfl))
      (v.valuation_le_one_iff.1 (h.valuation_derivative hv hs).le)) (v.ord f)) using 1
  simp only [dlog, map_mul, map_intCast, zsmul_eq_mul] at e ⊢
  linear_combination b * e

variable [IsParameter k t] {V : Type} [AddCommGroup V] [Module L V] (κ : L → V)

variable (k t r) in
abbrev _root_.MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism.logForms : Submodule (regular k t .univ) (L × V) :=
  span _ (Set.range fun f => (dlog k t r f, κ f))

omit h in
theorem exists_regular_uniformizer (hv : t ∈ v.ring) : ∃ s ∈ regular k t .univ, v.ord s = 1 := by
  obtain ⟨s, hs⟩ := v.exists_ord_eq_one
  obtain ⟨d, -, hd, mem⟩ := exists_mul_mem_regular k t hv (v.ord_nonneg_iff (f := s).1 (by simp [hs]))
  exact ⟨_, mem, by rwa [Place.ord, map_mul, hd, one_mul]⟩

theorem exists_one_mem_logForms : ∃ η, (1, η) ∈ logForms k t r κ := by
  let I : Ideal _ := ((logForms k t r κ).map (.fst _ L V)).comap (Algebra.linearMap (regular k t .univ) L)
  suffices I = ⊤ by simpa [I] using (Ideal.eq_top_iff_one I).1 this
  by_contra hI
  obtain ⟨v, hv, hI⟩ := exists_zero_of_ne_top k t hI
  obtain ⟨s, mem, hs⟩ := exists_regular_uniformizer hv
  exact (hI ⟨_, mem_regular_univ.2 fun w hw => h.derivative_mem hw (mem_regular_univ.1 mem w hw)⟩
    ⟨_, smul_mem _ ⟨s, mem⟩ (subset_span ⟨s, rfl⟩), mul_dlog s⟩).ne (h.valuation_derivative hv hs)

variable {κ} (mul : ∀ {f g}, f ≠ 0 → g ≠ 0 → κ (f * g) = κ f + κ g) (const : ∀ c, κ (algebraMap k L c) = 0)
include mul const

theorem mem_span_exact {x : L × V} (hx : x ∈ logForms k t r κ) (h0 : x.1 = 0) :
    x ∈ span (regular k t .univ) (Set.range fun b : regular k t .univ => b.1 • (dlog k t r b, κ b)) := by
  set ℓ := fun f => (dlog k t r f, κ f)
  have ℓmul {f g} (hf : f ≠ 0) (hg : g ≠ 0) : ℓ (f * g) = ℓ f + ℓ g := Prod.ext (dlog_mul hf hg) (mul hf hg)
  set E := Set.range fun b : regular k t .univ => b.1 • (dlog k t r b, κ b)
  let I : Ideal _ := (span (regular k t .univ) E).comap (.toSpanSingleton (regular k t .univ) _ x)
  suffices I = ⊤ by simpa [I] using (Ideal.eq_top_iff_one I).1 this
  by_contra hI
  obtain ⟨v, hv, hI⟩ := exists_zero_of_ne_top k t hI
  obtain ⟨s, mem, hs⟩ := exists_regular_uniformizer hv
  have s0 : s ≠ 0 := v.ne_zero_of_ord_ne_zero (by simp [hs])
  have loc (y) (hy : y ∈ span v.ring E) :
      y.1 ∈ v.ring ∧ ∃ d : regular k t .univ, v.valuation d = 1 ∧ d • y ∈ span (regular k t .univ) E := by
    induction hy using span_induction with
    | mem y hy =>
      refine ⟨?_, 1, map_one _, smul_mem _ _ (subset_span hy)⟩
      obtain ⟨b, rfl⟩ := hy
      simpa [mul_dlog] using h.derivative_mem hv (mem_regular_univ.1 b.2 v hv)
    | zero => exact ⟨zero_mem _, 1, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy, d, hd, my⟩ := hy
      obtain ⟨hz, e, he, mz⟩ := hz
      refine ⟨add_mem hy hz, d * e, by simp [hd, he], ?_⟩
      simpa only [smul_add, smul_smul, mul_comm] using add_mem (smul_mem _ e my) (smul_mem _ d mz)
    | smul a y _ hy =>
      obtain ⟨hy, d, hd, my⟩ := hy
      obtain ⟨e, me, he, ma⟩ := exists_mul_mem_regular k t hv a.2
      refine ⟨mul_mem a.2 hy, d * ⟨e, me⟩, by simp [hd, he], ?_⟩
      convert smul_mem _ ⟨_, ma⟩ my using 1
      show (d.1 * e) • a.1 • y = (e * a.1) • d.1 • y
      module
  have div {a b} (hb : b ∈ regular k t .univ) (b0 : b ≠ 0) (ha : a / b ∈ v.ring) : a • ℓ b ∈ span v.ring E := by
    rw [← div_mul_cancel₀ a b0, mul_smul]
    exact smul_mem _ (⟨_, ha⟩ : v.ring) (subset_span ⟨⟨b, hb⟩, rfl⟩)
  have unit {b} (hb : b ∈ regular k t .univ) (h1 : v.valuation b = 1) : ℓ b ∈ span v.ring E := by
    simpa using div (a := 1) hb (by rintro rfl; simp at h1) (v.valuation_le_one_iff.1 (by simp [h1]))
  have (y) (hy : y ∈ logForms k t r κ) : ∃ a : L, y - a • ℓ s ∈ span v.ring E := by
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      obtain ⟨u, hu, e⟩ := exists_unit_part ℓmul (by simpa [ℓ, dlog] using const 0) hs f
      obtain ⟨d, md, hd, mu⟩ := exists_mul_mem_regular k t hv (v.valuation_le_one_iff.1 hu.le)
      have := sub_mem (unit mu (by simp [hu, hd])) (unit md hd)
      rw [ℓmul (by rintro rfl; simp at hd) (by rintro rfl; simp at hu), add_sub_cancel_left, ← e] at this
      exact ⟨v.ord f, by rwa [Int.cast_smul_eq_zsmul]⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [add_smul, add_sub_add_comm]; exact add_mem ha hb⟩
    | smul b y _ hy =>
      obtain ⟨a, ha⟩ := hy
      refine ⟨b * a, ?_⟩
      rw [mul_smul, Subalgebra.smul_def, ← smul_sub]
      exact smul_mem _ (⟨b, mem_regular_univ.1 b.2 v hv⟩ : v.ring) ha
  obtain ⟨a, ha⟩ := this x hx
  obtain ⟨-, d, hd, hx⟩ := loc _ <| add_mem ha <| div (a := a) mem s0 <| by
    have := (loc _ ha).1
    rw [← v.valuation_le_one_iff] at this ⊢
    simp only [Prod.fst_sub, h0, zero_sub, Valuation.map_neg, ℓ, Prod.smul_fst, smul_eq_mul, dlog] at this
    rwa [← mul_comm_div, map_mul, h.valuation_derivative hv hs, mul_one] at this
  exact (hI d (by simpa [I] using hx)).ne hd

theorem snd_mem [Module k V] [IsScalarTower k L V] {Z : Submodule (regular k t .univ) V}
    (add : ∀ a ∈ regular k t .univ, ∀ b ∈ regular k t .univ, (a + b) • κ (a + b) - (a • κ a + b • κ b) ∈ Z)
    {x : L × V} (hx : x ∈ logForms k t r κ) (h0 : x.1 = 0) : x.2 ∈ Z := by
  have leibniz (a b : L) : (a * b) • κ (a * b) = a • b • κ b + b • a • κ a := by
    by_cases h : a = 0 ∨ b = 0
    · rcases h with rfl | rfl <;> simp
    · rw [mul (not_or.1 h).1 (not_or.1 h).2]; module
  let D : Derivation k (regular k t .univ) (V ⧸ Z) := .mk'
    { toFun b := Z.mkQ (b.1 • κ b)
      map_add' a b := (Submodule.Quotient.eq Z).2 (add _ a.2 _ b.2)
      map_smul' c b := congrArg Z.mkQ (a₂ := c • b.1 • κ b) (by simp [Algebra.smul_def, leibniz, const]) }
    fun a b => congrArg Z.mkQ (leibniz a b)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.mem_span_exact mul const hx h0)
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at h0 ⊢
  rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, Prod.snd_sum, map_sum]
  refine sum_smul_derivation_eq_zero k t D (fun b : c.support => c b) (·.1) (mul_left_cancel₀ h.ne_zero ?_)
  rw [mul_zero, ← h0, Prod.fst_sum, Finset.mul_sum]
  simp [mul_dlog, Subalgebra.smul_def, mul_left_comm]

end IsCanonicalPencil
end

theorem IsCanonicalPencil.exists_thirdKind {k L : Type} [NormedField k] [IsAlgClosed k] [CharZero k] [Field L]
    [Algebra k L] [IsFunctionField k L] {t r : L} [IsParameter k t] (h : IsCanonicalPencil k t r) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → regular k t .univ) (K : ι → ℝ) (c : Place k L → ι → k)
      (u : Place k L → ι → L), ∀ f, ∃ s : Finset (Place k L), (∀ v ∈ s, ∀ i, ‖c v i‖ ≤ K i) ∧
        dlog k t r f - ∑ v ∈ s, ∑ i, (v.ord f * c v i) • (b i).1 * dlog k t r (u v i) ∈ inside k t := by
  classical
  obtain ⟨ι, _, a, b, u, -, kernel⟩ := exists_cauchyKernel k t
  choose K hK using fun i => exists_norm_eval_le (a i).2
  refine ⟨ι, ‹_›, b, K, fun v i => v.eval (a i), fun v i => u i - algebraMap k L (v.eval (u i)), fun f => ?_⟩
  let s := (principalDivisor k f).support.filter fun v => t ∈ v.ring ∧ ‖v.eval t‖ ≤ 1
  have hs {v} (hv : v ∈ s) := (Finset.mem_filter.1 hv).2
  refine ⟨s, fun v hv i => hK i v (hs hv).1 (hs hv).2, fun c hc w hw => ?_⟩
  rw [← w.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv_iff₀] at hw
  have ht : t ∈ w.ring := by simpa using add_mem (w.valuation_le_one_iff.1 hw.2.le) (w.algebraMap_mem c)
  obtain ⟨π, hπ⟩ := w.exists_ord_eq_one
  have total : ∑ v ∈ s, ∑ i, v.ord f * v.eval (a i) *
      (w.eval (b i) * w.ord (u i - algebraMap k L (v.eval (u i)))) = w.eval 1 * w.ord f := by
    rw [Finset.sum_congr (s₁ := s) (g := fun v => (v.ord f : k) * if v = w then 1 else 0) rfl fun v hv => by
      simp only [← kernel v w (hs hv).1 ht, Finset.mul_sum, mul_assoc], (w.eval_eq_iff (c := 1) (one_mem _)).2 (by simp)]
    simp +contextual [s, ht, (w.eval_eq_iff ht).2 hw.2, mem_closedBall_zero_iff.1 hc]
  convert sub_mem (h.residue ht hπ (one_mem _) f) (sum_mem (t := s) fun v _ => sum_mem (t := .univ) fun i _ =>
    mul_mem (w.algebraMap_mem (v.ord f * v.eval (a i)))
      (h.residue ht hπ (mem_regular_univ.1 (b i).2 w ht) (u i - algebraMap k L (v.eval (u i))))) using 1
  rw [← total]
  simp only [map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, Algebra.smul_def, one_mul,
    sub_sub_sub_cancel_right]

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
