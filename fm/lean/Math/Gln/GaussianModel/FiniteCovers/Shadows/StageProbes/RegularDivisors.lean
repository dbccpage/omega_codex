import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Quantile
import Gln.GaussianModel.LanglandsGroup.Lattice.SheafApproximation

namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω : SubField L} {f : L.Place → ℝ}

def Regular (Ω : SubField L) (f : L.Place → ℝ) : Prop :=
  ∀ ε > 0, ∃ I : L.Sheaf Unit, images Ω.toClass I ∧ sheafCorank I ≤ ε ∧ lenMod f I ≤ ε ∧ height I ≤ (∫ v, f v) + ε

theorem lenMod_le_add {g} (i : Integrable f) (j : Integrable g) (I : L.Sheaf Unit) : lenMod f I ≤ lenMod g I + ∫ v, |f v - g v| :=
  sub_le_iff_le_add'.1 ((le_of_abs_le (abs_lenMod_sub_le i j I)).trans (mul_le_of_le_one_left (by positivity) (rk_le_one _)))

namespace Regular

theorem congr {g} (h : Regular Ω f) (e : g =ᵐ[volume] f) : Regular Ω g := by simpa only [Regular, lenMod_congr e, integral_congr_ae e] using h

theorem divOver {V : L.Div} (h : Regular Ω (order V)) (p : 0 ≤ V) : LanglandsGroupTheory.DivOver Ω V := (LanglandsGroupTheory.divOver_iff p).2 fun ε e => by
  obtain ⟨I, m, a, b, c⟩ := h ε e
  exact ⟨I, m, sub_le_comm.1 a, lenMod_order p I ▸ b, by simpa [integral_order p] using c⟩

theorem of_near (i : Integrable f) (h : ∀ ε > 0, ∃ g, Integrable g ∧ Regular Ω g ∧ ∫ v, |f v - g v| ≤ ε) : Regular Ω f := fun ε p => by
  obtain ⟨g, j, r, d⟩ := h _ (half_pos p)
  obtain ⟨I, m, a, b, c⟩ := r _ (half_pos p)
  have := (abs_le.1 (abs_integral_le_integral_abs.trans d)).1
  rw [integral_sub i j] at this
  exact ⟨I, m, by linarith, by linarith [lenMod_le_add i j I], by linarith⟩

theorem of_tails (i : Integrable f) (h : ∀ ε > 0, ∃ (F : L.Sheaf Unit) (g : L.Place → ℝ), ∃ t > 0, images Ω.toClass F ∧ sat F = ⊤ ∧ Integrable g ∧
    ∫ v, |f v - g v| ≤ ε ∧ height F ≤ t * ((∫ v, f v) + ε) ∧ ∀ᵐ v, ∀ a ∈ Ico 0 (g v), t ≤ tail F v a) : Regular Ω f := fun ε p => by
  obtain ⟨F, g, t, t0, m, full, j, d, short, tails⟩ := h _ (half_pos p)
  have z : sheafCorank F = 0 := by simp [sheafCorank, full]
  obtain ⟨s, near, s0, lt⟩ := (((((tendsto_const_nhds (x := height F)).div tendsto_id t0.ne').eventually_lt_const (u := (∫ v, f v) + ε)
    (((div_le_iff₀' t0).2 short).trans_lt (by linarith))).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT t0)).exists
  have c := z.trans_lt s0
  obtain ⟨π, sep⟩ := Vanishing.exists_separate_all F
  have T := Vanishing.tendsTo_sorted sep c
  have small : ∫ v, quantile F s v < (∫ v, f v) + ε := (integral_quantile_le c).trans_lt (near.trans_le' (by grw [z, ← hiddenDegree_nonneg]; simp))
  obtain ⟨n, a, b, k⟩ := ((T.cork.eventually_le_const p).and ((T.lenMod.eventually_le_const (half_pos p)).and (T.height.eventually_le_const small))).exists
  refine ⟨_, Class.sorted _ fun _ _ => images_move (fun _ => Ω.perm_mem _) m, a, ?_, k⟩
  grw [lenMod_le_add i j, d, lenMod_mono_left T.integrable ?_, b, add_halves]
  filter_upwards [tails, ae_lt_quantile_iff F] with v k e
  exact not_lt.1 fun l => ((e s c _ (quantile_nonneg ..)).2 (lt.trans_le (k _ ⟨quantile_nonneg .., l⟩))).false

theorem exists_locLen (h : Regular Ω f) (i : Integrable f) (n : 0 ≤ f) {ε : ℝ} (p : 0 < ε) :
    ∃ I : L.Sheaf Unit, images Ω.toClass I ∧ ∫ v, |locLen I v - f v| ≤ ε := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (2 * (∫ v, f v) + 3)
  obtain ⟨I, m, a, b, c⟩ := h η q
  have x := integrable_locLen I; have y := (integrable_lenTo I i).const_mul 2; have z := i.const_mul (2 * η - 1)
  refine ⟨I, m, (integral_mono_ae (x.sub i).abs ((x.add y).add z) ((ae_rk_mul_le I).mono fun v k => ?_)).trans ?_⟩
  · have := k (f v); have : 0 ≤ f v := n v; have := lenTo_nonneg I v (f v)
    simp only [sheafCorank, Nat.card_unique, Nat.cast_one] at a
    simp only [Pi.add_apply, Pi.sub_apply, abs_le]; constructor <;> nlinarith
  · have := hiddenDegree_nonneg I
    rw [hid] at this; rw [lenMod] at b
    rw [integral_add' (x.add y) z, integral_add' x y, integral_const_mul, integral_const_mul]; linarith

end Regular
end FiniteCoverTheory.Shadows.Low
