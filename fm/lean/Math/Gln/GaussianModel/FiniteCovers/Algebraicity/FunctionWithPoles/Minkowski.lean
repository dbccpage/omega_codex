import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.PoleDepthBoundsLeak
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.LargeCommonDivisors

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {R : Carrier I} {L : MarkedPrimeParameters I X} (D : Poles L) (T : Theory I X) {a a' e μ t v : I.K}
  (ha : 0 < a) {K : T.gen.Noise (int I)}

structure Ready (K : T.gen.Noise (int I)) (e μ : I.K) : Prop extends D.Bounds T ha μ where
  one : 1 ≤ a
  tight : D.Tight T K a e
  low : ∃ v, v + D.step a < 0 ∧ K ≤ T.piece (D.line ha) (L.w + L.m) 0 v

abbrev resWidths : D.Res.Widths := (Widths.const _ L.m).pow _

variable {D T ha}

theorem Ready.map_inK_le_piece (h : D.Ready T ha K e μ) (ht : 0 ≤ t) (hv : 0 ≤ v) {q} (hq : q ∈ D.Q) : K.map (D.inK q) ≤ T.piece (D.sub ha) t 0 v := by
  obtain ⟨x, lt, le⟩ := h.low
  exact (Noise.map_mono (le.trans (T.piece_mono _ 0 (by linarith) (by linarith)))).trans
    (D.map_inK_piece_le_piece T ha hq t 0 (v := (x - D.step a) / 2) (by linarith))

theorem Ready.exists_point (h : D.Ready T ha K e μ) (ha' : 0 < a') {p : I.P} (free : (D.total ha' (.id _) D.resWidths).Free p none)
    {c u s : I.K} (pc : 0 < c) (hc : p.log ≤ c.log) (le : c * a' ≤ a) (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ L.m)
    (big : Fintype.card X.G * ((Fintype.card X.G * μ + e) / u + 1) < D.Q.card.val * (s - 3)) :
    ∃ ρ α, T.IsVector (D.total ha' (.id _) D.resWidths) p none 0 (3 * u) (couple ρ α) ∧ (∀ q, (D.res q ρ).val.size ≤ L.m) ∧
      (D.Q.family.mean fun q => ((D.res q ρ).val.gcd (q.ofSize L.m)).size) ≤ s := by
  classical
  set M := D.total ha (.id _) D.resWidths
  have pm := L.m_pos; have pw := L.w_pos
  have gap : T.rk.gap ((T.gen.box D.resWidths 0).prod (D.ys T 0)) (T.piece M 0 0 u) ≤ (Fintype.card X.G * μ + e) / u := by
    obtain ⟨H, hH, l⟩ := D.add_all T ha (.id _) D.resWidths h.tight le_rfl 0 0 (T.ht_piece M 0 0 u) fun q hq =>
      Noise.map_le_iff.2 fun x k => by
        rw [Hom.comp_app, Hom.inr_app]
        exact D.sub_le_total T ha _ _ 0 0 hu (h.map_inK_le_piece le_rfl le_rfl hq (Noise.app_mem_map _ k))
    have := T.le_h0 M (t := 0) u (sup_le ((Noise.prod_mono le_rfl (D.ys_le_gen_box_widths T 0)).trans box_prod.ge) (T.piece_le ..)) hH
    rw [le_div_iff₀ hu, Rank.gap]
    rw [Pretheory.height] at l
    linarith [mul_le_mul_of_nonneg_left (h.h1_le (w := L.w + 0) ⟨by linarith, by linarith⟩) (X.card_pos I).le]
  let W := D.resWidths.prod (Conj.widths X L.w)
  let g : (D.Res.prod (Conj I X)).Hom (D.Res.prod D.Vars) := .prodMap (.id _) (.inl _ _)
  have near (S : Finset X.G) : T.rk.Nearly (T.gen.box W 0) (S.card * ((Fintype.card X.G * μ + e) / u)) fun x =>
      ∀ σ ∈ S, ((Hom.prodMap (.id _) (D.perm σ)).comp g) x ∈ T.piece M 0 0 u := by
    induction S using Finset.induction with
    | empty => exact (T.rk.nearly (P := fun _ => True) (by simp)).mono (by simp) (by simp)
    | insert σ S k ih =>
      refine (((T.rk.nearly_mem.2 gap).comp (V := T.gen.box W 0) ((Hom.prodMap (.id _) (D.perm σ)).comp g) ?_).and ih).mono
        (by simp [k, add_mul, add_comm]) fun x _ h => (Finset.forall_mem_insert ..).2 h
      simp +contextual [W, g, ys]
  obtain ⟨Z, hZ, mem⟩ := near .univ
  rw [Rank.gap_eq, Finset.card_univ, show T.rk.dim (T.gen.box W 0) = D.Q.card.val * L.m + Fintype.card X.G * L.w by
    simp [W, T.rk.dim_pi _ fun _ => T.gen.β L.m, T.rk.dim_β pm.le, T.rk.dim_β pw.le]] at hZ
  obtain ⟨x, l₁, l₂⟩ := exists_between (a₁ := D.Q.card.val * (L.m + 3 - s) + Fintype.card X.G * (L.w + 1))
    (a₂ := T.rk.dim (T.gen.box W 0 ⊓ Z)) (by linarith)
  obtain ⟨E, hE, inv, mean⟩ := D.exists_index.choose_spec.2.2.2
  obtain ⟨bad, card, small⟩ := exists_bad D.Q.card (Fintype.card X.G) hE pm.le pw.le (mul_nonneg D.card_pos.le hs) (x := x)
    (by push_cast; linarith)
  obtain ⟨α, good, holds, vec⟩ := T.exists_vector_notMem (g := g) (t := 0) (u := 2 * u) (u' := 3 * u) free (by linarith)
    (inf_le_left (a := T.gen.box W 0) (b := Z)) 0 (fun ξ hξ σ _ => Noise.map_le_iff.2 fun x k => by
      obtain ⟨r, pr, rfl⟩ := Index.K.exists_log_eq (a := ξ) (b := c) (by rw [abs_of_nonneg hξ.1]; linarith [hξ.2])
      have r₁ : 1 ≤ r := (Index.K.log_le_log_iff one_pos pr).1 (by simpa using hξ.1)
      have r₂ : r ≤ c := (Index.K.log_le_log_iff pr pc).1 (by linarith [hξ.2])
      have m := (D.maps_turn ha (.id _) D.resWidths ha' σ⁻¹ (s := r) (by nlinarith) (by nlinarith)).turn σ
      rw [Marking.turn_turn, inv_mul_cancel, Marking.turn_one] at m
      rw [Noise.mem_inf] at k
      have := T.map_piece_le m 0 (t := 0) (t' := 0) (u := u) (u' := 2 * u) (by simp +contextual [Noise.map_le_iff, box_eq])
        (by nlinarith) (Noise.app_mem_map _ (mem x k.1 k.2 σ (by simp)))
      rwa [zero_add, show Hom.prodMap (.id _) (D.perm σ⁻¹) (((Hom.prodMap (.id _) (D.perm σ)).comp g) x) = g x by
        simp [g, Conj.ext_iff]] at this) bad card l₂
    (by linarith [mul_nonneg D.card_pos.le (sub_nonneg.2 hs'), D.card_pos, X.card_pos I, mul_pos (X.card_pos I) pw])
  refine ⟨Hom.fst _ _ α, _, by simpa [g] using vec, fun q => (holds.fst.eval _).size_le (.inr pm.le), ?_⟩
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (small α good holds)) D.card_pos
  exact (mean _ (by fun_prop)).trans (N.sum_congr _ fun j lt => by rw [res, index, (inv j lt).2]; rfl)

theorem Ready.filtered (h : D.Ready T ha K e μ) (g : R.Hom D.Res) (w) {ε η φ} (rigid : D.Rigid T ha t ε⁻¹ η φ) (ht : t ∈ Icc 0 L.w)
    (top : a + D.step a < ε⁻¹) (hμ : Fintype.card X.G * (2 * μ) ≤ ε⁻¹) (small : Fintype.card X.G * η + e ≤ ε ^ 2) :
    (D.ext ha g).Filtered T w t ε (D.ys T t) φ where
  le_box := D.ys_le_gen_box_widths T t
  neutral := ((Pretheory.Neutral.β _).pi _).map _
  whole := D.sub_eq_box T ha t 0 top
  gap_le := by
    obtain ⟨v, lt, le⟩ := h.corank_neg (w := L.w + t) 0 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [T.corank_eq, base_width, box_zero] at le
    grw [ext_sub, ← D.conj_le T ha t 0 lt, ys, Rank.gap_map_le, Rank.gap_conj, le, hμ]
  internal := rigid.internal
  last := by
    have := D.step_pos ha
    exact (rigid.le ⟨by linarith, le_rfl⟩).trans (by rw [T.h1_eq_zero _ _ (by rw [down_line]; linarith), mul_zero])
  sub_le h k _ := rigid.sub_le 0 h k
  shortfall {v r} hv _ := by
    obtain ⟨H, hH, l⟩ := D.add_all T ha g w h.tight ht.1 r v ((T.ht_piece (D.sub ha) t 0 v).map (.inr R _)) fun q hq =>
      (Noise.map_map _).ge.trans (Noise.map_mono (h.map_inK_le_piece ht.1 hv.1 hq))
    have e : (T.gen.box w r).prod (D.ys T t) ⊔ (T.piece (D.sub ha) t 0 v).map (.inr R _) =
        (T.gen.box w r).prod (T.piece (D.sub ha) t 0 v ⊔ D.ys T t) := by simp only [Noise.prod, Noise.map_sup]; ac_rfl
    rw [e] at hH l
    rw [Extension.gain_inr, Rank.gap, ← Noise.map_sup, T.rk.dim_map_of_injective (by simp), T.rk.dim_map_of_injective (by simp),
      sup_comm (D.ys T t), Pretheory.height] at l
    refine ⟨H, by simpa using hH.map (.snd _ _), ?_⟩
    simp only [ext_sub] at l ⊢
    linarith [rigid.ge hv]
  exact {r} _ := by
    have tight : D.Tight T (T.gen.β (L.w + L.m)) a 0 := by
      have : D.miss T (T.gen.β (L.w + L.m)) a none = fun _ => 0 := funext fun q =>
        Rank.gap_of_le _ (le_sup_of_le_right (T.deep_le.trans (T.hat_beta _).ge))
      simp [Tight, this]
    obtain ⟨H, hH, l⟩ := D.add_res T ha g w tight (.box w r) ((Pretheory.Ht.box D.widths t).map (.inr R _))
      (fun q _ => (Noise.map_map _).ge.trans (Noise.map_mono ((Noise.map_mono (β_mono (by linarith [ht.1]))).trans (D.map_inK_le_box _ t q))))
      fun γ => (Noise.map_map _).ge.trans (Noise.map_mono ((Noise.map_mono (β_mono (by linarith [ht.1]))).trans (D.map_inY_le_box _ t γ)))
    rw [Extension.gain_inr, add_zero, add_zero, add_zero] at l
    exact le_of_add_le_of_nonneg_left l hH.nonneg

end FiniteCoverTheory.DivisibilityMarkings.Poles
