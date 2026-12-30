import Gln.GaussianModel.AllRanks.Chart.Decay.Product
import Gln.GaussianModel.AllRanks.Chart.Decay.Fixed

noncomputable section

namespace Grand.Tube

open MeasureTheory 𝔸 Limit Ample AtomicBall
open Matrix hiding vec single
open Test (transform)

variable {n : ℕ} [HasField n] {P ι κ : Type} [Setting n P] [Fintype κ] [Nonempty κ] {R T : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {ℓ : Fin 2 → ℕ}
  {χ : κ → ∀ i, AtomicBall n (.sym (M i)) → ℝ} {Ψ : ι → Test (Fin n × κ) ℂ}

def Sees {N : Window} (χ : AtomicBall n N → ℝ) (c : Chain n) : Prop := ∃ t ∈ c.times N.mod, χ (c.ball N t) ≠ 0

theorem sees_of_origin {N : Window} {χ : AtomicBall n N → ℝ} {c : Chain n} (h : Converges c N χ) (z : χ 0 ≠ 0) : Sees χ c := by
  by_contra e
  have : (c.times N.mod).indicator (fun t => χ (c.ball N t)) = 0 := funext fun t => Set.indicator_apply_eq_zero.2 fun m => by_contra fun z => e ⟨t, m, z⟩
  simp only [Converges, this, Pi.zero_apply, zero_sub, integrable_fun_neg_iff] at h
  simpa [z] using (integrable_indicator_iff measurableSet_Iic).1 h

theorem half_of_not_sees {N : Window} {χ : AtomicBall n N → ℝ} {c : Chain n} (h : Converges c N χ) (e : ¬Sees χ c) (φ) : χ 0 = 0 ∧ half χ φ c = 0 := by
  have z := not_not.1 (mt (sees_of_origin h) e)
  exact ⟨z, (total_eq (by simp [z]) c).trans (setIntegral_eq_zero_of_forall_eq_zero fun t m => mul_eq_zero_of_left (by_contra fun z => e ⟨t, m, z⟩) _)⟩

theorem exists_spaced_ne {N : Window} {χ : AtomicBall n N → ℝ} {c : Chain n} {r t : ℝ} (h : Sees χ c) (o : 0 ≤ r) (s : ∀ B, χ B ≠ 0 → B.Spaced r)
    (m : t ∈ c.times N.mod) (w : χ (c.ball N t) ≠ χ 0) : ∃ t ∈ c.times N.mod, χ (c.ball N t) ≠ χ 0 ∧ (0 < c.z → (c.ball N t).Spaced (Real.exp 2 * r)) := by
  by_contra! k
  obtain ⟨p, e⟩ := k t m w
  obtain ⟨u, -, z⟩ := h
  have l : r ≤ Real.exp 2 * r := le_mul_of_one_le_left o (Real.one_le_exp zero_le_two)
  have eq {u} (s : (c.ball N u).Spaced (Real.exp 2 * r)) : χ (c.ball N u) = χ 0 := by_contra fun z => (k u (mem_times_of_pos p ..) z).2 s
  have all (j : ℕ) : χ (c.ball N (u + c.z * j)) ≠ 0 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have := spaced_move (s _ ih) o zero_le_one
      rwa [Nat.cast_succ, mul_add, ← add_assoc, eq (by rwa [move_ball_eq, mul_one 2] at this), ← eq ((s _ z).mono l)]
  obtain ⟨j, v⟩ := exists_nat_ge ((t - u) / c.z)
  exact e (((precedes (mem_times_of_pos p ..) (sub_le_iff_le_add'.1 ((div_le_iff₀' p).1 v))).spaced o (s _ (all j))).mono l)

omit [Nonempty κ] in
theorem exists_common_bound (h : ∀ a, Basic R (fun i => .sym (M i)) (χ a)) : ∃ r : ι → ℝ, Bounded R r ∧ ∀ a i, (Window.sym (M i)).size ≤ r i ∧
    ∀ B, |χ a i B| ≤ r i ∧ (χ a i B ≠ 0 → B.Spaced (r i)) := by
  choose A u v using fun a => exists_weight_le (h a).weight
  choose r w p m using fun a => (h a).moderate
  choose C hC using fun a => ((h a).size.max ((u a).max ((Bounded.const (n + 1 : ℝ)).mul ((w a).big.pow 4)))).exists_le
  refine ⟨_, Bounded.self.big.pow (Finset.univ.sup C), fun a i => ?_⟩
  have := (hC a i).trans (big_pow_le _ (Finset.le_sup (f := C) (Finset.mem_univ a)))
  simp only [max_le_iff] at this
  refine ⟨this.1, fun B => ⟨(v a i B).trans this.2.1, fun z => (spaced_of_moderate ?_ (one_le_big _) this.2.2).1⟩⟩
  exact ⟨(m a i B z).radius.trans (le_big _), fun f e u w => (inv_anti₀ (p a i) (le_big _)).trans ((m a i B z).length f e u w)⟩

theorem exists_rescale {L : ℝ} (o : 1 ≤ L) (hT : Bounded T R) (T0 : ∀ i, 0 ≤ T i) :
    ∃ S : ι → ℝ, T = (L * S ·) ∧ Bounded S R ∧ (∀ i, 0 ≤ S i) ∧ ∀ {i}, 4 ≤ S i → 4 ≤ L * S i := by
  have p := one_pos.trans_le o
  have e (i) := mul_div_cancel₀ (T i) p.ne'
  exact ⟨(T · / L), (funext e).symm, hT.trans (((Bounded.const L).mul .self).congr e), fun i => div_nonneg (T0 i) p.le, fun l => by nlinarith⟩

variable (P) (h : ∀ a, Basic R (fun i => .sym (M i)) (χ a)) (s : Steady R M Ψ) (hT : Bounded T R) (T0 : ∀ i, 0 ≤ T i)

omit [Fintype κ] in
include h in
theorem bounded_level : Bounded R fun i => (M i : ℝ) := (h (Classical.arbitrary κ)).size.of_nonneg (fun _ => by positivity) fun i => den_le_size (.sym (M i))

include h s hT T0

theorem negligible_thin (adm : ∀ i, Admissible ℓ (Ψ i)) (thin : ∀ i c, 4 ≤ T i → (∀ a, Sees (χ a i) c) → ∀ a, ∀ t ∈ c.times (M i),
    χ a i (c.ball _ t) ≠ 0 → ¬(c.ball (.sym (M i)) t).Spans (M i ^ 2 * T i)) : Negligible R fun i => product P (χ · i) (Ψ i) := by
  obtain ⟨L, o, mul⟩ := exists_multiplies n
  obtain ⟨T, rfl, hT, T0, up⟩ := exists_rescale o hT T0
  obtain ⟨τ⟩ := nonempty_tiles (Fin n) κ one_pos
  obtain ⟨r, hr, common⟩ := exists_common_bound h
  obtain ⟨C, hC⟩ := exists_total_le n
  refine τ.negligible s (bounded_level h) hT T0 (u := fun a i θ p => half (χ a i) θ (chain p))
    (fun a I S e θ l d g => (basic_reindex (h a) e l).bounded_half P (fun k => Window.fits_of_level (d k) (d k))
      fun l => (g l).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun _ => Test.seminorm_le_gauge ..)
    (linearAt_product P h) (fun i θ => product_columns P h) 0 4 ((hr.mul (hr.big.pow C)).mul (.const 2)) fun i j y z l K g p => ?_
  have a₀ := Classical.arbitrary κ
  have K0 := (Test.gauge_nonneg ..).trans (g a₀)
  have r0 := (abs_nonneg _).trans ((common a₀ i).2 0).1
  have r1 := big_pos (r i)
  have z0 : 0 ≤ Limit.z p := (chain p).z_nonneg
  obtain ⟨four, l⟩ := max_le_iff.1 l
  by_cases sees : ∀ a, Sees (χ a i) (chain p)
  swap
  · exact (not_forall.1 sees).imp fun a e => by rw [(half_of_not_sees ((h a).converges i p) e _).2, abs_zero]; positivity
  obtain ⟨t₀, m₀, z₀⟩ := sees a₀
  have on := Tiles.onCells (y := y) l
  refine ((Tiles.independent (adm i).prime (adm i).ne (s.level i) (fun k X z _ => Multiplies.regular ((adm i).regular k X z)) z).exists_misses
    (mul _ (isFixed p)) on (T0 i)
    (S := {t | t ∈ (chain p).times (M i) ∧ ∃ a, χ a i ((chain p).ball _ t) ≠ 0}) ⟨t₀, m₀, a₀, z₀⟩
    fun t ⟨m, a, z⟩ => ⟨m, thin i _ (up four) sees a t m z⟩).imp fun a w => ?_
  have := hC (N := .sym (M i)) (c := chain p) (χ := χ a i) (ψ := τ.factor j y a) (T := T i) (common a i).1 (by linarith) (fun B => ((common a i).2 B).1)
    (fun t m z => ⟨((common a i).2 _).2 z, (w t ⟨m, a, z⟩).2⟩) (fun x => (Test.norm_le_gauge _ 0 x).trans (g a))
    fun x z => by linarith [(on a x z).1, sq_nonneg ‖real x‖]
  simp only [zeroMass, (w t₀ ⟨m₀, a₀, z₀⟩).1, integral_zero, mul_zero, sub_zero] at this
  exact this.trans_eq (by ring)

theorem negligible_thick {A : ℝ} (flat : ∀ i X, (Test.fieldFourierTransform (Ψ i)).mat X ≠ 0 → SpansBy A (X.map Prod.fst))
    (adm : ∀ i c, 4 ≤ T i → (∀ a, Sees (χ a i) c) → Admissible ℓ (Ψ i) ∨ ∃ a, χ a i 0 = 0)
    (thick : ∀ i c, 4 ≤ T i → (∀ a, Sees (χ a i) c) → ∀ a, ∀ t ∈ c.times (M i), χ a i (c.ball _ t) ≠ χ a i 0 → (c.ball (.sym (M i)) t).BlurLE (T i ^ 2) →
      Admissible ℓ (Ψ i) ∧ ¬(c.ball (.sym (M i)) t).Spaced (M i ^ 2 * T i)) : Negligible R fun i => product P (χ · i) (Ψ i) := by
  obtain ⟨L, o, mul⟩ := exists_multiplies n
  obtain ⟨T, rfl, hT, T0, up⟩ := exists_rescale (one_le_pow₀ (n := 3) o) hT T0
  obtain ⟨A, A0, spans⟩ := Multiplies.exists_flat n κ A
  obtain ⟨τ⟩ := nonempty_tiles (Fin n) κ (ε := (2 * (n + 1) * A)⁻¹) (by positivity)
  obtain ⟨r, hr, common⟩ := exists_common_bound h
  obtain ⟨l, C, hC⟩ := exists_faint_wide (Multiplies.basis n) L
  obtain ⟨D, hD⟩ := exists_faint_short (Multiplies.basis n) L
  have s' := s.dual (bounded_level h)
  have fit {i} {θ : Test (Fin n) ℝ} (d : θ.level ∣ M i) : (Window.sym (M i)).Fits θ.mirror := Window.fits_of_level (θ.level_mirror_dvd.trans d) (θ.level_mirror_dvd.trans d)
  refine (τ.negligible s' (bounded_level h) hT T0 (u := fun a i θ p => half (χ a i) θ.mirror (chain p) - χ a i 0 * (chain p).G θ.mirror)
    (F := fun i Θ => product P (χ · i) (transform Θ)) (fun a I S e θ l d g => ?_) (fun i => ?_) (fun i θ d => ?_) l (max 4 (n * (2 * A) ^ 2))
    ((hr.mul (((Bounded.const (Real.exp 2)).mul hr).big.pow (C + D))).mul (.const 4)) fun i j y z le K g p => ?_).congr
    fun i => congrArg _ (Test.transform_reflect_transform _)
  · have g (k) : Bounded S fun i => (θ i).mirror.gauge k :=
      let ⟨l, C, _, h⟩ := Test.gauge_mirror_le (Fin n) k; ((Bounded.const C).mul (g l)).of_nonneg (fun _ => Test.gauge_nonneg ..) fun _ => h _
    exact ((basic_reindex (h a) e l).bounded_half P (fun k => fit (d k)) fun l => (g l).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun _ => Test.seminorm_le_gauge ..).sub
      ((boundedTame_G (g _)).mul (((hr.comp e).trans l).of_abs_le fun _ => ((common a _).2 0).1))
  · obtain ⟨k, B, L⟩ := linearAt_product P h i
    obtain ⟨l, C, o, t⟩ := Test.seminorm_transform_le (Fin n × κ) ℂ k
    have d {Θ : Test (Fin n × κ) ℂ} (d : Θ.level ∣ M i) := Θ.level_transform_dvd.trans d
    have := L.nonneg
    refine ⟨l, B * (C * M i ^ Fintype.card (Fin n × κ)) ^ (root P : ℝ)⁻¹, by positivity, fun a b => by simp only [map_add, L.map_add (d a) (d b)],
      fun c _ a => by simp only [map_smul, L.map_smul c (d a)], fun {Θ} a => (L.norm_le (d a)).trans ?_⟩
    have := Θ.seminorm_nonneg l
    have := (transform Θ).seminorm_nonneg k
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    gcongr; grw [t, Nat.le_of_dvd (NeZero.pos _) a]
  · exact (product_transform P h d).trans (Finset.prod_congr rfl fun a _ => cls_eq_of_unit (by
      simp only [sub_sub_cancel]; exact Submodule.smul_mem _ (χ a i 0) (G_mem_units _)))
  have a₀ := Classical.arbitrary κ
  have K0 := (Test.gauge_nonneg ..).trans (g a₀)
  have r0 := (abs_nonneg _).trans ((common a₀ i).2 0).1
  have r1 := one_le_big (Real.exp 2 * r i)
  have r2 : r i ≤ Real.exp 2 * r i := le_mul_of_one_le_left r0 (Real.one_le_exp zero_le_two)
  have z0 : 0 ≤ Limit.z p := (chain p).z_nonneg
  simp only [max_le_iff] at le
  by_cases sees : ∀ a, Sees (χ a i) (chain p)
  swap
  · exact (not_forall.1 sees).imp fun a e => by simp only [half_of_not_sees ((h a).converges i p) e (τ.factor j y a).mirror, zero_mul, sub_zero, abs_zero]; positivity
  have on := Tiles.onCells (y := y) le.2
  have neg (X) : (Test.fieldFourierTransform (Ψ i)).mat ((twist n).1 * -X) = (transform (Ψ i)).reflect.mat X :=
    (Test.mat_transform ..).symm.trans (Test.reflect_apply (transform (Ψ i)) fun q => X q.1 q.2).symm
  have tr := Tiles.transverse A0 (fun X z => spans X (flat i _ ((neg X).trans_ne z))) z le.1.2
  have ind (adm : Admissible ℓ (Ψ i)) := Tiles.independent adm.prime adm.ne (s'.level i) (fun k X z _ => Multiplies.dual (adm.dual k _ ((neg X).trans_ne z))) z
  replace mul := mul _ (isFixed p)
  let S := {t | t ∈ (chain p).times (M i) ∧ ∃ a, χ a i ((chain p).ball _ t) ≠ χ a i 0}
  suffices ∃ a, Separates (chain p).core (τ.factor j y a) ∧ ∀ t ∈ S, Faint (M i) (chain p) (τ.factor j y a) (big (Real.exp 2 * r i) ^ (C + D) * Real.exp (-T i / 4) * K) t from
    this.imp fun a w => (abs_sub_half_le ((h a).converges_half i p (fit (τ.level_factor j y a))) (τ.level_factor j y a) (fun B => ((common a i).2 B).1) (by positivity) w.1
      fun t m z => w.2 t ⟨m, a, z⟩).trans_eq (by ring)
  rcases S.eq_empty_or_nonempty with e | ⟨t, m, a, w⟩
  · refine ((ind ((adm i _ (up le.1.1) sees).resolve_right fun ⟨a, z⟩ => ?_)).exists_core on tr mul).imp fun a w => ⟨w, by simp [e]⟩
    exact (sees a).elim fun t m => e.le ⟨m.1, a, z ▸ m.2⟩
  obtain ⟨t₀, m₀, w₀, sp⟩ := exists_spaced_ne (sees a) r0 (fun B => ((common a i).2 B).2) m w
  have ε0 : 0 ≤ big (Real.exp 2 * r i) ^ (C + D) * Real.exp (-T i / 4) * K := by positivity
  refine (exists_forall_of_mono (Q := fun a => Faint (M i) (chain p) (τ.factor j y a) _) (S := S ∩ Set.Iic t₀)
    ⟨t₀, ⟨m₀, a, w₀⟩, le_refl t₀⟩ (fun a _ _ _ l f => Faint.mono f ε0 l) ?_).imp fun b f =>
    have f₀ := f t₀ ⟨⟨m₀, a, w₀⟩, le_refl t₀⟩; ⟨f₀.core, fun t m => (le_total t t₀).elim (fun l => f t ⟨m, l⟩) (f₀.mono ε0)⟩
  rintro t ⟨⟨m, a, w⟩, u⟩
  have th := thick i _ (up le.1.1) sees a t m w
  rcases (chain p).z_nonneg.eq_or_lt' with s | s
  · exact tr.faint_sharp mul on (T0 i) s m fun x => (th ((isSharp_of_z s ..).blurLE (sq_nonneg _))).2
      (x.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ o three_ne_zero) (T0 i)) (sq_nonneg _)))
  replace sp := (precedes (N := .sym (M i)) m₀ u).spaced (by positivity) (sp s)
  by_cases b : ((chain p).ball (.sym (M i)) t).BlurLE ((L ^ 3 * T i) ^ 2)
  · refine hD mul (ind (th b).1) on s sp ((common a i).1.trans r2) (by linarith [le.1.1]) (th b).2 fun a => ?_
    grw [Test.gauge_mono _ l.zero_le, g a, big_pow_le _ (D.le_add_left C)]
  · refine hC mul tr (τ.level_factor j y) s sp ((common a i).1.trans r2) (by linarith [le.1.1])
      (fun x => b (x.mono (by rw [mul_pow, ← pow_mul]; gcongr; exact le_self_pow₀ o (by simp)))) fun a => ?_
    grw [g a, big_pow_le _ (C.le_add_right D)]

end Grand.Tube
