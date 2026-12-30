import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ConeRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.BoundaryRemoval

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport
open Transport.Frame (KilledByEquation killedByEquation_iff form_pow power)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Mods (tw res)
open scoped Grand.GradedComplexes

variable (d : ℕ) [NeZero d]

irreducible_def price : ℝ := ((Frame.exists_rounds d 2).and (Frame.eventually_killed d 2)).exists.choose

theorem frames : HasFrames d 2 (price d) := by rw [price]; exact ((Frame.exists_rounds d 2).and (Frame.eventually_killed d 2)).exists.choose_spec.1

theorem price_one_le_frameConstant : 1 ≤ price d := (frames d).1

def slight : ℝ := (20 * price d)⁻¹

theorem slight_pos : 0 < slight d := by have := price_one_le_frameConstant d; unfold slight; positivity

theorem slight_le : slight d ≤ (price d)⁻¹ := by have := price_one_le_frameConstant d; unfold slight; gcongr; linarith

theorem slight_le_one : slight d ≤ 1 := (slight_le d).trans (inv_le_one_of_one_le₀ (price_one_le_frameConstant d))

variable {d} {P ι : Type} [Divisors P] [Fintype ι] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g Z G : Deg H} {E A : Y.Cx H} {D : Set (P → ℝ)}
  {t : Test H} {b θ : ι → ℝ} {a a' x y : ℝ} {σ : Stability (Y.Cx H)}

local notation "𝐜" => price d

def twisted (t : Test H) (g : Deg H) : Test H := t ∘ₗ .funLeft ℝ ℝ (g + ·)

omit [NeZero d] in
theorem value_twisted : value (twisted t g) E = value t ((tw g).obj E) := congrArg t (funext fun a => ((Frame.chi_shift ..).trans (congrArg _ (add_comm a g))).symm)

omit [NeZero d] in
theorem small_insert (s : AreSmall Y D g) (p : 0 ≤ Z.1) (k : Dom (Y.all.rich H) g Z) : AreSmall Y (insert Z.1 D) g := Set.forall_mem_insert.2 ⟨⟨p, Z, rfl, k⟩, s⟩

variable (am : IsAmple (X.self.all.rich H) h)
include am

theorem price_areSmall_inv_smul_of_areSmall (s : AreSmall X.self D (slight d • h)) : AreSmall Y D (𝐜⁻¹ • h) :=
  AreSmall.more (Y := Y) (x := slight d) (h := h) s am.nef (by simp) (by have := price_one_le_frameConstant d; positivity) (slight_le d)

omit [NeZero d] in
theorem bounded_two {f} (k : Bounded X t D h f) : Bounded X t D ((2 : ℝ) • h) f := fun _ _ e => k (e.less (by simpa [two_smul] using! am.nef))

theorem share_gauge (s : IsShare σ E A h 𝐜 x (Y.all.rich H)) (x0 : 0 ≤ x) (p : 0 ≤ y) (q : y ≤ 1) : gauge h y A ≤ 2 * x * gauge h y E := by
  have g0 : 0 ≤ gauge h y E := gauge_nonneg p
  have : thinAt h y A ≤ x * gauge h y E := thin_le_of (by positivity) fun z u n => by grw [s.3 z p q (.refl ((Y.all.rich H).nef.smul_mem p am.nef)), loss_le_thin u n]; rfl
  simp only [Transport.gauge] at this ⊢
  grw [this, s.2]; linarith [mul_nonneg x0 (show 0 ≤ thinAt h y E from thin_nonneg ..)]

theorem share_thick (s : IsShare σ E A h 𝐜 x (Y.all.rich H)) (x0 : 0 ≤ x) (k : IsThick E) : IsThick A :=
  (isThick_iff (Y := Y) am).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) fun _ m =>
    (le_add_of_nonneg_right (mul_nonneg m.1.le (size_nonneg h A))).trans (share_gauge am s x0 m.1.le m.2))
      (by simpa using! ((k.tendsto (h := h) am.nef).add ((tendsto_id'.2 nhdsWithin_le_nhds).mul_const (size h E))).const_mul (2 * x))

theorem share_le (r : Rounds h 2 𝐜 σ) (small : AreSmall X.self (insert Z.1 D) (slight d • h)) (fine : IsFine D h E) (s : IsShare σ E A h 𝐜 x (Y.all.rich H)) (x0 : 0 ≤ x)
    (k : KilledByEquation Z A) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (bound : Bounded X t (insert Z.1 D) h fun _ E => a * size h E + gauges h b θ E) :
    |value t A| ≤ 𝐜 * a * size h A + 2 * 𝐜 * (2 * x * gauges h b (2 * θ ·) E) := by
  have := price_one_le_frameConstant d; have w' := w.mul two_pos (x := 1) (by simp)
  grw [(r.part (price_areSmall_inv_smul_of_areSmall am small) fine s.1 ((killedByEquation_iff (small _ (.inl rfl)).1).1 k) (share_thick am s x0 fine.thick)).le w a0 (by positivity) (bounded_two am bound),
    gauges_le w' fun i => share_gauge am s x0 (w'.pos i).le (w'.le i)]

variable (big : X.IsBig H) (small : AreSmall X.self D (slight d • h))
include big small

theorem bounded_chain {S : ℕ → Deg H} {k : ℕ} (zero : S 0 = 0) (up : ∀ j, 0 ≤ (S (j + 1) - S j).1) (dom : ∀ i j, i ≤ j → j ≤ k → Dom (X.self.all.rich H) (slight d • h) (S j - S i))
    (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (each : ∀ j < k, Bounded X t (insert (S (j + 1) - S j).1 D) h fun _ E => a * size h E + gauges h b θ E) :
    Bounded X t (insert (S k).1 D) h fun _ E => 2 * 𝐜 ^ 3 * a * size h E + 168200 * k * 𝐜 ^ 5 * gauges h b (2 * θ ·) E := fun Y E fine => by
  obtain ⟨σ, r⟩ := (frames d).2 big am Y
  have := price_one_le_frameConstant d
  have prod n : 0 ≤ (S n).1 ∧ ∏ j ∈ range n, (Y.all.cox H).form (S (j + 1) - S j) = (Y.all.cox H).form (S n) := by
    induction n with
    | zero => simp [zero, Tests.Cox.form_zero]
    | succ n ih => exact ⟨ih.1.trans (sub_nonneg.1 (up n)), by rw [prod_range_succ, ih.2, ← (Y.all.cox H).form_add ih.1 (up n), add_sub_cancel]⟩
  obtain ⟨I, Q, i⟩ := r.exists_images (y := fun j => (Y.all.cox H).form (S (j + 1) - S j)) (fun _ => Tests.Cox.form_g ..) dom (r.narrow fine.regular)
  have sum := i.sum (additive_value t) le_rfl
  rw [(additive_value t).zero (i.last ((prod k).2 ▸ (killedByEquation_iff (prod k).1).2
    (r.kills (price_areSmall_inv_smul_of_areSmall am (small_insert small (prod k).1 (by simpa [zero] using dom 0 k))) fine (.inl rfl)))), sub_zero] at sum
  grw [← sum, abs_sum_le_sum_abs, sum_le_sum fun j m => have l := mem_range.1 m
    share_le am r (small_insert small (up j) (dom _ _ j.le_succ l)) (fine.fewer (Set.subset_insert ..)) (i.cokernel r.1 l) (by positivity) (i.step j l).2.1 w a0 (each j l),
    sum_add_distrib, ← mul_sum, i.sum_size r.1 le_rfl, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bounded_twisted (dom : Dom (X.self.all.rich H) ((1 : ℝ) • h) g) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (k : Bounded X t D h fun _ E => a * size h E + gauges h b θ E) :
    Bounded X (twisted t g) D h fun _ E => 𝐜 * cost d 1 * a * size h E + 2 * 𝐜 * cost d 1 * gauges h b (2 * θ ·) E := fun _ _ fine => by
  have c0 := cost_twist_constant_pos d 1
  refine (Bounded.shorter (a := cost d 1 * a) (fun Y E fine => ?_) (frames d) big am (price_areSmall_inv_smul_of_areSmall am small) (w.heavier c0.le) (by positivity) fine).trans_eq
    (by simp only [gauges, mul_assoc, ← mul_sum])
  grw [value_twisted, k (Y := Y) (IsFine.twisted (Y := Y) (k := (1 : ℝ) • h) (by simpa [two_smul] using fine) dom)]
  dsimp only
  grw [size_tw (A := Y.all.rich H) am.nef dom, gauges_le (C := cost d 1) (h' := h) (θ' := θ) (E' := E) w fun i => by
    have := w.pos i
    simp only [Transport.gauge, thinAt]; grw [size_tw (A := Y.all.rich H) am.nef dom, thin_tw (A := Y.all.rich H) am.nef dom]; linarith]
  simp only [gauges, mul_assoc, ← mul_sum]; linarith

theorem bounded_cone (p : 0 ≤ Z.1) (dom : Dom (X.self.all.rich H) (slight d • h) (power d • 2 • Z)) (one : Dom (X.self.all.rich H) ((1 : ℝ) • h) Z)
    (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (k : Bounded X t (insert (power d • 2 • Z).1 D) h fun _ E => a * size h E + gauges h b θ E) :
    Bounded X (t - twisted t (-Z)) D ((2 : ℝ) • h) fun _ E => 𝐜 * cost d 1 * a * along h Z E + 2 * 𝐜 * (cost d 1 + 1) * gauges h b (2 * θ ·) E := fun Y E fine => by
  have := price_one_le_frameConstant d; have w' := w.mul two_pos le_rfl
  have tri := Tests.Mods.ext_res' ((Y.all.cox H).form Z) E
  rw [Tests.Cox.form_g] at tri
  have splits := ((Frame.exists_rounds d 2).and (Frame.eventually_killed d 2)).exists.choose_spec.2
  rw [← price_def] at splits
  replace splits := splits (Y := Y) (Z := 2 • Z) big am (nsmul_nonneg p 2) (price_areSmall_inv_smul_of_areSmall am (small_insert small (nsmul_nonneg (nsmul_nonneg p 2) _) dom))
    (IsFine.twisted (Y := Y) (k := (1 : ℝ) • h) (by simpa [two_smul] using fine) one.neg) (fine.less (by simpa [two_smul] using! am.nef)) tri
    (by rw [KilledByEquation, ← form_pow p, sq]; exact Tests.Mods.kills_twist_obj.2 (Tests.Mods.kills_cone ..))
  change |value t E - value (twisted t (-Z)) E| ≤ _
  grw [value_twisted, additive_value t tri, add_sub_cancel_left, splits.le w a0 (by positivity) (bounded_two am k), size_tw (A := Y.all.rich H) am.nef one.neg, size_res,
    gauges_le (C := cost d 1 + 1) (h' := h) (θ' := (2 * θ ·)) (E' := E) w' fun i => by
      have := w.pos i
      simp only [Transport.gauge, thinAt]
      grw [(isSize_size h).le₃ tri, (isSize_thin ..).le₃ tri, size_tw (A := Y.all.rich H) am.nef one.neg, thin_tw (A := Y.all.rich H) am.nef one.neg]; linarith,
    show ((Y.all.cox H).form Z).x = Y.all.of Z 1 from ite_eq_left p, Tests.Cox.form_g]
  exact le_of_eq (by dsimp only; ring)

set_option maxHeartbeats 600000 in
theorem bounded_even {K : ℕ} (K0 : 0 < K) (p : 0 ≤ G.1) (dom : Dom (X.self.all.rich H) (slight d • h) (K • G)) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (a1 : 0 ≤ a')
    {b' θ' : ι → ℝ} (v : Weighs b' θ' (1 / 2)) (inner : Bounded X t D ((2 : ℝ) • h) fun _ E => 0 * size h E + K * a * along h G E + gauges h b θ E)
    (outer : Bounded X t (insert (K • G).1 D) h fun _ E => a' * size h E + gauges h b' θ' E) : Bounded X t D h fun _ E =>
      (1029 * cost d 1 * 𝐜 ^ 6 * a + 145 * 𝐜 ^ 3 * a') * size h E + 580 * 𝐜 ^ 3 * (gauges h b (2 * θ ·) E + gauges h b' (2 * θ' ·) E) := fun Y E fine => by
  obtain ⟨σ, r⟩ := (frames d).2 big am Y
  have c1 := price_one_le_frameConstant d; have k1 := cost_one_le_constant d 1; have s0 := slight_pos d; have := size_nonneg h E; have := Real.two_le_pi; have w' := w.mul two_pos (x := 1) (by simp)
  have root (n : ℕ) : Dom (Y.all.rich H) ((n / K * slight d) • h) (n • G) := (dom.smul (x := n / K) (by positivity)).congr (e' := by match_scalars; field_simp)
  have less {n : ℕ} (l : n ≤ K) : n / K * slight d ≤ slight d := mul_le_of_le_one_left s0.le (div_le_one_of_le₀ (mod_cast l) K.cast_nonneg)
  obtain ⟨I, Q, i⟩ := r.exists_images (y := fun _ => (Y.all.cox H).form G) (d := (· • G)) (k := K) (by simp [add_smul]) (fun a c l top => by
    rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact (root _).of_le am.nef (less (by omega))) (r.narrow fine.regular)
  obtain ⟨j, l, best⟩ := exists_le_of_sum_le (nonempty_range_iff.2 K0.ne') (f := fun j => size h (Q j)) (g := fun _ => 2 * 𝐜 ^ 2 * size h E / K)
    ((i.sum_size r.1 le_rfl).trans_eq (by simp; field_simp))
  rw [mem_range] at l
  obtain ⟨T, tri, above, dies⟩ := i.quot j l.le
  rw [prod_const, card_range, form_pow p] at dies
  have image := i.image r.1 l.le
  have thick := share_thick am image (by positivity) fine.thick
  have loss := i.loss_le r.1 am.nef l ⟨by positivity, less K0⟩ (by simpa only [one_smul] using! root 1)
  rw [show ((Y.all.cox H).form G).x = Y.all.of G 1 from ite_eq_left p, Tests.Cox.form_g] at loss
  have even : K * (along h G (I j) + (1 : ℕ) / K * slight d * size h (I j)) ≤ 1029 * cost d 1 * 𝐜 ^ 5 * size h E := by
    grw [along, loss, r.mass_le, r.mass_le, best, image.2, slight_le_one]
    calc _ = (14 * cost d 1 * 𝐜 ^ 4 + 870 * cost d 1 * 𝐜 ^ 5 + 145 * 1 * 𝐜 ^ 2) * size h E := by push_cast; field_simp; ring
      _ ≤ (14 * cost d 1 * 𝐜 ^ 5 + 870 * cost d 1 * 𝐜 ^ 5 + 145 * cost d 1 * 𝐜 ^ 5) * size h E := by gcongr <;> simp
      _ = _ := by ring
  grw [additive_value t tri, abs_add_le, share_le am r (small_insert small (nsmul_nonneg p K) dom) fine (r.pieces (r.narrow fine.regular).mono tri (i.narrow j l.le).below.mono above).2
    (by positivity) (KilledByEquation.mono dies (nsmul_nonneg p j) (nsmul_le_nsmul_left p l.le)) v a1 outer,
    (r.cone (price_areSmall_inv_smul_of_areSmall am small) fine image.1.zero image.1 image.1.2.above.cuts.isExt thick).le_along w le_rfl (by positivity) (by positivity)
      ⟨by positivity, (less K0).trans (slight_le_one d)⟩ p (by simpa only [one_smul] using! root 1) inner,
    gauges_le w' fun k => share_gauge am image (by positivity) (w'.pos k).le (w'.le k)]
  grw [(r.pieces (r.narrow fine.regular).mono tri (i.narrow j l.le).below.mono above).2.2]
  push_cast at even ⊢; linarith only [mul_le_mul_of_nonneg_left even (by positivity : 0 ≤ 𝐜 * a)]

end FormsAsCovers.Summit.Layers
