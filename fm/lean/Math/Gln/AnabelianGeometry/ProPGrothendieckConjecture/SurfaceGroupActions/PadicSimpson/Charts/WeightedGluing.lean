import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialGrowth
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.OneHole

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [IsUltrametricDist L]
theorem ratFunc_eventually_eval_mul (r s : RatFunc (Qb p)) : ∀ᶠ z in cofinite, (r * s).eval (RingHom.id _) z = r.eval (RingHom.id _) z * s.eval (RingHom.id _) z := by
  filter_upwards [eventually_cofinite_eval_ne_zero r.denom_ne_zero, eventually_cofinite_eval_ne_zero s.denom_ne_zero] with z h1 h2 using RatFunc.eval_mul _ _ h1 h2
theorem ratFunc_eventually_eval_sub (u v : RatFunc (Qb p)) : ∀ᶠ z in cofinite, (u - v).eval (RingHom.id _) z = u.eval (RingHom.id _) z - v.eval (RingHom.id _) z :=
  (eventually_ratFunc_eval_add (u - v) v).mono fun z e => by rw [sub_add_cancel] at e; rw [e, add_sub_cancel_right]
theorem exists_ratFunc_eventually_eval_sub_and_inv (a : Qb p) : ∃ x y : RatFunc (Qb p), ∀ᶠ z in cofinite, z - a ≠ 0 ∧ x.eval (RingHom.id _) z = z - a ∧ y.eval (RingHom.id _) z = (z - a)⁻¹ := by
  refine ⟨_, _, ((eventually_cofinite_ne a).and ((eventually_cofinite_eval_div (X - C a) 1 one_ne_zero).and (eventually_cofinite_eval_div 1 (X - C a) (X_sub_C_ne_zero a)))).mono fun z h => ⟨sub_ne_zero.2 h.1, h.2.1.trans (by simp), h.2.2.trans (by simp)⟩⟩
theorem exists_ratFunc_weighted_gluing (ι : Qb p →+* L) (hι : ∀ x, ‖ι x‖ = ‖x‖) {n : ℕ} (Y : Fin n → Set (Qb p)) (a : Fin n → Qb p) (f : Fin n → RatFunc (Qb p)) (φ : Qb p → L) (δ : ℝ)
    (hY : ∀ i, IsAffinoidOrLineDomain p (Y i)) (cv : ∀ᶠ z in cofinite, ∃ i, z ∈ Y i)
    (h : ∀ᶠ z in cofinite, ∀ i, z ∈ Y i → ‖ι (z - a i) * φ z - ι ((f i).eval (RingHom.id _) z)‖ ≤ δ ∧ ∀ j, ‖z - a i‖ ≤ ‖z - a j‖) :
    ∃ u : RatFunc (Qb p), ∀ᶠ z in cofinite, ∀ i, z ∈ Y i → ‖ι (z - a i) * (φ z - ι (u.eval (RingHom.id _) z))‖ ≤ δ := by
  classical
  obtain ⟨a₀, i, ha⟩ := cv.exists
  choose x y hx using fun i => exists_ratFunc_eventually_eval_sub_and_inv (a i)
  let G : Finset (Fin n) → Prop := fun I => i ∈ I ∧ IsAffinoidOrLineDomain p (⋃ j ∈ I, Y j) ∧ ∃ u : RatFunc (Qb p), ∀ᶠ z in cofinite, ∀ j ∈ I, z ∈ Y j → ‖ι (z - a j) * (φ z - ι (u.eval (RingHom.id _) z))‖ ≤ δ
  have g0 : G {i} := ⟨by simp, by simpa using hY i, y i * f i, by
    filter_upwards [h, hx i, ratFunc_eventually_eval_mul (y i) (f i)] with z h1 h2 h3 j hj m
    obtain rfl := Finset.mem_singleton.1 hj
    rw [h3, h2.2.2, mul_sub, ← map_mul, mul_inv_cancel_left₀ h2.1]; exact (h1 j m).1⟩
  obtain ⟨I, mI, hI⟩ := Finset.exists_max_image (Finset.univ.filter G) Finset.card ⟨_, by simpa using g0⟩
  obtain ⟨iI, aI, u, hu⟩ := (Finset.mem_filter.1 mI).2
  have dj : ∀ j k z, z ∈ Y j → z ∈ Y k → j ∈ I → k ∈ I := fun j k z zj zk jI => by_contra fun kI => by
    obtain ⟨af, sp⟩ := m1_holds₃ p _ _ aI (hY k) ⟨z, Set.mem_biUnion jI zj, zk⟩
    have s : IsSmallOffFiniteSet p ((⋃ j ∈ I, Y j) ∩ Y k) (f k - x k * u) δ := by
      filter_upwards [h, hu, hx k, ratFunc_eventually_eval_sub (f k) (x k * u), ratFunc_eventually_eval_mul (x k) u] with w h1 h2 h3 h4 h5 m
      obtain ⟨j, b, c⟩ := Set.mem_iUnion₂.1 m.1
      have h6 : ‖ι (w - a k) * (φ w - ι (u.eval (RingHom.id _) w))‖ ≤ δ := by
        refine le_trans ?_ (h2 j b c)
        rw [norm_mul, norm_mul, hι, hι]; gcongr; exact (h1 k m.2).2 j
      rw [h4, h5, h3.2.1, ← hι]
      convert ultrametric_norm_sub_le_of_le₇ h6 (h1 k m.2).1 using 2
      rw [map_sub ι (RatFunc.eval _ _ _), map_mul]; ring
    obtain ⟨v, v1, v2⟩ := sp _ _ s
    have : G (insert k I) := ⟨Finset.mem_insert_of_mem iI, by rwa [Finset.set_biUnion_insert, Set.union_comm], u + y k * v, by
      filter_upwards [h, hu, hx k, ratFunc_eventually_eval_sub (f k) (x k * u), ratFunc_eventually_eval_mul (x k) u, v1, v2, ratFunc_eventually_eval_sub (f k - x k * u) v, eventually_ratFunc_eval_add u (y k * v), ratFunc_eventually_eval_mul (y k) v]
        with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 j m mj
      rw [h9, h10, h3.2.2, map_add, ← sub_sub, mul_sub, ← map_mul]
      rcases Finset.mem_insert.1 m with rfl | m
      · rw [h8, h4, h5, h3.2.1, ← hι] at h7
        convert ultrametric_norm_add_le_of_le₁₀ (h7 mj) (h1 j mj).1 using 2
        rw [mul_inv_cancel_left₀ h3.1, map_sub ι _ (RatFunc.eval _ _ _), map_sub ι (RatFunc.eval _ _ _), map_mul]; ring
      · refine ultrametric_norm_sub_le_of_le₇ (h2 j m mj) (le_trans ?_ (h6 (Set.mem_biUnion m mj)))
        rw [hι, ← mul_assoc, norm_mul, norm_mul, norm_inv]
        exact mul_le_of_le_one_left (norm_nonneg _) (mul_inv_le_one_of_le₀ ((h1 j mj).2 k) (norm_nonneg _))⟩
    have := hI _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)
    rw [Finset.card_insert_of_notMem kI] at this
    omega
  exact ⟨u, hu.mono fun z k j m => k j (line_cover_connected Y hY cv (· ∈ I) dj ha m iI) m⟩
theorem exists_partial_fractions_simple_poles (u : RatFunc (Qb p)) (B : Finset (Qb p)) (M : ℝ) (h : ∀ᶠ z in cofinite, ∃ a ∈ B, ‖(z - a) * u.eval (RingHom.id _) z‖ ≤ M) :
    ∃ c : Qb p → Qb p, ∀ᶠ z in cofinite, u.eval (RingHom.id _) z = ∑ b ∈ B, c b * (z - b)⁻¹ := by
  classical
  obtain ⟨_, a₀, h₀, -⟩ := h.exists
  have e : ∀ᶠ z in cofinite, (algebraMap _ _ (Lagrange.nodal B id) * u).eval (RingHom.id _) z = (Lagrange.nodal B id).eval z * u.eval (RingHom.id _) z :=
    (ratFunc_eventually_eval_mul _ u).mono fun z k => by rw [k, RatFunc.eval_algebraMap]; rfl
  obtain ⟨q, q1, q2⟩ := exists_polynomial_of_ratFunc_polynomialGrowth (algebraMap _ _ (Lagrange.nodal B id) * u) (B.card - 1) (M * (1 + ∑ b ∈ B, ‖b‖) ^ (B.card - 1)) (by
    filter_upwards [h, e] with z ⟨a, m, k⟩ k'
    rw [k', Lagrange.eval_nodal, ← Finset.mul_prod_erase _ _ m, mul_right_comm, norm_mul, mul_assoc, ← mul_pow, norm_prod, ← Finset.card_erase_of_mem m, ← Finset.prod_const]
    refine mul_le_mul k (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => ?_) (by positivity) ((norm_nonneg _).trans k)
    have h1 : ‖b‖ ≤ ∑ b ∈ B, ‖b‖ := Finset.single_le_sum (f := fun b : Qb p => ‖b‖) (fun _ _ => norm_nonneg _) (Finset.mem_of_mem_erase hb)
    have h2 := norm_sub_le z b
    have h3 := le_max_left 1 ‖z‖
    have h4 := le_max_right 1 ‖z‖
    have := norm_nonneg b
    simp only [id]; nlinarith)
  have d : q.degree < B.card := degree_le_natDegree.trans_lt (by have := Finset.card_pos.2 ⟨a₀, h₀⟩; norm_cast; omega)
  refine ⟨fun b => Lagrange.nodalWeight B id b * q.eval b, ?_⟩
  filter_upwards [e, B.finite_toSet.compl_mem_cofinite] with z k n
  have n' : ∀ b ∈ B, z ≠ id b := fun b m k => n (k ▸ m)
  rw [q2, Lagrange.eq_interpolate (Set.injOn_id _) d, Lagrange.eval_interpolate_not_at_node _ n', mul_right_inj' (Lagrange.eval_nodal_not_at_node n')] at k
  rw [← k]; exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring
theorem norm_sum_residues_sub_le (ι : Qb p →+* L) (hι : ∀ x, ‖ι x‖ = ‖x‖) (B : Finset (Qb p)) (c : Qb p → Qb p) (φ r : Qb p → L) (r' : L) (δ ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ᶠ z in cofinite, (∃ a ∈ B, (∀ b ∈ B, ‖z - a‖ ≤ ‖z - b‖) ∧ ‖ι (z - a) * (φ z - ι (∑ b ∈ B, c b * (z - b)⁻¹))‖ ≤ δ) ∧
      (ρ⁻¹ ≤ ‖z‖ → ‖ι z * φ z - r'‖ ≤ δ) ∧ ∀ b ∈ B, ‖z - b‖ ≤ ρ → ‖ι (z - b) * φ z - r b‖ ≤ δ) : ‖∑ b ∈ B, r b - r'‖ ≤ δ := by
  classical
  have ci : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hι).continuous
  obtain ⟨_, ⟨_, -, -, d0⟩, -⟩ := h.exists
  have h1 : ∀ b ∈ B, ‖ι (c b) - r b‖ ≤ δ := fun b hb => by
    have t1 : ContinuousAt (fun z => ‖ι (c b + (z - b) * ∑ a ∈ B.erase b, c a * (z - a)⁻¹) - r b‖) b := by
      refine ((ci.continuousAt.comp (continuousAt_const.add (ContinuousAt.mul (by fun_prop) (tendsto_finsetSum _ fun a m => ?_)))).sub continuousAt_const).norm
      exact continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm))
    have t2 := t1.tendsto.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))
    simp only [sub_self, zero_mul, add_zero] at t2
    have t3 : ∀ x > 0, ∀ᶠ z in 𝓝[≠] b, ‖z - b‖ < x := fun x hx => nhdsWithin_le_nhds (by simpa only [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds b hx)
    refine le_of_tendsto t2 ?_
    filter_upwards [nhdsNE_le_cofinite b h, t3 ρ hρ, self_mem_nhdsWithin,
      (eventually_all_finset (B.erase b)).2 fun a m => t3 _ (norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase m)))] with z ⟨⟨a, m, k1, k2⟩, _, k3⟩ k4 k5 k6
    obtain rfl : a = b := by_contra fun n => by
      have := k6 a (Finset.mem_erase.2 ⟨n, m⟩)
      have := k1 b hb
      rcases (ultrametric_triangle_cases z a b).2.2.1 with k | k <;> linarith
    refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_sub_le_of_le₇ (k3 a hb k4.le) k2)
    rw [← Finset.add_sum_erase _ _ hb, mul_sub, ← map_mul, mul_add, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.2 k5)]; ring
  have h2 : ‖∑ b ∈ B, ι (c b) - r'‖ ≤ δ := by
    have t1 : ContinuousAt (fun w => ‖ι (∑ b ∈ B, c b * (1 - b * w)⁻¹) - r'‖) 0 := by
      refine ((ci.continuousAt.comp (tendsto_finsetSum _ fun a m => ?_)).sub continuousAt_const).norm
      exact continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
    have t2 := t1.tendsto.comp tendsto_inv₀_cobounded
    simp only [mul_zero, sub_zero, inv_one, mul_one, map_sum ι c] at t2
    refine le_of_tendsto t2 ?_
    filter_upwards [Bornology.le_cofinite _ h, eventually_cobounded_le_norm ρ⁻¹,
      (eventually_all_finset B).2 fun a m => eventually_cobounded_le_norm (‖a‖ + 1)] with z ⟨⟨a, m, k1, k2⟩, k3, _⟩ k4 k6
    have l : ∀ a ∈ B, ‖a‖ < ‖z‖ := fun a m => (lt_add_one _).trans_le (k6 a m)
    have z0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (l a m))
    rw [norm_mul, hι, norm_sub_eq_max_of_norm_ne_norm (l a m).ne', max_eq_left (l a m).le, ← hι, ← norm_mul] at k2
    have e : ∑ b ∈ B, c b * (1 - b * z⁻¹)⁻¹ = z * ∑ b ∈ B, c b * (z - b)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b n => ?_
      have : z - b ≠ 0 := sub_ne_zero.2 fun k => (l b n).ne (k ▸ rfl)
      field_simp
    refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_sub_le_of_le₇ (k3 k4) k2)
    rw [e, map_mul]; ring
  have h3 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans d0) h1
  refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_sub_le_of_le₇ h2 h3)
  rw [Finset.sum_sub_distrib]; ring
theorem weighted_gluing_of_base : W0 → SumOfResidues₃ := by
  intro ⟨_, _, _, _, _, _, ev, _⟩ p _ X p2 t B n c φ r r' δ ρ ⟨hB, hc, ht, cv, _⟩ hρ hf h
  choose Y ψ a' hY _ y1 y2 using fun i => exists_chart_image_line (c i) ht (hc i)
  choose a ha f hf hM hA using hf
  choose M hM using hM
  choose g _ hg using fun i => exists_ratFunc_value_eq ht (hf i)
  choose V hV using fun z => (((ev p X p2).2 t ht).2.1 z).1
  have eV : ∀ z, X.ev (V z) t = z := fun z => (hV z).2.2
  have pt : ∀ᶠ z in cofinite, V z ∈ X.PP t (B : Set _)ᶜ ∧ (∃ i, z ∈ Y i) ∧ ∀ i, z ∈ Y i → V z ∈ (c i).Y0 ∧ X.ev (V z) (f i) = (g i).eval (RingHom.id _) z := by
    filter_upwards [hB.compl_mem_cofinite, (Set.finite_range a').compl_mem_cofinite] with z b k
    obtain ⟨v, mt, -⟩ := hV z
    have b' : V z ∈ X.PP t (B : Set _)ᶜ := ⟨v, mt, (eV z).symm ▸ b⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (cv.ge b')
    refine ⟨b', ⟨i, eV z ▸ (y1 i _ hi).2.2⟩, fun i hi => ?_⟩
    have := y2 i _ v mt (fun e => k ⟨i, e.symm.trans (eV z)⟩) ((eV z).symm ▸ hi)
    exact ⟨this, by rw [(hg i _ v mt).2 (hM i _ (Y0_subset_Y this)).1, eV]⟩
  let ι := algebraMap (Qb p) ℂ_[p]
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := PadicComplex.norm_extends p
  have k : ∀ᶠ z in cofinite, ∀ i, z ∈ Y i → ‖ι (z - a i) * φ (V z) - ι ((g i).eval (RingHom.id _) z)‖ ≤ δ ∧ (∀ b ∈ B, ‖z - a i‖ ≤ ‖z - b‖) ∧ ‖(g i).eval (RingHom.id _) z‖ ≤ M i := by
    filter_upwards [pt] with z ⟨_, _, k⟩ i m
    obtain ⟨k1, k2⟩ := k i m
    have k3 := hA i _ k1
    have k4 := (ha i).2.2 _ k1
    simp only [eV, k2] at k3 k4
    exact ⟨k3, k4, k2 ▸ (hM i _ (Y0_subset_Y k1)).2⟩
  obtain ⟨u, hu⟩ := exists_ratFunc_weighted_gluing ι hι Y a g (φ ∘ V) δ hY (pt.mono fun z k => k.2.1) (k.mono fun z k i m => ⟨(k i m).1, fun j => (k i m).2.1 _ (ha j).1⟩)
  obtain ⟨N, hN⟩ := Finite.exists_le M
  obtain ⟨e, he⟩ := exists_partial_fractions_simple_poles u B (max δ N) (by
    filter_upwards [pt, k, hu] with z ⟨_, ⟨i, m⟩, _⟩ k1 k2
    refine ⟨a i, (ha i).1, ?_⟩
    rw [← hι]
    refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_add_le_of_le₁₀ ((ultrametric_norm_sub_le_of_le₇ (k1 i m).1 (k2 i m)).trans (le_max_left δ N)) ((hι _).trans_le ((k1 i m).2.2.trans ((hN i).trans (le_max_right δ N)))))
    rw [map_mul, Function.comp]; ring)
  refine norm_sum_residues_sub_le ι hι B e (φ ∘ V) r r' δ ρ hρ ?_
  filter_upwards [pt, k, hu, he] with z ⟨b, ⟨i, m⟩, _⟩ k1 k2 k3
  have := h _ b
  rw [eV] at this
  exact ⟨⟨a i, (ha i).1, (k1 i m).2.1, k3 ▸ k2 i m⟩, this⟩
end ProPGrothendieck.PadicSimpsonCocycles
