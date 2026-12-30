import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit
import Gln.GaussianModel.AllRanks.Descent.TwistedLine

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Lin.Sub Function Far 𝔸 Matrix MeasureTheory
open scoped Pointwise

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [NeZero n] {Λ : Type} {κ ε : ℝ} {K : Set (Fin n → 𝔸)} {U : Set ((Fin n → 𝔸) × 𝕋)}

theorem eventually_phases (u : U ∈ 𝓝 0) : ∀ᶠ ξ in cocompact _, ∀ᶠ g in recedingFilter n, ∀ ϑ, ∃ t, (address g t, ϑ + phase (ξ ⬝ᵥ address g t)) ∈ U := by
  obtain ⟨V, o, z, add⟩ := exists_open_nhds_zero_half u
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun a : 𝕋 => (fun ϑ => (0, ϑ - a)) ⁻¹' V) fun a => (o.preimage (by fun_prop)).mem_nhds (by simpa)
  have h (a : 𝕋) : ∀ᶠ ξ in cocompact _, ∃ u, (u, a + phase (ξ ⬝ᵥ u)) ∈ V := by
    obtain ⟨f, one, zero, c, i⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := ((0 : Fin n → 𝔸), -a)))
      (o.preimage (f := fun x : (Fin n → 𝔸) × 𝕋 => (x.1, a + x.2)) (by fun_prop)).isClosed_compl (by simpa)
    filter_upwards [(tendsto_integral_phase f.continuous c).eventually_const_lt
      (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun x => (i x).1) ((one rfl).trans_ne one_ne_zero))] with ξ h
    contrapose! h
    simp [fun u => @zero (u, phase (ξ ⬝ᵥ u)) (h u)]
  filter_upwards [s.eventually_all.2 fun a _ => h a] with ξ h
  choose! u h using h
  filter_upwards [s.eventually_all.2 fun a m => eventually_dense
    ((o.preimage (f := fun x => (x + u a, a + phase (ξ ⬝ᵥ (x + u a)))) (by fun_prop)).mem_nhds (by simpa using h a m))] with g h ϑ
  obtain ⟨a, m, v⟩ := Set.mem_iUnion₂.1 (cover.ge (Set.mem_univ ϑ))
  exact (h a m (u a)).imp fun t h => by simpa [← add_assoc] using add _ v _ h

theorem _root_.Grand.Crossings.eventually_follows (m : Crossings W n) (k : IsCompact K) (u : U ∈ 𝓝 0) : ∃ N ∈ 𝓝 0, ∀ᶠ ξ in cocompact _, ∀ᶠ i in m.𝒰, ∀ a : ZMod (m.p i), ∃ s, (address (m.c i).g s, 0) ∈ U ∧
    ∀ t, address (m.c i).g t ∈ K → res (m.p i) (m.c i).α (t + s) = res (m.p i) (m.c i).α t + res (m.p i) (m.c i).α s ∧ ∀ l, address (m.c i).h l - ξ ∈ N →
      (address (m.c i).g s, angle (a + res (m.p i) (m.c i).π l * res (m.p i) (m.c i).α (t + s)) - phase (ξ ⬝ᵥ address (m.c i).g t)) ∈ U := by
  obtain ⟨B, b, z⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨U₁, u₁, U₂, u₂, sub⟩ := mem_nhds_prod_iff.1 u
  obtain ⟨V, v, add⟩ := exists_nhds_zero_quarter u₂
  have small : ∀ᶠ η in 𝓝 0, ∀ u ∈ K + B, phase (η ⬝ᵥ u) ∈ V := (k.add b).eventually_forall_of_forall_eventually fun u _ =>
    (Continuous.tendsto' (f := fun x : (Fin n → 𝔸) × _ => phase (x.1 ⬝ᵥ x.2)) (by fun_prop) _ _ (by simp)) v
  refine ⟨_, inter_mem small z, (eventually_phases (prod_mem_nhds (inter_mem u₁ z) v)).mono fun ξ h => ?_⟩
  filter_upwards [m.tendsto_g.eventually h, m.tendsto_p.eventually (eventually_res_add (k.union b)),
    m.tendsto_p.eventually (Crossing.eventually_angle ((b.image (continuous_add_const ξ)).union (k.add b)) (neg_mem_nhds_zero _ v))] with i h r p a
  obtain ⟨s, ⟨s₁, s₂⟩, s₃⟩ := h (angle a)
  refine ⟨s, sub ⟨s₁, mem_of_mem_nhds u₂⟩, fun t mt => ⟨r _ le_rfl _ (m.c i).integral_g _ _ _ (.inl mt) (.inr s₂), fun l ml => sub ⟨s₁, ?_⟩⟩⟩
  have mem : address (m.c i).g (t + s) ∈ K + B := by rw [map_add]; exact Set.add_mem_add mt s₂
  convert add s₃ (ml.1 _ mem) (Set.mem_neg.1 (p _ (m.c i) le_rfl l (t + s) a (.inl ⟨_, ml.2, by simp⟩) (.inr mem))) (mem_of_mem_nhds v) using 1
  simp only [map_add, map_sub, dotProduct_add, sub_dotProduct]; abel

variable [HasField n] (m : Mirror W n)

variable (n) in
omit [NeZero n] in
theorem tendsto_twist : Tendsto ((twist n).1 *ᵥ ·) (cocompact _) (cocompact _) := (𝔸.mulEquiv (twist n)).toHomeomorph.map_cocompact.le

theorem thin_lang [Finite Λ] (E : Λ → Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) (w : Pos) (k0 : 0 ≤ κ) (le : ∀ l x, E l x ≤ κ) {M : ℕ}
    (mass : ∀ l, (E l).mass < M * w) (p : 0 < ε) : ∀ᶠ α in thin (FarGroup n), ∀ (t w' : Pos) (q : ℕ), 1 ≤ t.1 → 2 ≤ q → q * α.mass = w'.1 → 2 * t.1 * κ < w'.1 →
      ∃ R : Λ → m.field.Sub (Fin (q * M) ⊕ Unit), ∀ᶠ ξ in cocompact _,
        Akin ε (fun l => (R l).relImage ((m.symm.model.kernels w' (α.about ξ)).pow _)) fun l => m.model.kernelsAtFrequency ((twist n).1 *ᵥ ξ) (t * w) (t.1 • E l) := by
  obtain ⟨B, b, z⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨K, k, supp⟩ : ∃ K, IsCompact K ∧ ∀ l u x ϑ, x ∈ B → 0 < E l (u + x, ϑ) → u ∈ K :=
    ⟨_, ((isCompact_iUnion fun l => (E l).hasCompactSupport_points).image continuous_fst).add b.neg, fun l u x ϑ m h =>
      ⟨_, ⟨_, Set.mem_iUnion_of_mem l (subset_tsupport _ h.ne'), rfl⟩, _, Set.neg_mem_neg.2 m, by simp⟩⟩
  obtain ⟨D, card⟩ := exists_card_le k
  have w0 := w.2
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ * D / w < ε / 9 ∧ ∀ l, (E l).mass + δ * D < M * w := Eventually.exists_gt <|
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and
      (eventually_all.2 fun l => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using mass l))
  obtain ⟨N, nhd, follows⟩ := m.eventually_follows k (inter_mem (continuous_fst.tendsto 0 z)
    (eventually_abs_sub_le E d0))
  filter_upwards [thin_support (G := FarGroup n) ((shift (V := Fin n → 𝔸)).symm.continuous.tendsto 1
    (Continuous.tendsto' (f := ((twist n).1 *ᵥ ·)) (by fun_prop) 0 0 (by simp) nhd)), thin_le (δ := ε / 4 * w) (by positivity)] with α inside low t w' q t1 two mul wide
  have t0 := t.2
  have w1 := w'.2
  have sc i := (m.𝕜 i).frames.scale_width (mul_pos w1 (mul_pos (mul_pos (m.scale_pos i) (density_pos (m.c i).g)) (density_pos (twist n * (m.c i).h))))
  choose R _ h using fun i => (m.𝕜 i).exists_lang_far (m.c i).g (m.c i).α (m.scale_pos i) (t * w)
    ((m.𝕜 i).frames.frame (w' * (m.scale i * density (m.c i).g * density (twist n * (m.c i).h)))) (κ := t * κ) (θ := ε / 3) two (by positivity)
    (by rw [sc, mul_assoc (m.scale i), density_twist_mul, Crossing.density_mul]; nlinarith [mul_pos (m.scale_pos i) (Nat.cast_pos.2 (m.p i).2.pos)]) (by positivity)
    (fun _ : Λ => (t * w).1) (O := fun l a x => t * E l (address (m.c i).g x, angle a)) (fun _ _ _ => by gcongr; apply le) M
  obtain ⟨R', limit⟩ := exists_ultralimit_rel m.𝒰 (Residue.exists_frames W).choose_spec.1 R
  use R'
  filter_upwards [(tendsto_twist n).eventually follows, (tendsto_twist n).eventually <| eventually_all.2 fun l =>
    ((tendsto_integral_phase (by fun_prop) (E l).hasCompactSupport_points).add_const _).eventually_lt_const (mass_shift (E l) ▸ d2 l)] with ξ follows mass
  refine limit _ (fun i l => (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) (t * w) (((t.1 • E l).divisorAtFrequency ((twist n).1 *ᵥ ξ)).divisorProfile, (t * w).1)) ε
    (fun _ => Residue.on_farModel ..) ?_
  have deg l := (((tendsto_degree ((t.1 • E l).divisorAtFrequency ((twist n).1 *ᵥ ξ)).divisorProfile).comp m.tendsto_g).add_const (t * δ * D)).eventually_le_const (u := M * (t.1 * w.1)) (by
    simp [t0.le, mul_nonneg, integral_const_mul]; nlinarith [mass l])
  have cell : Tendsto (fun i => |q * (degree (twist n * (m.c i).h) (α.about ξ).divisorProfile / w') - 1|) m.𝒰 (𝓝 0) := by
    convert (((((tendsto_degree (α.about ξ).divisorProfile).comp m.symm.tendsto_g).div_const w'.1).const_mul (q : ℝ)).sub_const 1).abs
    · rfl
    simp [-about_shift, ← mass_shift, ← mul_div_assoc, mul, w1.ne']
  obtain ⟨b, inj, inj'⟩ := ((Crossing.eventually_injOn k).and (Crossing.eventually_injOn (α.about ξ).hasCompactSupport_points)).exists
  filter_upwards [follows, eventually_all.2 deg, cell.eventually_lt_const one_pos, (cell.const_mul (2 + M : ℝ)).eventually_le_const (u := ε / 3) (by simpa),
    m.apart b, m.tendsto_g.eventually card, m.tendsto_g.eventually ((tendsto_density.const_mul_atTop w0).eventually_ge_atTop κ)]
    with i follows deg one small apart card large
  have r := density_pos (m.c i).g
  have s := density_pos (twist n * (m.c i).h)
  have l0 := m.scale_pos i
  let γ c := ∑ l ∈ vectors (twist n * (m.c i).h) (α.about ξ).divisorProfile with res (m.p i) (m.c i).π l = c, max ((α.about ξ).divisorProfile (address (twist n * (m.c i).h) l) / (w' * density (twist n * (m.c i).h))) 0
  have sum : ∑ c, γ c = degree (twist n * (m.c i).h) (α.about ξ).divisorProfile / w' := by
    rw [sum_fiberwise, degree, div_div, sum_div]
    exact sum_congr rfl fun _ _ => by rw [← max_div_div_right (by positivity), zero_div, mul_comm]
  have inj' : Set.InjOn (res (m.p i) (m.c i).π) (vectors (twist n * (m.c i).h) (α.about ξ).divisorProfile) :=
    (inj' _ _ apart.2.twisted).mono fun _ h => Set.mem_preimage.2 (subset_tsupport _ (mem_vectors.1 (mem_coe.1 h)))
  have := h i _ rfl γ (finite_address (m.c i).g k).toFinset (fun l => ((t.1 • E l).divisorAtFrequency ((twist n).1 *ᵥ ξ)).divisorProfile) (t * δ) (fun _ => sum_nonneg (by simp)) (sum ▸ one)
    (fun c => sum_fibre_cases (P := fun x => x * ((m.𝕜 i).frames.width (w' * (m.scale i * density (m.c i).g * density (twist n * (m.c i).h)))).scale <
      ε / 3 * ((t * w).1 * (m.scale i * density (m.c i).g))) inj'
      (by rw [zero_mul, Positive.val_mul]; positivity) fun l _ _ => ?_) (by positivity)
    (fun l x h => by simpa using supp l _ 0 _ (mem_of_mem_nhds z) ((E l).nonneg _ |>.lt_of_ne' (by simpa [t0.le, t0.ne'] using h)))
    (by simpa using inj _ _ apart.1) (fun l u => by simpa [t0.le, mul_assoc, t0] using (le ..).trans large)
    (fun l => le_trans (by rw [Function.comp_apply]; gcongr) (deg l)) fun a => ?_
  · convert this.mono ?_ using 4
    · rw [Residue.farModel, div_self w1.ne']
      exact Ordinary.Frame.model_eq_residueOrderPolys _ ((sc i).ge.trans_lt' (by positivity)) (by simp [Residue.Has, Crossing.swap, Crossing.twisted])
    grw [sum, small, Positive.val_mul, card]
    rw [mul_assoc, mul_div_mul_left _ _ t0.ne']; linarith
  · rw [max_eq_left (div_nonneg (by simp) (by positivity)), sc, Divisor.divisorProfile_apply, about_shift]
    grw [low]
    rw [Positive.val_mul]; field_simp; linarith
  obtain ⟨x, mx, h⟩ := follows a
  refine ⟨.addRight x, _, fun y my => (h y (by simpa using my)).imp_right fun h l c pos => ?_, fun y l c _ pos => ?_⟩
  · obtain ⟨y', my, -⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    obtain ⟨my, rfl⟩ := mem_filter.1 my
    have := (h y' (by
      rw [← twist_cancel (m.c i).h, address_mul, ← mulVec_sub]
      exact inside (subset_tsupport α (show α (shift (address (twist n * (m.c i).h) y' - ξ)) ≠ 0 by simpa using my)))).2 l
      (address (m.c i).g y, phase (((twist n).1 *ᵥ ξ) ⬝ᵥ address (m.c i).g y))
    simpa [t0.le, mul_nonneg, ← mul_sub, abs_of_pos t0, t0, add_comm (address _ x)] using this
  simpa using supp l (address _ y) _ _ mx.1 (by simpa [t0] using pos)

end Grand.Mirror
