import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial Filter Topology
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {π : K}
theorem norm_algebraMap_zmod_le_one (c : ZMod p) : ‖algebraMap _ K c‖ ≤ 1 := by
  rw [← ZMod.natCast_zmod_val c, map_natCast]; exact IsUltrametricDist.norm_natCast_le_one K _
theorem norm_algebraMap_zmod_eq_one {c : ZMod p} (h : c ≠ 0) : ‖algebraMap _ K c‖ = 1 := (norm_algebraMap_zmod_le_one c).antisymm (by
  have := norm_algebraMap_zmod_le_one (K := K) c⁻¹
  rw [map_inv₀, norm_inv] at this
  exact (inv_le_one₀ (by simpa using h)).1 this)
variable (h : ‖π‖ < 1)
include h
theorem norm_aeval_zmod_le_one (P : (ZMod p)[X]) : ‖aeval π P‖ ≤ 1 := P.induction_on' (fun _ _ a b => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)) fun n c => by
  rw [aeval_monomial, norm_mul, norm_pow]; exact mul_le_one₀ (norm_algebraMap_zmod_le_one c) (by positivity) (pow_le_one₀ (norm_nonneg _) h.le)
theorem norm_aeval_zmod_by_coeff_zero {P : (ZMod p)[X]} : (P.coeff 0 = 0 → ‖aeval π P‖ ≤ ‖π‖) ∧ (P.coeff 0 ≠ 0 → ‖aeval π P‖ = 1) := by
  have e : aeval π P = π * aeval π P.divX + algebraMap _ K (P.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add P, map_add, map_mul, aeval_X, aeval_C]
  have l : ‖π * aeval π P.divX‖ ≤ ‖π‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_aeval_zmod_le_one h _)
  refine ⟨fun o => by simpa [e, o] using l, fun o => ?_⟩
  have := (l.trans_lt h).trans_eq (norm_algebraMap_zmod_eq_one (K := K) o).symm
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_algebraMap_zmod_eq_one o]
theorem exists_digit_norm_aeval_div_sub_le (h0 : π ≠ 0) (n : ℕ) : ∀ P Q : (ZMod p)[X], Q.natDegree ≤ n → ‖aeval π P / aeval π Q‖ ≤ 1 → ∃ c : ZMod p, ‖aeval π P / aeval π Q - algebraMap _ K c‖ ≤ ‖π‖ := by
  have k : ∀ P Q : (ZMod p)[X], Q.coeff 0 ≠ 0 → ∃ c : ZMod p, ‖aeval π P / aeval π Q - algebraMap _ K c‖ ≤ ‖π‖ := fun P Q o => ⟨P.coeff 0 / Q.coeff 0, by
    have a := (norm_aeval_zmod_by_coeff_zero h).2 o
    have b := (norm_aeval_zmod_by_coeff_zero h (P := P - Q * C (P.coeff 0 / Q.coeff 0))).1 (by simp [mul_div_cancel₀ _ o])
    rwa [div_sub' (by rw [← norm_ne_zero_iff, a]; simp), norm_div, a, div_one, ← aeval_C π, ← map_mul, ← map_sub]⟩
  induction n with
  | zero =>
    intro P Q d _
    by_cases o : Q.coeff 0 = 0
    · exact ⟨0, by rw [eq_C_of_natDegree_le_zero d, o]; simp⟩
    · exact k P Q o
  | succ n i =>
    intro P Q d l
    by_cases o : Q.coeff 0 = 0
    swap
    · exact k P Q o
    by_cases z : aeval π Q = 0
    · exact ⟨0, by simp [z]⟩
    have o' : P.coeff 0 = 0 := by_contra fun o' => by
      rw [norm_div, (norm_aeval_zmod_by_coeff_zero h).2 o', div_le_one (norm_pos_iff.2 z)] at l
      exact (((norm_aeval_zmod_by_coeff_zero h).1 o).trans_lt h).not_ge l
    rw [← X_mul_divX_add P, ← X_mul_divX_add Q, o, o', C_0, add_zero, add_zero, map_mul, map_mul, aeval_X, mul_div_mul_left _ _ h0] at l ⊢
    exact i _ _ (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) l
include p in
theorem totallyBounded_unitBall_closure_singleton (h0 : π ≠ 0) : TotallyBounded {a ∈ Subfield.closure {π} | ‖a‖ ≤ 1} := by
  have r : ∀ y ∈ Subring.closure {π}, ∃ P : (ZMod p)[X], aeval π P = y := fun y m =>
    (Subring.closure_le (t := (aeval (R := ZMod p) π).toRingHom.range)).2 (by rintro _ rfl; exact ⟨X, aeval_X _⟩) m
  have k : ∀ n : ℕ, ∃ t : Set K, t.Finite ∧ ∀ a ∈ Subfield.closure {π}, ‖a‖ ≤ 1 → ∃ y ∈ t, ‖a - y‖ ≤ ‖π‖ ^ n := fun n => by
    induction n with
    | zero => exact ⟨{0}, by simp, fun a _ l => ⟨0, rfl, by simpa using l⟩⟩
    | succ n i =>
      obtain ⟨t, f, i⟩ := i
      refine ⟨_, Set.Finite.image2 (fun c y => algebraMap (ZMod p) K c + π * y) Set.finite_univ f, fun a m l => ?_⟩
      obtain ⟨y, u, z, v, e⟩ := Subfield.mem_closure_iff.1 m
      obtain ⟨P, rfl⟩ := r y u
      obtain ⟨Q, rfl⟩ := r z v
      obtain ⟨c, g⟩ := exists_digit_norm_aeval_div_sub_le h h0 _ P Q le_rfl (e ▸ l)
      rw [e] at g
      obtain ⟨y, s, w⟩ := i ((a - algebraMap _ K c) / π) (div_mem (sub_mem m (by rw [← ZMod.natCast_zmod_val c, map_natCast]; exact natCast_mem _ _)) (Subfield.subset_closure rfl))
        (by rw [norm_div]; exact div_le_one_of_le₀ g (norm_nonneg _))
      refine ⟨_, ⟨c, trivial, y, s, rfl⟩, ?_⟩
      rw [show a - (algebraMap _ K c + π * y) = ((a - algebraMap _ K c) / π - y) * π by field, norm_mul, pow_succ]
      exact mul_le_mul_of_nonneg_right w (norm_nonneg _)
  refine Metric.totallyBounded_iff.2 fun ε e => ?_
  obtain ⟨n, g⟩ := exists_pow_lt_of_lt_one e h
  obtain ⟨t, f, k⟩ := k n
  refine ⟨t, f, fun a m => ?_⟩
  obtain ⟨y, s, w⟩ := k a m.1 m.2
  exact Set.mem_biUnion s (mem_ball_iff_norm.2 (w.trans_lt g))
include p in
theorem exists_isCompact_containing_bounded [CompleteSpace K] (h0 : π ≠ 0) (S : Submodule (Subfield.closure {π}).topologicalClosure K) [Module.Finite (Subfield.closure {π}).topologicalClosure S] (R : ℝ) :
    ∃ T, IsCompact T ∧ ∀ x ∈ S, ‖x‖ ≤ R → x ∈ T := by
  let F := (Subfield.closure {π}).topologicalClosure
  let _ : NontriviallyNormedField F := { (inferInstance : NormedField F) with
    non_trivial := ⟨⟨π⁻¹, inv_mem (Subfield.le_topologicalClosure _ (Subfield.subset_closure rfl))⟩, show 1 < ‖π⁻¹‖ by rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, h⟩⟩ }
  let _ : NormedSpace F K := ⟨fun a b => (norm_mul a.1 b).le⟩
  have c := (Subfield.isClosed_topologicalClosure (Subfield.closure {π})).isClosedEmbedding_subtypeVal.isCompact_preimage ((totallyBounded_unitBall_closure_singleton (p := p) h h0).closure.isCompact_of_isClosed isClosed_closure)
  have : LocallyCompactSpace F := IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (G := F) c (x := 0) (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun a m =>
    show a.1 ∈ closure _ from closure_mono (s := Metric.ball (0 : K) 1 ∩ Subfield.closure {π}) (fun _ o => And.intro o.2 (mem_ball_zero_iff.1 o.1).le) (Metric.isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 (mem_ball_zero_iff.1 m), a.2⟩))
  have := FiniteDimensional.proper F S
  exact ⟨_, (isCompact_closedBall (0 : S) R).image continuous_subtype_val, fun x m l => ⟨⟨x, m⟩, mem_closedBall_zero_iff.2 l, rfl⟩⟩
end ProPGrothendieck.CurveTowers.U
