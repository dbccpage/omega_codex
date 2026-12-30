import Gln.GaussianModel.Cohomology.State.Restriction.Defs
import Gln.GaussianModel.Cohomology.State.Restriction.Free
import Gln.GaussianModel.Cohomology.State.Restriction.Ideal

noncomputable section
namespace GaussianCohomology.State
open RamanujanBound Variety GaussianFoundations.Laurent Angles Window Restrict Finset
variable {k : Type} [Field k] {r n : ℕ} {X : Variety k} {S : X.System (Fin (r + 1))}

namespace Restrict

theorem exists_resolves (h : X.VeryAmple S.deg) (e : Submodule.span k (.range S.val) = X.deg S.deg) : ∃ C, Resolves S C := by
  obtain ⟨K, _, _, twist, koszul⟩ := exists_koszul k r
  obtain ⟨_, F, b, one, span, exact⟩ := exists_resolution (s := {p : Poly k r | (∃ j, p.IsHomogeneous j) ∧ p.aeval S.val = 0}) fun _ => And.left
  exact ⟨⟨K, twist _, koszul, F, b, one, exact⟩, h, e,
    fun a => (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval S.val))).2 (fun _ => And.right) (span.le (Ideal.subset_span ⟨a, rfl⟩)),
    fun a z => span.ge (Ideal.subset_span ⟨⟨_, a⟩, z⟩)⟩

theorem embeds_id : Embeds S (.id X) (ray n S) :=
  ⟨(Ideal.map_id _).trans_le Ideal.le_radical, realised_ray S, fun i => by simpa using i.2.1, fun i => by simp [← natCast_zsmul, i.2.1.le], fun _ => rfl⟩

theorem embeds_diagonal : Embeds S ((Map.id X).pair (.id X)) ((ray n S).prod (ray n S)) where
  closed := (Ideal.map_mono (X.fst X).irr_le).trans <| (Ideal.map_radical_le _).trans <| Ideal.radical_mono <| by
    rw [Ideal.map_map]; exact Ideal.map_le_iff_le_comap.2 fun _ m => X.irr.mul_mem_right _ m
  realised := (realised_ray S).prod (realised_ray S)
  pos i := Nat.add_pos_left (embeds_id.pos i.1) _
  deg i := (congrArg₂ (· + ·) (embeds_id.deg i.1) (embeds_id.deg i.2)).trans (add_smul ..).symm
  form a := (map_mul (MvPolynomial.aeval S.val) a.1.1 a.2.1).symm

end Restrict

theorem exists_restricted [X.Projective] [X.IsSmooth] (h : X.VeryAmple S.deg) (e : Submodule.span k (.range S.val) = X.deg S.deg) (long : Long S n) (pos : 0 < n) :
    ∃ L > n, ∀ H : Polynomial ℝ, ∃ C : ℝ, ∀ (R : Type) [OpField R] [Algebra k R] (K : GenericBundleRepresentationTester k R r L), ∀ c > (0 : ℝ), K.hilbert = c • H →
      ∃ D : Restricted K long.window, ‖D.p * (∑ a ∈ Ioc 0 n, K.e a) * D.q‖ * ‖(D.κ⁻¹).1‖ ≤ C := by
  obtain ⟨C, res⟩ := exists_resolves h e
  obtain ⟨s, le⟩ : ∃ s, r + (r + 2) ≤ s := ⟨_, le_rfl⟩
  obtain ⟨L, top⟩ := exists_gt (s + 2 * n + C.D)
  refine ⟨L, by omega, fun H => ?_⟩
  obtain ⟨b, inv⟩ := exists_inverse (r := r) X S.deg (s + C.F.twist C.b - ·) fun t => H.eval (t : ℝ)
  refine ⟨|total r (fun j => dims ((Ray.chart S n).prod (Ray.chart S n)) ((Map.id X).pair (.id X)) ((s + C.F.twist C.b - j) • S.deg)) fun t => H.eval (t : ℝ)| * b,
    fun R _ _ K c hc hK => ?_⟩
  obtain ⟨D⟩ := nonempty_corner (S := S) (K := K) pos (by omega) top fun _ _ a z => poly_mem_rels K C (res.mem a z)
  obtain ⟨y, one, bound⟩ := inv R (total_ne_zero (by simpa [hK, Polynomial.natDegree_smul _ hc.ne'] using K.natDegree_le) fun z => by simpa [hK, z] using K.coeff_pos)
  have val {f} (m : f ∈ ends K) (i : f * f = f) := (D.cuts_left m i).elim fun _ cuts =>
    res.value embeds_id (fun a g => long.restricts a fun i l => g _ i l rfl) le (by omega) (fun i => by have := i.2.2; simp only; omega) (nice_part C m i D.le) cuts
      (fun t => ‖K.v t * f‖) fun t _ l => by rw [deg_part m rfl l]; exact realDim_span_singleton _
  obtain ⟨_, cuts⟩ := D.cuts_prod
  obtain ⟨reg, cl, dim⟩ := res.value embeds_diagonal (fun a g => long.restricts₂ long a fun i j _ _ => g _ (i + j) (by omega) (add_smul i j S.deg).symm) le (by omega)
    (fun i => by have := i.1.2.2; have := i.2.2.2; simp only; omega) (nice_part C (e_mem K 0) (K.homs.idem.idem 0) D.le) cuts (c • fun t : ℕ => H.eval (t : ℝ))
    fun t a l => by rw [deg_part _ rfl l]; exact (realDim_span_singleton _).trans (by simp [K.rank_e a L.zero_le, hK])
  have x := mem_ends K K.rep.commute_x; have x' := mem_ends K K.rep.commute_y
  have a := val x K.rep.idem_x; have a' := val x' K.rep.idem_y; have a₁ := val (e_mem K 1) (K.homs.idem.idem 1)
  have add : (fun t => ‖K.v t * K.pos‖) + (fun t => ‖K.v t * K.neg‖) = fun t => ‖K.v t * K.e 1‖ := funext K.rank_add
  have left : D.ρ.comp Algebra.TensorProduct.includeLeft = D.ρ₁ := Algebra.TensorProduct.lift_comp_includeLeft ..
  have sum := D.keep_ends (f := ∑ a ∈ Ioc 0 n, K.e a) (sum_mem fun a _ => e_mem K a)
  refine ⟨{
    V := cut K C s n, p := D.q, q := D.q, ρ := D.ρ
    definable := definable_cut ..
    moderate := moderate_cut (by omega)
    presents := ⟨Submodule.eq_top_iff'.2 fun z => Submodule.mem_sup.2 ⟨_, (D.ker _).1 (by simp [sub_mul, mul_assoc, D.idem]), _, Submodule.mem_span_singleton.2 ⟨z, rfl⟩,
      sub_add_cancel ..⟩, eq_bot_iff.2 (Formula.img_le.2 fun z => (D.ker z).2), by rw [D.idem, D.idem]⟩
    word := fun b => (D.left.word b).imp fun _ h => ⟨h.1.1, by simpa [D.sum_v] using h.2⟩
    hom_e := fun m => by simp [D.right.map_e m]
    hom_x := by simp [D.right.map_X, D.hom]
    onto := D.onto
    regular := fun {f} m => by
      obtain rfl | rfl | rfl : f = K.pos ∨ f = K.neg ∨ f = K.e 1 := by simpa using m
      · rw [left, D.keep_ends x]; exact ⟨_, a.1⟩
      · rw [left, D.keep_ends x']; exact ⟨_, a'.1⟩
      · rw [left, D.keep_ends (e_mem K 1)]; exact ⟨_, a₁.1⟩
    norm_add := by
      rw [D.keep_ends x, D.keep_ends x', D.keep_ends (e_mem K 1)]; simp only [← realDim_span_singleton]
      exact (congrArg₂ (· + ·) a.2.2 a'.2.2).trans (.trans (by rw [← map_add, add]) a₁.2.2.symm)
    cl_add := by
      rw [left, D.keep_ends x, D.keep_ends x', D.keep_ends (e_mem K 1), cl_def _ (D.commute_left x), cl_def _ (D.commute_left x'), cl_def _ (D.commute_left (e_mem K 1)),
        a.2.1, a'.2.1, a₁.2.1, ← map_add, ← map_add, add]
    regular₂ := by rw [sum]; exact ⟨_, reg⟩
    κ := .mkOfMulEqOne (c • _) (c⁻¹ • y) ((smul_mul_smul_comm ..).trans ((congrArg _ one).trans (by simp [hc.ne'])))
    cl₂ := by rw [sum, cl_def _ D.commute, cl, map_smul]; rfl }, ?_⟩
  change ‖D.q * _ * D.q‖ * ‖c⁻¹ • y‖ ≤ _
  rw [sum, (realDim_span_singleton _).symm.trans dim, map_smul, norm_smul, smul_eq_mul, mul_mul_mul_comm, Real.norm_of_nonneg (by positivity), mul_inv_cancel₀ hc.ne', one_mul]
  exact mul_le_mul (le_abs_self _) bound (norm_nonneg _) (abs_nonneg _)

end GaussianCohomology.State
