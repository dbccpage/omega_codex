import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Tilt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.Tilt
open P.Bdry.Tilting (AddMod Surj rt root_pow_prime_pow root_succ_pow₂)
open C.Rec.LF (O mem_O)
variable {p : ℕ} [hp : Fact p.Prime] {Ω T : Type} [NormedField Ω] [IsUltrametricDist Ω]

open Polynomial in
theorem closed_of_near [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
    (h : ∀ P : (O T)[X], P.Monic → 0 < P.degree → ∀ ε > 0, ∃ x, ‖(P.eval x).1‖ < ε) : IsAlgClosed T := by
  obtain ⟨L, _, _, _, _⟩ : ∃ (L : Type) (_ : NormedField L) (_ : NormedAlgebra T L), Algebra.IsAlgebraic T L ∧ IsAlgClosed L :=
    ⟨AlgebraicClosure T, spectralNorm.normedField T _, spectralNorm.normedAlgebra T _, AlgebraicClosure.isAlgebraic T, AlgebraicClosure.isAlgClosed T⟩
  refine .of_ringEquiv L _ (RingEquiv.ofBijective (algebraMap T L) ⟨RingHom.injective _, fun a => ?_⟩).symm
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff (O T) T L).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  suffices ∃ x, (minpoly T (d • a)).IsRoot x by
    obtain ⟨y, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (degree_eq_one_of_irreducible_of_root (minpoly.irreducible i.tower_top) this.choose_spec)
    exact ⟨d.1⁻¹ * y, by rw [map_mul, e, ← Algebra.smul_def]; exact inv_smul_smul₀ (by simpa) a⟩
  have far : ∀ Q : L[X], (∀ x, Q.eval (algebraMap T L x) ≠ 0) → ∃ ε > 0, ∀ x, ε ≤ ‖Q.eval (algebraMap T L x)‖ := fun Q => by
    induction IsAlgClosed.splits Q using Submonoid.closure_induction with
    | one => exact fun _ => ⟨1, by simp⟩
    | mul _ _ _ _ a b =>
      simp only [eval_mul, norm_mul, mul_ne_zero_iff, forall_and]
      exact fun h => (a h.1).elim fun u a => (b h.2).elim fun v b => ⟨_, mul_pos a.1 b.1, fun x => mul_le_mul (a.2 x) (b.2 x) b.1.le (norm_nonneg _)⟩
    | mem P hP =>
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hP <;> intro h
      · exact ⟨‖c‖, by simpa using h⟩
      contrapose! h
      exact Exists.imp (by simp +contextual) ((algebraMap_isometry T L).isClosedEmbedding.isClosed_range.closure_subset (a := -c)
        (Metric.mem_closure_range_iff.2 (by simpa [dist_eq_norm'] using h)))
  by_contra! n
  obtain ⟨ε, e0, le⟩ := far ((minpoly T (d • a)).map (algebraMap T L)) fun x => by rw [eval_map_apply, _root_.map_ne_zero]; exact n x
  obtain ⟨x, hx⟩ := h _ (minpoly.monic i) (minpoly.degree_pos i) ε e0
  have := le (algebraMap (O T) T x)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' T i, eval_map_apply, eval_map_apply, norm_algebraMap'] at this
  exact hx.not_ge this

theorem dvd_iff (a b : O Ω) : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := (Valuation.valuationSubring.integers (NormedField.valuation (K := Ω))).dvd_iff_le

variable (p) in
theorem q_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)

variable [NormedField T] [CharP T p] [PerfectRing T p] {s : T →*₀ Ω} (ns : ∀ x, ‖s x‖ = ‖x‖) (add : AddMod p s) (np : ‖(p : Ω)‖ = (p : ℝ)⁻¹) (surj : Surj p s)

theorem norm_root_le_iff {r : ℝ} (h : 0 ≤ r) (k) (x : T) : ‖rt p k x‖ ≤ r ↔ ‖x‖ ≤ r ^ p ^ k := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) h (NeZero.ne (p ^ k)), ← norm_pow, root_pow_prime_pow]

variable (p T) in
theorem exists_norm_lt_of_norm_root_le {ε : ℝ} (h : 0 < ε) : ∃ k, ∀ x : T, ‖rt p k x‖ ≤ (p : ℝ)⁻¹ → ‖x‖ < ε := (exists_pow_lt_of_lt_one h (q_lt p)).imp fun k hk x l =>
  (((norm_root_le_iff (by positivity) k x).1 l).trans (pow_le_pow_of_le_one (by positivity) (q_lt p).le (Nat.lt_pow_self hp.out.one_lt).le)).trans_lt hk

include ns add
theorem ultra : IsUltrametricDist T := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
  simpa [sub_sub, ns] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((add x y).trans (mul_le_of_le_one_left (by positivity) (q_lt p).le))
    (IsUltrametricDist.norm_add_le_max (s x) (s y)))

variable [IsUltrametricDist T]
include np
theorem exists_red (k : ℕ) : ∃ (f : O T → O Ω) (ψ : O T →+* O Ω ⧸ Ideal.span {(p : O Ω)}), (∀ x, f x = s (rt p k x.1)) ∧ (∀ x, ψ x = Ideal.Quotient.mk _ (f x)) ∧
    ∀ x, ψ x = 0 ↔ ‖rt p k x.1‖ ≤ (p : ℝ)⁻¹ := by
  have le : ∀ x : O T, ‖s (rt p k x.1)‖ ≤ 1 := fun x => by rw [ns, norm_root_le_iff zero_le_one, one_pow]; exact x.2
  obtain ⟨f, hf⟩ : ∃ f : O T →* O Ω, ∀ x, f x = s (rt p k x.1) := ⟨⟨⟨fun x => ⟨_, le x⟩, Subtype.ext (by simp)⟩, fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  refine ⟨f, .mk' ((Ideal.Quotient.mk _).toMonoidHom.comp f) fun x y => Ideal.Quotient.eq.2 (show f (x + y) - (f x + f y) ∈ _ from ?_), hf, fun _ => rfl,
    fun x => (Ideal.Quotient.eq_zero_iff_dvd _ (f x)).trans (by simp [dvd_iff, hf, ns, np])⟩
  simpa [Ideal.mem_span_singleton, dvd_iff, hf, np, sub_sub] using (add _ _).trans (mul_le_of_le_one_right (by positivity) (max_le (le x) (le y)))

include surj
theorem complete [CompleteSpace Ω] : CompleteSpace T := by
  choose f ψ h1 h2 h3 using exists_red ns add np
  have key : ∀ k x y, (p : O Ω) ∣ f k x - f k y ↔ ‖rt p k (x.1 - y)‖ ≤ (p : ℝ)⁻¹ := fun k x y => by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, RingHom.map_sub, ← h2, ← h2, ← RingHom.map_sub, h3]; rfl
  have q0 : 0 < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
  refine NormedField.completeSpace_iff_isComplete_closedBall.2 (completeSpace_coe_iff_isComplete.1 (Metric.complete_of_cauchySeq_tendsto fun u hu => ?_))
  obtain ⟨y, hy⟩ : ∃ y : ℕ → O T, ∀ n, (u n).1 = y n := ⟨fun n => ⟨u n, mem_closedBall_zero_iff.1 (u n).2⟩, fun _ => rfl⟩
  have pw : ∀ k j x, f (k + j) x ^ p ^ j = f k x := fun k j x => by
    induction j with
    | zero => simp
    | succ j ih => rw [← ih, pow_succ', pow_mul]; congr 1; ext; push_cast; rw [h1, h1, ← map_pow, ← add_assoc, root_succ_pow₂]
  choose v hv using fun k => cauchySeq_tendsto_of_complete (u := fun n => (f k (y n)).1) (Metric.cauchySeq_iff'.2 fun ε e0 => by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e0 (q_lt p)
    refine (Metric.cauchySeq_iff'.1 hu _ (pow_pos q0 (p ^ (k + j)))).imp fun N h n hn => lt_of_le_of_lt ?_ hj
    have := (h n hn).le
    rw [Subtype.dist_eq, dist_eq_norm, hy, hy, ← norm_root_le_iff q0.le, ← key] at this
    simpa [pw, dvd_iff, np, dist_eq_norm] using (pow_dvd_pow _ j.le_succ).trans (dvd_sub_pow_of_dvd_sub this j))
  obtain ⟨x, hx⟩ := surj v fun k => tendsto_nhds_unique ((hv _).pow p) (by simpa [← pw k 1] using hv k)
  have x1 : ‖x‖ ≤ 1 := by simpa [← hx, ns] using le_of_tendsto' (hv 0).norm fun n => mem_O.1 (f 0 (y n)).2
  refine ⟨⟨x, by simpa⟩, Metric.tendsto_nhds.2 fun ε e0 => ?_⟩
  obtain ⟨k, hk⟩ := exists_norm_lt_of_norm_root_le p T e0
  filter_upwards [Metric.tendsto_nhds.1 (hv k) _ q0] with n h
  rw [Subtype.dist_eq, dist_eq_norm, hy]
  exact hk _ ((key k (y n) ⟨x, x1⟩).1 (by simpa [dvd_iff, np, dist_eq_norm, h1, hx] using h.le))

open Polynomial in
theorem closed [CompleteSpace T] [IsAlgClosed Ω] : IsAlgClosed T := by
  have su : ∀ a, ∃ x, s x = a := fun a => by
    choose r hr using fun a : Ω => IsAlgClosed.exists_pow_nat_eq a hp.out.pos
    exact (surj (r^[·] a) fun n => by rw [Function.iterate_succ_apply', hr]).imp fun x h => by simpa using h 0
  let _ : NontriviallyNormedField T := ⟨(su (p : Ω)⁻¹).imp fun x h => by simpa [← ns, h, np] using hp.out.one_lt⟩
  refine closed_of_near fun P m d ε e0 => ?_
  obtain ⟨k, hk⟩ := exists_norm_lt_of_norm_root_le p T e0
  obtain ⟨f, ψ, h1, h2, h3⟩ := exists_red ns add np k
  have : Nontrivial (O Ω ⧸ Ideal.span {(p : O Ω)}) := ⟨ψ 1, 0, (h3 1).not.2 (by simpa using q_lt p)⟩
  obtain ⟨Q, e, dQ, mQ⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective Ideal.Quotient.mk_surjective _) (m.map ψ)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero Ω Q (by rw [dQ, m.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O Ω) ⟨Q, mQ, ha⟩
  obtain ⟨x, rfl⟩ : ∃ x, f x = a := by
    obtain ⟨x, h⟩ := su a
    exact ⟨⟨x, by rw [mem_O, ← ns, h]; exact a.2⟩ ^ p ^ k, Subtype.ext (by rw [h1, ← h]; exact congrArg s (ArtinSoluble.P.Bdry.Tilting.root_eq_iff_eq_pow.2 rfl))⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, FaithfulSMul.algebraMap_eq_zero_iff] at ha
  exact ⟨x, hk _ ((h3 _).1 (by rw [← eval_map_apply, ← e, h2, eval_map_apply, ha, RingHom.map_zero]))⟩

end ArtinSoluble.L.BerkovichSpaces.Far.Tilt
