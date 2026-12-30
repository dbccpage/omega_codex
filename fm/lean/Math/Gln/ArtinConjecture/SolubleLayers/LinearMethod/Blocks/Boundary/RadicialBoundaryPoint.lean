import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalBanachRings
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.CanonicalLift
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {g : Kˣ} {c : ℕ} {S : Fam K}

def Fam.I (S : Fam K) : Ideal S.R := .span (insert (p : S.R) (S.t '' {d | Ker d}))

open Polynomial in
theorem unit_or_laurent {Q : Type} [CommRing Q] [Algebra (Unr p) Q] (π : S.R →ₐ[Unr p] Q) (pr : (p : Q) = 0) {T V e y : S.R} (inv : T * V = 1)
    (T1 : ‖T‖ < 1) (e1 : ‖e‖ < 1) (h : y ∈ Algebra.adjoin (Unr p) {T, V}) : IsUnit (π (y + e)) ∨ IsUnit (1 - π (y + e)) := by
  have pw := fun n => pow_mul_pow_eq_one n inv
  obtain ⟨N, F, rfl⟩ : ∃ (N : ℕ) (F : (Unr p)[X]), y = T * aeval T F * V ^ N := by
    induction h using Algebra.adjoin_induction with
    | mem x h => obtain rfl | rfl := h; exacts [⟨0, 1, by simp⟩, ⟨2, 1, by simp [sq, ← mul_assoc, inv]⟩]
    | algebraMap a => exact ⟨1, .C a, by rw [mul_right_comm]; simp [inv]⟩
    | add _ _ _ _ a b =>
      obtain ⟨N, F, rfl⟩ := a; obtain ⟨M, G, rfl⟩ := b
      refine ⟨N + M, F * X ^ M + G * X ^ N, ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X]
      linear_combination -T * aeval T F * V ^ N * pw M - T * aeval T G * V ^ M * pw N
    | mul _ _ _ _ a b => obtain ⟨N, F, rfl⟩ := a; obtain ⟨M, G, rfl⟩ := b; exact ⟨N + M, X * F * G, by simp only [map_mul, aeval_X]; ring⟩
  have sm : ∀ (F : (Unr p)[X]) (N : ℕ), ‖T * aeval T F + e * T ^ N‖ < 1 := fun F N => by
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ((mul_le le_rfl ?_).trans_lt T1) ((mul_le le_rfl (S.O.pow_mem T1.le N)).trans_lt e1))
    rw [aeval_def, eval₂_eq_sum_range]; exact S.O.sum_mem fun i _ => S.O.mul_mem (S.coef.norm_le _) (S.O.pow_mem T1.le i)
  clear h
  induction N generalizing F with
  | zero => exact .inr (by simpa using (isUnit_one_sub_of_norm_lt_one (sm F 0)).map π)
  | succ N ih =>
    obtain ⟨G, a, rfl⟩ : ∃ G a, X * G + .C a = F := ⟨_, _, F.X_mul_divX_add⟩
    rw [pow_succ', mul_mul_mul_comm, inv, one_mul]
    obtain l | l := (norm_unr_le a).lt_or_eq
    · obtain ⟨b, rfl⟩ := Tilt.p_dvd_unr l; simpa [pr] using ih G
    obtain ⟨n, n0, l⟩ := P.exists_pow_near l one_pos
    have u := Tilt.isUnit_one_sub (u := 1 - a ^ n) (by push_cast; rwa [norm_sub_rev])
    rw [sub_sub_cancel, isUnit_pow_iff n0.ne'] at u
    obtain ⟨b, hb⟩ := u.exists_right_inv
    refine .inl (.map π (isUnit_of_dvd_unit ⟨algebraMap _ _ b * T ^ N, ?_⟩
      (isUnit_one_sub_of_norm_lt_one ((mul_le le_rfl (S.coef.norm_le (-b))).trans_lt (sm G N)))))
    simp only [map_add, map_mul, map_neg, aeval_X, aeval_C]
    linear_combination -map_mul_eq_one (algebraMap _ S.R) hb - (T * aeval T G + algebraMap _ S.R a) * algebraMap _ S.R b * pw N

theorem unit_or (hp : p ≠ 2) (hg : Cyc g) (h : Good g c S) (gen : Gen g S) {J : Ideal S.R} (le : S.I ≤ J)
    (br : ∀ u, ∃ a : Unr p, ∃ v ∈ StrictBoundaryNorm.principalUnits₄ K, (S.δ u - algebraMap _ S.R a * S.δ v : S.R) ∈ J) (x : S.R ⧸ J) : IsUnit x ∨ IsUnit (1 - x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨pr, ker⟩ := Set.insert_subset_iff.1 (Ideal.span_le.1 le)
  obtain ⟨V, inv⟩ := h.scale.unit.exists_right_inv
  obtain ⟨i, hi⟩ := hg.exists_pow hp
  let π := Ideal.Quotient.mkₐ (Unr p) J
  let E := (((Algebra.adjoin (Unr p) {S.t g, V}).map π).comap π).topologicalClosure
  suffices k : x ^ p ^ i ∈ E by
    obtain ⟨z, ⟨y, hy, (e : π y = π z)⟩, l⟩ := SeminormedAddCommGroup.mem_closure_iff.1 k 1 one_pos
    have := unit_or_laurent π ((map_natCast π p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 pr)) inv h.scale.lt l hy
    rw [map_add, e, ← map_add, add_sub_cancel, map_pow, isUnit_pow_iff (NeZero.ne _)] at this
    exact this.imp_right (isUnit_of_dvd_unit (one_sub_dvd_one_sub_pow _ _))
  have cl : IsClosed (E : Set S.R) := isClosed_closure
  have mJ : ∀ {x y}, x - y ∈ J → y ∈ E → x ∈ E := fun {x y} a b => sub_add_cancel x y ▸
    E.add_mem (subset_closure ⟨0, zero_mem _, (Ideal.Quotient.eq_zero_iff_mem.2 a).symm⟩) b
  have mT : ∀ x ∈ ({S.t g, V} : Set S.R), x ∈ E := fun x h => subset_closure ⟨x, Algebra.subset_adjoin h, rfl⟩
  clear_value E
  refine Dense.induction gen (P := (· ^ p ^ i ∈ E)) (fun x hx => ?_) (cl.preimage (continuous_pow _)) x
  induction hx using Algebra.adjoin_induction with
  | algebraMap a => exact pow_mem (E.algebraMap_mem a) _
  | mul _ _ _ _ a b => rw [mul_pow]; exact mul_mem a b
  | add x y _ _ a b =>
    obtain ⟨z, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) x y i
    exact mJ (J.mem_of_dvd ⟨x * y * z, by rw [e]; ring⟩ pr) (add_mem a b)
  | mem x hx =>
    obtain e | ⟨u, rfl⟩ := hx; · exact pow_mem (mT _ (.inr (inv_unique e inv))) _
    obtain ⟨a, v, hv, m⟩ := br u
    refine mJ (J.mem_of_dvd (sub_dvd_pow_sub_pow ..) m) ?_
    rw [mul_pow]
    refine mul_mem (pow_mem (E.algebraMap_mem a) _) (cl.closure_subset (SeminormedAddCommGroup.mem_closure_iff.2 fun ε ε0 => ?_))
    obtain ⟨n, d, k, l⟩ := hg.approx hp (pow_mem hv _) (hi v hv) S.δ (half_pos ε0)
    rw [map_pow] at l
    refine ⟨_, ?_, l.trans_lt (half_lt_self ε0)⟩
    exact E.mul_mem (mJ (ker ⟨d, k, rfl⟩) E.one_mem) (pow_mem (by simpa [Fam.t] using add_mem (mT _ (.inl rfl)) E.one_mem) _)

end ArtinSoluble.L.Blk.BlockBoundary
