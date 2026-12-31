import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part26
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_prime_pow_dvd_of_dvd_mul_pow {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (ne : l ≠ p) {A : ℤ} (A0 : A ≠ 0) (k : ℕ) : ∃ j : ℕ, ∀ (a : ℤ) (t : ℕ), (l : ℤ) ^ j ∣ A * a * p ^ t → (l : ℤ) ^ k ∣ a := by
  have l1 := Nat.prime_iff_prime_int.1 hl
  obtain ⟨n, B, b, rfl⟩ := WfDvdMonoid.max_power_factor' A0 l1.not_unit
  refine ⟨n + k, fun a t h => ?_⟩
  rw [pow_add, mul_assoc, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ l1.ne_zero)] at h
  exact l1.pow_dvd_of_dvd_mul_right k (fun o => ne ((Nat.prime_dvd_prime_iff_eq hl hp).1 (Int.natCast_dvd_natCast.1 (l1.dvd_of_dvd_pow o)))) (l1.pow_dvd_of_dvd_mul_left k b h)
theorem exists_pow_apply_eq_self_of_isAlgebraic {F : Type} [Field F] (N : Subfield F) [Algebra.IsAlgebraic N F] {σ : RingAut F} (h : ∀ a ∈ N, σ a = a) (z) : ∃ m ≠ 0, (σ ^ m) z = z := by
  let s : F ≃ₐ[N] F := { σ with commutes' := fun a => h a a.2 }
  have i := (Algebra.IsAlgebraic.isAlgebraic (R := N) z).isIntegral
  have r : ∀ n : ℕ, (σ ^ n) z ∈ (minpoly N z).rootSet F := fun n => n.rec (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, minpoly.aeval _ _⟩) fun n o => by
    rw [pow_succ']; exact Polynomial.rootSet_mapsTo s.toAlgHom o
  obtain ⟨x, y, o, e⟩ := (Polynomial.rootSet_finite _ _).exists_lt_map_eq_of_forall_mem r
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt o
  exact ⟨m + 1, m.succ_ne_zero, (σ ^ x).injective (by rw [e, add_assoc, pow_add σ x]; rfl)⟩
theorem isOpen_normalCore_and_index_eq_prime_pow {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] {l e j : ℕ} (hl : l.Prime) {N S : Subgroup U} [N.Normal] (o : IsOpen (N : Set U)) (i : N.index = l ^ e) (s : IsOpen (S : Set U)) (h : ∀ x ∈ N, x ^ l ^ j ∈ S) :
    IsOpen (S.normalCore : Set U) ∧ ∃ e, S.normalCore.index = l ^ e := by
  have := Fact.mk hl
  have := S.quotient_finite_of_isOpen s
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.normalCore_isClosed (S.isClosed_of_isOpen s)), IsPGroup.iff_card.1 fun x => x.inductionOn fun u => ⟨e + j, (QuotientGroup.eq_one_iff (u ^ l ^ (e + j))).2 fun b => ?_⟩⟩
  rw [pow_add, pow_mul, ← conj_pow]
  exact h _ (Subgroup.Normal.conj_mem ‹_› _ (i ▸ N.pow_index_mem u) b)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
theorem exists_padicAbsGaloisGroup_pow_apply_algebraMap {θ : RingAut F} (h : ∀ c : ℚ_[p], θ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) : ∃ g : padicAbsGaloisGroup p, ∀ n : ℕ, ∀ c, (θ ^ n) (algebraMap _ F c) = algebraMap _ F ((g ^ n) c) := by
  let := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq' rfl
  let s : F ≃ₐ[ℚ_[p]] F := { θ with commutes' := h }
  refine ⟨s.restrictNormal _, fun n => n.rec (fun _ => rfl) fun n o c => ?_⟩
  rw [pow_succ', pow_succ']
  exact (congrArg θ (o c)).trans (s.restrictNormal_commutes _ _).symm
include na vc
theorem exists_mem_value_eq_of_mem_closure {B : Set F} {N : Subfield F} (b : B ⊆ N) {a} (h : a ∈ Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) F (algebraMap _ _ c))) : ∃ x ∈ N, v a = v x := by
  let := v.toNormedField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
  have m : a ∈ N.topologicalClosure := (Subfield.closure_le).2 (Set.union_subset (b.trans subset_closure) (by
    rintro _ ⟨c, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε e => ?_
    obtain ⟨q, o⟩ := Padic.rat_dense p c e
    refine ⟨q, SubfieldClass.ratCast_mem N q, ?_⟩
    rw [dist_eq_norm, ← map_ratCast (algebraMap (Qb p) F), ← map_ratCast (algebraMap ℚ_[p] (Qb p)), ← map_sub, ← map_sub]
    exact (vc _).trans_lt ((norm_algebraMap' _ _).trans_lt o))) h
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨0, zero_mem _, rfl⟩
  obtain ⟨x, o, e⟩ := Metric.mem_closure_iff.1 m _ (v.pos a0)
  rw [dist_comm, dist_eq_norm] at e
  refine ⟨x, o, ?_⟩
  rw [← add_sub_cancel a x, CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt na (show v _ < _ from e)]
theorem inertia_fixes_prime_pow_root_of_unity {l j : ℕ} (hl : l.Prime) (ne : l ≠ p) {θ : RingAut F} (h : ∀ a, v a ≤ 1 → v (θ a - a) < 1) {ω : F} (o : ω ^ l ^ j = 1) : θ ω = ω := by
  have n0 := pow_ne_zero j hl.ne_zero
  have v1 : ∀ x : F, x ^ l ^ j = 1 → v x = 1 := fun x e => (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 (by rw [← map_pow, e, map_one])
  have w0 : ω ≠ 0 := fun e => by simpa [e] using v1 ω o
  obtain ⟨u, hu⟩ : ∃ u, θ ω = u * ω := ⟨_, (div_mul_cancel₀ _ w0).symm⟩
  have u1 : u ^ l ^ j = 1 := by have := congrArg θ o; rwa [map_pow, map_one, hu, mul_pow, o, mul_one] at this
  have u2 : v (u - 1) < 1 := by simpa [hu, ← sub_one_mul, v1 ω o] using h ω (v1 ω o).le
  by_contra q
  have s : ∑ i ∈ Finset.range (l ^ j), u ^ i = 0 := (mul_eq_zero.1 ((geom_sum_mul u _).trans (by rw [u1, sub_self]))).resolve_right fun e => q (by rw [hu, sub_eq_zero.1 e, one_mul])
  have k : ∀ n : ℕ, v (u ^ n - 1) < 1 ∧ v (∑ i ∈ Finset.range n, u ^ i - n) < 1 := fun n => n.rec (by simp) fun n ⟨a, b⟩ =>
    ⟨by rw [show u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) by ring]; exact (na _ _).trans_lt (max_lt (by rwa [map_mul, v1 u u1, one_mul]) u2),
      by rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]; exact (na _ _).trans_lt (max_lt b a)⟩
  have := (k (l ^ j)).2
  rw [s, zero_sub, v.map_neg, ← map_natCast (algebraMap (Qb p) F), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
  exact ne ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 ((Fact.out : p.Prime).dvd_of_dvd_pow this)).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
