import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension MvPowerSeries
open scoped MvPowerSeries.WithPiTopology commutatorElement
open fwdDiff_aux Polynomial in
theorem periodic_eq_finite_binomial_sum {M : Type} [AddCommGroup M] {p k : ℕ} (hp : p.Prime) (h : ∀ m : M, p ^ k • m = 0) (φ : ℕ → M) (per : ∀ t, φ (t + p ^ k) = φ t) :
    ∃ (J : ℕ) (a : ℕ → M), ∀ t, φ t = ∑ j ∈ Finset.range J, t.choose j • a j := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (Polynomial.X : ℤ[X]) 1 k
  obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow ((Polynomial.X : ℤ[X]) ^ p ^ k) ((p : ℤ[X]) * -(Polynomial.X * r)) k
  have e (j : ℕ) : (Polynomial.X : ℤ[X]) ^ (p ^ k * k + j) = Polynomial.X ^ j * s * ((Polynomial.X + 1) ^ p ^ k - 1) +
      ((p ^ k : ℕ) : ℤ[X]) * (Polynomial.X ^ j * (-(Polynomial.X * r)) ^ k) := by
    rw [pow_add, pow_mul, sub_eq_iff_eq_add.1 hs, hr, mul_pow]
    push_cast
    ring
  have z (j : ℕ) : (fwdDiff 1)^[p ^ k * k + j] φ = 0 := by
    have := congrArg (fun f => aeval (fwdDiffₗ ℕ M 1) f φ) (e j)
    have b : ((fwdDiffₗ ℕ M 1 + 1) ^ p ^ k - 1 : Module.End ℤ (ℕ → M)) φ = 0 := by
      funext t
      have := shiftₗ_pow_apply (1 : ℕ) φ (p ^ k) t
      rw [smul_eq_mul, mul_one, per] at this
      exact sub_eq_zero.2 this
    simp only [map_add, map_mul, map_pow, map_sub, map_one, aeval_X, map_natCast, LinearMap.add_apply, Module.End.mul_apply, b, map_zero, zero_add,
      Module.End.natCast_apply] at this
    rw [coe_fwdDiffₗ_pow] at this
    rw [this]
    exact funext fun t => h _
  refine ⟨p ^ k * k, fun j => (fwdDiff 1)^[j] φ 0, fun t => ?_⟩
  have := shift_eq_sum_fwdDiff_iter (1 : ℕ) φ t 0
  rw [zero_add, smul_eq_mul, mul_one] at this
  rw [this, Finset.sum_subset (Finset.range_subset_range.2 (show t + 1 ≤ t + 1 + p ^ k * k by omega)),
    Finset.sum_subset (Finset.range_subset_range.2 (show p ^ k * k ≤ t + 1 + p ^ k * k by omega))]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt Finset.mem_range.2 hj))
    simp [z]
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (not_lt.1 (mt Finset.mem_range.2 hj)), zero_smul]
theorem coeff_one_add_X_pow_eq_choose {I R : Type} [CommRing R] (i : I) (t j : ℕ) : coeff (Finsupp.single i j) ((1 + X i : MvPowerSeries I R) ^ t) = t.choose j := by
  classical
  rw [add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one, ← nsmul_eq_mul', map_nsmul, coeff_X_pow, (Finsupp.single_injective i).eq_iff]
  rw [Finset.sum_eq_single j (fun b _ n => by simp [n.symm]) fun n => by simp [Nat.choose_eq_zero_of_lt (not_lt.1 (mt Finset.mem_range.2 n))]]
  simp
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {c : V → R} (h : ∀ u v, c (u * v) = c u + ψ u * c v)
include h
theorem twisted_cocycle_map_one : c 1 = 0 := by simpa using h 1 1
theorem cocycle_conj_eq (u v : V) : c (u * v * u⁻¹) = (1 - ψ v) * c u + ψ u * c v := by
  have a := h (u * v * u⁻¹) u
  have b : ψ (u * v * u⁻¹) = ψ v := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [inv_mul_cancel_right, h, b] at a
  linear_combination -a
theorem cocycle_relation_of_map_mul_comm {u v : V} (e : c (u * v) = c (v * u)) : (ψ u - 1) * c v = (ψ v - 1) * c u := by
  rw [h, h] at e
  linear_combination e
end
variable {p : ℕ} [Fact p.Prime] {P I : Type} [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (i : I) (κ : P →* MvPowerSeries I ℤ_[p]) (cκ : Continuous κ)
  (hx : κ (A.x (ofAdd 1)) = 1 + X i) (hy : κ (A.y (ofAdd 1)) = 1) {z : P → MvPowerSeries I ℤ_[p]} (cz : Continuous z) (h : ∀ u v, z (u * v) = z u + κ u * z v)
include cκ hx hy cz h
theorem mem_closure_commutator_of_cocycle_eq_zero (h1 : z (A.y (ofAdd 1)) = 1) {n : P} (hn : n ∈ A.N) (h0 : z n = 0) : n ∈ ⁅A.N, A.N⁆.topologicalClosure := by
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  let π := QuotientGroup.mk' V.toSubgroup
  obtain ⟨k, hk⟩ := A.free.1 V.toOpenSubgroup
  have hk (g : P) : π (g ^ p ^ k) = 1 := (QuotientGroup.eq_one_iff _).2 (hk ▸ V.toSubgroup.pow_index_mem g)
  let M := Additive (Abelianization (A.N.map π))
  let η : A.N →* Abelianization (A.N.map π) := Abelianization.of.comp (π.subgroupMap A.N)
  have hM (m : M) : p ^ k • m = 0 := by
    obtain ⟨⟨_, g, hg, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective (m : Abelianization (A.N.map π))
    change Abelianization.of _ ^ _ = 1
    rw [← map_pow, ← map_one Abelianization.of]
    exact congrArg _ (Subtype.ext ((map_pow π g _).symm.trans (hk g)))
  have yN (t : ℤ_[p]) : A.Y t 1 ∈ A.N := by
    change A.ex _ = 1
    simp [FreePair₂.Y, A.xy]
  have xn (t : ℕ) : A.x (ofAdd (t : ℤ_[p])) = A.x (ofAdd 1) ^ t := by rw [← map_pow, ← ofAdd_nsmul]; simp
  obtain ⟨J, a, ha⟩ := periodic_eq_finite_binomial_sum (M := M) Fact.out hM (fun t => Additive.ofMul (η ⟨_, yN t⟩)) fun t =>
    congrArg (fun g => Additive.ofMul (Abelianization.of g)) (Subtype.ext (show π _ = π _ by simp only [FreePair₂.Y, xn, pow_add, map_mul, map_inv, hk, mul_one]))
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : Module (ZMod (p ^ k)) M := AddCommGroup.zmodModule hM
  let L (g : MvPowerSeries I ℤ_[p]) : M := ∑ j ∈ Finset.range J, PadicInt.toZModPow k (coeff (Finsupp.single i j) g) • a j
  let D : Subgroup A.N :=
    { carrier := {g | κ g = 1 ∧ Additive.ofMul (η g) = L (z g)}
      one_mem' := ⟨map_one κ, by simp [L, twisted_cocycle_map_one h]⟩
      mul_mem' := fun {u v} b c => ⟨by simp [b.1, c.1], by simp [L, h, b.1, b.2, c.2, add_smul, Finset.sum_add_distrib]⟩
      inv_mem' := fun {u} b => by
        have e : κ u.1⁻¹ = 1 := by simpa [b.1] using (map_mul κ u.1⁻¹ u).symm
        have f : z u.1⁻¹ = -z u := by simpa [e, twisted_cocycle_map_one h, eq_neg_iff_add_eq_zero] using (h u.1⁻¹ u).symm
        exact ⟨e, by simp [L, f, b.2]⟩ }
  have cD : IsClosed (D : Set A.N) := by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    refine (isClosed_eq (cκ.comp continuous_subtype_val) continuous_const).inter (isClosed_eq (IsLocallyConstant.continuous ?_) ?_)
    · exact (IsLocallyConstant.desc (π.subgroupMap A.N) Subtype.val ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous continuous_subtype_val) Subtype.val_injective).comp
        fun g => Additive.ofMul (Abelianization.of g)
    · exact continuous_finsetSum _ fun j _ => (((isLocallyConstant_toZModPow₉ k).comp_continuous
        ((WithPiTopology.continuous_coeff _ _).comp (cz.comp continuous_subtype_val))).comp (· • a j)).continuous
  have cN : IsClosed (A.N : Set P) := isClosed_eq A.ex.continuous continuous_const
  have cD' : IsClosed (D.map A.N.subtype : Set P) := cN.isClosedMap_subtype_val _ cD
  have le : Subgroup.closure (Set.range fun t => A.Y t 1) ≤ D.map A.N.subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    refine PadicInt.denseRange_natCast.induction_on t (cD'.preimage (f := fun t => A.Y t 1) (by unfold FreePair₂.Y; fun_prop)) fun t => ⟨⟨_, yN t⟩, ⟨?_, ?_⟩, rfl⟩
    · change κ (_ * _ * _) = 1
      rw [map_mul, map_mul, hy, mul_one, ← map_mul, mul_inv_cancel, map_one]
    · refine (ha t).trans (Finset.sum_congr rfl fun j _ => ?_)
      simp only [FreePair₂.Y, cocycle_conj_eq h, hy, h1, xn, map_pow, hx, sub_self, zero_mul, zero_add, mul_one, coeff_one_add_X_pow_eq_choose, map_natCast, Nat.cast_smul_eq_nsmul]
  obtain ⟨g, ⟨-, hg⟩, rfl⟩ := cD'.closure_subset_iff.2 le (free_pair_kernel_generation p P A hn)
  have e : π.subgroupMap A.N g ∈ commutator _ := by
    rw [← Abelianization.ker_of]
    change Additive.ofMul (η g) = 0
    simp [hg, L, show z g = 0 from h0]
  have : π g ∈ ⁅A.N, A.N⁆.map π := by
    rw [Subgroup.map_commutator, ← Subgroup.map_subtype_commutator]
    exact ⟨_, e, rfl⟩
  obtain ⟨y, m, hy⟩ := this
  exact ⟨y, hV y hy.symm, m⟩
theorem mem_commutator_closure_of_cocycle_eq_zero (h1 : IsUnit (z (A.y (ofAdd 1)))) {n : P} (hn : n ∈ A.N) (h0 : z n = 0) : n ∈ ⁅A.N, A.N⁆.topologicalClosure := by
  obtain ⟨u, hu⟩ := h1.exists_left_inv
  exact mem_closure_commutator_of_cocycle_eq_zero A i κ cκ hx hy (z := fun g => u * z g) (continuous_const.mul cz) (fun a b => by rw [h]; ring) hu hn (by rw [h0, mul_zero])
end ProPGrothendieck.FourPuncturedLine
