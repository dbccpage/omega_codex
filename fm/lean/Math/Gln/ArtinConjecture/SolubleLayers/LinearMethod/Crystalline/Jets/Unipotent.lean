import Mathlib
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial
variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [Fintype ι] (r : A →ₐ[k] k)

structure Unip where
  e : Multiplicative k →* Aˣ
  poly : ∃ P : A[X], ∀ t, e t = P.eval (algebraMap k A t.toAdd)
  red : ∀ t, r (e t) = 1

instance : Nonempty (Unip r) := ⟨1, ⟨1, by simp⟩, by simp⟩

variable [IsLocalRing A]

theorem unit_iff {x : A} : IsUnit x ↔ r x ≠ 0 :=
  have := IsLocalHom.of_surjective r.toRingHom fun x => ⟨_, r.commutes x⟩
  (isUnit_map_iff r.toRingHom x).symm.trans isUnit_iff_ne_zero

variable [Module.Finite k A]

theorem nil_of {x : A} (h : r x = 0) : IsNilpotent x :=
  have := IsArtinianRing.of_finite k A
  Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 fun u => (unit_iff r).1 u h

theorem exists_root {P : A[X]} {a : k} (h : (P.map r).eval a = 0) (s : (P.map (r : A →+* k)).derivative.eval a ≠ 0) : ∃ x, r x = a ∧ P.eval x = 0 := by
  have e (P : A[X]) : r (aeval (algebraMap k A a) P) = (P.map r).eval a := by simpa using (P.eval_map_apply (r : A →+* k) (algebraMap k A a)).symm
  obtain ⟨x, ⟨n, z⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (nil_of r ((e P).trans h)) ((unit_iff r).2 (by rwa [e, ← derivative_map]))
  exact ⟨x, .symm (by simpa [sub_eq_zero] using n.map r), z⟩

variable [CharZero k]

theorem exists_unip {u : A} (h : r u = 1) {f : k} (hf : f ≠ 0) : ∃ U : Unip r, U.e (.ofAdd f) = u := by
  let _ := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have := IsArtinianRing.of_finite k A
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical A
  obtain ⟨P, P0, P1, hP⟩ : ∃ P : A[X], P.coeff 0 = 1 ∧ P.coeff 1 = 1 ∧ ∀ x, r x = 0 → IsNilpotent.exp x = P.eval x :=
    ⟨∑ i ∈ .range (N + 2), (i.factorial : ℚ)⁻¹ • X ^ i, by simp, by simp, fun x h => by
      rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (N.le_add_right 2) (hN.le (Ideal.pow_mem_pow (mem_nilradical.2 (nil_of r h)) N)))]
      simp [eval_finsetSum]⟩
  obtain ⟨l, l0, e⟩ := exists_root r (P := P - C u) (a := 0) (by simp [← coeff_zero_eq_eval_zero, P0, h])
    (by simp [← coeff_zero_eq_eval_zero, coeff_derivative, P1])
  have z (t : k) : r (t • f⁻¹ • l) = 0 := by simp [l0]
  let E : Multiplicative k →* A := ⟨⟨fun t => IsNilpotent.exp (t.toAdd • f⁻¹ • l), by simp⟩, fun s t => by
    simp only [toAdd_mul, add_smul]; exact IsNilpotent.exp_add_of_commute (.all _ _) (nil_of r (z _)) (nil_of r (z _))⟩
  have v (t) : E.toHomUnits t = P.eval (t.toAdd • f⁻¹ • l) := hP _ (z _)
  refine ⟨⟨E.toHomUnits, ⟨P.comp (X * C (f⁻¹ • l)), fun t => by rw [v, eval_comp, eval_mul, eval_X, eval_C, Algebra.smul_def]⟩, fun t => ?_⟩,
    (v _).trans (by simpa [hf, sub_eq_zero] using e)⟩
  rw [v]
  exact (P.eval_map_apply (r : A →+* k) _).symm.trans (by rw [RingHom.coe_coe, z, ← coeff_zero_eq_eval_zero, coeff_map, P0, map_one])

def hensel (Q : A[X]) (β f : k) : Unip r := Classical.epsilon fun U => ∃ x, Q.eval x = 0 ∧ β • (U.e (.ofAdd f)).1 * x = 1

theorem hensel_spec {Q : A[X]} {β : ι → k} (ne : ∀ j, β j ≠ 0) (inj : β.Injective) (h : Q.map r = ∏ j, (1 - C (β j) * X)) (Q0 : Q.coeff 0 = 1)
    (deg : Q.natDegree ≤ Fintype.card ι) {f : k} (hf : f ≠ 0) : Q = ∏ j, (1 - C (β j • ((hensel r Q (β j) f).e (.ofAdd f)).1) * X) := by
  classical
  have (j : ι) : ∃ U : Unip r, ∃ x, Q.eval x = 0 ∧ β j • (U.e (.ofAdd f)).1 * x = 1 := by
    rw [Fintype.prod_eq_mul_prod_compl j] at h
    obtain ⟨x, e, z⟩ := exists_root r (P := Q) (a := (β j)⁻¹) (by rw [h]; simp [ne])
      (by rw [h]; simp [ne, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, eq_mul_inv_iff_mul_eq₀, inj.eq_iff])
    obtain ⟨u, hu⟩ := ((unit_iff r (x := β j • x)).2 (by simp [e, ne])).exists_left_inv
    obtain ⟨U, rfl⟩ := exists_unip r (u := u) (by simpa [e, ne, mul_left_comm (β j)] using congrArg r hu) hf
    exact ⟨U, x, z, by simpa using hu⟩
  replace this (j : ι) : ∃ x, Q.eval x = 0 ∧ β j • ((hensel r Q (β j) f).e (.ofAdd f)).1 * x = 1 := Classical.epsilon_spec (this j)
  choose x z e using this
  have rx (j) : r (x j) = (β j)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [Unip.red] using congrArg r (e j))
  refine sub_eq_zero.1 (by_contra fun n => (monic_prod_X_sub_C (Option.elim · 0 x) .univ).not_dvd_of_natDegree_lt n ?_
    (Fintype.prod_dvd_of_coprime (fun i j n => isCoprime_X_sub_C_of_isUnit_sub ((unit_iff r).2 ?_)) fun j => dvd_iff_isRoot.2 ?_))
  · rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_option, Nat.lt_succ_iff]
    exact (natDegree_sub_le _ _).trans (max_le deg ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => by compute_degree).trans (by simp))))
  · cases i <;> cases j <;> simpa [rx, ne, sub_eq_zero, inj.eq_iff] using n
  rw [IsRoot, eval_sub, eval_prod]
  obtain _ | j := j
  · simp [← coeff_zero_eq_eval_zero, Q0]
  · rw [Option.elim, z, Finset.prod_eq_zero (Finset.mem_univ j), sub_self]
    rw [eval_sub, eval_one, eval_C_mul, eval_X, e, sub_self]

end ArtinSoluble.L.Crys.CrystallineJets
