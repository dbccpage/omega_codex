import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.Surjectivity

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.IR ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem liesOverRationalPointOutside_inv {V B : Subgroup Y.Q} {u : MulAut Y.Q} (o : IsOpen (V : Set Y.Q)) (k : Kb V u B) {r} {c : Fin r → V} (R : SO.U.HasRootsOnCharacters V u B c) : Kb V u⁻¹ B ∧ SO.U.HasRootsOnCharacters V u⁻¹ B fun i => (c i)⁻¹ := by
  have e := (preserves_of_trivialOnQuotient o k).inv
  refine ⟨⟨continuous_inv_mulAut_of_t2 k.1, fun y => ⟨e.2 y, fun m => by simpa using inv_mem ((k.2 _).2 ((e.2 y).2 m))⟩⟩, fun k' ψ A a f cψ n z on => ?_⟩
  obtain ⟨κ, A₀, e₀, on₀⟩ := t1_ex k z
  have := (t1_fd o cψ n).1
  have i : A * A₀ = 1 := gi_uniq (gi_mul on₀ on) ((funext fun y => Subtype.ext ((e₀ _).trans ((congrArg u (f y)).trans (u.apply_symm_apply _))) : κ ∘ k' = id) ▸ gi_one)
  have d := rk_det fun a => R κ ψ A₀ a e₀ cψ n z on₀
  have d1 := d X
  have d2 := d (C a * X - 1)
  have w (i) : ψ (c i)⁻¹ * ψ (c i) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [aeval_X] at d1
  rw [map_sub, map_mul, aeval_X, aeval_C, map_one, ← i, ← sub_mul, map_mul, d1, Algebra.algebraMap_eq_smul_one] at d2
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (d2.trans ?_)
  · rw [eval_X]; exact right_ne_zero_of_mul_eq_one (w i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_sub, eval_mul, eval_C, eval_X, eval_one, sub_mul, w]
theorem Rs_of_orbit_cover {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q} (h : rlC X O t u) (ro : RootsMapOntoRoots) {r : ℕ} (a : Fin (r + 1) → FrattiniTowerIntersection X O) (cov : ∀ x, isInverseRootOnFloors X O t u x → ∃ j, ∃ y ∈ O, rlE X O t x (y * a j * (u y)⁻¹)) : FinitelyManyRootOrbits t u a := by
  rintro i l hl l0 inv _ ⟨_, ⟨e, rfl⟩, r', c', α, β, -, k', R', rfl⟩
  have o := h.op i
  have lB (x) (m : x ∈ saturatedLogImage X O t i) : l x = 0 := ((h.bn _ o x).1 m).2 l hl l0
  by_cases ne : saturatedLogImage X O t i = FrattiniTowerStep X O i
  · exact lB _ (ne.ge (c' α * (c' β)⁻¹).2)
  obtain ⟨B, mB⟩ : ∃ B : Subgroup Y.Q, ∀ y, y ∈ B ↔ y ∈ FrattiniTowerStep X O i ∧ l y = 0 := ⟨_, fun y => (rk_cl (S := {l}) (by simpa)).trans (by simp)⟩
  have st : IsSaturatedLatticePreimage (FrattiniTowerStep X O i) B := fun y => ⟨fun m => ⟨((mB y).1 m).1, fun _ _ z => z y m⟩, fun m => (mB y).2 ⟨m.1, m.2 l hl fun b w => ((mB b).1 w).2⟩⟩
  have le : saturatedLogImage X O t i ≤ B := fun y m => (mB y).2 ⟨h.bV m, lB y m⟩
  have kb {κ} (k : Kb (FrattiniTowerStep X O i) κ (saturatedLogImage X O t i)) : Kb (FrattiniTowerStep X O i) κ B := ⟨k.1, fun y => ⟨(k.2 y).1, fun m => le ((k.2 y).2 m)⟩⟩
  obtain ⟨s, c, R⟩ := h.rt i
  let a₀ : FrattiniTowerStep X O i := ⟨a 0, Hs_le_Vn i (a 0).2⟩
  have R₀ : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u B fun _ : Fin s => a₀⁻¹ := fun k ψ A z b1 b2 b3 b4 b5 => (R k ψ A z b1 b2 b3 ((Subgroup.comap_mono le).trans b4) b5).trans (Finset.prod_congr rfl fun b _ => by
    obtain ⟨x, x1, x2⟩ := h.on ro i R ne b
    obtain ⟨j, y, yO, w⟩ := cov x x1
    have xV := Hs_le_Vn i x1.1
    have : l x = l (a 0) := by
      rw [← inv y yO j 0]
      rw [← mul_inv_cancel_left x (y * a j * (u y)⁻¹), hl.2.2 _ xV _ (h.bV (w i)), lB _ (w i), add_zero]
    rw [← mul_inv_cancel_right (c b) a₀, map_mul, show ψ (c b * a₀) = 1 from b4 ((mB _).2 ⟨(c b * a₀).2, (hl.2.2 _ (c b).2 _ a₀.2).trans (this ▸ (hl.2.2 _ (c b).2 _ xV).symm.trans (lB _ x2))⟩), one_mul])
  obtain ⟨n, n0, g, -, eu⟩ := h.hu
  obtain ⟨M, M0, e₀, y, yV, hM⟩ := t1_P o h.sm.1 n g one_ne_zero
  rw [pow_one, ← eu] at hM
  have e0 : e₀ ≠ 0 := fun z => h.ni (n * M) (mul_ne_zero n0 M0) (by
    obtain ⟨w', o⟩ := t1_c1 (t ^ n) ((t ^ n) g) M
    rw [← mul_conj_eq_conj_mul, ← eu, hM, z, pow_zero, one_mul, ← pow_mul] at o
    exact ⟨w'⁻¹ * y, by rw [map_mul, o, map_inv, inv_mul_cancel_left]⟩)
  obtain ⟨κ, m, t₀, k, R₁, d, dV, w⟩ : ∃ κ, ∃ (m : ℕ) (t₀ : _), Kb (FrattiniTowerStep X O i) κ B ∧ (SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) κ B fun _ : Fin s => t₀) ∧ ∃ d ∈ FrattiniTowerStep X O i, (t ^ e) ^ e₀ = (κ ^ M * conj d) ^ m := by
    obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg
    · exact ⟨u, m, _, kb (h.kB i), R₀, _, inv_mem yV, by rw [zpow_natCast, pow_right_comm, hM, map_inv, mul_inv_cancel_right]⟩
    · refine ⟨u⁻¹, m, _, (liesOverRationalPointOutside_inv o (kb (h.kB i)) R₀).1, (liesOverRationalPointOutside_inv o (kb (h.kB i)) R₀).2, _, (((h.ke i).pow M).2 y).2 yV, ?_⟩
      rw [zpow_neg, zpow_natCast, ← inv_pow, pow_right_comm, inv_pow u, mul_conj_eq_conj_mul, MulAut.inv_apply_self, hM, mul_inv_rev, mul_inv_cancel_left, inv_pow t]
  obtain ⟨d', dV', w'⟩ := exists_mem_mul_conj_pow_eq ((preserves_of_trivialOnQuotient o k).pow M) dV m
  obtain ⟨t₁, q⟩ := t1_one o st (kb k') k e0 dV' (w.trans (w'.trans (by rw [← pow_mul]))) (fun k ψ A z b1 b2 b3 b4 b5 => R' k ψ A z b1 b2 b3 ((Subgroup.comap_mono le).trans b4) b5) R₁
  exact ((mB _).1 (by simpa [mul_assoc] using mul_mem (q α) (inv_mem (q β)))).2
end ProPGrothendieck.SO.A.B
