import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CharacterComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem b0_le {M F : Type} [Field M] [Field F] [Algebra M F] (V : ValuationSubring F) {y : F} {n : ℕ} (n0 : n ≠ 0) {a : M} (e : y ^ n = algebraMap M F a)
    (h : ∀ (b : M) i, 0 < i → i < n → V.valuation y ^ i ≠ V.valuation (algebraMap M F b)) (σ : F →+* F) (s : ∀ b, σ (algebraMap M F b) = algebraMap M F b) {z : F} (m : z ∈ M⟮y⟯) (l : z ∈ V) : σ z ∈ V := by
  have r : aeval y (X ^ n - C a) = 0 := by simp [e]
  have mo := monic_X_pow_sub_C a n0
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, mo.ne_zero, r⟩, Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  have d : (f %ₘ (X ^ n - C a)).natDegree < n := by
    simpa [natDegree_X_pow_sub_C] using natDegree_modByMonic_lt f mo fun o => n0 (by simpa [natDegree_X_pow_sub_C] using congrArg natDegree o)
  change aeval y f ∈ V at l
  change σ (aeval y f) ∈ V
  rw [← aeval_modByMonic_eq_self_of_root r, aeval_eq_sum_range' d] at l ⊢
  generalize (f %ₘ (X ^ n - C a)).coeff = c at *
  simp only [Algebra.smul_def] at l ⊢
  have y1 : V.valuation (σ y) = V.valuation y := (pow_left_inj₀ zero_le zero_le n0).1 (by rw [← map_pow, ← map_pow, ← map_pow, e, s])
  have ds : ∀ i j, i < j → j < n → V.valuation (algebraMap M F (c i) * y ^ i) = V.valuation (algebraMap M F (c j) * y ^ j) → V.valuation (algebraMap M F (c j) * y ^ j) = 0 := fun i j a b o => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt a
    by_contra u
    simp only [map_mul, map_pow, add_assoc, pow_add _ i, mul_eq_zero, not_or] at o u
    refine h (c i / c (i + (k + 1))) (k + 1) (by omega) (by omega) ?_
    rw [map_div₀, map_div₀, eq_div_iff u.1]
    exact mul_right_cancel₀ u.2.1 (by rw [o]; ac_rfl)
  obtain ⟨j, mj, hj⟩ := (Finset.range n).exists_max_image (fun i => V.valuation (algebraMap M F (c i) * y ^ i)) ⟨0, Finset.mem_range.2 n0.bot_lt⟩
  have : V.valuation (algebraMap M F (c j) * y ^ j) ≤ 1 := by
    by_cases u : V.valuation (algebraMap M F (c j) * y ^ j) = 0
    · exact u.trans_le zero_le
    rw [← V.valuation.map_sum_eq_of_lt mj (f := fun i => algebraMap M F (c i) * y ^ i) fun i mi => ?_]
    · exact (V.valuation_le_one_iff _).2 l
    rw [Finset.mem_sdiff, Finset.mem_singleton] at mi
    refine (hj i mi.1).lt_of_ne fun o => u ?_
    rcases lt_or_gt_of_ne mi.2 with q | q
    · exact ds i j q (Finset.mem_range.1 mj) o
    · exact o.symm.trans (ds j i q (Finset.mem_range.1 mi.1) o.symm)
  rw [map_sum]
  exact sum_mem fun i mi => (V.valuation_le_one_iff _).1 (le_trans (by simp only [map_mul, map_pow, s, y1, le_refl]) ((hj i mi).trans this))
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q)
theorem exists_valuation_eq_of_unramified_root (O : OpenSubgroup Y.Q) (V : ValuationSubring T.KK) {y : T.KK} (m : y ^ p ∈ fx (Qb p) T.af O) (h : ∀ d ∈ O, Kv (T.af d) V → T.af d y = y) :
    ∃ a ∈ fx (Qb p) T.af O, V.valuation y = V.valuation a := by
  have pp : p.Prime := Fact.out
  by_contra! n
  obtain ⟨d, md, nd⟩ : ∃ d ∈ O.toSubgroup, T.af d y ≠ y := by
    by_contra! u
    exact n y ((tower_mem_fixedField_iff T _ y).2 u) rfl
  have y0 : V.valuation y ≠ 0 := fun u => n 0 (zero_mem _) (by simp [u])
  have k : ∀ d ∈ O.toSubgroup, ∀ z ∈ (fx (Qb p) T.af O)⟮y⟯, z ∈ V → T.af d z ∈ V := fun d md z => b0_le V pp.ne_zero (a := ⟨_, m⟩) rfl (fun b i a c e => by
    obtain ⟨j, -, u⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_of_lt_prime a.ne' c pp).symm) pp.one_lt
    refine n _ (div_mem (pow_mem b.2 j) (pow_mem m (i * j / p))) ?_
    rw [map_div₀, map_pow, map_pow, map_pow, show V.valuation b.1 = _ from e.symm, ← pow_mul, ← pow_mul, eq_div_iff (pow_ne_zero _ y0), ← pow_succ', ← u, Nat.div_add_mod])
    (T.af d).toRingHom fun b => (tower_mem_fixedField_iff T _ _).1 b.2 d md
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af O) := (inclusion (tower_fixedField_top_le T O)).toRingHom.toAlgebra
  have : IsScalarTower (fx (Qb p) T.af ⊤) (fx (Qb p) T.af O) T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := tower_isGalois_fixedField_top T
  have : IsGalois (fx (Qb p) T.af O) T.KK := IsGalois.tower_top_of_isGalois (fx (Qb p) T.af ⊤) _ _
  have st : ∀ z ∈ (fx (Qb p) T.af O)⟮y⟯, T.af d z ∈ (fx (Qb p) T.af O)⟮y⟯ := fun z mz => by
    induction mz using adjoin_induction with
    | mem z o =>
      obtain rfl := o
      have z0 : z ≠ 0 := by simpa using y0
      have : (T.af d z / z) ^ p = 1 := by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 m d md, div_self (pow_ne_zero _ z0)]
      obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (IsAlgebraic.of_pow pp.pos (this ▸ isAlgebraic_one)).isIntegral))
      rw [← div_mul_cancel₀ (T.af d z) z0, ← e]
      exact mul_mem ((fx (Qb p) T.af O)⟮z⟯.algebraMap_mem (algebraMap _ _ c)) (mem_adjoin_simple_self _ _)
    | algebraMap c => exact ((tower_mem_fixedField_iff T _ _).1 c.2 d md).symm ▸ (fx (Qb p) T.af O)⟮y⟯.algebraMap_mem c
    | add _ _ _ _ a b => exact map_add (T.af d) _ _ ▸ add_mem a b
    | inv _ _ a => exact map_inv₀ (T.af d) _ ▸ inv_mem a
    | mul _ _ _ _ a b => exact map_mul (T.af d) _ _ ▸ mul_mem a b
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := (fx (Qb p) T.af O)⟮y⟯) V (V.comap (T.af d).toRingHom) (SetLike.ext fun z : (fx (Qb p) T.af O)⟮y⟯ => ⟨k d md z z.2, fun u => by
    have := k _ (inv_mem md) _ (st z z.2) u
    rwa [map_inv, show (T.af d)⁻¹ (T.af d z) = z from (T.af d).symm_apply_apply _] at this⟩)
  obtain ⟨d', hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 O.toSubgroup O.isClosed γ.toRingEquiv fun z hz => γ.commutes (algebraMap (fx (Qb p) T.af O) _ ⟨z, (tower_mem_fixedField_iff T _ z).2 hz⟩)
  have := h (d * d') (mul_mem md hd) fun z => by rw [map_mul, e]; exact hγ z
  rw [map_mul, e] at this
  exact nd ((congrArg (T.af d) (γ.commutes ⟨y, mem_adjoin_simple_self _ _⟩)).symm.trans this)
theorem inertia_fixes_root_of_unit₅ {x : T.KK} [Algebra.IsAlgebraic (Qb p)⟮x⟯ T.KK] {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) {d} (k : Kv (T.af d) V) {w : T.KK} (e : T.af d (w ^ p) = w ^ p) (u : V.valuation (w ^ p) = 1) : T.af d w = w := by
  have pp : p.Prime := Fact.out
  rw [map_pow, pow_eq_one_iff_of_nonneg zero_le pp.ne_zero] at u
  have w0 : w ≠ 0 := by rintro rfl; simp at u
  obtain ⟨c, l⟩ := SurfaceActionLimitTower.A.place_exists_residue x pl ((V.valuation_le_one_iff _).1 u.le)
  have l' := (MarkedLine.ac_lt (T.af d) k _).2 l
  rw [map_sub, T.lin.1] at l'
  have : (T.af d w / w) ^ p = 1 := by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero _ w0)]
  have := MarkedLine.isAlgebraic_eq_zero_of_valuation_lt_one pl ((IsAlgebraic.of_pow pp.pos (this ▸ isAlgebraic_one)).sub isAlgebraic_one) (c := T.af d w / w - 1) (by
    rw [div_sub_one w0, map_div₀, u, div_one]
    simpa using V.valuation.map_sub_lt l' l)
  rwa [sub_eq_zero, div_eq_one_iff_eq w0] at this
end
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) {a b : F}
theorem b0_mul (a0 : a ≠ 0) (b0 : b ≠ 0) : D (a * b) / (a * b) = D a / a + D b / b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
theorem b0_pow (a0 : a ≠ 0) (n : ℕ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, b0_mul D (pow_ne_zero _ a0) a0, i, Nat.cast_succ]; ring
end
end ProPGrothendieck.CurveTowers.A.P
