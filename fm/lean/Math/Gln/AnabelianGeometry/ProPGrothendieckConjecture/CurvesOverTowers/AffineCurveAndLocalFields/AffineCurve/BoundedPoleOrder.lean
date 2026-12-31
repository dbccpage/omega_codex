import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.ReducedDivisors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem a2_d0 : a1_d (0 : Rb p) = 0 := by
  rw [a1_d, (Algebra.norm_eq_zero_iff_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1).basis).2 rfl, natDegree_zero]
theorem poleOrder_aeval_add_le_iff (p2 : p ≠ 2) (u v : (PrimeFieldAlgClosure p)[X]) (n : ℕ) : a1_d (aeval a1_Y u + aeval a1_Y v * (a1_S : Rb p)) ≤ n ↔ u.degree + u.degree ≤ n ∧ v.degree + v.degree + p ≤ n := by
  by_cases h : u ≠ 0 ∨ v ≠ 0
  · rw [← max_le_iff, ← (poleOrder_aeval_add_aeval_mul p2 u v h).2, Nat.cast_le]
  · push Not at h
    simp [h, a2_d0]
theorem poleOrder_mul_le₂ (g h : Rb p) : a1_d (g * h) ≤ a1_d g + a1_d h := by
  by_cases a : g = 0
  · simp [a, a2_d0]
  by_cases b : h = 0
  · simp [b, a2_d0]
  exact (poleOrder_mul₂ a b).le
theorem poleOrder_algebraMap (c : PrimeFieldAlgClosure p) : a1_d (algebraMap (PrimeFieldAlgClosure p) (Rb p) c) = 0 := by
  by_cases a : c = 0
  · simp [a, a2_d0]
  exact natDegree_eq_zero_of_isUnit (((Ne.isUnit a).map _).map _)
def a2_L (p2 : p ≠ 2) (n : ℕ) : Submodule (PrimeFieldAlgClosure p) (Rb p) where
  carrier := {g | a1_d g ≤ n}
  zero_mem' := a2_d0.trans_le n.zero_le
  smul_mem' c g h := by
    rw [Algebra.smul_def]; exact (poleOrder_mul_le₂ _ _).trans (by rw [poleOrder_algebraMap, zero_add]; exact h)
  add_mem' {g h} a b := by
    obtain ⟨u, v, rfl⟩ := exists_eq_aeval_add_aeval_mul₂ g
    obtain ⟨u', v', rfl⟩ := exists_eq_aeval_add_aeval_mul₂ h
    have a := (poleOrder_aeval_add_le_iff p2 u v n).1 a
    have b := (poleOrder_aeval_add_le_iff p2 u' v' n).1 b
    have := (poleOrder_aeval_add_le_iff p2 (u + u') (v + v') n).2 ⟨by
      rcases le_max_iff.1 (degree_add_le u u') with h | h
      exacts [(add_le_add h h).trans a.1, (add_le_add h h).trans b.1], by
      rcases le_max_iff.1 (degree_add_le v v') with h | h
      exacts [(add_le_add (add_le_add h h) le_rfl).trans a.2, (add_le_add (add_le_add h h) le_rfl).trans b.2]⟩
    show a1_d _ ≤ n
    convert this using 2
    simp only [map_add]; ring
def a2_B (p2 : p ≠ 2) (n : ℕ) : Submodule (PrimeFieldAlgClosure p) (Rb p)[X] where
  carrier := {W | ∀ j, W.coeff j ∈ a2_L p2 (n + p * j)}
  zero_mem' j := by simp
  smul_mem' c g h j := by rw [coeff_smul]; exact Submodule.smul_mem _ c (h j)
  add_mem' a b j := by rw [coeff_add]; exact add_mem (a j) (b j)
theorem mul_mem_boundedPoleOrder (p2 : p ≠ 2) {n m k : ℕ} {V W : (Rb p)[X]} (a : V ∈ a2_B p2 n) (b : W ∈ a2_B p2 m) (h : n + m ≤ k) : V * W ∈ a2_B p2 k := fun j => by
  rw [coeff_mul]
  refine sum_mem fun c hc => (poleOrder_mul_le₂ _ _).trans ((add_le_add (a c.1) (b c.2)).trans ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hc, mul_add]; omega
theorem monomial_mem_boundedPoleOrder (p2 : p ≠ 2) {n k : ℕ} {g : Rb p} (h : a1_d g ≤ n + p * k) : monomial k g ∈ a2_B p2 n := fun j => by
  rw [coeff_monomial]
  split_ifs with e
  · exact e ▸ h
  · exact zero_mem _
theorem a2_B1 (p2 : p ≠ 2) (n k : ℕ) : (X ^ k : (Rb p)[X]) ∈ a2_B p2 n := by
  rw [X_pow_eq_monomial k]; exact monomial_mem_boundedPoleOrder p2 (((congrArg a1_d (map_one _).symm).trans (poleOrder_algebraMap 1)).trans_le (Nat.zero_le _))
theorem pow_mem_boundedPoleOrder (p2 : p ≠ 2) {n : ℕ} {W : (Rb p)[X]} (a : W ∈ a2_B p2 n) (k : ℕ) : W ^ k ∈ a2_B p2 (n * k) := by
  induction k with
  | zero => simpa using a2_B1 p2 0 0
  | succ k ih => rw [pow_succ W]; exact mul_mem_boundedPoleOrder p2 ih a (mul_add_one n k).ge
def a2_ev (x : QuadraticArtinSchreierPoint p) : Rb p →ₐ[PrimeFieldAlgClosure p] PrimeFieldAlgClosure p := { a0_ev x with commutes' := fun c => by change a0_ev x (AdjoinRoot.mk _ (C (C c))) = c; simp [a0_ev] }
theorem evalAtPoint_first_coordinate (x : QuadraticArtinSchreierPoint p) : a2_ev x a1_S = x.1.1 := by change a0_ev x _ = _; simp [a0_ev, a1_S]
theorem evalAtPoint_second_coordinate (x : QuadraticArtinSchreierPoint p) : a2_ev x a1_Y = x.1.2 := by change a0_ev x _ = _; simp [a0_ev, a1_Y]
theorem a2_m {x : QuadraticArtinSchreierPoint p} {g : Rb p} : g ∈ a0_m x ↔ a2_ev x g = 0 := by rw [a1_ker]; rfl
theorem divisorIdeal_single (x : QuadraticArtinSchreierPoint p) (n : ℕ) : mE (Finsupp.single x (n : ℤ)) = a0_m x ^ n := by rw [mE, Finsupp.prod_single_index (by simp)]; rfl
theorem charP_coordinateRing : CharP (Rb p) p := charP_of_injective_ringHom (algebraMap (PrimeFieldAlgClosure p) (Rb p)).injective p
def a2_e (M : ℕ) (x : QuadraticArtinSchreierPoint p) : (Fin M → PrimeFieldAlgClosure p) →ₗ[PrimeFieldAlgClosure p] Rb p ⧸ a0_m x ^ M := Fintype.linearCombination _ fun j => Ideal.Quotient.mk _ (a1_S - algebraMap _ _ x.1.1) ^ j.1
def a2_W (p : ℕ) [Fact p.Prime] (M : ℕ) : (Rb p)[X] := C a1_Y - ∑ i ∈ Finset.range M, ((2 : PrimeFieldAlgClosure p) • monomial 1 a1_S + X ^ 2) ^ p ^ i
def a2_th (x : QuadraticArtinSchreierPoint p) : (Rb p)[X] →ₐ[PrimeFieldAlgClosure p] Rb p := aevalTower ((Algebra.ofId _ _).comp (a2_ev x)) (a1_S - algebraMap _ _ x.1.1)
theorem expansionAtPoint_X (x : QuadraticArtinSchreierPoint p) : a2_th x X = a1_S - algebraMap _ _ x.1.1 := aevalTower_X _ _
theorem expansionAtPoint_C (x : QuadraticArtinSchreierPoint p) (a : Rb p) : a2_th x (C a) = algebraMap _ _ (a2_ev x a) := aevalTower_C _ _ _
theorem expansionAtPoint_monomial (x : QuadraticArtinSchreierPoint p) (n : ℕ) (a : Rb p) : a2_th x (monomial n a) = a2_ev x a • (a1_S - algebraMap _ _ x.1.1) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul (a2_th x), map_pow (a2_th x), expansionAtPoint_C, expansionAtPoint_X, Algebra.smul_def]
theorem truncation_eq_mk_expansionAtPoint (M : ℕ) (x : QuadraticArtinSchreierPoint p) (V : (Rb p)[X]) : a2_e M x (fun j => a2_ev x (V.coeff j)) = Ideal.Quotient.mkₐ (PrimeFieldAlgClosure p) (a0_m x ^ M) (a2_th x V) := by
  induction V using Polynomial.induction_on' with
  | add a b s t => rw [map_add, map_add, ← s, ← t, ← map_add]; congr 1; ext j; simp
  | monomial n a =>
    rw [expansionAtPoint_monomial, map_smul, a2_e, Fintype.linearCombination_apply]
    by_cases l : n < M
    · rw [Finset.sum_eq_single ⟨n, l⟩ (fun j _ h => by rw [coeff_monomial, if_neg fun e => h (Fin.ext e.symm), map_zero, zero_smul]) (by simp), coeff_monomial, if_pos rfl]; rfl
    · rw [Finset.sum_eq_zero fun j _ => by rw [coeff_monomial, if_neg fun e : n = j => l (e ▸ j.2), map_zero, zero_smul], Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right (not_lt.1 l) (Ideal.pow_mem_pow (a2_m.2 (by simp [evalAtPoint_first_coordinate])) n)), smul_zero]
theorem a2_tW (M : ℕ) (x : QuadraticArtinSchreierPoint p) : a2_th x (a2_W p M) - a1_Y ∈ a0_m x ^ M := by
  have := charP_coordinateRing (p := p)
  obtain ⟨y, hy⟩ : ∃ y : Rb p, y = a1_Y - algebraMap _ _ x.1.2 := ⟨_, rfl⟩
  have r : a2_th x ((2 : PrimeFieldAlgClosure p) • monomial 1 a1_S + X ^ 2) = y ^ p - y := by
    have := congrArg (algebraMap (PrimeFieldAlgClosure p) (Rb p)) x.2
    rw [map_sub, map_pow (algebraMap _ _), map_pow (algebraMap _ _)] at this
    rw [map_add, map_smul, expansionAtPoint_monomial, map_pow (a2_th x), expansionAtPoint_X, evalAtPoint_first_coordinate x, hy, sub_pow_char a1_Y, two_smul, Algebra.smul_def]
    linear_combination a1_r (p := p) + this
  have : a2_th x (a2_W p M) - a1_Y = -y ^ p ^ M := by
    rw [a2_W, map_sub, map_sum, Finset.sum_congr rfl fun i _ => by rw [map_pow (a2_th x), r, sub_pow_char_pow, ← pow_mul, ← pow_succ'], Finset.sum_range_sub fun i => y ^ p ^ i, expansionAtPoint_C, evalAtPoint_second_coordinate x, pow_zero, pow_one]
    linear_combination hy
  rw [this]
  exact neg_mem (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (Ideal.pow_mem_pow (a2_m.2 (by simp [hy, evalAtPoint_second_coordinate])) _))
theorem a2_K (p2 : p ≠ 2) (M : ℕ) (g : Rb p) : ∃ c : Fin M → Rb p, (a1_d g ≤ M → ∀ j, a1_d (c j) ≤ (2 * p + 2) * M) ∧ ∀ x, a2_e M x (fun j => a2_ev x (c j)) = Ideal.Quotient.mk _ g := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, v, rfl⟩ := exists_eq_aeval_add_aeval_mul₂ g
  let W := a2_W p M
  have dS : a1_d (a1_S : Rb p) ≤ p := by simpa using (poleOrder_aeval_add_le_iff p2 0 1 p).2 (by simp)
  have dY : a1_d (a1_Y : Rb p) ≤ 2 := by simpa using (poleOrder_aeval_add_le_iff p2 X 0 2).2 (by simp; rfl)
  have w : W ∈ a2_B p2 2 := sub_mem (monomial_mem_boundedPoleOrder p2 (k := 0) dY) (sum_mem fun i _ => by
    simpa using mul_mem_boundedPoleOrder p2 (pow_mem_boundedPoleOrder p2 (n := 0) (add_mem (Submodule.smul_mem _ (2 : PrimeFieldAlgClosure p) (monomial_mem_boundedPoleOrder p2 (k := 1) (by simpa using dS))) (a2_B1 p2 0 2)) (p ^ i)) (a2_B1 p2 0 0) (k := 2) (by simp))
  have au (u : (PrimeFieldAlgClosure p)[X]) (h : u.degree + u.degree ≤ M) : aeval W u ∈ a2_B p2 (2 * M) := by
    have : u.natDegree ≤ M := by
      by_cases z : u = 0
      · simp [z]
      rw [degree_eq_natDegree z] at h
      norm_cast at h; omega
    rw [aeval_eq_sum_range]
    refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
    have := Finset.mem_range.1 hi
    simpa using mul_mem_boundedPoleOrder p2 (pow_mem_boundedPoleOrder p2 w i) (a2_B1 p2 0 0) (k := 2 * M) (by omega)
  refine ⟨fun j => (aeval W u + aeval W v * (C a1_S + X ^ 1)).coeff j, fun h j => ?_, fun x => ?_⟩
  · have h := (poleOrder_aeval_add_le_iff p2 u v M).1 h
    have := add_mem (mul_mem_boundedPoleOrder p2 (au u h.1) (a2_B1 p2 p 0) le_rfl) (mul_mem_boundedPoleOrder p2 (au v (le_trans (le_add_of_nonneg_right (by norm_cast; omega)) h.2)) (add_mem (monomial_mem_boundedPoleOrder p2 (k := 0) dS) (a2_B1 p2 p 1)) le_rfl) j
    rw [pow_zero, mul_one] at this
    refine le_trans this ?_
    have := j.2
    nlinarith
  · let π := Ideal.Quotient.mkₐ (PrimeFieldAlgClosure p) (a0_m x ^ M)
    have eW : π (a2_th x W) = π a1_Y := Ideal.Quotient.eq.2 (a2_tW M x)
    have eu (u : (PrimeFieldAlgClosure p)[X]) : π (a2_th x (aeval W u)) = π (aeval a1_Y u) := by rw [← aeval_algHom_apply (a2_th x), ← aeval_algHom_apply π, ← aeval_algHom_apply π, eW]
    have eS : a2_th x (C a1_S + X ^ 1) = a1_S := by rw [map_add, expansionAtPoint_C, pow_one, expansionAtPoint_X, evalAtPoint_first_coordinate x, add_sub_cancel]
    refine (truncation_eq_mk_expansionAtPoint M x _).trans ?_
    change π _ = π _
    rw [map_add (a2_th x), map_mul (a2_th x), eS, map_add π, map_mul π, eu, eu, map_add π, map_mul π]
theorem a2_det (p2 : p ≠ 2) {n k : ℕ} (G : Matrix (Fin n) (Fin n) (Rb p)) (h : ∀ i j, G i j ∈ a2_L p2 k) : G.det ∈ a2_L p2 (k * n) := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => Submodule.smul_of_tower_mem _ _ ?_
  have (s : Finset _) : a1_d (∏ i ∈ s, G (σ i) i) ≤ k * s.card := by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg a1_d (map_one _).symm).trans (poleOrder_algebraMap 1)).le
    | insert a s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, mul_add_one, add_comm]
      exact (poleOrder_mul_le₂ _ _).trans (add_le_add (h _ _) ih)
  have := this Finset.univ
  rwa [Finset.card_fin] at this
theorem a2_bij (p2 : p ≠ 2) (M : ℕ) (x : QuadraticArtinSchreierPoint p) : Function.Bijective (a2_e M x) := by
  have s : Function.Surjective (a2_e M x) := fun g => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    obtain ⟨c, -, h⟩ := a2_K p2 M g
    exact ⟨_, h x⟩
  have := Module.Finite.of_surjective _ s
  have d := a1_deg (Finsupp.single x (M : ℤ)) (Finsupp.single_nonneg.2 (by positivity))
  rw [divisorIdeal_single, Finsupp.degree_single, Nat.cast_inj] at d
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [d, Module.finrank_fin_fun])).2 s, s⟩
theorem a2_z {g : Rb p} (g0 : g ≠ 0) (T : Finset (QuadraticArtinSchreierPoint p)) (h : ∀ x ∈ T, a2_ev x g = 0) : T.card ≤ a1_d g := by
  have m : g ∈ ∏ x ∈ T, a0_m x ^ 1 := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime fun x _ y _ h => (a0_co h).pow]
    exact Ideal.mem_iInf.2 fun x => Ideal.mem_iInf.2 fun t => by rw [pow_one]; exact a2_m.2 (h x t)
  have := a0_fin g0 (Ideal.mem_span_singleton_self g)
  have c := sum_le_finrank_quotient_prod_pointIdeal g0 T (fun _ => 1) m
  rw [← a1_df g0, Finset.card_eq_sum_ones]
  rcases ((Ideal.span_singleton_le_iff_mem _).2 m).eq_or_lt with e | l
  · rw [e]; exact c
  · exact c.trans (a0_lt l).le
theorem a2_cnt (p2 : p ≠ 2) (M : ℕ) (x0 : QuadraticArtinSchreierPoint p) (h0 : Finsupp.single x0 (M : ℤ) ∉ PrincipalDivisors₃ p) (T : Finset (QuadraticArtinSchreierPoint p)) (h : ∀ x ∈ T, Finsupp.single x (M : ℤ) ∈ PrincipalDivisors₃ p) : T.card ≤ (2 * p + 2) * M * M := by
  classical
  let A (x : QuadraticArtinSchreierPoint p) : a2_L p2 M →ₗ[PrimeFieldAlgClosure p] Fin M → PrimeFieldAlgClosure p := (LinearEquiv.ofBijective _ (a2_bij p2 M x)).symm.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ (PrimeFieldAlgClosure p) (a0_m x ^ M)).toLinearMap ∘ₗ (a2_L p2 M).subtype
  have kA x g : A x g = 0 ↔ g.1 ∈ a0_m x ^ M := (LinearEquiv.map_eq_zero_iff (LinearEquiv.ofBijective _ (a2_bij p2 M x)).symm (x := Ideal.Quotient.mk _ g.1)).trans Ideal.Quotient.eq_zero_iff_mem
  have n0 (x : QuadraticArtinSchreierPoint p) : 0 ≤ Finsupp.single x (M : ℤ) := Finsupp.single_nonneg.2 (by positivity)
  have i0 : LinearMap.ker (A x0) = ⊥ := LinearMap.ker_eq_bot'.2 fun g hg => Subtype.ext (by_contra fun g0 => h0 ((a0_holds p p2).2 g _ g0 (n0 _) (fun x => by
    by_cases e : x0 = x
    · subst e; rw [Finsupp.single_eq_same, divisorIdeal_single]; exact (kA _ _).1 hg
    · simp [e, mE]) (by rw [Finsupp.degree_single]; exact Nat.cast_le.2 g.2)))
  have := Module.Finite.of_injective _ (LinearMap.ker_eq_bot.1 i0)
  have r := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 i0)
  rw [Module.finrank_fin_fun] at r
  obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective _ i0
  let b := Module.finBasis (PrimeFieldAlgClosure p) (a2_L p2 M)
  choose c c1 c2 using a2_K p2 M
  let G : Matrix _ _ (Rb p) := Matrix.of fun i k => ∑ j, b.repr (B (Pi.single j 1)) i • c (b k) j
  have e x : a2_ev x G.det = LinearMap.det (B ∘ₗ A x) := by
    rw [AlgHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i k
    have : A x (b k) = fun j => a2_ev x (c (b k) j) := (LinearEquiv.symm_apply_eq _).2 (c2 _ x).symm
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, this, LinearMap.pi_apply_eq_sum_univ B]
    simp only [G, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]; congr 4; ext l; simp [Pi.single_apply, eq_comm]
  refine (a2_z (g := G.det) (fun z => by simpa [z, hB] using e x0) T fun x t => ?_).trans ?_
  · obtain ⟨g, g0, q⟩ := exists_divisorIdeal_eq_span_of_principal (n0 x) (h x t)
    have d := a1_deg _ (n0 x)
    rw [q, a1_df g0, Finsupp.degree_single, Nat.cast_inj] at d
    rw [e, LinearMap.det_eq_zero_iff_ker_ne_bot]
    refine (Submodule.ne_bot_iff _).2 ⟨⟨g, d.le⟩, ?_, fun z => g0 (congrArg Subtype.val z)⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, (kA _ _).2 (by rw [← divisorIdeal_single, q]; exact Ideal.mem_span_singleton_self g), map_zero]
  · refine le_trans (a2_det p2 (k := (2 * p + 2) * M) G fun i k => ?_) (Nat.mul_le_mul_left _ r)
    simp only [G, Matrix.of_apply]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (c1 _ (b k).2 j)
end ProPGrothendieck.CurvesOverTowers
