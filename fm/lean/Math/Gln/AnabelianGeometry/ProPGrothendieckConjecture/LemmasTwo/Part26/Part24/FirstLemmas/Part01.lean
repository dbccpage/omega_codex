import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Polynomial Matrix
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_newton_interpolation_dvd {O : Type} [CommRing O] (x : ℕ → O) (P : O[X]) : ∃ c : ℕ → O, ∀ j, ∏ l ∈ Finset.range j, (X - C (x l)) ∣ P - ∑ i ∈ Finset.range j, (∏ l ∈ Finset.range i, (X - C (x l))) * C (c i) := by
  let R : ℕ → O[X] := fun n => n.rec P fun i r => r /ₘ (X - C (x i))
  refine ⟨fun i => (R i).eval (x i), fun j => ⟨R j, ?_⟩⟩
  induction j with
  | zero => simp [R]
  | succ j ih =>
    have := modByMonic_add_div (R j) (X - C (x j))
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← sub_sub, ih, mul_assoc, ← mul_sub, sub_eq_iff_eq_add'.2 this.symm]
theorem det_divided_differences_expansion {O : Type} [CommRing O] [Nontrivial O] (x : ℕ → O) {j : ℕ} (P : Fin j → O[X]) : ∃ c : Matrix (Fin j) (Fin j) O, (of fun (i : Fin j) n => (P n).eval (x i)).det = (vandermonde fun i : Fin j => x i).det * c.det ∧
    ∀ (S : Type) [CommRing S] (ψ : O →+* S) (s w : S), (∀ l, ψ (x l) = w) → ∀ n, (s - w) ^ j ∣ (P n).eval₂ ψ s - ∑ i, (s - w) ^ i.1 * ψ (c i n) := by
  choose c hc using fun n => exists_newton_interpolation_dvd x (P n)
  refine ⟨of fun i n => c n i, ?_, fun S _ ψ s w h n => ?_⟩
  · rw [det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i : Fin j => ∏ l ∈ Finset.range i, (X - C (x l))) (fun i => by rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp)
      fun i => monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _, ← det_mul]
    congr 1
    ext i n
    have := eval_dvd (x := x i) (hc n j)
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 i.2) (by simp), zero_dvd_iff, eval_sub, sub_eq_zero, Finset.sum_range, eval_finsetSum] at this
    simpa [Matrix.mul_apply] using this
  · have := map_dvd (eval₂RingHom ψ s) (hc n j)
    simp only [map_sub, map_sum, map_mul, map_prod, Finset.sum_range] at this
    simpa [h] using this
theorem prod_fin_pow_eq_pow_choose_two {K : Type} [CommRing K] (y : K) (j : ℕ) : ∏ i : Fin j, y ^ i.1 = y ^ j.choose 2 := by
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]
theorem coeff_eq_coeff_one_pow_choose_mul_det {K : Type} [CommRing K] {j : ℕ} {y H : PowerSeries K} (y0 : y.constantCoeff = 0) (g : K) (c : Matrix (Fin (j + 1)) (Fin (j + 1)) K)
    (h : ∀ n, .X ^ (j + 1) ∣ (if n = Fin.last j then H else (.C g + .X) ^ n.1) - ∑ i, y ^ i.1 * .C (c i n)) : H.coeff j = y.coeff 1 ^ (j + 1).choose 2 * c.det := by
  obtain ⟨y, rfl⟩ := PowerSeries.X_dvd_iff.2 y0
  have e : (of fun m n : Fin (j + 1) => (if n = Fin.last j then H else (.C g + .X) ^ n.1).coeff m) = (of fun m i : Fin (j + 1) => ((.X * y) ^ i.1).coeff m) * c := by
    ext m n
    simpa [Matrix.mul_apply, sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 (h n) m m.2
  have b : ∀ m n, ((.C g + .X : PowerSeries K) ^ n).coeff m = g ^ (n - m) * n.choose m := fun m n => by
    rw [← coeff_X_add_C_pow, ← coeff_coe, add_comm]; simp
  replace e := congrArg det e
  rw [det_mul, det_of_isUpperTriangular, det_of_isLowerTriangular] at e
  · simpa [Fin.prod_univ_castSucc (n := j) fun n => (if n = Fin.last j then H else (.C g + .X) ^ n.1).coeff n, b, mul_pow, PowerSeries.coeff_X_pow_mul', prod_fin_pow_eq_pow_choose_two, Fin.castSucc_ne_last] using e
  · exact fun m n l => by simp [mul_pow, PowerSeries.coeff_X_pow_mul', not_le.2 (show m < n from l)]
  · exact fun m n l => by simp [b, Fin.ne_last_of_lt (show n < m from l), Nat.choose_eq_zero_of_lt (show n < m from l)]
theorem derivation_eval2_eq_derivative_mul {k A E : Type} [CommRing k] [CommRing A] [CommRing E] [Algebra k E] (d : Derivation k E E) (φ : A →+* E) (h : ∀ a, d (φ a) = 0) (f : E) (P : A[X]) :
    d (P.eval₂ φ f) = P.derivative.eval₂ φ f * d f := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => simp [a, b, add_mul]
  | monomial n c => simp [h, Derivation.leibniz_pow, derivative_monomial]; ring
theorem auxiliary_statement_holds₆ : DD := by
  intro p hp F _ _ v D L p2 na vc x k E _ _ _ ρ d r a q u f σ z g sm dx rc re eq uq mf vf σu mg vg G mG eG
  subst eq
  have q0 := pow_ne_zero a hp.out.ne_zero
  have f0 : f ≠ 0 := by rintro rfl; simp at vf
  have sc : ∀ (τ : F ≃ₐ[L] F) (c : Qb p) y, τ (c • y) = c • τ y := fun τ c y => by rw [Algebra.smul_def, Algebra.smul_def, map_mul]; exact congrArg (· * _) (τ.commutes ⟨_, L.algebraMap_mem c⟩)
  wlog u1 : v u = 1 generalizing u f
  · obtain ⟨N, ϖ, -, n1, -, n2⟩ := sm.2.1 {⟨f, mf⟩}
    obtain ⟨n, hn⟩ := (n2 _ (n1 _ (Finset.mem_singleton_self _))).1 f0
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n)⁻¹ (Nat.pos_of_ne_zero q0)
    have c1 : v (c ^ p ^ a • f) = 1 := by rw [abv_smul_eq_norm_mul vc, e, norm_inv, norm_zpow, ← hn, inv_mul_cancel₀ (v.ne_zero f0)]
    have c0 : c ≠ 0 := by rintro rfl; simp [zero_pow q0] at c1
    have e1 : D (c ^ p ^ a • f) / (c ^ p ^ a • f) = D f / f := by rw [D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simp [c0])]
    have le : L⟮u⟯ ≤ L⟮c • u⟯ := adjoin_simple_le_iff.2 (by
      simpa [Algebra.smul_def, c0] using mul_mem (L⟮c • u⟯.algebraMap_mem ⟨_, L.algebraMap_mem c⁻¹⟩) (mem_adjoin_simple_self L (c • u)))
    have := this (c • u) _ (L.smul_mem mf) (e1 ▸ vf) (by rw [sc, σu, smul_comm]) (le mG) (by rw [_root_.smul_pow, uq]) (v.ne_zero_iff.1 (c1 ▸ one_ne_zero))
      ((pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (by rw [← map_pow, _root_.smul_pow, uq, c1]))
    rw [e1] at this
    exact ⟨this.1, fun j κ t a b c H m => this.2 j κ t a b c H (le m)⟩
  have := ((CurvesPositiveChar.rc_holds p).2 k ρ rc).2.1
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨A, π, hA, rs, eπ⟩ := CurvesPositiveChar.exists_surjective_residue_ringHom re na vc
  obtain ⟨O, K, _, _, ρ', hO, -, h0⟩ := s0_res na (by rw [s0_nat vc]; exact Padic.norm_p_lt_one : v (p : F) < 1) ⊤
  simp only [Subfield.mem_top, true_and] at hO
  let j : A →+* O := Subring.inclusion fun a m => (hO a).2 ((hA a).1 m).2
  have π0 : ∀ a, π a = 0 ↔ v a < 1 := fun a => eπ a ▸ CurvesPositiveChar.residue_map_eq_zero_iff_lt_one re ((hA a).1 a.2).1 ((hA a).1 a.2).2
  obtain ⟨ι, eι⟩ : ∃ ι : E →+* K, ∀ a, ι (π a) = ρ' (j a) := ⟨_, π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv rs) ⟨ρ'.comp j, fun a m => (h0 _).2 ((π0 a).1 m)⟩⟩
  have f1 : v f = 1 := by rw [← uq, map_pow, u1, one_pow]
  rw [map_div₀, f1, div_one] at vf
  have mD : ∀ a : A, D a ∈ A := fun a => let ⟨m, l⟩ := (hA a).1 a.2; (hA _).2 ((sm.2.2.2.2 a m).imp_right fun h => h.trans (by simpa [dx] using l))
  have dπ : ∀ a : A, d (π a) = π ⟨_, mD a⟩ := fun a => let ⟨m, l⟩ := (hA a).1 a.2; by rw [eπ, eπ]; exact (re.1 a m a m l l).2.2.2
  lift f to A using (hA f).2 ⟨mf, f1.le⟩
  lift g to A using (hA g).2 ⟨mg, vg⟩
  lift u to O using (hO u).2 u1.le
  have df : d (π f) ≠ 0 := by rw [dπ, Ne, π0]; exact vf.not_lt
  have u2 : ρ' u ^ p ^ a = ι (π f) := by rw [eι, ← map_pow]; exact congrArg _ (Subtype.ext uq)
  let φ := (iterateFrobenius E p a).comp π
  let ψ := (iterateFrobenius K p a).comp ρ'
  have ev : ∀ (P : A[X]) y, (P.eval₂ j y).1 = aeval y.1 P := fun P y => hom_eval₂ P j O.subtype y
  have fr : ∀ P : A[X], ψ (P.eval₂ j u) = ι (P.eval₂ φ (π f)) := fun P => by
    rw [hom_eval₂, hom_eval₂, ← u2]; congr 1; ext a; simp [ψ, φ, iterateFrobenius_def, eι]
  have ind : ∀ P : A[X], P.degree < (p ^ a : ℕ) → v (aeval u.1 P) < 1 → ∀ i, v (P.coeff i) < 1 := fun P l h i => by
    let := ι.toAlgebra
    have m := minpoly.eq_of_irreducible_of_monic (x := ρ' u) (X_pow_sub_C_irreducible_of_prime_pow hp.out p2 a (a := π f) fun b e => df (by simp [← e, Derivation.leibniz_pow]))
      (by rw [map_sub, map_pow, aeval_X, aeval_C, u2]; exact sub_self _) (monic_X_pow_sub_C _ q0)
    rw [← ev, ← h0, hom_eval₂] at h
    rw [← π0, ← coeff_map, eq_zero_of_dvd_of_degree_lt (minpoly.dvd E (ρ' u) (p := P.map π) (by rw [aeval_def, eval₂_map, ← h]; congr 1; exact RingHom.ext eι))
      (by rw [← m, degree_X_pow_sub_C (Nat.pos_of_ne_zero q0)]; exact degree_map_le.trans_lt l), coeff_zero]
  have pol : ∀ b ∈ L⟮u.1⟯, ∀ g : A, v (b ^ p ^ a - g) < 1 → ∃ P : A[X], aeval u.1 P = b ∧ P.eval₂ φ (π f) = π g := fun b m g e => by
    have b1 := et_le1 q0 (et_int na (v.map_sub _ _ ▸ e) ((hA _).1 g.2).2)
    have mo := monic_X_pow_sub_C (⟨f, mf⟩ : L) q0
    have ro : aeval u.1 (X ^ p ^ a - C ⟨f, mf⟩ : L[X]) = 0 := by simp [uq]
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, mo.ne_zero, ro⟩] at m
    obtain ⟨Q, eQ⟩ := Algebra.adjoin_mem_exists_aeval _ _ m
    have dQ := degree_modByMonic_lt Q mo
    rw [← aeval_modByMonic_eq_self_of_root ro] at eQ
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero q0)] at dQ
    generalize Q %ₘ _ = Q at eQ dQ
    have li : ∀ Q : L[X], (∀ i, v (Q.coeff i) ≤ 1) → ∃ P : A[X], P.map A.subtype = Q.map (algebraMap L F) ∧ aeval u.1 P = aeval u.1 Q := fun Q h => by
      obtain ⟨P, e⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := A.subtype) (Q.map (algebraMap L F))).2 fun i => ⟨⟨Q.coeff i, (hA _).2 ⟨(Q.coeff i).2, h i⟩⟩, by simp⟩)
      exact ⟨P, e, by rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← e]; rfl⟩
    obtain ⟨P, -, eP⟩ := li Q fun i => not_lt.1 fun l => by
      obtain ⟨n, -, hn⟩ := Q.support.exists_max_image (fun i => v (Q.coeff i)) ⟨i, mem_support_iff.2 fun e => by norm_num [e] at l⟩
      replace hn : ∀ i, v (Q.coeff i) ≤ v (Q.coeff n) := fun i => (em _).elim (hn i) fun h => by simp [notMem_support_iff.1 h]
      replace l := l.trans_le (hn i)
      have l0 := zero_lt_one.trans l
      obtain ⟨P, e1, e2⟩ := li (C (Q.coeff n)⁻¹ * Q) fun i => by simpa [inv_mul_le_one₀ l0] using hn i
      have := ind P (by rw [← degree_map_eq_of_injective A.subtype_injective, e1, ← smul_eq_C_mul]; exact (degree_map_le.trans (degree_smul_le _ _)).trans_lt dQ)
        (by simpa [e2, eQ, inv_mul_lt_one₀ l0] using b1.trans_lt l) n
      rw [show (P.coeff n).1 = _ from (coeff_map A.subtype n).symm, e1] at this
      simp [l0.ne'] at this
    refine ⟨P, eP.trans eQ, ι.injective ?_⟩
    rw [← fr, eι, ← sub_eq_zero, show ψ _ = ρ' (_ ^ p ^ a) from (map_pow ρ' _ _).symm, ← map_sub, h0]
    simpa [ev, eP, eQ, show (j g).1 = g from rfl] using e
  obtain ⟨P, rfl, eP⟩ := pol G mG g eG
  have ac : ∀ (i : ℕ) (P : A[X]), (σ ^ i) (aeval u.1 P) = aeval (z ^ i • u.1) P := fun i P => by
    have : (σ ^ i) u = z ^ i • u.1 := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, sc, σu, smul_smul, pow_succ]
    rw [← this, aeval_def, aeval_def]
    refine (hom_eval₂ P _ (σ ^ i).toRingEquiv.toRingHom _).trans ?_
    congr 1
    exact RingHom.ext fun a => (σ ^ i).commutes ⟨a, ((hA _).1 a.2).1⟩
  have z1 : z ^ p ^ a = 1 := smul_left_injective _ f0 (by
    have := σ.commutes ⟨f, mf⟩
    simpa [← uq, σu, _root_.smul_pow] using this)
  obtain ⟨Z, eZ⟩ : ∃ Z : O, Z.1 = algebraMap _ F z := ⟨⟨_, (hO _).2 (et_le1 q0 (by rw [← map_pow, z1]; simp))⟩, rfl⟩
  have Z1 : ψ Z = 1 := by rw [show ψ Z = ρ' (Z ^ p ^ a) from (map_pow ρ' _ _).symm, show Z ^ p ^ a = 1 from Subtype.ext (by simp [eZ, ← map_pow, z1]), map_one]
  have Zu : ∀ i : ℕ, (Z ^ i * u).1 = z ^ i • u.1 := fun i => by simp [eZ, Algebra.smul_def]
  obtain ⟨m, em⟩ : ∃ m : A, D g / (D f / f) = m := ⟨⟨_, (hA _).2 ⟨div_mem ((hA _).1 (mD g)).1 (div_mem ((hA _).1 (mD f)).1 mf), by simpa [vf, f1] using ((hA _).1 (mD g)).2⟩⟩, rfl⟩
  have kd : a ≠ 0 → ∀ δ : Derivation k E E, δ (π g) = P.derivative.eval₂ φ (π f) * δ (π f) := fun a0 δ =>
    eP ▸ derivation_eval2_eq_derivative_mul δ φ (fun b => by simp [φ, iterateFrobenius_def, Derivation.leibniz_pow, a0, -map_pow]) _ _
  have km : a ≠ 0 → π m = P.derivative.eval₂ φ (π f) * π f := fun a0 => mul_right_cancel₀ df (by
    have := v.ne_zero_iff.1 (vf ▸ one_ne_zero)
    rw [mul_right_comm, ← kd a0, dπ, dπ, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp only [Subring.coe_mul, ← em]; field_simp)))
  have fin : ∀ (c : Qb p) (y : O) (w : A), c ≠ 0 → ψ y = ι (π w) → v ((c • y.1) ^ p ^ a - c ^ p ^ a • w.1) < ‖c‖ ^ p ^ a := fun c y w c0 e => by
    rw [_root_.smul_pow, ← smul_sub, abv_smul_eq_norm_mul vc, norm_pow, mul_lt_iff_lt_one_right (pow_pos (norm_pos_iff.2 c0) _)]
    exact (h0 (y ^ p ^ a - j w)).1 (by rw [map_sub, map_pow, ← eι]; exact sub_eq_zero.2 e)
  rw [em]
  refine ⟨fun o => ?_, fun n κ t eκ κ1 ty H mH h mh w mw vh vw eH ew => ?_⟩
  · obtain ⟨c, e⟩ := (P.map j).binomExpansion u ((Z - 1) * u)
    rw [show u + (Z - 1) * u = Z ^ 1 * u by ring, derivative_map, eval_map, eval_map, eval_map] at e
    convert fin _ (P.derivative.eval₂ j u * u + c * (Z - 1) * u ^ 2) m (sub_ne_zero.2 o) (by
      rw [km fun h => o (by simpa [h] using z1)]
      simp only [map_add, map_mul, map_sub, fr, Z1, map_one, sub_self, mul_zero, zero_mul, add_zero, ← u2]; rfl)
    rw [← pow_one σ, ac, ← Zu, ← ev, e, ← ev, Algebra.smul_def, map_sub, ← eZ]
    push_cast; ring
  have κ0 : κ ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) κ1)
  have nq : n + 1 ≤ p ^ a := not_lt.1 fun l => q0 (congrArg Fin.val (det_vandermonde_ne_zero_iff.1 (eκ ▸ κ0) (a₁ := ⟨_, l⟩) (a₂ := 0) (by simp [z1])))
  lift h to A using (hA h).2 ⟨mh, vh⟩
  lift w to A using (hA w).2 ⟨mw, vw⟩
  rw [← eπ] at ty ew
  rw [← eπ] at ew
  obtain ⟨Q, rfl, eQ⟩ := pol H mH h eH
  obtain ⟨c, e1, e2⟩ := det_divided_differences_expansion (fun i => Z ^ i * u) fun i : Fin (n + 1) => (if i = Fin.last n then Q else P ^ i.1).map j
  let s := (PowerSeries.map ι).comp t.toRingHom
  have s0 : ∀ b i, (s b).coeff i = ι ((t b).coeff i) := fun _ _ => rfl
  have s1 : ∀ b, (s b - .C (ι b)).constantCoeff = 0 := fun b => by rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, s0]; simp [ty.1]
  have : CharP (PowerSeries K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have s2 : ∀ R : A[X], .X ^ p ^ a ∣ s (R.eval₂ φ (π f)) - (R.map j).eval₂ (PowerSeries.C.comp ψ) (s (π f)) := fun R => by
    induction R using Polynomial.induction_on' with
    | add P Q a b => simpa [add_sub_add_comm] using a.add b
    | monomial n c => simpa [φ, ψ, iterateFrobenius_def, sub_mul, sub_pow_char_pow, eι] using (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (s1 (π c))) (p ^ a)).mul_right (s (π f) ^ n)
  have e3 := coeff_eq_coeff_one_pow_choose_mul_det (s1 (π f)) (H := s (π h)) (ι (π g)) (c.map ψ) fun i => by
    have := ((pow_dvd_pow _ nq).trans (s2 (if i = Fin.last n then Q else P ^ i.1))).add ((pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (s1 _)) _).trans
      (e2 _ (PowerSeries.C.comp ψ) (s (π f)) (.C (ι (π f))) (fun l => by rw [RingHom.comp_apply, map_mul, map_pow, Z1, one_pow, one_mul, ← u2]; rfl) i))
    rw [sub_add_sub_cancel] at this
    convert this using 2
    split_ifs
    · rw [eQ]
    · rw [eval₂_pow, eP, map_pow]; simp [s, ty.2]
    · rfl
  have e4 : (π m * (t (π f)).coeff 1) ^ (n + 1).choose 2 = π f ^ (n + 1).choose 2 := by
    obtain rfl | n0 := n.eq_zero_or_pos
    · simp
    have a0 : a ≠ 0 := by rintro rfl; rw [pow_zero] at nq; omega
    have := kd a0 (.mk' (((PowerSeries.coeff 1).restrictScalars k).comp t.toLinearMap) fun b c => by simp [PowerSeries.coeff_one_mul, ty.1]; ring)
    simp [ty.2] at this
    rw [km a0, mul_right_comm, ← this, one_mul]
  convert fin κ (u ^ (n + 1).choose 2 * c.det) (m ^ (n + 1).choose 2 * w) κ0 (by
    rw [s0, ← ew, map_sub, s0, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero] at e3
    rw [map_mul, map_mul, map_mul, e3, ← mul_assoc, ← map_pow ι, ← map_mul ι, map_pow π, ← mul_pow, e4, map_pow, map_pow, ← u2, ψ.map_det]; rfl)
  replace e1 := congrArg O.subtype e1
  rw [map_mul, O.subtype.map_det, O.subtype.map_det] at e1
  rw [Subring.coe_mul, ← smul_mul_assoc]
  convert e1 using 2
  · ext i l
    simp only [of_apply, RingHom.mapMatrix_apply, map_apply, eval_map, Subring.coe_subtype, ev, Zu, ← ac, apply_ite (aeval u.1), map_pow]
  · rw [eκ, Algebra.smul_def, mul_comm, Subring.coe_pow, ← prod_fin_pow_eq_pow_choose_two, RingHom.map_det, ← det_mul_row]
    congr 1
    ext i l
    simp [eZ, mul_pow, mul_comm]
  all_goals rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
