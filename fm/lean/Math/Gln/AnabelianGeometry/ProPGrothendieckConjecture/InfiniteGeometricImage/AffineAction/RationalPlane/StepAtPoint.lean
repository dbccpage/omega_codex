import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix Finset ProPGrothendieck.SO.P
open scoped Classical
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {α β : k} {r m N : ℕ} {μ : Fin r → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {z Φ}
set_option maxHeartbeats 400000 in
theorem fp_st (sk : GradedSequenceCount) (st : ST) (a0 : α ≠ 0) (j : k⟦X⟧ →ₐ[k] Ω) (j0 : j X ≠ 0) (h : IsErrorLoweredFlag α β μ B m (N + 1) z Φ) : ∃ (s t c : ℕ) (ν : Fin s → k) (ω : Fin t → k) (p q A E : _) (ρ : Matrix (Fin s) (Fin r) (PolynomialPowerSeries Ω)) (σ : Matrix (Fin r) (Fin t) (PolynomialPowerSeries Ω)), IntertwinesOperatorPairs α β μ ν B A p ∧ IntertwinesOperatorPairs α β ω μ E B q ∧ s + t = r ∧
    Function.Injective p.mulVec ∧ Φ N = LinearMap.range p.mulVecLin ∧ q * p = 0 ∧ IsErrorLoweredFlag α β ν A m N z (fun n => (Φ n).comap p.mulVecLin) ∧ (Tm α β (β - α) ω ω)^[m + 1] E = mp Polynomial.coeToPowerSeries.ringHom (z N) • 1 ∧ (α = β → m = 0 ∨ P.LongWordsSmall α β ω E) ∧
    ρ * p.map (mp j.toRingHom) = 1 ∧ q.map (mp j.toRingHom) * σ = 1 ∧ p.map (mp j.toRingHom) * ρ + σ * q.map (mp j.toRingHom) = 1 ∧
    ∑ a, μ a = ∑ a, ν a + ∑ a, ω a ∧ ∑ a, μ a ^ 2 + 2 * α * β * c = ∑ a, ν a ^ 2 + ∑ a, ω a ^ 2 ∧ ((∃ S, IsCompl (Φ N) S) → c = 0) ∧ ∃ f ≠ (0 : Polynomial k⟦X⟧), ∃ (ρ : Matrix (Fin s) _ (PolynomialPowerSeries k⟦X⟧)) (σ : Matrix _ (Fin t) (PolynomialPowerSeries k⟦X⟧)), ρ * p = C f • (1 : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧)) ∧ q * σ = C f • (1 : Matrix (Fin t) (Fin t) (PolynomialPowerSeries k⟦X⟧)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨s, t, M, ν, ω, p, q, g1, g2, g3, g4, g5, g6, g7, g8⟩ := st k α β r a0 μ _ (h4 N).1
  obtain ⟨c, c0, c1, c2, c3⟩ := sk k α β r a0 s t μ ν ω p q M g1 g2 g3 (g5.symm.trans g4) g6
  have qp : q * p = 0 := mulVec_injective (funext fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact g5.le (g4.ge ⟨x, rfl⟩))
  have w1 : aw (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using aw_mul (1 : PolynomialPowerSeries k⟦X⟧) 1
  obtain ⟨A, hA⟩ := exists_mul_eq_of_mulVec_single (p := p) (q := B * p + p.map aw) fun b => (g4.le ((h4 N).2.1 _ (g4.ge ⟨Pi.single b 1, rfl⟩))).imp fun x o => o.trans (funext fun a => by simp [de, mul_apply, mulVec, dotProduct, aw_eq_X_mul_dw, Pi.single_apply])
  have dq : q.map aw * p + q * p.map aw = 0 := ext fun a b => by simpa [mul_apply, aw_mul, sum_add_distrib] using congrArg aw (congrFun₂ qp a b)
  choose E hE using fun a => g7 ((q * B - q.map aw) a) (congrFun (show (q * B - q.map aw) * p = 0 by
    rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_of_add_eq hA.symm, Matrix.mul_sub, ← Matrix.mul_assoc, qp, eq_neg_of_add_eq_zero_left dq]; simp) a)
  have P : IntertwinesOperatorPairs α β μ ν B A p := ⟨Tm_eq_zero_of_isWeightZeroMatrix g1, hA⟩
  have Q : IntertwinesOperatorPairs α β ω μ (of E) B q := ⟨Tm_eq_zero_of_isWeightZeroMatrix g2, eq_add_of_sub_eq (funext hE)⟩
  let W : PolynomialPowerSeries k⟦X⟧ := C (Polynomial.C (X ^ M))
  obtain ⟨σ, s1⟩ := exists_mul_eq_of_mulVec_single (t := t) (p := q) (q := W • 1) fun b => g6 _ fun a => by rw [smul_mulVec]; exact hasOrderAtLeast_C_X_pow_mul
  obtain ⟨ρ, s2⟩ := exists_mul_eq_of_mulVec_single (p := p) (q := W • 1 - σ * q) fun b => g4.le (g5.ge (show q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self, zero_mulVec]))
  have s3 : ρ * p = W • 1 := mulVec_injective (funext fun x => g3 (by rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, s2, Matrix.sub_mul, Matrix.mul_assoc, qp]; simp))
  have wv : aw (X ^ M : PolynomialPowerSeries k⟦X⟧) = 0 := polynomialPowerSeries_ext_cf fun i n e => by
    cases e
    · rw [(cf_aw i n 0).2]; simp [cf]
    · rw [(cf_aw ..).1]; simp only [cf, coeff_X_pow]; split_ifs <;> simp [Polynomial.coeff_one, apply_ite (coeff _), coeff_one]
  have dv (i y) : de α β ω (of E) i ((X ^ M : PolynomialPowerSeries k⟦X⟧) • y) = (X ^ M : PolynomialPowerSeries k⟦X⟧) • de α β ω (of E) i y := by
    simp only [de, mulVec_smul, smul_add, ← aw_eq_X_mul_dw]
    split_ifs
    · exact congrArg _ (funext fun a => by simp [aw_mul, wv])
    · simp
  have sv (y : Fin t → PolynomialPowerSeries k⟦X⟧) := g6 ((X ^ M : PolynomialPowerSeries k⟦X⟧) • y) fun a => (hasOrderAtLeast_X_pow_mul (n := 0)).2
  have jw : ∀ {n}, (j X ^ M)⁻¹ • (W • (1 : Matrix (Fin n) (Fin n) _)).map (mp j.toRingHom) = 1 := ext fun a b => by
    rw [Matrix.smul_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_C_C_mul, map_pow, inv_smul_smul₀ (pow_ne_zero _ j0)]; simp [one_apply, apply_ite (mp _)]
  refine ⟨s, t, c, ν, ω, p, q, A, _, (j X ^ M)⁻¹ • ρ.map (mp j.toRingHom), (j X ^ M)⁻¹ • σ.map (mp j.toRingHom), P, Q, c0, g3, g4, qp, ⟨?_, ?_, fun _ _ l => Submodule.comap_mono (h2 l), fun e => (h3 e).imp_right fun l n => ?_,
    fun n => ⟨fun x => ⟨fun f o i => ((h4 n).1 _).1 f o (by simpa [mulVec_smul] using i), fun i => (IntertwinesOperatorPairs.th P.1 x ▸ ((h4 n).1 _).2 i :)⟩, fun x i => (IntertwinesOperatorPairs.de P 0 x ▸ (h4 n).2.1 _ i :), (h4 n).2.2.1, fun x i => ?_⟩⟩,
    mulVec_injective (funext fun y => ?_), fun e => (h3 e).imp_right fun l n => ?_, ?_, ?_, ?_, c1, c2, fun o => c3.2 (g8 o), .C (X ^ M), Polynomial.C_ne_zero.2 (pow_ne_zero _ X_ne_zero), ρ, σ, s3, s1⟩
  · beta_reduce; rw [h0]; exact LinearMap.ker_eq_bot.2 g3
  · beta_reduce; rw [g4]; exact top_unique fun x _ => ⟨x, rfl⟩
  · refine (l (n + M)).imp fun _ o w e x a => hasOrderAtLeast_of_C_X_pow_mul (N := M) ?_
    have := or_mulVec (p := ρ) (o w e (p *ᵥ x)) a
    rwa [P.wd, mulVec_mulVec, s3, smul_mulVec, one_mulVec] at this
  · have := (h4 n).2.2.2 _ i
    rwa [mulVecLin_apply, IntertwinesOperatorPairs.de P, ← mulVec_smul, ← mulVec_sub] at this
  · obtain ⟨x, e⟩ := sv y
    have : q *ᵥ _ = 0 := g5.le ((h4 N).2.2.2 x (h1.ge trivial))
    rw [mulVec_sub, mulVec_smul, ← Q.de, e, dv, smul_comm, ← smul_sub, smul_eq_zero_iff_right (pow_ne_zero _ X_ne_zero), sub_eq_zero] at this
    simpa [de, smul_mulVec] using this
  · refine (l (n + M)).imp fun _ o w e y a => (hasOrderAtLeast_X_pow_mul (N := M)).1 ?_
    obtain ⟨x, f⟩ := sv y
    have := or_mulVec (p := q) (o w e x) a
    rw [← Q.wd, f] at this
    have u (w : List ℕ) : w.foldr (de α β ω (of E)) ((X ^ M : PolynomialPowerSeries k⟦X⟧) • y) = (X ^ M : PolynomialPowerSeries k⟦X⟧) • w.foldr (de α β ω (of E)) y := by
      induction w with
      | nil => rfl
      | cons i w I => rw [List.foldr_cons, I, dv, List.foldr_cons]
    rwa [u] at this
  · rw [Matrix.smul_mul, ← Matrix.map_mul, s3, jw]
  · rw [Matrix.mul_smul, ← Matrix.map_mul, s1, jw]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← smul_add, ← Matrix.map_add _ (map_add _), s2, sub_add_cancel, jw]
section
omit [CharZero k] [IsAlgClosed k]
variable {s : ℕ} {ν : Fin s → k} {A p} (P : IntertwinesOperatorPairs α β μ ν B A p) {f : Polynomial k⟦X⟧} {ρ : Matrix (Fin s) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
theorem fp_c : (C f • (1 : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧))).map constantCoeff = f • 1 := ext fun a b => by simp [Matrix.one_apply, apply_ite constantCoeff]
include P
theorem map_constantCoeff_mul_pow_intertwine (n : ℕ) : p.map constantCoeff * A.map constantCoeff ^ n = B.map constantCoeff ^ n * p.map constantCoeff := by
  have : p.map constantCoeff * A.map constantCoeff = B.map constantCoeff * p.map constantCoeff := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, P.2]; ext1 a b; simp [aw_eq_X_mul_dw]
  induction n with
  | zero => simp
  | succ n I => rw [pow_succ, ← Matrix.mul_assoc, I, Matrix.mul_assoc, this, pow_succ, Matrix.mul_assoc]
theorem isNilpotent_constantCoeff_of_left_inverse (h : IsNilpotent (B.map constantCoeff)) (f0 : f ≠ 0) (e : ρ * p = C f • (1 : Matrix _ _ (PolynomialPowerSeries k⟦X⟧))) : IsNilpotent (A.map constantCoeff) := h.imp fun n o => (smul_eq_zero_iff_right f0).1 (by
  have := congrArg (ρ.map constantCoeff * ·) (map_constantCoeff_mul_pow_intertwine P n)
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, e, o, fp_c] at this
  simpa using this)
theorem isNilpotent_constantCoeff_of_right_inverse (h : IsNilpotent (A.map constantCoeff)) (f0 : f ≠ 0) (e : p * ρ = C f • (1 : Matrix _ _ (PolynomialPowerSeries k⟦X⟧))) : IsNilpotent (B.map constantCoeff) := h.imp fun n o => (smul_eq_zero_iff_right f0).1 (by
  have := congrArg (· * ρ.map constantCoeff) (map_constantCoeff_mul_pow_intertwine P n)
  simp only [Matrix.mul_assoc, ← Matrix.map_mul, e, o, fp_c] at this
  simpa using this.symm)
theorem fp_sub (f0 : f ≠ 0) (e : ρ * p = C f • (1 : Matrix _ _ (PolynomialPowerSeries k⟦X⟧))) {S} (l : S ≤ LinearMap.range p.mulVecLin) (h : HasFiniteRankStableSet α β μ B S) : HasFiniteRankStableSet α β ν A (S.comap p.mulVecLin) := by
  obtain ⟨R, m, M, tr, m1, m2, m3⟩ := h
  have u (x) : ρ *ᵥ p *ᵥ x = C f • x := by rw [mulVec_mulVec, e, smul_mulVec, one_mulVec]
  refine ⟨R, m, M.comap p.mulVecLin.toAddMonoidHom, tr, fun x o => ⟨(m1 _ o).1, (P.de 0 x ▸ (m1 _ o).2.1 :), fun g => show p.mulVecLin _ ∈ M by rw [map_smul]; exact (m1 _ o).2.2 g⟩, fun x => (m2 fun i => ⟨_, (x i).2⟩).imp fun g o =>
    ⟨o.1, (smul_eq_zero_iff_right (C_injective.ne_iff' (map_zero _) |>.2 f0)).1 (by rw [← u, ← mulVec_zero ρ, ← o.2]; simp [mulVec_sum, mulVec_smul])⟩, fun x o => ?_⟩
  obtain ⟨g, g0, y, y1, y2⟩ := m3 _ o
  obtain ⟨y, y0, rfl⟩ := Submodule.span_le.2 (show (M : Set (Fin r → PolynomialPowerSeries k⟦X⟧)) ⊆ ((Submodule.span (PolynomialPowerSeries k⟦X⟧) (M.comap p.mulVecLin.toAddMonoidHom : Set (Fin s → PolynomialPowerSeries k⟦X⟧))).map p.mulVecLin : Submodule _ _) from
    fun z o => by obtain ⟨w, rfl⟩ := l (m1 z o).1; exact ⟨w, Submodule.subset_span o, rfl⟩) y1
  refine ⟨f * g, mul_ne_zero f0 g0, _, Submodule.smul_mem _ (C f) y0, fun a => ?_⟩
  have := congrFun (u (C g • x - y)) a
  rw [map_mul, mul_assoc, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  exact .trans (show X ∣ ∑ b, ρ a b * (p *ᵥ (C g • x - y)) b from dvd_sum fun b _ => .mul_left (by simpa [mulVec_sub, mulVec_smul] using y2 b) _) this.dvd
theorem fp_quo (f0 : f ≠ 0) (e : p * ρ = C f • (1 : Matrix _ _ (PolynomialPowerSeries k⟦X⟧))) (h : HasFiniteRankStableSet α β ν A ⊤) : HasFiniteRankStableSet α β μ B ⊤ := by
  obtain ⟨R, m, M, tr, m1, m2, m3⟩ := h
  refine ⟨R, m, M.map p.mulVecLin.toAddMonoidHom, tr, by rintro _ ⟨x, o, rfl⟩; exact ⟨trivial, ⟨_, (m1 x o).2.1, (P.de 0 x).symm⟩, fun g => ⟨_, (m1 x o).2.2 g, map_smul p.mulVecLin _ x⟩⟩, fun x => ?_, fun x _ => ?_⟩
  · choose y y1 y2 using fun i => (x i).2
    exact (m2 fun i => ⟨_, y1 i⟩).imp fun g o => ⟨o.1, by simpa [← y2, mulVec_sum, mulVec_smul] using congrArg p.mulVec o.2⟩
  obtain ⟨g, g0, y, y1, y2⟩ := m3 (ρ *ᵥ x) trivial
  refine ⟨g * f, mul_ne_zero g0 f0, p *ᵥ y, Submodule.apply_mem_span_image_of_mem_span p.mulVecLin y1, fun a => ?_⟩
  have : X ∣ (p *ᵥ (C g • ρ *ᵥ x - y)) a := show X ∣ ∑ b, p a b * (C g * (ρ *ᵥ x) b - y b) from dvd_sum fun b _ => (y2 b).mul_left _
  simpa [mulVec_sub, mulVec_smul, e, smul_mulVec, mul_assoc] using this
end
theorem exists_perm_weights_eq (dg : BoundedDegreeOfFiniteRank) (cw : RationalLineWeightsAgree) {j j' : k⟦X⟧ →ₐ[k] Ω} (a0' : α ≠ 0) (g : OnPositiveRationalLine α β) (j0 : j X ≠ 0) (e : j' X = j X) {μ' B' u} {z : PolynomialPowerSeries (Polynomial k)} (w : ∀ j i, ((coeff (j + 1) z).coeff i).natDegree = 0)
    (h : (Tm α β (β - α) μ μ)^[0 + 1] B = mp Polynomial.coeToPowerSeries.ringHom z • 1) (h' : (Tm α β (β - α) μ' μ')^[0 + 1] B' = mp Polynomial.coeToPowerSeries.ringHom z • 1) (n : IsNilpotent (B.map constantCoeff))
    (a : HasFiniteRankStableSet α β μ B ⊤) (a' : HasFiniteRankStableSet α β μ' B' ⊤) (i : IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u) : ∃ π : Equiv.Perm (Fin r), μ' ∘ π = μ := by
  rcases r with _ | r
  · exact ⟨1, Subsingleton.elim ..⟩
  have z0 (i m) : ((coeff 0 z).coeff m).coeff i = 0 := by
    have t (m) : cl i m 0 B.trace = 0 := by simpa [← cf_eq_cl, cf, trace] using congrArg (coeff i <| ·.coeff m) (isNilpotent_trace_of_isNilpotent n).eq_zero
    have : a0 α β B.trace - (β - α) • B.trace = (r + 1) • mp Polynomial.coeToPowerSeries.ringHom z := by
      simpa [trace, Tm_apply₂, sum_add_distrib, smul_sum, sub_eq_add_neg, add_smul, add_comm] using congrArg trace h
    replace this := congrArg (cl i m 0) this
    rw [map_sub, map_smul, t, ← cf_eq_cl, a0_eq_D0, cf_D0₂, cf_eq_cl, cf_eq_cl, t, t, map_nsmul] at this
    simpa [← cf_eq_cl, cf, mp, Nat.cast_add_one_ne_zero, -coeff_zero_eq_constantCoeff] using this
  choose y hy using fun j : ℕ => exists_smul_add_derivative_eq (j * β - (β - α)) ((coeff j z).map Polynomial.constantCoeff)
  have c (i n j) : cf i n j (mp C (mk y)) = if i = 0 then (y j).coeff n else 0 := by simp [cf, mp, coeff_C]
  have q : a0 α β (mp C (mk y)) - (β - α) • mp C (mk y) = mp Polynomial.coeToPowerSeries.ringHom z := polynomialPowerSeries_ext_cf fun i n j => by
    have := congrArg (·.coeff n) (hy j).1
    rw [cf_eq_cl, map_sub, map_smul, ← cf_eq_cl, ← cf_eq_cl, a0_eq_D0, cf_D0₂, c, c]
    simp only [cf, mp, coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative, smul_eq_mul,
      Polynomial.constantCoeff_apply] at this ⊢
    rcases i with _ | i
    · simp; linear_combination this
    · rcases j with _ | j <;> simp [z0, Polynomial.coeff_eq_zero_of_natDegree_lt, w, -coeff_zero_eq_constantCoeff]
  have T {μ : Fin (r + 1) → k} {B} (h : (Tm α β (β - α) μ μ)^[0 + 1] B = mp Polynomial.coeToPowerSeries.ringHom z • 1) : Tm α β (β - α) μ μ (B - mp C (mk y) • 1) = 0 := (iterate_Tm_sub_smul_one B _ 1).trans (sub_eq_zero.2 (h.trans (congrArg (· • _) q.symm)))
  have R {μ : Fin (r + 1) → k} {B} (h : HasFiniteRankStableSet α β μ B ⊤) : HasFiniteRankStableSet α β μ (B - mp C (mk y) • 1) ⊤ := let ⟨A, m, M, tr, m1, m2⟩ := h; ⟨A, m, M, tr, fun x o => ⟨trivial, by
    convert sub_mem (m1 x o).2.1 ((m1 x o).2.2 (mp (algebraMap k A) (mk y))) using 1
    rw [show mp A.val.toRingHom _ = mp C (mk y) by ext; simp [mp]]
    simp [de, sub_mulVec, smul_mulVec, add_sub_right_comm], (m1 x o).2.2⟩, m2⟩
  refine cw k α β _ a0' Ω j j' μ μ' _ _ u g j0 e (T h) (T h') (dg k α β _ a0' _ _ g (T h) (R a)) (dg k α β _ a0' _ _ g (T h') (R a')) ⟨i.1, fun a b => (i.2 a b).trans (Matrix.ext_iff.2 ?_ a b)⟩
  have v (j : k⟦X⟧ →ₐ[k] Ω) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (PolynomialPowerSeries k⟦X⟧)) : (B - mp C (mk y) • (1 : Matrix (Fin (r + 1)) _ (PolynomialPowerSeries k⟦X⟧))).map (mp j.toRingHom) = B.map (mp j.toRingHom) - mp (algebraMap k Ω) (mk y) • 1 := ext fun a b => by
    simp [Matrix.one_apply, apply_ite (mp _), show mp (j : k⟦X⟧ →+* Ω) (mp C (mk y)) = mp (algebraMap k Ω) (mk y) by ext; simp [mp]; exact j.commutes _]
  rw [v, v]
  simp [smul_sub, sub_mul, mul_sub]
theorem fp_of (dg : BoundedDegreeOfFiniteRank) (cw : RationalLineWeightsAgree) : RationalLineTwoLeafPoints := by
  intro k _ _ _ α β r a0 Ω _ _ j j' μ μ' B B' u N z Φ Φ' g j0 e h h' af ni ra i f o
  replace ra := fun n (_ : n ≤ N) => ra n
  induction N generalizing r with
  | zero =>
    have : IsEmpty (Fin r) := ⟨fun a => by simpa using congrFun ((Submodule.mem_bot _).1 (h.1.le (h.2.1.ge (show Pi.single a 1 ∈ _ from trivial)))) a⟩
    exact ⟨0, by simp⟩
  | succ N I =>
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    obtain ⟨s, t, c, ν, ω, p, q, A, E, ρ, σ, P, Q, c0, g3, g4, qp, F, e1, l, r1, r2, r3, c1, c2, c3, w, w0, _, _, w1, w2⟩ := fp_st sk_holds (st_of saturatedStableFree_holds) a0 j j0 h
    obtain ⟨s', t', c', ν', ω', p', q', A', E', ρ', σ', P', Q', c0', -, g4', qp', F', e1', l', r1', r2', r3', c1', c2', -, w', w0', _, _, w1', w2'⟩ := fp_st sk_holds (st_of saturatedStableFree_holds) a0 j' (e ▸ j0) h'
    obtain rfl := c3 (o N)
    have ea : j' (C α * X) = j (C α * X) := by rw [map_mul, map_mul, e]; exact congrArg (· * _) ((j'.commutes α).trans (j.commutes α).symm)
    have n1 := isNilpotent_constantCoeff_of_left_inverse P ni w0 w1
    have R1 := fun n (l : n ≤ N) => And.intro (fp_sub P w0 w1 ((h.2.2.1 l).trans g4.le) (ra n (l.trans N.le_succ)).1) (fp_sub P' w0' w1' ((h'.2.2.1 l).trans g4'.le) (ra n (l.trans N.le_succ)).2)
    have R2 := And.intro (fp_quo Q w0 w2 (h.2.1 ▸ (ra _ le_rfl).1)) (fp_quo Q' w0' w2' (h'.2.1 ▸ (ra _ le_rfl).2))
    have n2 := isNilpotent_constantCoeff_of_right_inverse Q ni w0 w2
    have P := re_eq_zero_of_mr j P; have Q := re_eq_zero_of_mr j Q; have P' := ea ▸ re_eq_zero_of_mr j' P'; have Q' := ea ▸ re_eq_zero_of_mr j' Q'
    have k1 := fun n (l : n ≤ N) => map_span_comap_mulVecLin j p ((h.2.2.1 l).trans g4.le)
    have k2 := fun n (l : n ≤ N) => map_span_comap_mulVecLin j' p' ((h'.2.2.1 l).trans g4'.le)
    have T (j : k⟦X⟧ →ₐ[k] Ω) (s) : Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' ((⊤ : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin s → PolynomialPowerSeries k⟦X⟧)) : Set (Fin s → PolynomialPowerSeries k⟦X⟧))) = ⊤ := top_unique ((Pi.basisFun _ _).span_eq.ge.trans (Submodule.span_mono (by
      rintro _ ⟨b, rfl⟩; exact ⟨Pi.single b 1, trivial, funext fun a => by simp [Pi.single_apply, apply_ite (mp _)]⟩)))
    have fN := f N
    rw [← k1 N le_rfl, ← k2 N le_rfl, show (Φ N).comap _ = ⊤ from F.2.1, show (Φ' N).comap _ = ⊤ from F'.2.1, T, T] at fN
    replace qp : q.map (mp j.toRingHom) * p.map (mp j.toRingHom) = 0 := by rw [← Matrix.map_mul, qp, Matrix.map_zero _ (map_zero _)]
    replace qp' : q'.map (mp j'.toRingHom) * p'.map (mp j'.toRingHom) = 0 := by rw [← Matrix.map_mul, qp', Matrix.map_zero _ (map_zero _)]
    generalize p.map (mp j.toRingHom) = a at *
    generalize p'.map (mp j'.toRingHom) = a' at *
    generalize q.map (mp j.toRingHom) = b at *
    generalize q'.map (mp j'.toRingHom) = b' at *
    obtain ⟨⟨v, rfl⟩, i⟩ := iw_iff_isUnit_and_re_eq_zero.1 i
    obtain ⟨x, hx⟩ := exists_mul_eq_of_mulVec_single (p := a') (q := v.1 * a) fun d => (fN.le ⟨_, ⟨Pi.single d 1, trivial, rfl⟩, rfl⟩).imp fun _ w => w.2.trans (mulVec_mulVec _ v.1 a)
    obtain ⟨y, hy⟩ := exists_mul_eq_of_mulVec_single (p := v.1 * a) (q := a') fun d => by
      obtain ⟨_, ⟨w, -, rfl⟩, w1⟩ := fN.ge ⟨Pi.single d 1, trivial, rfl⟩
      exact ⟨w, (mulVec_mulVec ..).symm.trans w1⟩
    have xy : x * y = 1 := by rw [← Matrix.one_mul (x * y), ← r1', Matrix.mul_assoc, ← Matrix.mul_assoc a', hx, hy]
    have yx : y * x = 1 := by
      have : ρ * (v.inv * (v.1 * a * y * x)) = ρ * (v.inv * (v.1 * a)) := by rw [hy, hx]
      simpa only [← Matrix.mul_assoc, Matrix.mul_assoc ρ v.inv, v.inv_val, Matrix.mul_one, r1, Matrix.one_mul] using this
    have : CharZero (PolynomialPowerSeries Ω) := charZero_of_injective_algebraMap (algebraMap Ω _).injective
    obtain rfl : s = s' := by simpa [xy, yx] using trace_mul_comm y x
    obtain rfl : t = t' := by omega
    have qu : b' * v.1 * σ * b = b' * v.1 := by
      rw [Matrix.mul_assoc, eq_sub_of_add_eq' r3, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc b' v.1 a, ← hx, ← Matrix.mul_assoc, qp']; simp
    obtain ⟨π, hπ⟩ := exists_perm_weights_eq dg cw a0 g j0 e (af N) e1 e1' n2 R2.1 R2.2 (iw_iff_isUnit_and_re_eq_zero.2 ⟨IsUnit.of_mul_eq_one (a := b' * v.1 * σ) (b * (v.inv * σ')) (by
      rw [← Matrix.mul_assoc, qu, Matrix.mul_assoc, ← Matrix.mul_assoc v.1, v.val_inv, Matrix.one_mul, r2']), by
      have := intertwinerDefect_mul (β := β) (μ := ω') (ν := ω) (ω := μ) (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • E.map (mp j.toRingHom)) (j (C α * X) • E'.map (mp j'.toRingHom)) (b' * v.1 * σ) b
      rw [qu, intertwinerDefect_mul _ _ _ b', Q', i, Q] at this
      simpa [Matrix.mul_assoc, r2] using congrArg (· * σ) this.symm⟩)
    refine (I s ν ν' A A' x _ _ F F' n1 (iw_iff_isUnit_and_re_eq_zero.2 ⟨IsUnit.of_mul_eq_one _ xy, by
      have := intertwinerDefect_mul (β := β) (μ := μ') (ν := ν') (ω := ν) (j (C α * X) • A.map (mp j.toRingHom)) (j (C α * X) • A'.map (mp j'.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) a' x
      rw [hx, intertwinerDefect_mul _ _ _ v.1, P', i, P] at this
      simpa [← Matrix.mul_assoc, r1'] using congrArg (ρ' * ·) this.symm⟩) (fun n => ?_) (fun n => ?_) R1).elim fun d ⟨d1, d2⟩ => ?_
    · wlog l : n ≤ N generalizing n
      · have l := (not_le.1 l).le
        rw [show (Φ n).comap p.mulVecLin = (Φ N).comap _ from (top_unique (F.2.1.ge.trans (F.2.2.1 l))).trans F.2.1.symm, show (Φ' n).comap p'.mulVecLin = (Φ' N).comap _ from (top_unique (F'.2.1.ge.trans (F'.2.2.1 l))).trans F'.2.1.symm]
        exact this N le_rfl
      refine Submodule.map_injective_of_injective (f := a'.mulVecLin) (fun w w' (y : a' *ᵥ w = a' *ᵥ w') => by simpa [r1'] using congrArg (ρ' *ᵥ ·) y) ?_
      rw [k2 n l, ← f, ← k1 n l, ← Submodule.map_comp, ← Submodule.map_comp, ← mulVecLin_mul, ← mulVecLin_mul, hx]
    · rcases le_total n N with l | l
      · obtain ⟨S, w⟩ := o n
        refine ⟨S.comap p.mulVecLin, disjoint_iff.2 (by rw [← Submodule.comap_inf, w.inf_eq_bot]; exact LinearMap.ker_eq_bot.2 g3), codisjoint_iff.2 (top_unique fun x _ => ?_)⟩
        obtain ⟨y, y1, z, z1, y2⟩ := Submodule.mem_sup.1 (w.sup_eq_top.ge (show p *ᵥ x ∈ _ from trivial))
        obtain ⟨y, rfl⟩ := g4.le (h.2.2.1 l y1)
        exact Submodule.mem_sup.2 ⟨y, y1, x - y, by rwa [Submodule.mem_comap, map_sub, mulVecLin_apply, ← y2, add_sub_cancel_left], add_sub_cancel ..⟩
      · exact ⟨⊥, (show (Φ n).comap p.mulVecLin = ⊤ from top_unique (F.2.1.ge.trans (F.2.2.1 l))) ▸ isCompl_top_bot⟩
    · refine ⟨d + c', by rw [c1, c1', d1, ← hπ, ← Equiv.sum_comp π]; rfl, ?_⟩
      have : ∑ a, ω a ^ 2 = ∑ a, ω' a ^ 2 := by rw [← hπ, ← Equiv.sum_comp π fun a => ω' a ^ 2]; rfl
      push_cast at c2 ⊢
      linear_combination c2' - c2 + d2 - this
end ProPGrothendieck.SO.A
