import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootProjectorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.StepAtPoint

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix Finset ProPGrothendieck.SO.P
open scoped Classical
variable {k : Type} [Field k] {α β κ : k} {r s t : ℕ} {μ : Fin r → k} {ν : Fin s → k} {ω : Fin t → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {A : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧)} {E : Matrix (Fin t) (Fin t) (PolynomialPowerSeries k⟦X⟧)}
  {p : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin t) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {ρ : Matrix (Fin s) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {σ : Matrix (Fin r) (Fin t) (PolynomialPowerSeries k⟦X⟧)}
theorem gt_am (p : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)) (u : Matrix (Fin s) (Fin t) (PolynomialPowerSeries k⟦X⟧)) : (p * u).map aw = p.map aw * u + p * u.map aw := ext fun a b => by simp [mul_apply, aw_mul, sum_add_distrib]
theorem gt_w1 : aw (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using aw_mul (1 : PolynomialPowerSeries k⟦X⟧) 1
theorem gt_01 : a0 α β (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using a0_mul₂ (α := α) (β := β) (1 : PolynomialPowerSeries k⟦X⟧) 1
theorem gt_1 : IntertwinesOperatorPairs α β μ μ B B 1 := ⟨ext fun a b => by by_cases o : a = b <;> simp [Tm_apply₂, one_apply, o, gt_01], by simpa using Matrix.ext fun a b => by by_cases o : a = b <;> simp [one_apply, o, gt_w1]⟩
theorem graded_morphism_mul {u} (P : IntertwinesOperatorPairs α β μ ν B A p) (Q : IntertwinesOperatorPairs α β ν ω A E u) : IntertwinesOperatorPairs α β μ ω B E (p * u) := ⟨by simpa [P.1, Q.1] using Tm_add_mul (α := α) (β := β) (κ := 0) (μ := μ) (ν := ν) (ω := ω) (p := p) 0 u,
  by rw [Matrix.mul_assoc, Q.2, Matrix.mul_add, ← Matrix.mul_assoc, P.2, gt_am, Matrix.add_mul, Matrix.mul_assoc, add_assoc]⟩
theorem gt_sh (P : IntertwinesOperatorPairs α β μ ν B A p) (z : PolynomialPowerSeries k⟦X⟧) : IntertwinesOperatorPairs α β μ ν (B - z • 1) (A - z • 1) p := ⟨P.1, by simp [Matrix.mul_sub, Matrix.sub_mul, P.2, add_sub_right_comm]⟩
theorem commutator_term_mul_morphism (P : IntertwinesOperatorPairs α β μ ν B A p) : Tm α β (β - α) μ μ B * p = p * Tm α β (β - α) ν ν A := mulVec_injective (funext fun x => by simpa [de] using P.de 1 x)
theorem hasFiniteRankStableSet_map (P : IntertwinesOperatorPairs α β μ ν B A p) {S} (h : HasFiniteRankStableSet α β ν A S) : HasFiniteRankStableSet α β μ B (S.map p.mulVecLin) := by
  obtain ⟨R, m, M, tr, m1, m2, m3⟩ := h
  refine ⟨R, m, M.map p.mulVecLin.toAddMonoidHom, tr, by rintro _ ⟨x, o, rfl⟩; exact ⟨⟨x, (m1 x o).1, rfl⟩, ⟨_, (m1 x o).2.1, (P.de 0 x).symm⟩, fun g => ⟨_, (m1 x o).2.2 g, map_smul p.mulVecLin _ x⟩⟩, fun x => ?_, ?_⟩
  · choose y y1 y2 using fun i => (x i).2
    exact (m2 fun i => ⟨_, y1 i⟩).imp fun g o => ⟨o.1, by simpa [← y2, mulVec_sum, mulVec_smul] using congrArg p.mulVec o.2⟩
  rintro _ ⟨x, o, rfl⟩
  obtain ⟨g, g0, y, y1, y2⟩ := m3 x o
  refine ⟨g, g0, p *ᵥ y, Submodule.apply_mem_span_image_of_mem_span p.mulVecLin y1, fun a => ?_⟩
  have : X ∣ (p *ᵥ (C g • x - y)) a := show X ∣ ∑ b, p a b * (C g * x b - y b) from dvd_sum fun b _ => (y2 b).mul_left _
  simpa [mulVec_sub, mulVec_smul] using this
variable (α β μ ν ω B A E p q ρ σ) in
def IsSplitStep : Prop := IntertwinesOperatorPairs α β μ ν B A p ∧ IntertwinesOperatorPairs α β ω μ E B q ∧ Tm α β 0 μ ω σ = 0 ∧ ρ * p = 1 ∧ q * σ = 1 ∧ p * ρ + σ * q = 1 ∧ q * p = 0 ∧ s + t = r
theorem gt_st [CharZero k] [IsAlgClosed k] (a0 : α ≠ 0) {S} (sd : IsSaturatedStable α β μ S) (st : ∀ x ∈ S, de α β μ B 0 x ∈ S) (c : ∃ S', IsCompl S S') : ∃ (s t : ℕ) (ν : Fin s → k) (ω : Fin t → k) (A E p q ρ σ : _), IsSplitStep α β μ ν ω B A E p q ρ σ ∧ S = LinearMap.range p.mulVecLin := by
  obtain ⟨s, t, M, ν, ω, p, q, g1, g2, g3, g4, g5, g6, g7, g8⟩ := st_of saturatedStableFree_holds k α β r a0 μ _ sd
  obtain ⟨-, c0, -⟩ := sk_holds k α β r a0 s t μ ν ω p q M g1 g2 g3 (g5.symm.trans g4) g6
  have qp : q * p = 0 := mulVec_injective (funext fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact g5.le (g4.ge ⟨x, rfl⟩))
  obtain ⟨A, hA⟩ := exists_mul_eq_of_mulVec_single (p := p) (q := B * p + p.map aw) fun b => (g4.le (st _ (g4.ge ⟨Pi.single b 1, rfl⟩))).imp fun x o => o.trans (funext fun a => by simp [de, mul_apply, mulVec, dotProduct, aw_eq_X_mul_dw, Pi.single_apply])
  choose E hE using fun a => g7 ((q * B - q.map aw) a) (congrFun (show (q * B - q.map aw) * p = 0 by
    rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_of_add_eq hA.symm, Matrix.mul_sub, ← Matrix.mul_assoc, qp, eq_sub_of_add_eq (gt_am q p).symm, qp]; simp) a)
  have lf {n} {u : Matrix (Fin r) (Fin n) (PolynomialPowerSeries k⟦X⟧)} (h : q * u = 0) := exists_mul_eq_of_mulVec_single (p := p) (q := u) fun b => g4.le (g5.ge (show q *ᵥ _ = 0 by rw [mulVec_mulVec, h, zero_mulVec]))
  obtain ⟨σ, s1⟩ := exists_mul_eq_of_mulVec_single (t := t) (p := q) (q := 1) fun b => g8 c _
  obtain ⟨y, hy⟩ := lf (u := Tm α β 0 μ ω σ) (by simpa [s1, Tm_eq_zero_of_isWeightZeroMatrix g2, (gt_1 (B := 0)).1] using (Tm_add_mul (α := α) (β := β) (κ := 0) (μ := ω) (ν := μ) (ω := ω) (p := q) 0 σ).symm)
  choose z hz using fun b => gL_surjective (β := β) (A := diagonal fun a => ν a • 1) a0 (fun a b i n => by by_cases o : a = b <;> simp [o, polynomialPowerSeries_coeff_smul, cf, Polynomial.coeff_one, -coeff_zero_eq_constantCoeff]) (ω b) (yᵀ b)
  have s4 : q * (σ - p * (of z)ᵀ) = 1 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, qp, s1]; simp
  obtain ⟨ρ, s2⟩ := lf (u := 1 - (σ - p * (of z)ᵀ) * q) (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s4]; simp)
  refine ⟨s, t, ν, ω, A, of E, p, q, ρ, _, ⟨⟨Tm_eq_zero_of_isWeightZeroMatrix g1, hA⟩, ⟨Tm_eq_zero_of_isWeightZeroMatrix g2, eq_add_of_sub_eq (funext hE)⟩, ?_, mulVec_injective (funext fun x => g3 (by rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, s2, Matrix.sub_mul, Matrix.mul_assoc, qp]; simp)),
    s4, eq_sub_iff_add_eq.1 s2, qp, c0⟩, g4⟩
  have := Tm_add_mul (α := α) (β := β) (κ := 0) (μ := μ) (ν := ν) (ω := ω) (p := p) 0 (of z)ᵀ
  rw [Tm_eq_zero_of_isWeightZeroMatrix g1, Matrix.zero_mul, zero_add, zero_add, show Tm α β 0 ν ω (of z)ᵀ = y from ext fun a b => .trans (by simp [Tm_apply₂, gL_a, mulVec_diagonal, a0_eq_D0, sub_smul, add_sub_assoc]) (congrFun (hz b) a), hy] at this
  exact ext fun a b => .trans (by simp only [Tm_apply₂, Matrix.sub_apply, map_sub, smul_sub]; abel) (sub_eq_zero.2 (congrFun₂ this a b).symm)
theorem splitting_map_and_comap {J : Type} [Fintype J] {Φ} {L : J → k⟦X⟧} {ε} (h : IsSplitStep α β μ ν ω B A E p q ρ σ) (z : ∀ j, q * ε j * p = 0) (sp : IsRootProjectorFamily α β μ B Φ L ε) :
    IsRootProjectorFamily α β ω E (fun n => (Φ n).map q.mulVecLin) L (q * ε · * σ) ∧ ((∀ n, Φ n ≤ LinearMap.range p.mulVecLin) → IsRootProjectorFamily α β ν A (fun n => (Φ n).comap p.mulVecLin) L (ρ * ε · * p)) := by
  obtain ⟨P, Q, -, s1, s2, s3, -⟩ := h
  have e1 (j) : p * (ρ * ε j * p) = ε j * p := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq_sub_of_add_eq s3, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc σ, Matrix.mul_assoc σ, z]; simp
  have e2 (j) : q * ε j * σ * q = q * ε j := by rw [Matrix.mul_assoc _ σ, eq_sub_of_add_eq' s3, Matrix.mul_sub, ← Matrix.mul_assoc, z]; simp
  have c1 {n} {u v : Matrix (Fin s) (Fin n) (PolynomialPowerSeries k⟦X⟧)} (h : p * u = p * v) : u = v := by simpa [← Matrix.mul_assoc, s1] using congrArg (ρ * ·) h
  have c2 {n} {u v : Matrix (Fin n) (Fin t) (PolynomialPowerSeries k⟦X⟧)} (h : u * q = v * q) : u = v := by simpa [Matrix.mul_assoc, s2] using congrArg (· * σ) h
  refine ⟨⟨by rw [← Matrix.sum_mul, ← Matrix.mul_sum, sp.1, Matrix.mul_one, s2], ?_⟩, fun l => ⟨by rw [← Matrix.sum_mul, ← Matrix.mul_sum, sp.1, Matrix.mul_one, s1], ?_⟩⟩ <;> rintro j _ rfl <;> obtain ⟨a, b, ⟨N, c⟩, d⟩ := sp.2 j _ rfl
  · refine ⟨fun i o => by simp only [← Matrix.mul_assoc, e2]; simp [Matrix.mul_assoc q, a i o], c2 ?_, ⟨N, by simp only [Matrix.map_mul, ← Matrix.mul_assoc, ← map_constantCoeff_mul_pow_intertwine (gt_sh Q _)]; simp [Matrix.mul_assoc (q.map _), c]⟩, ?_⟩
    · rw [Matrix.add_mul, Matrix.mul_assoc _ E, Matrix.mul_assoc E, eq_sub_of_add_eq Q.2.symm, eq_sub_of_add_eq (gt_am _ q).symm, e2, gt_am, Matrix.mul_sub, ← Matrix.mul_assoc, e2, Matrix.mul_assoc q _ B, b, Matrix.mul_add, ← Matrix.mul_assoc, Q.2, Matrix.add_mul, Matrix.mul_assoc E]; abel
    rintro n _ rfl
    rw [← Submodule.map_comp, ← mulVecLin_mul, e2, mulVecLin_mul, Submodule.map_comp]
    exact (d n _ rfl).imp Submodule.map_mono fun o u c v => hasFiniteRankStableSet_map (gt_sh Q _) (o u c v)
  refine ⟨fun i o => by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc ρ, a i o]; simp, c1 ?_, ⟨N, ?_⟩, ?_⟩
  · rw [Matrix.mul_add, ← Matrix.mul_assoc p A, ← Matrix.mul_assoc p, e1, eq_sub_of_add_eq' (gt_am p _).symm, e1, gt_am, Matrix.mul_assoc, P.2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc B, e1, ← Matrix.mul_assoc, b, Matrix.add_mul, Matrix.mul_assoc B]; abel
  · rw [← Matrix.one_mul (_ ^ N), ← Matrix.map_one constantCoeff (map_zero _) (map_one _), ← s1, Matrix.map_mul, Matrix.mul_assoc (ρ.map _), s1, map_constantCoeff_mul_pow_intertwine (gt_sh P _), Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, e1, Matrix.map_mul, ← Matrix.mul_assoc (_ ^ N), c]; simp
  rintro n _ rfl
  rw [show Submodule.map (ρ * ε j * p).mulVecLin _ = ((Φ n).map (ε j).mulVecLin).comap p.mulVecLin by
    rw [← Submodule.comap_map_eq_of_injective (f := p.mulVecLin) (Function.LeftInverse.injective (g := ρ.mulVec) fun x => by simp [s1]) (Submodule.map _ _), ← Submodule.map_comp, ← mulVecLin_mul, e1, mulVecLin_mul, Submodule.map_comp, Submodule.map_comap_eq_self (l n)]]
  exact ⟨Submodule.comap_mono (d n _ rfl).1, fun u c v => fp_sub (gt_sh P _) one_ne_zero (by simpa using s1) ((d n _ rfl).1.trans (l n)) ((d n _ rfl).2 u c v)⟩
theorem triangular_fromBlocks_submatrix (e : Fin r ≃ Fin s ⊕ Fin t) (D) (a : IsTriangularOneRootBlocks κ ν A) (b : IsTriangularOneRootBlocks κ ω E) : IsTriangularOneRootBlocks κ (Sum.elim ν ω ∘ e) ((fromBlocks A D 0 E).submatrix e e) := by
  obtain ⟨o, c, A', a1, a2, a3, n, a4⟩ := a
  obtain ⟨o', c', E', b1, b2, b3, n', b4⟩ := b
  obtain ⟨M, hM⟩ := (Set.finite_range (o · + 1)).bddAbove
  replace hM : ∀ i, o i < M := fun i => hM ⟨i, rfl⟩
  have ne (i j) : o i ≠ M + o' j := ((hM i).trans_le le_self_add).ne
  have it (N) (y y') : (de κ (2 * κ) (Sum.elim ν ω ∘ e) ((fromBlocks A' 0 0 E').submatrix e e) 0)^[N] (Sum.elim y y' ∘ e) = Sum.elim ((de κ (2 * κ) ν A' 0)^[N] y) ((de κ (2 * κ) ω E' 0)^[N] y') ∘ e := N.rec rfl fun N I => by
    simp only [Function.iterate_succ_apply', I]
    exact funext (e.symm.surjective.forall.2 fun a => by cases a <;> simp [de, submatrix_mulVec_equiv, Function.comp_assoc, fromBlocks_mulVec])
  have z {s} (ν : Fin s → k) (A) : de κ (2 * κ) ν A 0 0 = 0 := funext fun a => by simp [de, ← aw_eq_X_mul_dw]
  refine ⟨Sum.elim o (M + o' ·) ∘ e, fun i => if i < M then c i else c' (i - M), (fromBlocks A' 0 0 E').submatrix e e, ext (e.symm.surjective.forall₂.2 fun a b => ?_), e.symm.surjective.forall₂.2 fun a b => ?_, ext (e.symm.surjective.forall₂.2 fun a b => ?_),
    max n n', fun N => e.symm.surjective.forall₂.2 fun a b i m j => ?_⟩
  · cases a <;> cases b <;> simp [a1, b1, diagonal_apply, ne, (ne _ _).symm, hM]
  · cases a <;> cases b <;> simp
    exacts [a2 _ _, fun l => absurd (le_self_add.trans_lt l) (hM _).not_gt, b2 _ _]
  · cases a <;> cases b
    exacts [by simpa [Tm_apply₂] using congrFun₂ a3 _ _, by simp [Tm_apply₂], by simp [Tm_apply₂], by simpa [Tm_apply₂] using congrFun₂ b3 _ _]
  rw [show (Pi.single (e.symm b) 1 : Fin r → PolynomialPowerSeries k⟦X⟧) = Sum.elim (b.elim (Pi.single · 1) 0) (b.elim 0 (Pi.single · 1)) ∘ e from funext (e.symm.surjective.forall.2 fun a => by cases a <;> cases b <;> simp [Pi.single_apply]), it]
  cases a <;> cases b <;> simp [Function.iterate_fixed (z _ _)]
  exacts [fun h => .inl (a4 _ _ _ _ _ _ h), fun h => .inr (b4 _ _ _ _ _ _ h)]
variable (κ μ B) in
def IsTriangularizingGauge (g : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) : Prop := ∃ ν B', IsUnit g ∧ IntertwinesOperatorPairs κ (2 * κ) μ ν B B' g ∧ IsTriangularOneRootBlocks κ ν B'
theorem gt_ex {g g'} (h : IsSplitStep κ (2 * κ) μ ν ω B A E p q ρ σ) (a : IsTriangularizingGauge κ ν A g) (b : IsTriangularizingGauge κ ω E g') : ∃ G, IsTriangularizingGauge κ μ B G ∧ ∀ a : Fin s, ∃ a' : Fin r, a'.val = a.val ∧ ∀ b, G b a' = (p * g) b a := by
  obtain ⟨P, Q, s0, -, s2, s3, s4, rfl⟩ := h
  obtain ⟨ν', A', ⟨g, rfl⟩, a2, a3⟩ := a
  obtain ⟨ω', E', ⟨g', rfl⟩, b2, b3⟩ := b
  have P' := graded_morphism_mul P a2
  have T : Tm κ (2 * κ) 0 μ ω' (σ * g'.1) = 0 := by simpa [s0, b2.1] using Tm_add_mul (α := κ) (β := 2 * κ) (κ := 0) (μ := μ) (ν := ω) (ω := ω') (p := σ) 0 g'.1
  obtain ⟨D, hD⟩ : ∃ D, p * g.1 * D + σ * g'.1 * E' = B * (σ * g'.1) + (σ * g'.1).map aw := ⟨g⁻¹.1 * (ρ * (B * (σ * g'.1) + (σ * g'.1).map aw)), by
    rw [Matrix.mul_assoc p, ← Matrix.mul_assoc g.1, g.mul_inv, Matrix.one_mul, Matrix.mul_assoc σ, b2.2, show E * g'.1 + g'.1.map aw = q * (B * (σ * g'.1) + (σ * g'.1).map aw) by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, Q.2, Matrix.add_mul, add_assoc, ← gt_am, Matrix.mul_assoc E, ← Matrix.mul_assoc q, s2, Matrix.one_mul], ← Matrix.mul_assoc p, ← Matrix.mul_assoc σ, ← Matrix.add_mul, s3, Matrix.one_mul]⟩
  let e := (finSumFinEquiv (m := s) (n := t)).symm
  refine ⟨(fromCols (p * g.1) (σ * g'.1)).submatrix id e, ⟨_, _, .of_mul_eq_one ((fromRows (g⁻¹.1 * ρ) (g'⁻¹.1 * q)).submatrix e id) ?_, ⟨ext fun a => e.symm.surjective.forall.2 fun b => ?_, ?_⟩, triangular_fromBlocks_submatrix e D a3 b3⟩, fun a => ⟨a.castAdd t, rfl, fun b => by simp [e]⟩⟩
  · rw [submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.1, g.mul_inv, ← Matrix.mul_assoc g'.1, g'.mul_inv, Matrix.one_mul, Matrix.one_mul, s3]; rfl
  · cases b
    exacts [by simpa [Tm_apply₂] using congrFun₂ P'.1 _ _, by simpa [Tm_apply₂] using congrFun₂ T _ _]
  rw [submatrix_mul_equiv, fromCols_mul_fromBlocks, hD, P'.2]
  exact ext fun a => e.symm.surjective.forall.2 fun b => by cases b <;> simp [mul_apply]
theorem coeff_eq_zero_of_commutation {u v : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {l l' : k⟦X⟧} (n : l ≠ l') {N N'} (a : (B - (C (.C l) : PolynomialPowerSeries k⟦X⟧) • 1).map constantCoeff ^ N * u.map constantCoeff = 0) (b : (B - (C (.C l') : PolynomialPowerSeries k⟦X⟧) • 1).map constantCoeff ^ N' * v.map constantCoeff = 0) (m : ℕ) :
    ∀ Z, Z * B = B * Z + Z.map aw → u * Z = Z → Z * v = Z → ∀ a b, coeff m (Z a b) = 0 := by
  have z (Z : Matrix _ _ _) (h : Z * B = B * Z + Z.map aw) (h1 : u * Z = Z) (h2 : Z * v = Z) : Z.map constantCoeff = 0 := by
    have c : Commute (Z.map constantCoeff) (B.map constantCoeff) := by rw [Commute, SemiconjBy, ← Matrix.map_mul, ← Matrix.map_mul, h]; ext1 a b; simp [aw_eq_X_mul_dw]
    rw [Matrix.map_sub _ (map_sub _), fp_c] at a b
    replace h1 := congrArg (·.map constantCoeff) h1
    replace h2 := congrArg (·.map constantCoeff) h2
    simp only [Matrix.map_mul] at h1 h2
    generalize Z.map constantCoeff = Z, B.map constantCoeff = B at *
    have := ((Commute.refl B).sub_right (.smul_right (.one_right _) (Polynomial.C l'))).sub_left (.smul_left (.one_left _) (Polynomial.C l)) |>.neg_right.add_pow' (N + N')
    rw [show B - Polynomial.C l • 1 + -(B - Polynomial.C l' • 1) = Polynomial.C (l' - l) • 1 by rw [map_sub, sub_smul]; abel, smul_pow, one_pow] at this
    rw [← smul_eq_zero_iff_right (pow_ne_zero (N + N') (Polynomial.C_ne_zero.2 (sub_ne_zero.2 n.symm))), ← Matrix.one_mul Z, ← Matrix.smul_mul, this, sum_mul]
    refine sum_eq_zero fun i o => ?_
    rw [smul_mul_assoc, mul_assoc, ← ((c.sub_right (.smul_right (.one_right _) _)).neg_right.pow_right _).eq, smul_eq_zero_of_right]
    obtain o | o : N ≤ i.1 ∨ N' ≤ i.2 := by rw [HasAntidiagonal.mem_antidiagonal] at o; omega
    · rw [← mul_assoc, ← h1, ← pow_sub_mul_pow _ o, mul_assoc _ (_ ^ N), ← mul_assoc (_ ^ N), a]; simp
    rw [((c.sub_right (.smul_right (.one_right _) _)).neg_right.pow_right _).eq, neg_pow, ← pow_sub_mul_pow (B - _) o, mul_assoc, mul_assoc, ← h2, ← mul_assoc (_ ^ N'), ← ((c.sub_right (.smul_right (.one_right _) _)).pow_right _).eq, mul_assoc Z, b]; simp
  refine m.rec (fun Z h h1 h2 a b => (coeff_zero_eq_constantCoeff_apply _).trans (congrFun₂ (z Z h h1 h2) a b)) fun m I Z h h1 h2 a b => ?_
  choose Y hY using fun a b => X_dvd_iff.2 (congrFun₂ (z Z h h1 h2) a b : constantCoeff (Z a b) = 0)
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix _ _ _, Z = (X : PolynomialPowerSeries k⟦X⟧) • Y := ⟨of Y, Matrix.ext hY⟩
  have w : aw (X : PolynomialPowerSeries k⟦X⟧) = 0 := polynomialPowerSeries_ext_cf fun i n e => by
    cases e
    · rw [(cf_aw i n 0).2]; simp [cf]
    · rw [(cf_aw ..).1]; simp only [cf, coeff_X]; split_ifs <;> simp [Polynomial.coeff_one, apply_ite (coeff _), coeff_one]
  have i := smul_right_injective (Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (X_ne_zero (R := Polynomial k⟦X⟧))
  exact (coeff_succ_X_mul ..).trans (I Y (i (by simpa [show ((X : PolynomialPowerSeries k⟦X⟧) • Y).map aw = (X : PolynomialPowerSeries k⟦X⟧) • Y.map aw from Matrix.ext fun a b => by simp [aw_mul, w]] using h)) (i (by simpa using h1)) (i (by simpa using h2)) a b)
variable [CharZero k] [IsAlgClosed k] (dg : BoundedDegreeOfFiniteRank) (k0 : κ ≠ 0) {J : Type} [Fintype J] {L : J → k⟦X⟧} (iL : Function.Injective L)
include dg k0
theorem gt_on {l : k⟦X⟧} (T : Tm κ (2 * κ) (2 * κ - κ) μ μ B = 0) (n : IsNilpotent ((B - (C (.C l) : PolynomialPowerSeries k⟦X⟧) • 1).map constantCoeff)) (h : ∀ c, l = C c * X → HasFiniteRankStableSet κ (2 * κ) μ (B - (C (.C l) : PolynomialPowerSeries k⟦X⟧) • 1) ⊤) : IsTriangularizingGauge κ μ B 1 := by
  refine ⟨μ, B, isUnit_one, gt_1, ?_⟩
  rcases r with _ | r
  · exact ⟨0, 0, _, rfl, fun a => a.elim0, Subsingleton.elim .., 0, fun _ a => a.elim0⟩
  have e : l = C (coeff 1 l) * X := PowerSeries.ext fun i => by
    have t (m) : cl i m 0 B.trace = if m = 0 then (r + 1) * coeff i l else 0 := by
      have := (isNilpotent_trace_of_isNilpotent n).eq_zero
      rw [Matrix.map_sub _ (map_sub _), fp_c, trace_sub, sub_eq_zero, trace_smul, trace_one, smul_eq_mul, ← map_natCast Polynomial.C, ← map_mul, ← map_natCast C] at this
      simpa [← cf_eq_cl, cf, trace, Polynomial.coeff_C, apply_ite (coeff i), mul_comm, -map_mul, -map_add, -map_natCast] using congrArg (coeff i <| ·.coeff m) this
    have : a0 κ (2 * κ) B.trace - (2 * κ - κ) • B.trace = 0 := by simpa [trace, Tm_apply₂, sum_add_distrib, smul_sum, sub_eq_add_neg, add_smul, add_comm] using congrArg trace T
    replace this := congrArg (cl i 0 0) this
    rw [map_sub, map_smul, t, ← cf_eq_cl, a0_eq_D0, cf_D0₂, cf_eq_cl, cf_eq_cl, t, t] at this
    by_cases o : i = 1
    · simp [o]
    simpa [coeff_X, o, k0, sub_eq_zero, Nat.cast_add_one_ne_zero] using show ((i : k) - 1) * κ * (r + 1) * coeff i l = 0 by simp at this; linear_combination this
  have T' : Tm κ (2 * κ) (2 * κ - κ) μ μ (B - (C (.C l) : PolynomialPowerSeries k⟦X⟧) • 1) = 0 := (iterate_Tm_sub_smul_one B _ 1).trans (sub_eq_zero.2 (T.trans (smul_eq_zero_of_left (polynomialPowerSeries_ext_cf fun i n j => by
    have c (i n) : cf i n j (C (.C l)) = if j = 0 ∧ n = 0 ∧ i = 1 then coeff 1 l else 0 := by
      conv_lhs => rw [e]
      by_cases o : j = 0 <;> by_cases u : n = 0 <;> simp [cf, coeff_C, Polynomial.coeff_C, coeff_X, o, u, -map_mul]
    simp only [Function.iterate_one, polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_smul, a0_eq_D0, cf_D0₂, c, polynomialPowerSeries_coeff_zero]
    by_cases o : j = 0 ∧ n = 0 ∧ i = 1
    · simp [o]; ring
    simp [o]) _).symm))
  exact ⟨0, fun _ => coeff 1 l, _, by beta_reduce; rw [← e, smul_one_eq_diagonal]; congr 1, fun _ _ o => absurd o (lt_irrefl _), by rwa [show 2 * κ - κ = κ by ring] at T', dg k κ _ _ k0 _ _ ⟨1, 2, κ, one_pos, one_lt_two, by simp, by simp⟩ T' (h _ e)⟩
include iL
theorem exists_isTriangularizingGauge (F : Finset J) : ∀ r (μ : Fin r → k) B ε, Tm κ (2 * κ) (2 * κ - κ) μ μ B = 0 → IsRootProjectorFamily κ (2 * κ) μ B (fun _ => ⊤) L ε → (∀ j ∉ F, ε j = 0) → ∃ g, IsTriangularizingGauge κ μ B g := by
  refine F.induction_on (fun r μ B ε T sp z => ⟨1, ?_⟩) fun j F _ I r μ B ε T sp z => ?_
  · rcases r with _ | r
    exacts [⟨μ, B, isUnit_one, gt_1, 0, 0, _, rfl, fun a => a.elim0, Subsingleton.elim .., 0, fun _ a => a.elim0⟩, by simpa [z] using sp.1]
  have h := fun j => sp.2 j _ rfl
  have id (i) : ε i * ε i = ε i := by simpa [sp.1] using ((Matrix.sum_mul univ ε (ε i)).trans (sum_eq_single i (fun l _ o => (h i).1 l o) (by simp))).symm
  have cm {u v : Matrix _ _ _} (a : u * B = B * u + u.map aw) (b : v * B = B * v + v.map aw) : u * v * B = B * (u * v) + (u * v).map aw := by rw [mul_assoc, b, mul_add, ← mul_assoc, a, gt_am, add_mul, mul_assoc, add_assoc]
  have y0 : Tm κ (2 * κ) 0 μ μ (ε j) = 0 := by
    have y1 := Tm_add_mul (α := κ) (β := 2 * κ) (κ := 0) (μ := μ) (ν := μ) (ω := μ) (p := ε j) 0 (ε j)
    have y2 := Tm_add_mul (α := κ) (β := 2 * κ) (κ := 0) (μ := μ) (ν := μ) (ω := μ) (p := ε j) (2 * κ - κ) B
    have y3 := Tm_add_mul (α := κ) (β := 2 * κ) (κ := 2 * κ - κ) (μ := μ) (ν := μ) (ω := μ) (p := B) 0 (ε j)
    rw [T, add_zero, zero_mul, zero_add] at y3
    rw [T, mul_zero, add_zero, zero_add, (h j).2.1, show Tm κ (2 * κ) (2 * κ - κ) μ μ (B * ε j + _) = Tm κ (2 * κ) (2 * κ - κ) μ μ (B * ε j) + (Tm κ (2 * κ) 0 μ μ (ε j)).map aw from ext fun a b => by
      simp only [Tm_apply₂, Matrix.add_apply, map_apply, map_add, map_smul, a0_aw_comm]; module, y3] at y2
    rw [id, add_zero] at y1
    generalize Tm κ (2 * κ) 0 μ μ (ε j) = Y at y1 y2
    rw [← mul_one Y, ← one_mul Y, ← sp.1, sum_mul, sum_mul]
    refine sum_eq_zero fun i _ => (mul_sum ..).trans (sum_eq_zero fun l _ => ?_)
    by_cases o : i = l
    · subst o
      replace y1 := congrArg (ε i * · * ε i) y1
      by_cases o : i = j
      · simpa [o, mul_add, add_mul, mul_assoc, ← mul_assoc (ε j) (ε j), id] using y1
      simpa [mul_add, add_mul, mul_assoc, ← mul_assoc (ε i) (ε j), (h j).1 i o, (h i).1 j (Ne.symm o)] using y1
    exact ext fun a b => PowerSeries.ext fun m => coeff_eq_zero_of_commutation (iL.ne o) (h i).2.2.1.choose_spec (h l).2.2.1.choose_spec m _ (cm (cm (h i).2.1 y2.symm) (h l).2.1) (by simp only [← mul_assoc, id]) (by simp only [mul_assoc, id]) a b
  have M : IntertwinesOperatorPairs κ (2 * κ) μ μ B B (ε j) := ⟨y0, (h j).2.1⟩
  have ip : IsIdempotentElem (ε j).mulVecLin := (mulVecLin_mul ..).symm.trans (congrArg _ (id j))
  obtain ⟨s, t, ν, ω, A, E, p, q, ρ, σ, st, e⟩ := gt_st (S := LinearMap.range (ε j).mulVecLin) (B := B) k0 (fun x => ⟨fun f o m => ⟨x, smul_right_injective _ o ((map_smul ..).symm.trans ((LinearMap.IsIdempotentElem.mem_range_iff ip).1 m))⟩,
    by rintro ⟨x, rfl⟩; exact ⟨_, (IntertwinesOperatorPairs.th y0 x).symm⟩⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨_, (M.de 0 x).symm⟩) ⟨_, LinearMap.IsIdempotentElem.isCompl ip⟩
  have ⟨P, Q, _, s1, s2, _, s4, _⟩ := st
  have ep : ε j * p = p := mulVec_injective (funext fun x => (mulVec_mulVec ..).symm.trans ((LinearMap.IsIdempotentElem.mem_range_iff ip).1 (e.ge ⟨x, rfl⟩)))
  obtain ⟨y, hy⟩ := exists_mul_eq_of_mulVec_single (p := p) (q := ε j) fun b => e.le ⟨_, rfl⟩
  have sq := (splitting_map_and_comap st (fun i => by
    by_cases o : i = j
    exacts [by rw [o, Matrix.mul_assoc, ep, s4], by rw [← ep, ← Matrix.mul_assoc, Matrix.mul_assoc q, (h j).1 i o]; simp]) sp).1
  rw [Submodule.map_top, LinearMap.range_eq_top.2 (Function.RightInverse.surjective (g := σ.mulVec) fun x => by simp [s2])] at sq
  obtain ⟨g, G⟩ := I _ _ _ _ (by simpa [T, Matrix.mul_assoc, s2] using congrArg (· * σ) (commutator_term_mul_morphism Q)) sq fun i o => by
    by_cases u : i = j
    exacts [by rw [u, ← hy, ← Matrix.mul_assoc, s4]; simp, by simp [z i (by simp [o, u])]]
  refine (gt_ex st (gt_on dg k0 (l := L j) (by simpa [T, ← Matrix.mul_assoc, s1] using congrArg (ρ * ·) (commutator_term_mul_morphism P).symm) ((h j).2.2.1.imp fun N c => ?_) fun c v => ?_) G).imp fun _ o => o.1
  · rw [← Matrix.one_mul (_ ^ N), ← Matrix.map_one constantCoeff (map_zero _) (map_one _), ← s1, Matrix.map_mul, Matrix.mul_assoc (ρ.map _), s1, map_constantCoeff_mul_pow_intertwine (gt_sh P _), ← ep, Matrix.map_mul, ← Matrix.mul_assoc (_ ^ N), c]; simp
  have := fp_sub (gt_sh P _) one_ne_zero (by simpa using s1) ((Submodule.map_top _).trans e).le (((h j).2.2.2 0 _ rfl).2 zero_ne_one c v)
  rwa [Submodule.map_top, e, LinearMap.range_eq_map, Submodule.comap_map_eq, top_sup_eq] at this
omit k0 iL [CharZero k] [IsAlgClosed k] [Field k] [Fintype J] in
theorem gt_of : ExistsTriangularBasis := by
  intro k _ _ _ κ _ r k0 μ B N Φ J _ L ε x fg cp iL sp e x0 x1 x2
  suffices ∃ g, IsTriangularizingGauge κ μ B g ∧ ∃ a : Fin r, a.val = 0 ∧ ∀ b, g b a = x b from let ⟨g, ⟨ν, B', h⟩, a, o⟩ := this; ⟨ν, g, B', a, h.1, h.2.1, h.2.2, o⟩
  obtain ⟨-, h1, h2, -, h4⟩ := fg
  replace h4 := fun n (_ : n ≤ N) => h4 n
  replace sp := fun _ : N ≠ 0 => sp
  induction N generalizing r with
  | zero =>
    obtain rfl : r = 1 := by simpa using (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (PolynomialPowerSeries k⟦X⟧) _ x) ⟨smul_left_injective _ x0, fun y => Submodule.mem_span_singleton.1 (e.le (h1.ge trivial))⟩).finrank_eq.symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e.le (h1.ge (trivial : (1 : Fin 1 → _) ∈ ⊤)))
    refine ⟨of fun a _ => x a, ⟨0, 0, (isUnit_iff_isUnit_det _).2 (by simpa using IsUnit.of_mul_eq_one_right c (congrFun hc 0)), ⟨ext fun a b => by simpa [Tm_apply₂, a0_eq_D0] using x1 a, ext fun a b => by simpa [de, mul_apply, mulVec, dotProduct, aw_eq_X_mul_dw] using (congrFun x2 a).symm⟩,
      0, 0, 0, ext fun a b => by simp, fun _ _ _ => rfl, ext fun a b => by simp [Tm_apply₂], 0, fun N a b i n j o => by_contra fun l => o ?_⟩, 0, rfl, fun _ => rfl⟩
    cases N
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_le.1 l).ne'
      simp [Subsingleton.elim a b, cf, coeff_one, Polynomial.coeff_one, apply_ite (Polynomial.coeff · n), apply_ite (coeff (i + 1))]
    rw [Function.iterate_succ_apply, show de _ _ _ _ 0 _ = 0 from funext fun a => by simp [de, ← aw_eq_X_mul_dw, Subsingleton.elim a b, gt_w1], Function.iterate_fixed (funext fun a => by simp [de, ← aw_eq_X_mul_dw])]; exact polynomialPowerSeries_coeff_zero
  | succ N I =>
    replace sp := sp N.succ_ne_zero
    obtain ⟨s, t, ν, ω, A, E, p, q, ρ, σ, st, f⟩ := gt_st k0 (h4 _ le_rfl).1 (h4 _ le_rfl).2.1 (cp _)
    have ⟨P, Q, _, s1, s2, _, s4, _⟩ := st
    have kq {y} (m : y ∈ Φ (N + 1)) : q *ᵥ y = 0 := (f.le m).elim fun w o => by simp [← o, s4]
    have z (j) : q * ε j * p = 0 := mulVec_injective (funext fun y => by simpa [Matrix.mul_assoc] using kq (((sp.2 j _ rfl).2.2.2 _ _ rfl).1 ⟨_, f.ge ⟨y, rfl⟩, rfl⟩))
    have re (m : ℕ → ℕ) (h : ∀ n ≠ 1, m n ≠ 1) : IsRootProjectorFamily κ (2 * κ) μ B (Φ ∘ m) L ε := ⟨sp.1, fun j B' b => (sp.2 j B' b).imp_right (.imp_right (.imp_right fun u n S v => (u (m n) S v).imp_right (· ∘ h n)))⟩
    have sq := (splitting_map_and_comap st z (re (fun _ => N + 2) fun _ _ => by omega)).1
    simp only [Function.comp, h1, Submodule.map_top, LinearMap.range_eq_top.2 (Function.RightInverse.surjective (f := q.mulVecLin) (g := σ.mulVec) fun x => by simp [s2])] at sq
    obtain ⟨g', G'⟩ := exists_isTriangularizingGauge dg k0 iL univ _ _ _ _ (mulVec_injective (funext fun y => by simpa [de, s2] using (Q.de 1 (σ *ᵥ y)).trans (kq (by simpa using (h4 _ le_rfl).2.2.2 _ (h1.ge trivial))))) sq (by simp)
    obtain ⟨y, rfl⟩ := f.le (h2 (by omega) (e.ge (Submodule.mem_span_singleton_self x)))
    have ip : Function.Injective p.mulVecLin := Function.LeftInverse.injective (g := ρ.mulVec) fun x => by simp [s1]
    have le (n) : Φ (min n (N + 1)) ≤ LinearMap.range p.mulVecLin := (h2 (min_le_right ..)).trans f.le
    obtain ⟨g, G, a, a0, ha⟩ := I s ν A (fun n => (Φ (min n (N + 1))).comap p.mulVecLin) (ρ * ε · * p) y (fun n => (cp _).elim fun S o => ⟨S.comap _, disjoint_iff.2 (by rw [← Submodule.comap_inf, o.inf_eq_bot]; exact LinearMap.ker_eq_bot.2 ip), codisjoint_iff_le_sup.2 fun w _ => by
        obtain ⟨u, u1, v, v1, b⟩ := Submodule.mem_sup.1 (o.sup_eq_top.ge (trivial : p.mulVecLin w ∈ ⊤))
        obtain ⟨u, rfl⟩ := le n u1
        exact Submodule.mem_sup.2 ⟨u, u1, w - u, show _ ∈ S by rwa [map_sub, ← b, add_sub_cancel_left], add_sub_cancel ..⟩⟩)
      (by rw [min_eq_left (by omega), e, ← Set.image_singleton, ← Submodule.map_span, Submodule.comap_map_eq_of_injective ip]) (fun o => x0 (by simp [o])) (congrFun (ip ((IntertwinesOperatorPairs.th P.1 y).symm.trans ((funext x1).trans (map_zero _).symm))))
      (ip ((P.de 0 y).symm.trans (x2.trans (map_zero _).symm))) (by rw [min_self, f]; exact top_unique fun x _ => ⟨x, rfl⟩) (fun _ _ l => Submodule.comap_mono (h2 (min_le_min_right _ l))) (fun n l => by
        have := h4 n (by omega)
        simp only [min_eq_left (show n ≤ N + 1 by omega), min_eq_left (show n + 1 ≤ N + 1 by omega)]
        refine ⟨fun x => ⟨fun f o i => (this.1 _).1 f o (by simpa [mulVec_smul] using i), fun i => (IntertwinesOperatorPairs.th P.1 x ▸ (this.1 _).2 i :)⟩, fun x i => (IntertwinesOperatorPairs.de P 0 x ▸ this.2.1 _ i :), this.2.2.1, fun x i => ?_⟩
        have := this.2.2.2 _ i
        rwa [mulVecLin_apply, IntertwinesOperatorPairs.de P, ← mulVec_smul, ← mulVec_sub] at this) fun o => (splitting_map_and_comap st z (re (min · (N + 1)) fun _ _ => by omega)).2 le
    obtain ⟨G'', u, v⟩ := gt_ex st G G'
    exact ⟨G'', u, (v a).imp fun a' w => ⟨w.1.trans a0, fun b => (w.2 b).trans (by simp [mul_apply, ha, mulVec, dotProduct])⟩⟩
end ProPGrothendieck.SO.A.U
