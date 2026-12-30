import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N h : ℕ}

def PeriodMatrixCongruent (Y Z : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (U : Matrix (Fin N) (Fin N) A) : Prop :=
  ∃ W, Z = Y * (U.map (aR p A) + μR p A ^ (p - 1) • W)
section
variable {Y Z Z' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {U U' : Matrix (Fin N) (Fin N) A}
theorem PeriodMatrixCongruent.rf (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (U : Matrix (Fin N) (Fin N) A) : PeriodMatrixCongruent Y (Y * U.map (aR p A)) U :=
  ⟨0, by simp⟩
theorem PeriodMatrixCongruent.trans (a : PeriodMatrixCongruent Y Z U) (b : PeriodMatrixCongruent Z Z' U') : PeriodMatrixCongruent Y Z' (U * U') := by
  obtain ⟨W, rfl⟩ := a
  obtain ⟨W', rfl⟩ := b
  refine ⟨W * U'.map (aR p A) + U.map (aR p A) * W' + μR p A ^ (p - 1) • (W * W'), ?_⟩
  rw [Matrix.mul_assoc, Matrix.map_mul]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  abel
theorem PeriodMatrixCongruent.left (a : PeriodMatrixCongruent Y Z U) (T : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : PeriodMatrixCongruent (T * Y) (T * Z) U :=
  a.imp fun W e => by rw [e, Matrix.mul_assoc]
theorem PeriodMatrixCongruent.right (a : PeriodMatrixCongruent Y Z U) (D : Matrix (Fin N) (Fin N) A) : PeriodMatrixCongruent Y (Z * D.map (aR p A)) (U * D) :=
  a.trans (PeriodMatrixCongruent.rf Z D)
theorem PeriodMatrixCongruent.sub (a : PeriodMatrixCongruent Y Z U) (b : PeriodMatrixCongruent Y Z' U) : ∃ V, Z - Z' = μR p A ^ (p - 1) • V := by
  obtain ⟨W, rfl⟩ := a
  obtain ⟨W', rfl⟩ := b
  exact ⟨Y * (W - W'), by rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul]⟩
theorem PeriodMatrixCongruent.sum {ι : Type} [Fintype ι] {Z : ι → Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {U : ι → Matrix (Fin N) (Fin N) A}
    (a : ∀ i, PeriodMatrixCongruent Y (Z i) (U i)) : PeriodMatrixCongruent Y (∑ i, Z i) (∑ i, U i) := by
  choose W hW using a
  refine ⟨∑ i, W i, ?_⟩
  have : (∑ i, U i).map (aR p A) = ∑ i, (U i).map (aR p A) := map_sum (aR p A).mapMatrix _ _
  rw [this, Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hW i
theorem PeriodMatrixCongruent.dv (a : PeriodMatrixCongruent Y Z U) (H : HasScaledRightInverse (μR p A ^ h) Y) (hU : IsUnit U) : HasScaledRightInverse (μR p A ^ h) Z := by
  obtain ⟨W, rfl⟩ := a
  obtain ⟨u, rfl⟩ := hU
  have e : u.val.map (aR p A) + μR p A ^ (p - 1) • W =
      u.val.map (aR p A) * (1 + μR p A ^ (p - 1) • (u⁻¹.val.map (aR p A) * W)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, matrix_one_map_ringHom,
      Matrix.one_mul]
  rw [e]
  exact H.mul_unit ((a_unit u).mul (G_unit _))
variable [Module.Finite ℤ_[p] A]
theorem nz : μR p A ∈ nonZeroDivisors (AinfWithCoefficients p A) := by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := A) 1
theorem am (x : A) (e : μR p A ∣ aR p A x) : x = 0 := e.elim fun y hy => eq_zero_of_aR_eq_mu_mul x y hy
theorem PeriodMatrixCongruent.uq (hh : h + 2 ≤ p) (H : HasScaledRightInverse (μR p A ^ h) Y) (a : PeriodMatrixCongruent Y Z U) (b : PeriodMatrixCongruent Y Z U') : U = U' := by
  obtain ⟨W, e⟩ := a
  obtain ⟨W', e'⟩ := b
  obtain ⟨Q, hQ⟩ := H
  refine sub_eq_zero.1 (FontaineLaffailleLifts.zero_of_dvd nz am hQ (V := μR p A ^ (p - 1 - (h + 1)) • (Y * (W' - W))) ?_)
  rw [smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega, Matrix.map_sub _ (map_sub _),
    ← Matrix.mul_smul, smul_sub, Matrix.mul_sub, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add, ← Matrix.mul_add,
    ← Matrix.mul_add, ← e, add_comm, ← e']
end

def DegreeProjector (B : Type) [CommRing B] (γ : Fin N → ZMod f) (m : ZMod f) : Matrix (Fin N) (Fin N) B :=
  diagonal fun j => if γ j = m then 1 else 0
def Tm (ε : ZMod f → AinfWithCoefficients p A) (gr : Fin N → ZMod f) (m : ZMod f) : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A) :=
  diagonal fun i => ε (gr i + m)
omit [NeZero f] in
theorem degreeProjector_map {B C : Type} [CommRing B] [CommRing C] (x : B →+* C) (γ : Fin N → ZMod f) (m : ZMod f) :
    (DegreeProjector B γ m).map x = DegreeProjector C γ m := by
  rw [DegreeProjector, diagonal_map (map_zero x)]
  congr 1; funext j; split_ifs <;> simp
omit [NeZero f] in
theorem Dm_mul_comm_iff_entry_eq_zero {B : Type} [CommRing B] {γ γ' : Fin N → ZMod f} {k : ZMod f} {M : Matrix (Fin N) (Fin N) B} :
    (∀ m, DegreeProjector B γ (m + k) * M = M * DegreeProjector B γ' m) ↔ ∀ i j, γ i ≠ γ' j + k → M i j = 0 := by
  constructor
  · intro e i j hn
    have := congrFun (congrFun (e (γ' j)) i) j
    simpa [DegreeProjector, hn] using this.symm
  · intro e m
    ext i j
    simp only [DegreeProjector, diagonal_mul, mul_diagonal]
    by_cases c : γ i = γ' j + k
    · simp [c]
    · simp [e i j c]
theorem mul_eq_mul_degreeProjector_of_graded {ε : ZMod f → AinfWithCoefficients p A} (hε : CompleteOrthogonalIdempotents ε) {gr γ : Fin N → ZMod f}
    {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} (H : GrY ε gr γ Y) (m : ZMod f) :
    Tm ε gr m * Y = Y * (DegreeProjector A γ m).map (aR p A) := by
  ext i j
  rw [degreeProjector_map, Tm, DegreeProjector, diagonal_mul, mul_diagonal]
  conv_lhs => rw [← H i j, ← mul_assoc, hε.toOrthogonalIdempotents.mul_eq]
  by_cases c : γ j = m
  · rw [if_pos c, if_pos (by rw [c]), ← c, H i j, mul_one]
  · rw [if_neg c, if_neg (fun e => c (add_left_cancel e).symm), zero_mul, mul_zero]

theorem PeriodMatrixCongruent.gr [Module.Finite ℤ_[p] A] (hh : h + 2 ≤ p) {ε : ZMod f → AinfWithCoefficients p A} (hε : CompleteOrthogonalIdempotents ε)
    {gr γ γ' : Fin N → ZMod f} {Y Z : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {U : Matrix (Fin N) (Fin N) A}
    (H : HasScaledRightInverse (μR p A ^ h) Y) (y : GrY ε gr γ Y) (z : GrY ε gr γ' Z) (a : PeriodMatrixCongruent Y Z U) :
    ∀ i j, γ i ≠ γ' j + 0 → U i j = 0 := Dm_mul_comm_iff_entry_eq_zero.1 fun m => by
  have a1 := a.left (Tm ε gr m)
  rw [mul_eq_mul_degreeProjector_of_graded hε y, mul_eq_mul_degreeProjector_of_graded hε z] at a1
  rw [add_zero]
  exact ((PeriodMatrixCongruent.rf Y _).trans a1).uq hh H (a.right _)

theorem ex_col {B : Type} [CommRing B] [IsLocalRing B] (U : ZMod f → Matrix (Fin N) (Fin N) B) (e : ∑ m, U m = 1) :
    ∃ γ : Fin N → ZMod f, IsUnit (Matrix.of fun i j => U (γ j) i j).det := by
  have h1 : (1 : B) = ∑ γ : Fin N → ZMod f, (Matrix.of fun i j => U (γ j) i j).det := by
    rw [← det_one (n := Fin N), ← e]
    simp only [det_apply', Matrix.sum_apply, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
  obtain ⟨γ, -, hγ⟩ := IsLocalRing.exists_of_isUnit_sum (h1 ▸ isUnit_one)
  exact ⟨γ, hγ⟩

theorem ex_nz {K : Type} [Field K] {U : Matrix (Fin N) (Fin N) K} (e : U.det ≠ 0) :
    ∃ π : Equiv.Perm (Fin N), ∀ j, U (π j) j ≠ 0 := by
  by_contra hn
  push Not at hn
  refine e ?_
  rw [det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj⟩ := hn σ
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun i => U (σ i) i) (Finset.mem_univ j) hj)

omit [NeZero f] in
theorem ex_pi {K : Type} [Field K] {μ μ' : Fin N → ℕ} {γ γ' : Fin N → ZMod f} {U U' : Matrix (Fin N) (Fin N) K}
    (fU : Fil μ μ' U) (fU' : Fil μ' μ U') (e : U * U' = 1) (gU : ∀ i j, γ i ≠ γ' j + 0 → U i j = 0) :
    ∃ π : Equiv.Perm (Fin N), μ' ∘ π = μ ∧ γ' ∘ π = γ := by
  have d := congrArg det e
  rw [det_mul, det_one] at d
  obtain ⟨π, hπ⟩ := ex_nz (left_ne_zero_of_mul_eq_one d)
  obtain ⟨σ, hσ⟩ := ex_nz (right_ne_zero_of_mul_eq_one d)
  have l1 : ∀ j, μ' j ≤ μ (π j) := fun j => not_lt.1 fun c => hπ j (fU _ _ c)
  have l2 : ∀ j, μ j ≤ μ' (σ j) := fun j => not_lt.1 fun c => hσ j (fU' _ _ c)
  have s : ∑ j, μ' j = ∑ j, μ (π j) := le_antisymm (Finset.sum_le_sum fun j _ => l1 j) (by
    rw [Equiv.sum_comp π μ, ← Equiv.sum_comp σ μ']
    exact Finset.sum_le_sum fun j _ => l2 j)
  have q := (Finset.sum_eq_sum_iff_of_le fun j _ => l1 j).1 s
  refine ⟨π.symm, funext fun j => ?_, funext fun j => ?_⟩
  · simpa using q (π.symm j) (Finset.mem_univ _)
  · by_contra c
    exact hπ (π.symm j) (gU _ _ fun z => c (by simpa using z.symm))

omit [Fact p.Prime] in
theorem dividedFrobeniusMatrix_mul {B : Type} [CommRing B] {μ : Fin N → ℕ} {U V : Matrix (Fin N) (Fin N) B} (a : Fil μ μ U)
    (b : Fil μ μ V) : weightScaledMatrix p μ μ (U * V) = weightScaledMatrix p μ μ U * weightScaledMatrix p μ μ V := by
  ext i j
  simp only [weightScaledMatrix, of_apply, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases c : μ i < μ k
  · simp [a i k c]
  by_cases c' : μ k < μ j
  · simp [b k j c']
  rw [show μ i - μ j = (μ i - μ k) + (μ k - μ j) by omega, pow_add]; ring

theorem det_phi {E : PadicCoeffField p} {μ : Fin N → ℕ} {U : Matrix (Fin N) (Fin N) (OE E)} (fU : Fil μ μ U) :
    (weightScaledMatrix p μ μ U).det = U.det := by
  have l0 : ((p : OE E) : Qp p) ≠ 0 := by simpa using LocalLiftingRing.l_ne (l := p)
  have dD : (diagonal fun i => (p : OE E) ^ μ i).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ fun e => l0 (by rw [e]; rfl)
  have := congrArg Matrix.det (FB.phi_D (p := p) fU)
  rw [det_mul, det_mul, mul_comm] at this
  exact (mul_right_cancel₀ dD this).symm

theorem IsGradedFontaineLaffaille₂.perm {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ W Y}
    (H : IsGradedFontaineLaffaille h d ε gr γ X μ W Y) (π : Equiv.Perm (Fin N)) :
    IsGradedFontaineLaffaille h d ε gr (γ ∘ π) (FontaineLaffailleLifts.pX π X) (μ ∘ π) W (Y.submatrix id π) :=
  ⟨H.per, FontaineLaffailleLifts.IsFontaineLaffaille.perm H.fl π, fun i j c => by rw [FontaineLaffailleLifts.val_pX_eq_submatrix]; exact H.x _ _ c, H.w, fun i j => H.y i (π j)⟩
end TotallyRealModularity.FontaineLaffaille.g
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Kronecker
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N M h : ℕ}
section
variable (e : Fin M ≃ ZMod f × Fin N) {B C : Type} [CommRing B] [CommRing C]
def kr (S : Matrix (ZMod f) (ZMod f) B) (X : Matrix (Fin N) (Fin N) B) : Matrix (Fin M) (Fin M) B :=
  (S ⊗ₖ X).submatrix e e
def Sh (B : Type) [CommRing B] (k : ZMod f) : Matrix (ZMod f) (ZMod f) B := of fun a b => if a = b + k then 1 else 0
theorem reindexedKronecker_mul (S S' : Matrix (ZMod f) (ZMod f) B) (X X' : Matrix (Fin N) (Fin N) B) :
    kr e S X * kr e S' X' = kr e (S * S') (X * X') := by
  rw [kr, kr, kr, submatrix_mul_equiv, mul_kronecker_mul]
omit [NeZero f] in
theorem reindexedKronecker_one : kr e (1 : Matrix _ _ B) 1 = 1 := by rw [kr, one_kronecker_one, submatrix_one_equiv]
omit [NeZero f] in
theorem reindexedKronecker_map (x : B →+* C) (S : Matrix (ZMod f) (ZMod f) B) (X : Matrix (Fin N) (Fin N) B) :
    (kr e S X).map x = kr e (S.map x) (X.map x) := Matrix.ext fun _ _ => map_mul x _ _
omit [NeZero f] in
theorem reindexedKronecker_add_smul (S : Matrix (ZMod f) (ZMod f) B) (X X' : Matrix (Fin N) (Fin N) B) (t : B) :
    kr e S (X + t • X') = kr e S X + t • kr e S X' := by
  ext i j; simp [kr, kroneckerMap_apply]; ring
omit [NeZero f] in
theorem Sh_map (x : B →+* C) (k : ZMod f) : (Sh B k).map x = Sh C k := by
  ext a b; simp only [Sh, map_apply, of_apply]; split_ifs <;> simp
theorem Sh_mul (k : ZMod f) (S : Matrix (ZMod f) (ZMod f) B) : Sh B k * S = of fun a b => S (a - k) b := by
  ext a b; simp [Sh, mul_apply, ← sub_eq_iff_eq_add]
theorem mul_Sh (k : ZMod f) (S : Matrix (ZMod f) (ZMod f) B) : S * Sh B k = of fun a b => S a (b + k) := by
  ext a b; simp [Sh, mul_apply]
theorem Sh_inv {k k' : ZMod f} (z : k + k' = 0) : Sh B k * Sh B k' = 1 := by
  rw [mul_Sh]; ext a b; simp [Sh, one_apply, add_assoc, add_comm k' k, z]
def krG (k : ZMod f) (X : GL (Fin N) B) : GL (Fin M) B :=
  ⟨kr e (Sh B k) X.val, kr e (Sh B (-k)) X⁻¹.val, by rw [reindexedKronecker_mul, Sh_inv (by simp), Units.mul_inv, reindexedKronecker_one],
    by rw [reindexedKronecker_mul, Sh_inv (by simp), Units.inv_mul, reindexedKronecker_one]⟩
end

theorem big (e : Fin M ≃ ZMod f × Fin N) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (P : Per d ε) {X : GL (Fin N) A}
    {μ W Y} (F : IsFontaineLaffaille h X μ W Y) : IsFontaineLaffaille h (krG e 1 X) (fun x => μ (e x).2) (fun g => krG e (d g) (W g))
      (kr e (of fun a m => ε (a + m)) Y) := by
  obtain ⟨Q, hQ⟩ := F.inv
  refine ⟨fun _ => F.le _, ?_, ⟨kr e (of fun a m => ε (a + m)) Q, ?_⟩, fun g => ?_⟩
  · have : (diagonal fun x => iR p A (qt p) ^ μ (e x).2) = kr e 1 (diagonal fun j => iR p A (qt p) ^ μ j) := by
      rw [kr, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
      congr 1; funext x; simp
    rw [WachFrobeniusMatrix, this, reindexedKronecker_map, F.phi, krG, reindexedKronecker_map, reindexedKronecker_mul, reindexedKronecker_mul, Sh_map, Matrix.mul_one, mul_Sh, WachFrobeniusMatrix]
    congr 1
    ext a m; simp [P.phi, add_assoc]
  · have : (of fun a m => ε (a + m)) * (of fun a m => ε (a + m)) = 1 := by
      ext a b
      simp only [mul_apply, of_apply, P.idem.toOrthogonalIdempotents.mul_eq, add_comm _ b, add_left_inj, one_apply]
      split_ifs
      · rw [← P.idem.complete, ← Equiv.sum_comp (Equiv.addLeft a) ε]; rfl
      · simp
    rw [reindexedKronecker_mul, this, hQ, ← zero_add (_ • _), reindexedKronecker_add_smul, reindexedKronecker_one]
    simp [kr]
  · obtain ⟨V, hV⟩ := F.gal g
    refine ⟨kr e 1 V, ?_⟩
    rw [krG, reindexedKronecker_map, reindexedKronecker_map, reindexedKronecker_mul, hV, ← reindexedKronecker_one e, ← reindexedKronecker_add_smul, reindexedKronecker_mul, Matrix.mul_one, Sh_map, Sh_mul]
    congr 1
    ext a m; simp [P.gal]; congr 1; ring

theorem ex_U (hf : FontaineLaffailleFullyFaithful₂ p) {E : PadicCoeffField p} [fd : FiniteDimensional ℚ_[p] E] (hp : 4 * h + 7 ≤ p) {d : Γ p → ZMod f}
    {ε : ZMod f → AinfWithCoefficients p (OE E)} (P : Per d ε) {gr : Fin N → ZMod f} {X : GL (Fin N) (OE E)} {μ W Y}
    (F : IsFontaineLaffaille h X μ W Y) (w : GrW d gr W) : ∃ U : ZMod f → Matrix (Fin N) (Fin N) (OE E), ∀ m, Fil μ μ (U m) ∧
      U (m + 1) * X.val = X.val * weightScaledMatrix p μ μ (U m) ∧ PeriodMatrixCongruent Y (Tm ε gr m * Y) (U m) := by
  let e := (Fintype.equivFin (ZMod f × Fin N)).symm
  let c : Matrix (Fin N) (ZMod f × Fin N) (OE E) := of fun i x => if x = (gr i, i) then 1 else 0
  have cm : ∀ {B : Type} [CommRing B] (x : OE E →+* B) (Z : Matrix (ZMod f × Fin N) (ZMod f × Fin N) B) i y,
      ((c.submatrix id e).map x * Z.submatrix e e) i y = Z (gr i, i) (e y) := fun x Z i y => by
    rw [← submatrix_map, submatrix_mul_equiv, submatrix_apply, mul_apply, Finset.sum_eq_single (gr i, i)]
    · simp [c]
    · intro b _ hb; simp [c, hb]
    · simp
  obtain ⟨U, V, fU, hX, hY⟩ := hf _ _ h E X _ μ _ W _ Y _ (c.submatrix id e) fd hp F (big e P F) fun g => by
    ext1 i y
    have := cm (RingHom.id _) (Sh _ (d g) ⊗ₖ (W g).val) i y
    refine Eq.trans ?_ this.symm
    rw [mul_apply, Finset.sum_eq_single (e y).2]
    · by_cases z : (e y).1 = gr (e y).2
      · by_cases z' : gr i = gr (e y).2 + d g
        · simp [c, Sh, kroneckerMap_apply, Prod.ext_iff, z, z']
        · simp [w g _ _ z', kroneckerMap_apply]
      · by_cases z' : gr i = gr (e y).2 + d g
        · simp [c, Sh, kroneckerMap_apply, Prod.ext_iff, z, z', Ne.symm z]
        · simp [w g _ _ z', kroneckerMap_apply]
    · intro b _ hb; simp [c, Prod.ext_iff, hb.symm]
    · simp
  refine ⟨fun m => U.submatrix id fun j => e.symm (m, j), fun m => ⟨fun i j z => fU _ _ (by simpa using z), ?_,
    V.submatrix id fun j => e.symm (m, j), ?_⟩⟩
  · ext1 i j
    have := congrFun (congrFun hX i) (e.symm (m, j))
    rw [mul_apply, mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (m + 1)] at this
    · simpa [mul_apply, krG, kr, Sh, weightScaledMatrix, kroneckerMap_apply] using this
    · intro b _ hb; simp [krG, kr, Sh, kroneckerMap_apply, hb]
    · simp
  · ext1 i j
    have := congrFun (congrFun hY i) (e.symm (m, j))
    rw [kr, cm, mul_apply] at this
    rw [Tm, diagonal_mul, mul_apply]
    simpa [kroneckerMap_apply] using this

theorem cb {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hh : h + 2 ≤ p) {X : GL (Fin N) (OE E)} {μ W Y}
    (F : IsFontaineLaffaille (p := p) h X μ W Y) {V : Matrix (Fin N) (Fin N) (OE E)} (fV : Fil μ μ V) (uV : IsUnit V.det) :
    ∃ (X' : GL (Fin N) (OE E)) (Y' : _), V * X'.val = X.val * weightScaledMatrix p μ μ V ∧ IsFontaineLaffaille (p := p) h X' μ W Y' ∧ PeriodMatrixCongruent Y Y' V := by
  have u := (isUnit_iff_isUnit_det V).2 uV
  have u' := (isUnit_iff_isUnit_det _).2 (det_phi fV ▸ uV : IsUnit (weightScaledMatrix p μ μ V).det)
  have hX : V * (u.unit⁻¹ * X * u'.unit).val = X.val * weightScaledMatrix p μ μ V := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u.mul_val_inv, Matrix.one_mul]; rfl
  obtain ⟨ρ, Z, G⟩ := exists_isFontaineLaffaille₂ (p := p) (X := u.unit⁻¹ * X * u'.unit) hh F.le
  obtain ⟨c, R, e1, e2⟩ := fLmor p N N h (OE E) X _ μ μ W ρ Y Z V ⟨inferInstance, inferInstance⟩ hh F G fV hX
  have a : PeriodMatrixCongruent Y (c.map (aR p _) * Z) V := ⟨R, e1⟩
  refine ⟨_, _, hX, ⟨F.le, ?_, a.dv F.inv u, fun g => (G.gal g).imp fun T hT => ?_⟩, a⟩
  · rw [Matrix.map_mul, f_aM, G.phi, Matrix.mul_assoc]
  · rw [Matrix.map_mul, g_aM, ← Matrix.mul_assoc, ← Matrix.map_mul, e2, Matrix.map_mul, Matrix.mul_assoc, hT,
      Matrix.mul_assoc]

theorem grY [Module.Finite ℤ_[p] A] (hh : h + 2 ≤ p) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (P : Per d ε)
    {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ W Y} (F : IsFontaineLaffaille h X μ W Y) (x : GrX γ X)
    (a : ∀ m, ∃ V, Tm ε gr m * Y - Y * (DegreeProjector A γ m).map (aR p A) = μR p A ^ (p - 1) • V) : GrY ε gr γ Y := by
  choose V hV using a
  obtain ⟨c, hc⟩ := quot F.inv F.phi (N := of fun i j => ε (gr i + γ j) * Y i j) (by
    ext i j
    have := congrFun (congrFun F.phi i) j
    rw [map_apply] at this
    simp only [map_apply, of_apply, map_mul, P.phi, this, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases z : γ k = γ j + 1
    · rw [z, add_assoc]; simp only [mul_assoc]
    · have : WachFrobeniusMatrix (p := p) X μ k j = 0 := by rw [WachFrobeniusMatrix, mul_diagonal, map_apply, x k j z, map_zero, zero_mul]
      simp [this])
  obtain ⟨Q, hQ⟩ := F.inv
  have : c - 1 = 0 := FontaineLaffailleLifts.zero_of_dvd' nz am hQ
    (V := μR p A ^ (p - 1 - (h + 1)) • of fun i j => V (γ j) i j) (by
    rw [FontaineLaffailleLifts.map_sub_one_mul, hc, smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega]
    ext i j
    have := congrFun (congrFun (hV (γ j)) i) j
    rw [degreeProjector_map, Tm, DegreeProjector, Matrix.sub_apply, diagonal_mul, mul_diagonal, if_pos rfl, mul_one] at this
    exact this)
  rw [sub_eq_zero.1 this, matrix_one_map_ringHom, Matrix.one_mul] at hc
  exact fun i j => (congrFun (congrFun hc i) j).symm
end TotallyRealModularity.FontaineLaffaille.g
end
end
section
open Matrix PadicHodge IsLocalRing TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N h : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem l_zero : (p : OE E ⧸ maximalIdeal (OE E)) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (OE E))), Ideal.Quotient.eq_zero_iff_mem]
  exact prime_mem_maximalIdeal_integers

omit [FiniteDimensional ℚ_[p] E] in
theorem residue_det_eq_det_map (M : Matrix (Fin N) (Fin N) (OE E)) : rd E M.det = (M.map (rd E)).det := RingHom.map_det (rd E).toRingHom M

theorem unit_det {M : Matrix (Fin N) (Fin N) (OE E)} (e : (M.map (rd E)).det ≠ 0) : IsUnit M.det :=
  unit_of_mk (by rw [← residue_det_eq_det_map] at e; exact e)

omit [NeZero f] [FiniteDimensional ℚ_[p] E] in
theorem graded_of_mul_eq_mul_degree_zero {B : Type} [CommRing B] {γ : Fin N → ZMod f} {X X' : GL (Fin N) B} {U P : Matrix (Fin N) (Fin N) B}
    (x : GrX γ X) (u : ∀ i j, γ i ≠ γ j + 0 → U i j = 0) (q : ∀ i j, γ i ≠ γ j + 0 → P i j = 0) (uP : IsUnit P)
    (e : U * X.val = X'.val * P) : GrX γ X' := Dm_mul_comm_iff_entry_eq_zero.1 fun m => by
  have u' := Dm_mul_comm_iff_entry_eq_zero.2 u (m + 1)
  have q' := Dm_mul_comm_iff_entry_eq_zero.2 q m
  rw [add_zero] at u' q'
  rw [← uP.mul_left_inj, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, u', Matrix.mul_assoc, Dm_mul_comm_iff_entry_eq_zero.2 x m,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, q']

omit [FiniteDimensional ℚ_[p] E] in
theorem cmp {K : Type} [Field K] [Algebra ℤ_[p] K] [Module.Finite ℤ_[p] K] (h0 : (p : K) = 0) (hp : 4 * h + 7 ≤ p)
    {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p K} {gr γ γ' : Fin N → ZMod f} {X X' : GL (Fin N) K} {μ μ' W Y Y'}
    (G : IsGradedFontaineLaffaille h d ε gr γ X μ W Y) (G' : IsGradedFontaineLaffaille h d ε gr γ' X' μ' W Y') :
    (∃ π : Equiv.Perm (Fin N), μ' ∘ π = μ ∧ γ' ∘ π = γ) ∧ ∃ U : Matrix (Fin N) (Fin N) K, Fil μ μ' U ∧
      (∀ i j, γ i ≠ γ' j + 0 → U i j = 0) ∧ U.det ≠ 0 ∧ U * X'.val = X.val * weightScaledMatrix p μ μ' U ∧ PeriodMatrixCongruent Y Y' U := by
  obtain ⟨U, U', f1, f2, h1, -, r, a⟩ := isFontaineLaffaille_iso h0 hp G.fl G'.fl
  have q := PeriodMatrixCongruent.gr (by omega) G.per.idem G.fl.inv G.y G'.y a
  have dU := congrArg det h1
  rw [det_mul, det_one] at dU
  exact ⟨ex_pi f1 f2 h1 q, U, f1, q, left_ne_zero_of_mul_eq_one dU, r, a⟩

omit [NeZero f] in
theorem graded_congruence_of_eq_weights_degrees (hh : h + 2 ≤ p) {γ : Fin N → ZMod f} {X0 X : GL (Fin N) (OE E)} {μ : Fin N → ℕ} {W Y}
    (F : IsFontaineLaffaille (p := p) h X μ W Y) (x : GrX γ X) {Yr : Matrix (Fin N) (Fin N) (AinfWithCoefficients p (OE E ⧸ maximalIdeal (OE E)))}
    {U0 : Matrix (Fin N) (Fin N) (OE E ⧸ maximalIdeal (OE E))} (f0 : Fil μ μ U0)
    (g0 : ∀ i j, γ i ≠ γ j + 0 → U0 i j = 0) (d0 : U0.det ≠ 0)
    (r0 : U0 * X.val.map (rd E) = X0.val.map (rd E) * weightScaledMatrix p μ μ U0) (e0 : PeriodMatrixCongruent Yr (Y.map (mx (rd E)).R) U0) :
    ∃ X' : GL (Fin N) (OE E), GrX γ X' ∧ (∀ i j, X'.val i j - X0.val i j ∈ maximalIdeal (OE E)) ∧
      ∀ ρs Ys, IsFontaineLaffaille (p := p) h X' μ ρs Ys → Ys.map (mx (rd E)).R = Yr →
        ∃ c : GL (Fin N) (OE E), One c ∧ ∀ g, ρs g * c = c * W g := by
  classical
  let _ := Ideal.Quotient.field (maximalIdeal (OE E))
  have := finite_integers_quotient (E := E) (maximalIdeal _)
  choose s hs using fun x : OE E ⧸ maximalIdeal (OE E) => Ideal.Quotient.mk_surjective x
  let U : Matrix (Fin N) (Fin N) (OE E) := Matrix.of fun i j => if U0 i j = 0 then 0 else s (U0 i j)
  have fU : Fil μ μ U := fun i j hij => by simp [U, f0 i j hij]
  have gU : ∀ i j, γ i ≠ γ j + 0 → U i j = 0 := fun i j hij => by simp [U, g0 i j hij]
  have mU : U.map (rd E) = U0 := Matrix.ext fun i j => by
    by_cases hij : U0 i j = 0
    · simp [U, hij]
    · simp only [Matrix.map_apply, U, Matrix.of_apply, if_neg hij]; exact hs _
  have uU : IsUnit U.det := unit_det (mU ▸ d0)
  have u := (isUnit_iff_isUnit_det U).2 uU
  have uP : IsUnit (weightScaledMatrix p μ μ U).det := det_phi fU ▸ uU
  have u' := (isUnit_iff_isUnit_det _).2 uP
  have hXU : U * X.val = (u.unit * X * u'.unit⁻¹).val * weightScaledMatrix p μ μ U := by
    rw [Units.val_mul, Matrix.mul_assoc, u'.val_inv_mul, Matrix.mul_one, Units.val_mul]; rfl
  generalize u.unit * X * u'.unit⁻¹ = X' at hXU
  have hX0 : X'.val.map (rd E) = X0.val.map (rd E) := by
    have e1 := congrArg (Matrix.map · (rd E)) hXU
    simp only [Matrix.map_mul, frobeniusMatrix_map_algHom (rd E), mU] at e1
    have up : IsUnit (weightScaledMatrix p μ μ U0) := by
      rw [isUnit_iff_isUnit_det, ← mU, ← frobeniusMatrix_map_algHom (rd E), ← residue_det_eq_det_map]
      exact uP.map _
    exact (up.mul_left_inj).1 (e1.symm.trans r0)
  refine ⟨X', graded_of_mul_eq_mul_degree_zero x gU (fun i j z => by simp [weightScaledMatrix, gU i j z]) u' hXU,
    fun i j => Ideal.Quotient.eq.1 (congrFun (congrFun hX0 i) j), fun ρs Ys Fs ys => ?_⟩
  obtain ⟨c, V, e1, e2⟩ := fLmor p N N h (OE E) X' X μ μ ρs W Ys Y U ⟨inferInstance, inferInstance⟩ hh Fs F fU hXU
  obtain ⟨Q, hQ⟩ := (AinfFrobeniusEquations.IsFontaineLaffaille.map (rd E) F).inv
  have e3 := congrArg (Matrix.map · (mx (rd E)).R) e1
  have hf : (mx (rd E)).f (mu p) = mu p := rfl
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), FB.map_smul_ringHom, map_pow, Mor.morphism_map_ainf, hf, FontaineLaffailleLifts.cb, mU, ys] at e3
  obtain ⟨T, hT⟩ := PeriodMatrixCongruent.sub ⟨_, e3⟩ e0
  have c1 : c.map (rd E) = 1 := sub_eq_zero.1 (zero_of_dvd' nz am hQ (V := μR p _ ^ (p - 1 - (h + 1)) • T) (by
    rw [map_sub_one_mul, smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega, hT]))
  have uc : IsUnit c.det := unit_det (by rw [c1, det_one]; exact one_ne_zero)
  refine ⟨((isUnit_iff_isUnit_det c).2 uc).unit, fun i j => ?_, fun γ => Units.ext (e2 γ)⟩
  have e4 : (c - 1).map (rd E) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), c1, Matrix.map_one _ (map_zero _) (map_one _), sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun e4 i) j)
end TotallyRealModularity.FontaineLaffaille.g

namespace TotallyRealModularity.FontaineLaffaille
open g
theorem gr2 (p : ℕ) [Fact p.Prime] (h : FontaineLaffailleFullyFaithful₂ p) (g1 : GradedDataPushAndLift p) : GradedRepHasGradedData p := by
  intro f N k _ E d ε gr X μ W Y fd hp P F w
  have hh : k + 2 ≤ p := by omega
  obtain ⟨U, hU⟩ := ex_U h hp P F w
  have c := fun m => (hU m).2.2
  have s1 : ∑ m, U m = 1 := by
    refine (PeriodMatrixCongruent.sum c).uq hh F.inv ?_
    have : ∑ m, Tm ε gr m = 1 := by
      ext i j
      rw [Matrix.sum_apply, one_apply]
      simp only [Tm, diagonal_apply]
      split_ifs
      · rw [← P.idem.complete, ← Equiv.sum_comp (Equiv.addLeft (gr i)) ε]; rfl
      · simp
    rw [← Matrix.sum_mul, this, Matrix.one_mul]
    exact ⟨0, by simp⟩
  have o : ∀ m m', U m * U m' = if m = m' then U m else 0 := fun m m' => by
    refine ((c m).trans ((c m').left _)).uq hh F.inv ?_
    rw [← Matrix.mul_assoc, Tm, Tm, diagonal_mul_diagonal]
    simp only [P.idem.toOrthogonalIdempotents.mul_eq, add_right_inj]
    split_ifs
    · exact c m
    · exact ⟨0, by simp⟩
  obtain ⟨γ, uV⟩ := ex_col U s1
  set V := Matrix.of fun i j => U (γ j) i j
  have fV : Fil μ μ V := fun i j z => (hU _).1 i j z
  have hD : ∀ m, U m * V = V * g.DegreeProjector _ γ m := fun m => by
    ext1 i j
    have := congrFun (congrFun (o m (γ j)) i) j
    rw [g.DegreeProjector, mul_diagonal]
    refine Eq.trans this ?_
    by_cases z : γ j = m
    · simp [V, z]
    · simp [z, Ne.symm z]
  obtain ⟨X', Y', hX, F', a⟩ := g.cb hh F fV uV
  have x : GrX γ X' := Dm_mul_comm_iff_entry_eq_zero.1 fun m => by
    have e : weightScaledMatrix p μ μ (V * g.DegreeProjector _ γ m) = weightScaledMatrix p μ μ V * g.DegreeProjector _ γ m := by
      ext1 i j; simp only [weightScaledMatrix, g.DegreeProjector, mul_diagonal, of_apply, mul_assoc]
    rw [← ((isUnit_iff_isUnit_det V).2 uV).mul_right_inj, ← Matrix.mul_assoc, ← hD, Matrix.mul_assoc, hX,
      ← Matrix.mul_assoc, (hU m).2.1, Matrix.mul_assoc, ← dividedFrobeniusMatrix_mul (hU m).1 fV, hD, e, ← Matrix.mul_assoc, ← hX,
      Matrix.mul_assoc]
  exact ⟨γ, X', μ, Y', P, F', x, w, grY hh P F' x fun m => ((c m).trans (a.left _)).sub (hD m ▸ a.right _)⟩

theorem gr3 (p : ℕ) [Fact p.Prime] (g1 : GradedDataPushAndLift p) : GradedBasisReduction p := by
  intro f N h _ E d ε gr γ γ' X₀ X μ μ' W₀ Y₀ W Y fd hp G₀ G r
  have hh : h + 2 ≤ p := by omega
  let _ := Ideal.Quotient.field (maximalIdeal (OE E))
  have := finite_integers_quotient (E := E) (maximalIdeal _)
  have red := fun γ X μ => (g1 f N h _ _ (rd E) d ε gr γ X μ ⟨inferInstance, inferInstance⟩ hh).1
  have R₀ := red _ _ _ _ _ G₀
  have R := red _ _ _ _ _ G
  rw [r] at R
  obtain ⟨π, rfl, rfl⟩ := (cmp (K := OE E ⧸ maximalIdeal (OE E)) (l_zero (E := E)) hp R₀ R).1
  have G' := IsGradedFontaineLaffaille₂.perm G π
  have R' := red _ _ _ _ _ G'
  rw [r] at R'
  obtain ⟨V, f3, q, dV, r0, b⟩ := (cmp (K := OE E ⧸ maximalIdeal (OE E)) (l_zero (E := E)) hp R₀ R').2
  obtain ⟨X', x, e, H⟩ := graded_congruence_of_eq_weights_degrees hh G'.fl G'.x f3 q dV r0 b
  exact ⟨X', x, e, fun ρs Ys Fs _ ys => H ρs Ys Fs ys⟩
end TotallyRealModularity.FontaineLaffaille
end
end
