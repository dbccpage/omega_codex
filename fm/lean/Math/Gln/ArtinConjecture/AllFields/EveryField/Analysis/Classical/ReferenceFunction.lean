import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
open scoped Polynomial
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology Function IsLocalRing
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (𝒱 : Weight N)

section
variable {L : Type} [Field L] {x y : Matrix (Fin N) (Fin N) L} {n : ℕ}

def mn (n : ℕ) (y : Matrix (Fin N) (Fin N) L) : L := (Matrix.of fun i j => if j.1 < n then y i j else (1 : Matrix _ _ L) i j).det

def hwf (a : Fin N → ℤ) (y : Matrix (Fin N) (Fin N) L) : L :=
  ∏ i : Fin N, (y.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (a i - if h : i.1 + 1 < N then a ⟨_, h⟩ else 0)

theorem det_submatrix_eq_leadingMinor (h : n ≤ N) : (y.submatrix (Fin.castLE h) (Fin.castLE h)).det = mn n y := by
  rw [mn, Matrix.twoBlockTriangular_det' (.of _) (fun i : Fin N => i.1 < n) fun i a j b => by simp [b, show i ≠ j by omega],
    show Matrix.toSquareBlockProp _ (fun i : Fin N => ¬ i.1 < n) = 1 by ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.toSquareBlockProp_def, b, Matrix.one_apply],
    Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self (Fin.castLEquiv h)]
  exact congrArg _ (Matrix.ext fun i j => (if_pos j.2).symm)

theorem jacobi_det_mul_leadingMinor_inv (e : x * y = 1) (n) : x.det * mn n (y.submatrix Fin.rev Fin.rev) = mn (N - n) x := by
  rw [mn, ← Matrix.det_submatrix_equiv_self Fin.revPerm (.of _), ← Matrix.det_mul]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  by_cases h : j.1 < N - n
  · simp [Matrix.mul_apply, h, show ¬ N - (j + 1) < n by omega, Matrix.one_apply]
  · simpa [Matrix.mul_apply, h, show N - (j + 1) < n by omega] using congrFun₂ e i j

theorem highestWeightFunction_eq_prod (h : ∀ n, mn n y ≠ 0) (a) : hwf a y = ∏ i : Fin N, (mn (i + 1) y / mn i y) ^ a i := by
  have z : mn 0 y = 1 := by simp only [mn, Nat.not_lt_zero, if_false]; exact Matrix.det_one
  simp only [hwf, det_submatrix_eq_leadingMinor, zpow_sub₀ (h _), div_zpow, Finset.prod_div_distrib]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]; simp [z, Fin.succ]

theorem highestWeightFunction_inv (e : x * y = 1) (h : ∀ n, mn n x ≠ 0) (a) : hwf (fun i => -a i.rev) (y.submatrix Fin.rev Fin.rev) = hwf a x := by
  rw [highestWeightFunction_eq_prod h, highestWeightFunction_eq_prod fun n => right_ne_zero_of_mul ((jacobi_det_mul_leadingMinor_inv e n).trans_ne (h _))]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  rw [← mul_div_mul_left _ _ (Matrix.det_ne_zero_of_right_inverse e), jacobi_det_mul_leadingMinor_inv e, jacobi_det_mul_leadingMinor_inv e, ← inv_zpow', inv_div, show N - i = N - (i + 1) + 1 by omega]; rfl

theorem highestWeightFunction_transpose (a) : hwf a y.transpose = hwf a y := by simp only [hwf, ← Matrix.transpose_submatrix, Matrix.det_transpose]

theorem hwf_eq_det_pow_mul_prod_minors (y : GL (Fin N) L) (c : ℤ) : hwf (fun i => 𝒱.hw i + c) y.1 =
    y.det.1 ^ c * ∏ i : Fin N, (y.1.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0) := by
  rw [← Fintype.prod_ite_eq' (⊤ : Fin N) fun _ => y.det.1 ^ c, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i.1 + 1 < N
  · have a := 𝒱.anti (a := i) (b := ⟨_, h⟩) i.1.lt_succ_self
    have b := 𝒱.highestWeightEq i
    have d := 𝒱.highestWeightEq ⟨_, h⟩
    rw [dif_pos h, dif_pos h, if_neg (by simp [Fin.ext_iff]; omega), one_mul, ← zpow_natCast]
    congr 1; dsimp only at d ⊢; omega
  · have : mn i.1.succ y.1 = y.det.1 := congrArg Matrix.det (Matrix.ext fun _ j => if_pos (by omega))
    rw [dif_neg h, dif_neg h, if_pos (by simp [Fin.ext_iff]; omega), det_submatrix_eq_leadingMinor, this, sub_zero, zpow_add₀ y.det.ne_zero, zpow_natCast, mul_comm]; rfl

variable (L N) in
theorem exists_rev : ∃ g : GL (Fin N) L, ∀ x, (g * x * g)⁻¹.1 = x⁻¹.1.submatrix Fin.rev Fin.rev := by
  have e : (Fin.revPerm (n := N)).toPEquiv.toMatrix * Fin.revPerm.toPEquiv.toMatrix = (1 : Matrix _ _ L) := by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext; simp [Matrix.one_apply]
  refine ⟨⟨_, _, e, e⟩, fun x => ?_⟩
  simp only [mul_inv_rev, Units.val_mul, Units.inv_mk]
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]; rfl

theorem norm_det {C : Type} [NormedField C] [IsUltrametricDist C] {x : Matrix (Fin N) (Fin N) C} {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (le : ∀ i j, ‖x i j‖ ≤ 1)
    (d : ∀ i, ‖x i i‖ = 1) (lt : ∀ i j, j < i → ‖x i j‖ ≤ r) : ‖x.det‖ = 1 := by
  have a := BoundedFunctionSets.norm_det_sub (a := .of fun i j => if j < i then 0 else x i j) r0 le (fun i j => by by_cases h : j < i <;> simp [h, le])
    fun i j => by by_cases h : j < i <;> simp [h, lt, r0]
  have b : ‖(Matrix.of fun i j => if j < i then 0 else x i j).det‖ = 1 := by
    rw [Matrix.det_of_upperTriangular fun i j h => by exact if_pos h]; simp [d]
  rw [sub_eq_add_neg] at a
  rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (a.trans_lt (by simp [b, r1])), norm_neg, b]
end

variable {x : GL (Fin N) K}

theorem norm_leadingMinor_of_mem_iwahori (h : x ∈ iwahoriSubgroup₈ K N) (n) : ‖mn n x.1‖ = 1 := by
  obtain ⟨ϖ, _, u⟩ := exists_isUnif K
  have := CoefficientExtension₂.ultra K
  refine norm_det (C := K) (norm_nonneg _) ((u.lt _).2 le_rfl) (fun i j => ?_) (fun i => ?_) fun i j l => ?_ <;> rw [Matrix.of_apply] <;> split_ifs
  · exact (mem_iwahori_iff₆.1 h).1.1 i j
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · exact norm_diag h i
  · simp
  · exact (u.lt _).1 ((mem_iwahori_iff₆.1 h).2 i j l)
  · simp [l.ne']

theorem norm_highestWeightFunction_of_mem_iwahori (h : x ∈ iwahoriSubgroup₈ K N) (a) : ‖hwf a x.1‖ = 1 := by simp only [hwf, norm_prod, norm_zpow, det_submatrix_eq_leadingMinor, norm_leadingMinor_of_mem_iwahori h, one_zpow, Finset.prod_const_one]

theorem Nm_prod_minors_pow (y : Matrix (Fin N) (Fin N) K) (e : Fin N → ℕ) : NormToPadicComplex (∏ i : Fin N, (y.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ e i) =
    ∏ σ, ∏ i : Fin N, ((y.map (embIn ℂ_[p] σ)).submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ e i := by
  rw [Nm_eq_prod_embIn]; simp only [map_prod, map_pow, RingHom.map_det]; rfl

theorem exists_coef_eq_norm_highestWeightFunction : ∃ A, ∀ x : GL (Fin N) K, coef 𝒱 (fun _ => A) x = NormToPadicComplex (hwf (fun i => 𝒱.wt i + i) x⁻¹.1) := by
  obtain ⟨c, ne, e⟩ := 𝒱.exists_covec
  generalize c ⬝ᵥ 𝒱.vec = d at *
  refine ⟨.of fun v u => ∏ σ, (c (u σ) * 𝒱.vec (v σ) / d : ℂ_[p]), fun x => ?_⟩
  simp only [← 𝒱.highestWeightEq]
  rw [hwf_eq_det_pow_mul_prod_minors, map_mul, Nm_prod_minors_pow]
  simp only [← fun g => (inv_mul_eq_iff_eq_mul₀ (Int.cast_ne_zero.2 ne)).2 (e ℂ_[p] g), dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.prod_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  refine (congrArg _ (V_apply 𝒱 x⁻¹ u v)).trans ?_
  dsimp only [Matrix.of_apply]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ => by ring)

structure IsPrimitiveReferenceFunction (φ : GL (Fin N) K → Z2 p) : Prop where
  mem : φ ∈ CoefficientExtension₂.integralCoefficients₂ K 𝒱
  neb : ∀ z, act₀ F 𝒱 (Z2 p) z φ = φ
  unit : IsUnit (φ 1)

open Classical in
theorem isPrimitiveReferenceFunction_of {φ : GL (Fin N) K → Z2 p} (o g) (u : IsUnit (φ 1))
    (e : ∀ x, inc (φ x) = if idOrInverseTranspose o x ∈ iwahoriSubgroup₈ K N then NormToPadicComplex (hwf (fun i => 𝒱.wt i + i) (g * x * g)⁻¹.1) else 0) : IsPrimitiveReferenceFunction F 𝒱 φ := by
  obtain ⟨A, hA⟩ := exists_coef_eq_norm_highestWeightFunction (K := K) 𝒱
  simp only [← hA, ← TwoAux.coef_move, ← Subgroup.mem_comap] at e
  have op := ((iwahoriSubgroup₈ K N).comap (idOrInverseTranspose o)).isOpen_of_mem_nhds (mem_of_superset (basis_lev.mem 0) fun x h => lev_le (Circ.ori_mem_lev o h))
  have le : ((iwahoriSubgroup₈ K N).comap (idOrInverseTranspose o) : Set _) ⊆ cpt K N := fun x h => Circ.orient_orient₂ o x ▸ Circ.ori_mem_cptG o (Circ.iw_le_cptG h)
  have Z (z) : cen N F z ∈ (iwahoriSubgroup₈ K N).comap (idOrInverseTranspose o) := Circ.mem_iwahori_of_mem_nearCen F (Circ.ori_mem_nearCen (h := 0) F o ⟨z⁻¹, by simp⟩)
  generalize (iwahoriSubgroup₈ K N).comap (idOrInverseTranspose o) = U at *
  refine ⟨?_, fun z => funext fun x => inc_inj ?_, u⟩
  · refine (congrArg (IsCoef 𝒱) (funext fun x => (e x).trans ?_)).mpr
      (RationalInterpolation.isCoef_indicator (Φ := TwoAux.move (fun _ => A) g g) 𝒱 ⟨U.isClosed_of_isOpen op, op⟩ le (.const _))
    simp [Set.indicator_apply]
  · rw [act₀_apply, map_mul, e, e]
    simp only [U.mul_mem_cancel_left (Z z), mul_ite, mul_zero]
    exact if_congr .rfl (coef_cen ..) rfl

theorem isUnit_cycPow {z : K} (h : ‖z‖ = 1) (k) : IsUnit (cycPow k z) := by
  rw [GroupRingFactorisation.isUnit_iff, ← GroupRingFactorisation.norm_inc, inc_cycPow h, Nm_eq_prod_embIn, norm_prod]; simp only [FarTwistSite.norm_embIn, norm_zpow, h, one_zpow, Finset.prod_const_one]

theorem isPrimitiveReferenceFunction_ref : IsPrimitiveReferenceFunction F 𝒱 (ref (Z2 p) 𝒱.wt) := by
  refine isPrimitiveReferenceFunction_of F 𝒱 true 1 ?_ fun x => ?_
  · rw [ref, if_pos (iwahoriSubgroup₈ K N).one_mem, inv_one]
    exact .map _ (IsUnit.prod_univ_iff.2 fun i => isUnit_cycPow (by rw [det_submatrix_eq_leadingMinor, norm_leadingMinor_of_mem_iwahori (iwahoriSubgroup₈ K N).one_mem]) _)
  rw [ref, one_mul, mul_one, show idOrInverseTranspose true x = x from rfl]
  split_ifs with h
  · simp only [Algebra.algebraMap_self_apply, hwf, map_prod, det_submatrix_eq_leadingMinor, inc_cycPow (norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem h) _), Nat.cast_succ, add_assoc]
  · exact map_zero _

set_option maxHeartbeats 1600000 in
theorem exists_hi (P : Par N) (e : 𝒱.wt = P.twistedWeights) : ∃ φ, IsPrimitiveReferenceFunction F 𝒱 φ ∧ (∀ x, idOrInverseTranspose P.o x ∉ iwahoriSubgroup₈ K N → φ x = 0) ∧
    ∀ w x, P.hi w x = pw w (∏ σ ∈ cmType K !P.s, embIn ℂ_[p] σ (idOrInverseTranspose P.o x 0 0)) * inc (φ x) := by
  classical
  obtain ⟨g, c, det, h⟩ : ∃ (g : GL (Fin N) K) (c : ℤ), (∀ x : GL (Fin N) K, (idOrInverseTranspose P.o x).det.1 ^ c = x.det.1 ^ P.k) ∧ ∀ x, idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N →
      hwf (fun i => 𝒱.wt i + i) (g * x * g)⁻¹.1 = hwf (fun i => P.𝒱.hw i + c) (idOrInverseTranspose P.o x).1 := by
    simp only [e, Par.twistedWeights, sub_add_cancel]
    cases P.o
    · refine ⟨1, -P.k, fun x => ?_, fun x _ => by rw [one_mul, mul_one]; exact (highestWeightFunction_transpose _).symm⟩
      rw [show (idOrInverseTranspose false x).det.1 = x⁻¹.det.1 from Matrix.det_transpose _, map_inv, Units.val_inv_eq_inv_val, inv_zpow', neg_neg]
    · obtain ⟨g, h⟩ := exists_rev N K
      refine ⟨g, P.k, fun _ => rfl, fun x m => .trans ?_ (highestWeightFunction_inv x.mul_inv (fun n => norm_ne_zero_iff.1 ((norm_leadingMinor_of_mem_iwahori m n).trans_ne one_ne_zero)) _)⟩
      simp only [h, cond_true, neg_add']
  refine ⟨fun x => if idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N then cycPow 1 (hwf (fun i => P.𝒱.hw i + c) (idOrInverseTranspose P.o x).1) else 0,
    isPrimitiveReferenceFunction_of F 𝒱 P.o g ?_ fun x => ?_, fun _ h => if_neg h, fun w x => ?_⟩
  · rw [map_one, if_pos (iwahoriSubgroup₈ K N).one_mem]; exact isUnit_cycPow (norm_highestWeightFunction_of_mem_iwahori (iwahoriSubgroup₈ K N).one_mem _) _
  · split_ifs with m
    · rw [inc_cycPow (norm_highestWeightFunction_of_mem_iwahori m _), zpow_one, h x m]
    · exact map_zero _
  · dsimp only [Par.hi, Par.cut]
    split_ifs with m
    · rw [inc_cycPow (norm_highestWeightFunction_of_mem_iwahori m _), zpow_one, hwf_eq_det_pow_mul_prod_minors, map_mul, Nm_prod_minors_pow, det, algHom_const_eq_norm_zpow, mul_left_comm]; rfl
    · rw [map_zero, zero_mul, mul_zero]

theorem exists_hiIn (hp : 2 < p) {Λ : Type} [CommRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (NormalClosureIntegers K)[X] Λ] [HasQuad K] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ]
    (P : Par N) (e : 𝒱.wt = P.twistedWeights) (h0 : algebraMap (NormalClosureIntegers K)[X] Λ .X = 0) : ∃ φ, IsPrimitiveReferenceFunction F 𝒱 φ ∧ P.hiIn Λ = algebraMap _ Λ ∘ φ := by
  obtain ⟨φ, r, z, h⟩ := exists_hi F 𝒱 P e
  refine ⟨φ, r, funext fun x => WeightCharacter.evalAtWeight_eq_of_forall_dvd fun e => ?_⟩
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N; swap
  · exact ⟨0, fun w _ => by simp [h, z x m], by simp [z x m]⟩
  obtain ⟨u, hu⟩ := (norm_ne_zero_iff.1 ((norm_diag m 0).trans_ne one_ne_zero)).isUnit
  obtain ⟨Q, n⟩ := exists_near_pw_prod_embIn (s := P.s) hp u e
  have a := mul_X_dvd_wpow_sub_one (s := P.s) (R := Λ) hp u
  rw [h0, mul_zero, zero_dvd_iff, sub_eq_zero] at a
  have d := pow_dvd_evalAtWeight_sub (R := Λ) (exists_near_pw_prod_embIn hp u) n
  rw [← characterPow, a] at d
  refine ⟨Q * algebraMap _ _ (φ x), (congrArg (Near K e · (Q * algebraMap _ _ (φ x))) (funext fun w => ?_)).mp (WeightCharacter.near_mul n (WeightCharacter.near_poly e _)), ?_⟩
  · rw [h, hu, Pi.mul_apply, Polynomial.algebraMap_apply, Polynomial.aeval_C]; rfl
  · rw [map_mul, ← IsScalarTower.algebraMap_apply, comp_apply, ← one_sub_mul]; exact d.mul_right _

end ArtinAllFields.EF.An.ClassicalWeights
