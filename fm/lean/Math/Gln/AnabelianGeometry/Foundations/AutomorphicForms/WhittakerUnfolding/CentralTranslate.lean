import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.KernelTranslate
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.FiniteCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
theorem red_coe (a : x.1) : red x (a : K) = IsLocalRing.residue x.1 a := dif_pos a.2
theorem red_one : red x (1 : K) = 1 := (red_coe 1).trans (map_one _)
theorem red_zero : red x (0 : K) = 0 := (red_coe 0).trans (map_zero _)
theorem red_neg {a : K} (h : a ∈ x.1) : red x (-a) = -red x a := by
  lift a to x.1 using h; exact (red_coe (-a)).trans (by rw [map_neg, red_coe])
theorem red_dot {a b : Fin k → K} (ha : ∀ i, a i ∈ x.1) (hb : ∀ i, b i ∈ x.1) : red x (∑ i, a i * b i) = ∑ i, red x (a i) * red x (b i) := by
  lift a to Fin k → x.1 using ha
  lift b to Fin k → x.1 using hb
  have : (∑ i, (a i : K) * b i) = ((∑ i, a i * b i : x.1) : K) := by simp
  simp only [this, red_coe, map_sum, map_mul]
theorem lift_mem (r : Lo.κ x.1) : FunctionFieldLFunctionRoots.resLift x r ∈ x.1 := Subtype.property _
theorem red_lift (r : Lo.κ x.1) : red x (FunctionFieldLFunctionRoots.resLift x r) = r := (red_coe _).trans (IsLocalRing.residue_surjective r).choose_spec
theorem red_eq {π : Kˣ} (hu : IsUniformizerOfValuationSubring x.1 π) {a b : K} (ha : a ∈ x.1) (hb : b ∈ x.1) : red x a = red x b ↔ (a - b) / π ∈ x.1 := by
  lift a to x.1 using ha
  lift b to x.1 using hb
  rw [red_coe, red_coe, hu, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, x.1.valuation_lt_one_iff]; rfl
theorem residueCharacter_red_eq_div_uniformizer (hF : F.IsAdmissibleAdditiveCharacterFrame) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {a : K} (ha : a ∈ x.1) : residueAdditiveCharacter F x (red x a) = F.ps x (a / F.pi x) := by
  have := fr.2.2.2.2.1 _ ((red_eq (unV hF x) (lift_mem _) ha).1 (red_lift _))
  rw [residueAdditiveCharacter, ← sub_add_cancel (FunctionFieldLFunctionRoots.resLift x (red x a)) a, add_div, ps_add, show F.ps x _ = 1 from this, one_mul]
variable (x) in
def rm (u : GL (Fin k) K) : Matrix (Fin k) (Fin k) (Lo.κ x.1) := u.val.map (red x)
theorem residueMatrix_mul₂ {u u' : GL (Fin k) K} (a : Lo.Int x.1 u) (b : Lo.Int x.1 u') : rm x (u * u') = rm x u * rm x u' := by
  ext i j; exact red_dot (a i) fun c => b c j
theorem residueMatrix_one₂ : rm x (1 : GL (Fin k) K) = 1 := Matrix.map_one _ red_zero red_one
theorem rm_mul_of_mem_Kx {u u' : GL (Fin k) K} (a : u ∈ Kx k x) (b : u' ∈ Kx k x) : rm x (u * u') = rm x u * rm x u' := residueMatrix_mul₂ (mem_Kg_iff_integral_and_inv_integral.1 a).1 (mem_Kg_iff_integral_and_inv_integral.1 b).1
theorem residueMatrix_mul_inv_and_inv_mul {u : GL (Fin k) K} (a : u ∈ Kx k x) : rm x u * rm x u⁻¹ = 1 ∧ rm x u⁻¹ * rm x u = 1 := by
  rw [← rm_mul_of_mem_Kx a (inv_mem a), ← rm_mul_of_mem_Kx (inv_mem a) a]; simp [residueMatrix_one₂]
theorem rm_map_eq_map_residue (h : GL (Fin k) x.1) : rm x (GeneralLinearGroup.map x.1.subtype h) = h.val.map (IsLocalRing.residue x.1) := by
  ext i j; exact red_coe _
theorem trans_O {ξ : Fin k → Lo.κ x.1} (h : ξ ≠ 0) (j : Fin k) : ∃ M : Matrix (Fin k) (Fin k) x.1, IsUnit M.det ∧ ∀ a, IsLocalRing.residue x.1 (M a j) = ξ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  choose v hv using fun a => IsLocalRing.residue_surjective (ξ a)
  refine ⟨((1 : Matrix _ _ x.1).updateCol i v).submatrix id (Equiv.swap i j), ?_, fun a => by simp [hv]⟩
  rw [det_permute', ← cramer_apply, cramer_one]
  refine IsUnit.mul ?_ ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simpa [hv] using hi))
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with e | e <;> simp [e]
theorem trans_col {ξ : Fin k → Lo.κ x.1} (h : ξ ≠ 0) (j : Fin k) {c : Lo.κ x.1} (hc : c ≠ 0) : ∃ u ∈ Kx k x, rm x u *ᵥ Pi.single j c = ξ := by
  obtain ⟨M, a, b⟩ := trans_O (smul_ne_zero (inv_ne_zero hc) h) j
  refine ⟨_, ⟨((isUnit_iff_isUnit_det M).2 a).unit, rfl⟩, ?_⟩
  rw [rm_map_eq_map_residue]; funext i; simp [b]; field_simp
theorem trans_row {y : Fin k → Lo.κ x.1} (h : y ≠ 0) (j : Fin k) : ∃ u ∈ Kx k x, Pi.single j 1 ᵥ* rm x u⁻¹ = y := by
  obtain ⟨M, a, b⟩ := trans_O h j
  refine ⟨_, inv_mem ⟨((isUnit_iff_isUnit_det Mᵀ).2 (by rwa [det_transpose])).unit, rfl⟩, ?_⟩
  rw [inv_inv, rm_map_eq_map_residue]; funext i; simp [b]
def IsMulVecEquivariant (φ : ResidueVectorForm Om x k) : Prop := ∀ g, ∀ u ∈ Kx _ x, ∀ ξ, φ (g * Pi.mulSingle x u) ξ = φ g (rm x u *ᵥ ξ)
def IsVecMulEquivariant (φ : ResidueVectorForm Om x k) : Prop := ∀ g, ∀ u ∈ Kx _ x, ∀ y, φ (g * Pi.mulSingle x u) (y ᵥ* rm x u) = φ g y
def mvE {u : GL (Fin k) K} (a : u ∈ Kx k x) : (Fin k → Lo.κ x.1) ≃ (Fin k → Lo.κ x.1) :=
  ⟨(rm x u *ᵥ ·), (rm x u⁻¹ *ᵥ ·), fun _ => by simp only [mulVec_mulVec, (residueMatrix_mul_inv_and_inv_mul a).2, one_mulVec], fun _ => by simp only [mulVec_mulVec, (residueMatrix_mul_inv_and_inv_mul a).1, one_mulVec]⟩
def vmE {u : GL (Fin k) K} (a : u ∈ Kx k x) : (Fin k → Lo.κ x.1) ≃ (Fin k → Lo.κ x.1) :=
  ⟨(· ᵥ* rm x u), (· ᵥ* rm x u⁻¹), fun _ => by simp only [vecMul_vecMul, (residueMatrix_mul_inv_and_inv_mul a).1, vecMul_one], fun _ => by simp only [vecMul_vecMul, (residueMatrix_mul_inv_and_inv_mul a).2, vecMul_one]⟩
theorem IsMulVecEquivariant.ft {φ : ResidueVectorForm Om x k} (h : IsMulVecEquivariant φ) (s) : IsVecMulEquivariant (FT F x s φ) := fun g u hu y => by
  unfold FT
  rw [← finsum_comp_equiv (mvE hu) (f := fun ξ => _ * φ g ξ)]
  refine finsum_congr fun ξ => ?_
  rw [h g u hu, ← dotProduct_mulVec]; rfl
theorem IsVecMulEquivariant.ft {φ : ResidueVectorForm Om x k} (h : IsVecMulEquivariant φ) (s) : IsMulVecEquivariant (FT F x s φ) := fun g u hu y => by
  unfold FT
  rw [← finsum_comp_equiv (vmE hu)]
  refine finsum_congr fun ξ => ?_
  change residueAdditiveCharacter F x (_ * (y ⬝ᵥ (ξ ᵥ* rm x u))) * φ _ (ξ ᵥ* rm x u) = _
  rw [h g u hu, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
theorem residueVectorTransform_vecMul_residueMatrix_inv (ch : Lo.Chain) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {φ : ResidueVectorForm Om x k} (h : IsMulVecEquivariant φ) (h0 : ∀ g, φ g 0 = 0) (g) : ResidueVectorTransform F x φ g 0 = 0 ∧ ∀ u ∈ Kx _ x,
    ResidueVectorTransform F x φ g (Pi.single (Fin.last k) 1 ᵥ* rm x u⁻¹) = φ (g * Pi.mulSingle x (u * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1) := by
  have e : ∃ J, Lo.IsResidueFunctionTransform x.1 (F.pi x) (lc x φ g) J := ((ch K x.1 (F.pi x) Om _ k fr).1 _ ⟨fun _ => h0 _, fun g' u ξ => by
    simp only [lc, Pi.mulSingle_mul, ← mul_assoc]; rw [h _ _ ⟨u, rfl⟩, rm_map_eq_map_residue]⟩).exists
  simp only [ResidueVectorTransform, dif_pos e]
  obtain ⟨-, a, b⟩ := e.choose_spec
  refine ⟨a.1 _, fun u hu => ?_⟩
  obtain ⟨u', e'⟩ := id hu
  rw [← a.2 1 u', ← rm_map_eq_map_residue, e', one_mul, vecMul_vecMul, (residueMatrix_mul_inv_and_inv_mul hu).2, vecMul_one, b]; rfl
theorem eqP_JJ_of_eqM (ch : Lo.Chain) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {φ : ResidueVectorForm Om x k} (h : IsMulVecEquivariant φ) (h0 : ∀ g, φ g 0 = 0) : IsVecMulEquivariant (ResidueVectorTransform F x φ) := fun g u hu y => by
  by_cases hy : y = 0
  · rw [hy, zero_vecMul, (residueVectorTransform_vecMul_residueMatrix_inv ch fr h h0 _).1, (residueVectorTransform_vecMul_residueMatrix_inv ch fr h h0 _).1]
  · obtain ⟨u', hu', rfl⟩ := trans_row hy (Fin.last k)
    have := (residueVectorTransform_vecMul_residueMatrix_inv ch fr h h0 (g * Pi.mulSingle x u)).2 _ (mul_mem (inv_mem hu) hu')
    rw [_root_.mul_inv_rev, inv_inv, rm_mul_of_mem_Kx (inv_mem hu') hu, ← vecMul_vecMul] at this
    rw [this, (residueVectorTransform_vecMul_residueMatrix_inv ch fr h h0 _).2 _ hu', mul_assoc g, ← Pi.mulSingle_mul]; simp [mul_assoc]
def LastRowEvaluation (f : ResidueVectorForm Om x k) (g : Fam ka K (k + 1)) : Om := if ∀ j, (g x).val (Fin.last k) j ∈ x.1 then f g fun j => red x ((g x).val (Fin.last k) j) else 0
def InverseFirstColumnEvaluation (c : Lo.κ x.1) (f : ResidueVectorForm Om x k) (g : Fam ka K (k + 1)) : Om := if ∀ j, (g x)⁻¹.val j 0 ∈ x.1 then f g fun j => red x ((g x)⁻¹.val j 0) * c else 0
theorem row_mul {h c : GL (Fin k) K} {i} (a : ∀ j, h.val i j ∈ x.1) (b : Lo.Int x.1 c) : (∀ j, (h * c).val i j ∈ x.1) ∧
    (fun j => red x ((h * c).val i j)) = (fun j => red x (h.val i j)) ᵥ* rm x c :=
  ⟨fun j => by rw [Units.val_mul, mul_apply]; exact sum_mem fun l _ => mul_mem (a l) (b l j), funext fun j => red_dot a fun l => b l j⟩
theorem col_mul {h c : GL (Fin k) K} {i} (a : ∀ j, h⁻¹.val j i ∈ x.1) (b : Lo.Int x.1 c⁻¹) (r : Lo.κ x.1) : (∀ j, (h * c)⁻¹.val j i ∈ x.1) ∧
    (fun j => red x ((h * c)⁻¹.val j i) * r) = rm x c⁻¹ *ᵥ fun j => red x (h⁻¹.val j i) * r := by
  rw [_root_.mul_inv_rev]
  refine ⟨fun j => by rw [Units.val_mul, mul_apply]; exact sum_mem fun l _ => mul_mem (b j l) (a l), funext fun j => (congrArg (· * r) (red_dot (b j) a)).trans ?_⟩
  simp only [Finset.sum_mul, mul_assoc]; rfl
theorem wp_rk {f : ResidueVectorForm Om x k} (h : IsVecMulEquivariant f) (g) {u} (hu : u ∈ Kx _ x) : LastRowEvaluation f (g * Pi.mulSingle x u) = LastRowEvaluation f g := by
  simp only [LastRowEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same]
  by_cases e : ∀ j, (g x).val (Fin.last k) j ∈ x.1
  · have := row_mul e (mem_Kg_iff_integral_and_inv_integral.1 hu).1
    rw [if_pos e, if_pos this.1, this.2, h g u hu]
  · rw [if_neg e, if_neg fun e' => e (by simpa only [mul_inv_cancel_right] using (row_mul e' (mem_Kg_iff_integral_and_inv_integral.1 hu).2).1)]
theorem Wm_mul_mulSingle_of_mem_Kx {f : ResidueVectorForm Om x k} (h : IsMulVecEquivariant f) (c g) {u} (hu : u ∈ Kx _ x) : InverseFirstColumnEvaluation c f (g * Pi.mulSingle x u) = InverseFirstColumnEvaluation c f g := by
  simp only [InverseFirstColumnEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same]
  by_cases e : ∀ j, (g x)⁻¹.val j 0 ∈ x.1
  · have := col_mul e (mem_Kg_iff_integral_and_inv_integral.1 hu).2 c
    rw [if_pos e, if_pos this.1, this.2, h g u hu, mulVec_mulVec, (residueMatrix_mul_inv_and_inv_mul hu).1, one_mulVec]
  · rw [if_neg e, if_neg fun e' => e (by simpa only [mul_inv_cancel_right] using (col_mul (c := u⁻¹) e' (mem_Kg_iff_integral_and_inv_integral.1 hu).1 c).1)]
theorem up_row {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) (h : GL (Fin (k + 1)) K) (j) : (n * h).val (Fin.last k) j = h.val (Fin.last k) j := by
  simp [mul_apply, hn _ _ (Fin.le_last _)]
theorem up_col {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) (h : GL (Fin (k + 1)) K) (j) : (n * h)⁻¹.val j 0 = h⁻¹.val j 0 := by
  simp [mul_apply, up_inv hn _ _ (Fin.zero_le _), -coe_units_inv]
theorem hecke_power_sum_lastRowEvaluation (f : ResidueVectorForm Om x k) {g : Fam ka K (k + 1)} (hg : g x = 1) (l : List Om) : ∀ n (h : GL _ K), (∀ j, h.val (Fin.last k) j ∈ x.1) →
    OperatorProductCoeff (Lo.Zn x.1 (F.pi x)) l n (fun h => LastRowEvaluation f (g * Pi.mulSingle x h)) h = OperatorProductCoeff (ResidueVectorHeckeSum F x) l n f (g * Pi.mulSingle x h) fun j => red x (h.val (Fin.last k) j) := by
  induction l with
  | nil => intro n h e; unfold OperatorProductCoeff; split_ifs
           · simp [LastRowEvaluation, hg, e]
           · rfl
  | cons y l ih =>
    intro n h e; unfold OperatorProductCoeff
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (finsum_congr fun c => finsum_congr fun hc => ?_)
    have := row_mul e hc.1
    rw [ih _ _ this.1, this.2, Pi.mulSingle_mul, ← mul_assoc]; rfl
theorem Pw_Wm_eq_Pw_Rm (r) (f : ResidueVectorForm Om x k) {g : Fam ka K (k + 1)} (hg : g x = 1) (l : List Om) : ∀ n (h : GL _ K), (∀ j, h⁻¹.val j 0 ∈ x.1) →
    OperatorProductCoeff (InverseHeckeCosetSum x.1 (F.pi x)) l n (fun h => InverseFirstColumnEvaluation r f (g * Pi.mulSingle x h)) h = OperatorProductCoeff (ResidueFormHeckeOperator F x) l n f (g * Pi.mulSingle x h) fun j => red x (h⁻¹.val j 0) * r := by
  induction l with
  | nil => intro n h e; unfold OperatorProductCoeff; split_ifs
           · simp [InverseFirstColumnEvaluation, hg, e, -coe_units_inv]
           · rfl
  | cons y l ih =>
    intro n h e; unfold OperatorProductCoeff
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (finsum_congr fun c => finsum_congr fun hc => ?_)
    have := col_mul e hc.1 r
    rw [ih _ _ this.1, this.2, Pi.mulSingle_mul, ← mul_assoc]; rfl
theorem Pw_Rm_central_translate (f : ResidueVectorForm Om x k) {z : Fam ka K (k + 1)} (hz : ∀ g, z * g = g * z) (l : List Om) : ∀ n g,
    OperatorProductCoeff (ResidueFormHeckeOperator F x) l n (fun g => f (g * z)) g = OperatorProductCoeff (ResidueFormHeckeOperator F x) l n f (g * z) := by
  induction l with
  | nil => intro n h; unfold OperatorProductCoeff; split_ifs <;> rfl
  | cons y l ih =>
    intro n h; unfold OperatorProductCoeff
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun ξ => ?_)
    simp only [ResidueFormHeckeOperator, lc, ih, mul_assoc, hz]
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
