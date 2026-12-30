import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LocalHeckeStatements
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
section
open scoped Classical
open Polynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagLatticeOperators
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
set_option warn.classDefReducibility false
attribute [local instance] CommutingSubset.algI

variable (w) in
abbrev DeterminantGradedModule : Type := WithZero (Multiplicative ℤ) →₀ LatticeClassModule w 1

variable (w) in
def lift (f : Module.End ℚ (LatticeClassModule w 1)) : Module.End ℚ (DeterminantGradedModule w) := Finsupp.mapRange.linearMap f

variable (w) in
def OuterShift : Module.End ℚ (DeterminantGradedModule w) := Finsupp.lmapDomain (LatticeClassModule w 1) ℚ (· * WithZero.exp (-1))

theorem lift_single (f : Module.End ℚ (LatticeClassModule w 1)) (a : WithZero (Multiplicative ℤ)) (m : LatticeClassModule w 1) :
    lift w f (Finsupp.single a m) = Finsupp.single a (f m) := by
  simp [lift]

theorem outerShift_single (a : WithZero (Multiplicative ℤ)) (m : LatticeClassModule w 1) :
    OuterShift w (Finsupp.single a m) = Finsupp.single (a * WithZero.exp (-1)) m := by
  simp [OuterShift]

theorem lift_mul (f g : Module.End ℚ (LatticeClassModule w 1)) : lift w (f * g) = lift w f * lift w g :=
  Finsupp.mapRange.linearMap_comp f g

theorem lift_add (f g : Module.End ℚ (LatticeClassModule w 1)) : lift w (f + g) = lift w f + lift w g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext fun m => by
    simp [lift_single, Finsupp.single_add]

theorem lift_one : lift w 1 = 1 :=
  Finsupp.lhom_ext' fun a => LinearMap.ext fun m => by simp [lift_single]

theorem lift_zero : lift w 0 = 0 :=
  Finsupp.lhom_ext' fun a => LinearMap.ext fun m => by simp [lift_single]

theorem Gs_mul_lift_comm (f : Module.End ℚ (LatticeClassModule w 1)) : OuterShift w * lift w f = lift w f * OuterShift w :=
  Finsupp.lhom_ext' fun a => LinearMap.ext fun m => by
    simp [lift_single, outerShift_single]

variable (w) in
def cF : CommutingSubset ℚ (Module.End ℚ (DeterminantGradedModule w)) where
  s := Set.range (fun y : (cD w 1).A => lift w ((cD w 1).val y)) ∪ {OuterShift w}
  comm := by
    rintro a (⟨x, rfl⟩ | rfl) b (⟨y, rfl⟩ | rfl)
    · rw [← lift_mul, ← lift_mul, ← map_mul, ← map_mul, mul_comm]
    · exact (Gs_mul_lift_comm _).symm
    · exact Gs_mul_lift_comm _
    · rfl

variable (w) in
def phi : (cD w 1).A →+* (cF w).A where
  toFun y := (cF w).mkA (lift w ((cD w 1).val y)) (Algebra.subset_adjoin (Or.inl ⟨y, rfl⟩))
  map_one' := (cF w).val_inj (by
    show lift w ((cD w 1).val 1) = 1
    rw [map_one, lift_one])
  map_mul' x y := (cF w).val_inj (by
    show lift w ((cD w 1).val (x * y)) = lift w ((cD w 1).val x) * lift w ((cD w 1).val y)
    rw [map_mul, lift_mul])
  map_zero' := (cF w).val_inj (by
    show lift w ((cD w 1).val 0) = 0
    rw [map_zero, lift_zero])
  map_add' x y := (cF w).val_inj (by
    show lift w ((cD w 1).val (x + y)) = lift w ((cD w 1).val x) + lift w ((cD w 1).val y)
    rw [map_add, lift_add])

theorem val_phi (y : (cD w 1).A) : (cF w).val (phi w y) = lift w ((cD w 1).val y) := rfl

variable (w) in
def gA : (cF w).A := (cF w).mkA (OuterShift w) (Algebra.subset_adjoin (Or.inr rfl))
variable (w) in
def uP (b : ℕ) : (cF w).A := gA w ^ b * phi w (uD w 1 b)
variable (w) in
def fP : (cF w).A := gA w * phi w (fD w 1)
variable (w) in
def tP (j : ℕ) : (cF w).A := gA w ^ j * phi w (ReducedHeckeElement w 1 j)
variable (w) in
def sP (j : ℕ) : (cF w).A :=
  if j = 0 then tP w 0 else tP w j + ((qw w : ℕ) : (cF w).A) ^ (4 - j) * (phi w (fD w 1) * tP w (j - 1))

theorem tP1 : tP w 1 = uP w 1 + (((qw w : ℕ) : (cF w).A) ^ 1 + ((qw w : ℕ) : (cF w).A) ^ (1 + 1)) *
    (fP w * uP w 0) := by
  rw [tP, descended_hecke_one_eq]
  simp only [map_add, map_mul, map_pow, map_natCast, uP, fP]
  ring

theorem tP2 (b : ℕ) : tP w (b + 2) = uP w (b + 2) +
    (((qw w : ℕ) : (cF w).A) ^ (1 - b - 1) + ((qw w : ℕ) : (cF w).A) ^ (1 - b)) * (fP w * uP w (b + 1)) +
    (((qw w : ℕ) : (cF w).A) ^ (1 - b) * ((qw w : ℕ) : (cF w).A) ^ (1 - b)) * (fP w * fP w * uP w b) := by
  rw [tP, descended_hecke_add_two_eq]
  simp only [map_add, map_mul, map_pow, map_natCast, uP, fP]
  ring

theorem uP_big {b : ℕ} (hb : 1 < b) : uP w b = 0 := by
  rw [uP, uD_eq_zero_of_lt hb, map_zero, mul_zero]

theorem tP4 : tP w 4 = 0 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, tP, descended_hecke_add_two_eq, uD_eq_zero_of_lt (by omega), uD_eq_zero_of_lt (by omega), uD_eq_zero_of_lt (by omega)]
  simp

end FlagLatticeOperators
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagHeckePolynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
set_option warn.classDefReducibility false
attribute [local instance] CommutingSubset.algI

variable (w) in
def sQ (j : ℕ) : (cF w).A := if j ≤ 4 then sP w j else 0

theorem hp_key (x : (cF w).A) : (hpoly 4 (qw w) (sQ w)).eval x =
    (x - ((qw w : ℕ) : (cF w).A) ^ 3 * phi w (fD w 1)) * (hpoly 3 (qw w) (tP w)).eval x := by
  rw [eval_hpoly, eval_hpoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sQ, sP, tP4]
  norm_num
  ring

theorem aeval_sQ : MvPolynomial.aeval (sQ w) (Pres 4 (qw w)) = 0 := by
  have hu : ∀ b, 1 < b → uP w b = 0 := fun b hb => uP_big hb
  have v1 : ∀ lam : (cF w).A, (lam - ((qw w : ℕ) : (cF w).A) ^ 1) * (lam - ((qw w : ℕ) : (cF w).A) ^ (1 + 1)) = 0 →
      (hpoly 3 (qw w) (tP w)).eval (lam * fP w) = 0 :=
    fun lam h => vanish1 1 (qw w) (uP w) (tP w) (fP w) lam hu rfl tP1 tP2 h
  refine Pres_zero (by norm_num) _ _ (((qw w : ℕ) : (cF w).A) * fP w) ?_ ?_
  · rw [hp_key, v1 _ (by ring), mul_zero]
  · rw [hp_key, ← mul_assoc, v1 _ (by ring), mul_zero]

end FlagHeckePolynomial
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagLatticeDeterminant
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators FlagHeckePolynomial
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
set_option warn.classDefReducibility false
attribute [local instance] CommutingSubset.algI

variable (w) in
def dv (A : Set (Fin 3 → DefiniteUnitaryGroup.Ew E w)) : WithZero (Multiplicative ℤ) := Valued.v (hh w 3 A).val.det

theorem detValuation_lattice (h : GLw w 3) : dv w (lat w 3 h) = Valued.v h.val.det := by
  have hk := lat_inj (lattice_representative_lattice h)
  rw [dv, ← mul_inv_cancel_left h (hh w 3 (lat w 3 h)), Units.val_mul, Matrix.det_mul, map_mul, v_det_K hk, mul_one]

theorem dv_image_Lam_eq_valued_det_mul (g : GLw w 3) {b : ℕ} (hb : b ≤ 3) (S : Submodule (kw w) (Fin 3 → kw w))
    (hS : Module.finrank (kw w) S = 3 - b) :
    dv w ((g.val *ᵥ ·) '' Lam S) = Valued.v g.val.det * WithZero.exp (-(b : ℤ)) := by
  obtain ⟨δ, hδ, e⟩ := exists_mem_Tset_lat_eq_Lam hb S hS
  rw [← e, ← lat_mul, detValuation_lattice, Units.val_mul, Matrix.det_mul, map_mul, v_det_T hb hδ]

variable (w) in
def DetAndQuotientLineMap : LatticeClassModule w 3 →ₗ[ℚ] DeterminantGradedModule w := Finsupp.linearCombination ℚ fun p =>
  Finsupp.single (dv w p.2) (Finsupp.single (p.1, Fin.tail '' (Fin.tail '' p.2)) (1 : ℚ))

theorem detAndQuotientLineMap_single (p : Cls w 3) : DetAndQuotientLineMap w (Finsupp.single p 1) =
    Finsupp.single (dv w p.2) (Finsupp.single (p.1, Fin.tail '' (Fin.tail '' p.2)) 1) := by
  rw [DetAndQuotientLineMap, Finsupp.linearCombination_single, one_smul]

theorem Gs_pow_single (b : ℕ) (a : WithZero (Multiplicative ℤ)) (m : LatticeClassModule w 1) :
    (OuterShift w ^ b) (Finsupp.single a m) = Finsupp.single (a * WithZero.exp (-(b : ℤ))) m := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Module.End.mul_apply, outerShift_single, ih, mul_assoc, ← WithZero.exp_add]
    congr 3
    push_cast; ring

theorem Tb_eq_zero_of_three_lt {b : ℕ} (hb : 3 < b) (x : LatticeClassModule w 1) : ReducedHeckeOperator w 1 b x = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  simp only [ReducedHeckeOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    U_big (show 1 < c + 2 by omega), U_big (show 1 < c + 1 by omega), U_big (show 1 < c by omega),
    map_zero, smul_zero, add_zero]

theorem Rm_U_single_eq_Gs_pow_lift (g : GLw w 3) (c : WithZero (Multiplicative ℤ)) (b : ℕ) :
    DetAndQuotientLineMap w (U w 3 b (Finsupp.single (c, lat w 3 g) 1)) =
      (OuterShift w ^ b) (lift w (ReducedHeckeOperator w 1 b) (DetAndQuotientLineMap w (Finsupp.single (c, lat w 3 g) 1))) := by
  rcases le_or_gt b 3 with hb | hb
  · have e2 := two_step (n := 1) g c b
    rw [latticeClassProjection_single, latticeClassProjection_single] at e2
    rw [detAndQuotientLineMap_single, lift_single, Gs_pow_single, detValuation_lattice, ← e2, U_single hb, map_sum, map_sum, map_sum,
      Finsupp.single_finsetSum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [detAndQuotientLineMap_single, latticeClassProjection_single, latticeClassProjection_single, dv_image_Lam_eq_valued_det_mul g hb S (mem_subspacesOfDim_iff.1 hS)]
  · rw [U_big hb, map_zero, detAndQuotientLineMap_single, lift_single, Tb_eq_zero_of_three_lt hb, Finsupp.single_zero, map_zero]

theorem Rm_comp_Fm : DetAndQuotientLineMap w ∘ₗ UniformizerShift w 3 = lift w (UniformizerShift w 1) ∘ₗ DetAndQuotientLineMap w :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
    obtain ⟨c, A⟩ := p
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Fm_apply_single, detAndQuotientLineMap_single, lift_single])

end FlagLatticeDeterminant
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagQuotientOperator
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators FlagHeckePolynomial FlagLatticeDeterminant
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
set_option warn.classDefReducibility false
attribute [local instance] CommutingSubset.algI

variable (w) in
def FlagProjectionMap : (GLw w 4 ⧸ KOs w 4 →₀ ℤ) →ₗ[ℤ] DeterminantGradedModule w := ((DetAndQuotientLineMap w ∘ₗ LatticeClassProjection w 3).restrictScalars ℤ) ∘ₗ io w 4

variable (w) in
def key (x : GLw w 4 ⧸ KOs w 4) : WithZero (Multiplicative ℤ) × Cls w 1 :=
  (dv w (Fin.tail '' lat w 4 x.out), Valued.v x.out.val.det, Fin.tail '' (Fin.tail '' (Fin.tail '' lat w 4 x.out)))

theorem Qm_single_eq_single_single (x : GLw w 4 ⧸ KOs w 4) :
    FlagProjectionMap w (Finsupp.single x 1) = Finsupp.single (key w x).1 (Finsupp.single (key w x).2 1) := by
  simp only [FlagProjectionMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply, io, Finsupp.linearCombination_single,
    one_smul, latticeClassProjection_single, detAndQuotientLineMap_single, key]

theorem val_tP_eq_pow_mul_lift (j : ℕ) : (cF w).val (tP w j) = OuterShift w ^ j * lift w (ReducedHeckeOperator w 1 j) := by
  show (cF w).val (gA w) ^ j * lift w ((cD w 1).val (ReducedHeckeElement w 1 j)) = _
  rw [val_reducedHeckeElement]; rfl

theorem val_qw_pow_apply_eq_smul (k : ℕ) (y : DeterminantGradedModule w) :
    ((cF w).val (((qw w : ℕ) : (cF w).A) ^ k)) y = ((qw w : ℚ) ^ k) • y := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℚ]
  push_cast; rfl

theorem Qm_Hk_Tj_eq_sQ {j : ℕ} (hj : j ≤ 4) (X : GLw w 4 ⧸ KOs w 4 →₀ ℤ) :
    FlagProjectionMap w (CosetHeckeOperator (KOs w 4) (HeckeIndicator₂ w 4 j) X) = (cF w).val (sQ w j) (FlagProjectionMap w X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    simp only [FlagProjectionMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply, cosetToLattice_cosetHeckeOperator hj]
    simp only [io, Finsupp.linearCombination_single, one_smul]
    obtain ⟨h, hh'⟩ := tail_lat_ex (n := 3) x.out
    simp only [sQ, if_pos hj]
    match j with
    | 0 =>
      rw [latticeClassProjection_hecke_zero_single, latticeClassProjection_single, hh', Rm_U_single_eq_Gs_pow_lift]
      simp only [sP, ↓reduceIte, val_tP_eq_pow_mul_lift, Module.End.mul_apply]
    | b + 1 =>
      rw [line' x.out _ b, latticeClassProjection_single, hh', map_add, map_smul, ← LinearMap.comp_apply (DetAndQuotientLineMap w) (UniformizerShift w 3), Rm_comp_Fm,
        LinearMap.comp_apply, Rm_U_single_eq_Gs_pow_lift, Rm_U_single_eq_Gs_pow_lift]
      simp only [sP, if_neg (Nat.succ_ne_zero b), map_add, map_mul, LinearMap.add_apply, val_tP_eq_pow_mul_lift,
        Module.End.mul_apply, val_qw_pow_apply_eq_smul, Nat.add_sub_cancel, show 4 - (b + 1) = 3 - b by omega]
      rfl

theorem Qm_tU_eq_sQ (j : ℕ) (x : GLw w 4 ⧸ KOs w 4 →₀ ℤ) :
    (FlagProjectionMap w).toAddMonoidHom ((cU w 4).val (tU w 4 j) x) = (cF w).val (sQ w j) ((FlagProjectionMap w).toAddMonoidHom x) := by
  by_cases h : j ≤ 4
  · simp only [tU, if_pos h]; exact Qm_Hk_Tj_eq_sQ h x
  · simp only [tU, sQ, if_neg h, map_zero, LinearMap.zero_apply]

theorem Qm_aeval_tU_Pres_eq_zero (x : GLw w 4 ⧸ KOs w 4 →₀ ℤ) :
    FlagProjectionMap w ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w))) x) = 0 := by
  have := inter (cU w 4) (cF w) (FlagProjectionMap w).toAddMonoidHom (tU w 4) (sQ w) Qm_tU_eq_sQ (Pres 4 (qw w)) x
  rw [aeval_sQ, map_zero, LinearMap.zero_apply] at this
  exact this

end FlagQuotientOperator
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagDeterminantColumn
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators FlagLatticeDeterminant FlagQuotientOperator
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

variable (w) in
def evB (B : WithZero (Multiplicative ℤ) × Cls w 1 → Prop) : DeterminantGradedModule w →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun a => Finsupp.linearCombination ℚ fun p => if B (a, p) then (1 : ℚ) else 0

theorem ell (B : WithZero (Multiplicative ℤ) × Cls w 1 → Prop) (Z : GLw w 4 ⧸ KOs w 4 →₀ ℤ) :
    evB w B (FlagProjectionMap w Z) = ((∑ x ∈ Z.support, if B (key w x) then Z x else 0 : ℤ) : ℚ) := by
  have gen : ∀ Z : GLw w 4 ⧸ KOs w 4 →₀ ℤ, evB w B (FlagProjectionMap w Z) =
      Z.sum fun x c => (c : ℚ) * (if B (key w x) then 1 else 0) := fun Z => by
    induction Z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
    | single x c =>
      rw [Finsupp.sum_single_index (by simp),
        show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, map_zsmul, Qm_single_eq_single_single, evB, Finsupp.lsum_single, Finsupp.linearCombination_single, one_smul,
        ← Int.cast_smul_eq_zsmul ℚ c, smul_eq_mul]
  rw [gen, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem blk_zero (g : GLw w 4) (h : ∀ i : Fin 3, g.val i.succ 0 = 0) {v : Fin 3 → DefiniteUnitaryGroup.Ew E w}
    (hv : (blk g h).val *ᵥ v = 0) : v = 0 := by
  have := congrArg ((blk g h)⁻¹.val *ᵥ ·) hv
  simpa [Matrix.mulVec_mulVec] using this

theorem det_col (g : GLw w 4) (h : ∀ i : Fin 3, g.val i.succ 0 = 0) :
    g.val.det = g.val 0 0 * (blk g h).val.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h, blk_val]

theorem mem_lattice_iff_of_tail_eq_zero (g : GLw w 4) (h : ∀ i : Fin 3, g.val i.succ 0 = 0) {x : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : Fin.tail x = 0) :
    x ∈ lat w 4 g ↔ Valued.v (x 0) ≤ Valued.v (g.val 0 0) := by
  have h00 : g.val 0 0 ≠ 0 := fun e => by
    have := det_col g h; rw [e, zero_mul] at this
    exact (g.isUnit.map Matrix.detMonoidHom).ne_zero this
  rw [lat_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have ht : Fin.tail y = 0 := blk_zero g h (by rw [← tail_mulVec g h]; exact hx)
    have e : (g.val *ᵥ y) 0 = g.val 0 0 * y 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ]
      have h1 : y 1 = 0 := congrFun ht 0
      have h2 : y 2 = 0 := congrFun ht 1
      have h3 : y 3 = 0 := congrFun ht 2
      simp [h1, h2, h3]
    show Valued.v ((g.val *ᵥ y) 0) ≤ _
    rw [e, map_mul]
    exact mul_le_of_le_one_right' (hy 0)
  · intro hv
    refine ⟨Fin.cons (x 0 / g.val 0 0) 0, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, map_div₀]
        exact div_le_one_of_le₀ hv zero_le
      · simp
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_div_cancel₀ _ h00]
      · have := congrFun hx i
        simp only [Fin.tail, Pi.zero_apply] at this
        simp [mulVec, dotProduct, Fin.sum_univ_succ, h i, this]

end FlagDeterminantColumn
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing

def HeckeOrdinaryExactFibres : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') →
  (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ),
    (∀ j, j ≤ 4 → Finsupp.lmapDomain ℤ ℤ π ∘ₗ hkT w j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π) ∧
    Finsupp.lmapDomain ℤ ℤ π ∘ₗ Finsupp.lmapDomain ℤ ℤ φ = θ (MvPolynomial.X 5) ∘ₗ Finsupp.lmapDomain ℤ ℤ π ∧
    θ (MvPolynomial.X 0) = 1 ∧ θ (hlp (UnitarySimilitudeShimura.qw w)) = 0

def HeckeNonOrdinaryExactFibres : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α), W₁ ≤ W₂ → Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ ≤ 1 →
  3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ →
  (∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W₁ W₂ δ δ') →
  ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ),
    (∀ j, j ≤ 4 → Finsupp.lmapDomain ℤ ℤ π ∘ₗ hkT w j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π) ∧
    θ (MvPolynomial.X 0) = 1 ∧ θ (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) = 0

namespace DescendedOperator
variable {X α : Type} (π : X → α)

def descendOp (T : Module.End ℤ (X →₀ ℤ)) : Module.End ℤ (α →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun a =>
    if h : ∃ x, π x = a then Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single h.choose 1)) else 0

variable {π}

theorem descendOp_single (T : Module.End ℤ (X →₀ ℤ))
    (hT : ∀ x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single x' 1))) (x : X) :
    descendOp π T (Finsupp.single (π x) 1) = Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single x 1)) := by
  have h : ∃ x', π x' = π x := ⟨x, rfl⟩
  rw [descendOp, Finsupp.linearCombination_single, one_smul, dif_pos h]
  exact hT _ _ h.choose_spec

theorem descendOp_off (T : Module.End ℤ (X →₀ ℤ)) {a : α} (ha : a ∉ Set.range π) :
    descendOp π T (Finsupp.single a 1) = 0 := by
  rw [descendOp, Finsupp.linearCombination_single, one_smul, dif_neg fun ⟨x, hx⟩ => ha ⟨x, hx⟩]

theorem descendOp_comp (T : Module.End ℤ (X →₀ ℤ))
    (hT : ∀ x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (T (Finsupp.single x' 1))) :
    descendOp π T ∘ₗ Finsupp.lmapDomain ℤ ℤ π = Finsupp.lmapDomain ℤ ℤ π ∘ₗ T := by
  refine Finsupp.lhom_ext fun x b => ?_
  rw [← Finsupp.smul_single_one]
  simp only [LinearMap.comp_apply, LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [← Finsupp.lmapDomain_apply ℤ ℤ π, descendOp_single T hT]


variable (π) in
def descendedOperatorFamily (T : ℕ → Module.End ℤ (X →₀ ℤ)) (j : ℕ) : Module.End ℤ (α →₀ ℤ) := if j = 0 then 1 else descendOp π (T j)

theorem descendedOperatorFamily_comp_lmapDomain (T : ℕ → Module.End ℤ (X →₀ ℤ)) (h0 : T 0 = 1)
    (hf : ∀ j x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x' 1))) (j : ℕ) :
    descendedOperatorFamily π T j ∘ₗ Finsupp.lmapDomain ℤ ℤ π = Finsupp.lmapDomain ℤ ℤ π ∘ₗ T j := by
  by_cases hj : j = 0
  · subst hj; rw [descendedOperatorFamily, if_pos rfl, h0]; rfl
  · rw [descendedOperatorFamily, if_neg hj]; exact descendOp_comp _ (hf j)

theorem descendedOperatorFamily_comm (T : ℕ → Module.End ℤ (X →₀ ℤ)) (h0 : T 0 = 1)
    (hf : ∀ j x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x' 1)))
    (hc : ∀ i j x, Finsupp.lmapDomain ℤ ℤ π (T i (T j (Finsupp.single x 1))) =
      Finsupp.lmapDomain ℤ ℤ π (T j (T i (Finsupp.single x 1)))) (i j : ℕ) :
    descendedOperatorFamily π T i * descendedOperatorFamily π T j = descendedOperatorFamily π T j * descendedOperatorFamily π T i := by
  by_cases hi : i = 0
  · subst hi; rw [show descendedOperatorFamily π T 0 = 1 from if_pos rfl, one_mul, mul_one]
  by_cases hj : j = 0
  · subst hj; rw [show descendedOperatorFamily π T 0 = 1 from if_pos rfl, one_mul, mul_one]
  refine Finsupp.lhom_ext fun a b => ?_
  rw [← Finsupp.smul_single_one]
  simp only [LinearMap.map_smul]
  congr 1
  by_cases ha : a ∈ Set.range π
  · obtain ⟨x, rfl⟩ := ha
    have e : ∀ k, descendedOperatorFamily π T k (Finsupp.single (π x) 1) = Finsupp.lmapDomain ℤ ℤ π (T k (Finsupp.single x 1)) :=
      fun k => by
        have := LinearMap.congr_fun (descendedOperatorFamily_comp_lmapDomain T h0 hf k) (Finsupp.single x 1)
        simpa [Finsupp.mapDomain_single] using this
    have e2 : ∀ k y, descendedOperatorFamily π T k (Finsupp.lmapDomain ℤ ℤ π y) = Finsupp.lmapDomain ℤ ℤ π (T k y) :=
      fun k y => LinearMap.congr_fun (descendedOperatorFamily_comp_lmapDomain T h0 hf k) y
    simp only [Module.End.mul_apply, e, e2, hc]
  · simp only [Module.End.mul_apply, descendedOperatorFamily, if_neg hi, if_neg hj, descendOp_off _ ha, map_zero]

end DescendedOperator
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckePolynomialEvalZero
open DescendedOperator
variable {X α : Type}

def VanishesOnDescendedFamilies (π : X → α) (T : ℕ → Module.End ℤ (X →₀ ℤ)) (Q : MvPolynomial ℕ ℤ) : Prop :=
  ∀ (c : UnitarySimilitudeShimura.CC.CommutingSubset ℤ (Module.End ℤ (α →₀ ℤ))) (τ : ℕ → c.A),
    (∀ j y, Finsupp.lmapDomain ℤ ℤ π (T j y) = c.val (τ j) (Finsupp.lmapDomain ℤ ℤ π y)) →
    ∀ x, c.val (MvPolynomial.aeval τ Q) (Finsupp.lmapDomain ℤ ℤ π (Finsupp.single x 1)) = 0

def evZero (Q : MvPolynomial ℕ ℤ) : ℤ := MvPolynomial.eval (fun j => if j = 0 then (1 : ℤ) else 0) Q

theorem genTheta (π : X → α) (T : ℕ → Module.End ℤ (X →₀ ℤ)) (h0 : T 0 = 1)
    (hf : ∀ j x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (T j (Finsupp.single x' 1)))
    (hc : ∀ i j x, Finsupp.lmapDomain ℤ ℤ π (T i (T j (Finsupp.single x 1))) =
      Finsupp.lmapDomain ℤ ℤ π (T j (T i (Finsupp.single x 1))))
    (Q : MvPolynomial ℕ ℤ) (hQ : evZero Q = 0) (hv : VanishesOnDescendedFamilies π T Q) :
    ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ),
      (∀ j, Finsupp.lmapDomain ℤ ℤ π ∘ₗ T j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π) ∧
      θ (MvPolynomial.X 0) = 1 ∧ θ Q = 0 := by
  let c : UnitarySimilitudeShimura.CC.CommutingSubset ℤ (Module.End ℤ (α →₀ ℤ)) :=
    { s := Set.range (descendedOperatorFamily π T)
      comm := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact descendedOperatorFamily_comm T h0 hf hc i j }
  let τ : ℕ → c.A := fun j => c.mkA (descendedOperatorFamily π T j) (Algebra.subset_adjoin ⟨j, rfl⟩)
  let θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ) := c.val.toIntAlgHom.comp (MvPolynomial.aeval τ)
  have hX : ∀ j, θ (MvPolynomial.X j) = descendedOperatorFamily π T j := fun j => by
    simp only [θ, AlgHom.comp_apply, MvPolynomial.aeval_X, RingHom.toIntAlgHom_apply]; rfl
  have hint : ∀ j y, Finsupp.lmapDomain ℤ ℤ π (T j y) = c.val (τ j) (Finsupp.lmapDomain ℤ ℤ π y) :=
    fun j y => (LinearMap.congr_fun (descendedOperatorFamily_comp_lmapDomain T h0 hf j) y).symm
  have hoff : ∀ a, a ∉ Set.range π → ∀ P : MvPolynomial ℕ ℤ, θ P (Finsupp.single a 1) = evZero P • Finsupp.single a 1 := by
    intro a ha P
    induction P using MvPolynomial.induction_on with
    | C r => simp [θ, evZero]
    | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr, evZero, add_smul]
    | mul_X p j hp =>
      rw [map_mul, Module.End.mul_apply, hX]
      by_cases hj : j = 0
      · subst hj; simp [descendedOperatorFamily, hp, evZero]
      · simp [descendedOperatorFamily, hj, descendOp_off _ ha, evZero]
  refine ⟨θ, fun j => ?_, by rw [hX]; rfl, ?_⟩
  · rw [hX]; exact (descendedOperatorFamily_comp_lmapDomain T h0 hf j).symm
  · refine Finsupp.lhom_ext fun a b => ?_
    rw [← Finsupp.smul_single_one, LinearMap.map_smul, LinearMap.zero_apply]
    by_cases ha : a ∈ Set.range π
    · obtain ⟨x, rfl⟩ := ha
      have := hv c τ hint x
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this
      rw [show θ Q = c.val (MvPolynomial.aeval τ Q) from rfl, this, smul_zero]
    · rw [hoff a ha, hQ, zero_smul, smul_zero]

end HeckePolynomialEvalZero
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeEvalZeroVanishing
open HeckePolynomialEvalZero

variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)

theorem heckeOperator_zero_eq_one : hkT w 0 = 1 := by
  refine Finsupp.lhom_ext fun x b => ?_
  rw [← Finsupp.smul_single_one, LinearMap.map_smul, Module.End.one_apply]
  congr 1
  ext z
  rw [hkT, UnitarySimilitudeShimura.D.heckeIndicator_zero_eq_heckeAlgebraUnit, UnitarySimilitudeShimura.CC.Hk_single_one_apply UnitarySimilitudeShimura.D.heckeFunction_heckeAlgebraUnit, UnitarySimilitudeShimura.D.heckeAlgebraUnit, Finsupp.single_apply]
  rw [← UnitarySimilitudeShimura.CC.mk_eq_iff, QuotientGroup.out_eq', QuotientGroup.out_eq']
  split_ifs <;> simp_all

theorem evZero_hlp_eq_zero (q : ℕ) : evZero (hlp q) = 0 := by
  simp [evZero, hlp, hev, hod, satakeElementarySymmetric]

theorem evZero_pres (q : ℕ) : evZero (UnitarySimilitudeShimura.CC.Pres 4 q) = 0 := by
  rw [evZero, ← MvPolynomial.coe_aeval_eq_eval]
  refine UnitarySimilitudeShimura.CC.Pres_zero (by norm_num) q _ 0 ?_ ?_ <;>
    simp [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, Polynomial.eval_monomial]

end HeckeEvalZeroVanishing
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace OrdinaryNonOrdinaryFamilies
open HeckePolynomialEvalZero HeckeEvalZeroVanishing

section
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)
def ordinaryHeckeFamily (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w) (j : ℕ) : Module.End ℤ (CosetFreeModule w) :=
  if j ≤ 4 then hkT w j else if j = 5 then Finsupp.lmapDomain ℤ ℤ φ else 0
def truncatedHeckeFamily (j : ℕ) : Module.End ℤ (CosetFreeModule w) := if j ≤ 4 then hkT w j else 0
end

def HeckeDescendsAlongInvariants : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α), W₁ ≤ W₂ → (∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') →
  ∀ j, j ≤ 4 → ∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' →
    Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single (δ : LocalGL4 w ⧸ KLf w) 1)) =
      Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single (δ' : LocalGL4 w ⧸ KLf w) 1))

def FlatInv : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (δ δ' ε ε' : LocalGL4 w), SameInv W W δ δ' → IsFLat W δ ε → IsFLat W δ' ε' → SameInv W W ε ε'

def FrobeniusCommutesWithHecke : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∀ j, j ≤ 4 → ∀ x, Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single (φ x) 1)) =
    Finsupp.lmapDomain ℤ ℤ π (Finsupp.lmapDomain ℤ ℤ φ (hkT w j (Finsupp.single x 1)))

def OrdinaryHeckeProductVanishing : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') →
  (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) → VanishesOnDescendedFamilies π (ordinaryHeckeFamily w φ) (hlp (UnitarySimilitudeShimura.qw w))

def HeckeResultantVanishing : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α), W₁ ≤ W₂ → Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ ≤ 1 →
  3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ →
  (∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W₁ W₂ δ δ') →
  VanishesOnDescendedFamilies π (truncatedHeckeFamily w) (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w))

end OrdinaryNonOrdinaryFamilies
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace AdaptedLatticeSplitting

section split
variable {O K P Q : Type} [CommRing O] [AddCommGroup K] [AddCommGroup P] [AddCommGroup Q]
  [Module O K] [Module O P] [Module O Q]

theorem split_eq [Module.Projective O Q] (f : P →ₗ[O] Q) (hf : Function.Surjective f) (i : K →ₗ[O] P)
    (hi : Function.Injective i) (hk : ∀ x, f x = 0 ↔ x ∈ Set.range i) :
    ∃ e : (K × Q) ≃ₗ[O] P, (∀ k, e (k, 0) = i k) ∧ ∀ z, f (e z) = z.2 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hs' : ∀ q, f (s q) = q := fun q => LinearMap.congr_fun hs q
  have hb : Function.Bijective (i.coprod s) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨k, q⟩ h
      have h0 : i k + s q = 0 := by simpa using h
      have hfk : f (i k) = 0 := (hk _).2 ⟨k, rfl⟩
      have hq : q = 0 := by
        have := congrArg f h0
        rwa [map_add, hfk, hs', map_zero, zero_add] at this
      subst hq
      have : i k = 0 := by simpa using h0
      have hk0 : k = 0 := hi (by rw [this, map_zero])
      rw [hk0]; rfl
    · intro x
      obtain ⟨k, hk'⟩ := (hk (x - s (f x))).1 (by rw [map_sub, hs', sub_self])
      exact ⟨(k, f x), by simp [hk']⟩
  refine ⟨LinearEquiv.ofBijective _ hb, fun k => by simp, fun z => ?_⟩
  obtain ⟨k, q⟩ := z
  have hfk : f (i k) = 0 := (hk _).2 ⟨k, rfl⟩
  simp [hfk, hs']

variable {P' : Type} [AddCommGroup P'] [Module O P']

theorem step [Module.Projective O Q] (f : P →ₗ[O] Q) (f' : P' →ₗ[O] Q) (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (i : K →ₗ[O] P) (i' : K →ₗ[O] P') (hi : Function.Injective i)
    (hi' : Function.Injective i') (hk : ∀ x, f x = 0 ↔ x ∈ Set.range i) (hk' : ∀ x, f' x = 0 ↔ x ∈ Set.range i') :
    ∃ φ : P ≃ₗ[O] P', (∀ x, f' (φ x) = f x) ∧ ∀ k, φ (i k) = i' k := by
  obtain ⟨e, h1, h2⟩ := split_eq f hf i hi hk
  obtain ⟨e', h1', h2'⟩ := split_eq f' hf' i' hi' hk'
  refine ⟨e.symm ≪≫ₗ e', fun x => ?_, fun k => ?_⟩
  · rw [LinearEquiv.trans_apply, h2', ← h2, LinearEquiv.apply_symm_apply]
  · rw [LinearEquiv.trans_apply, ← h1, LinearEquiv.symm_apply_apply, h1']
end split

section adapted
variable {O E V : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

theorem isTorsionFree_of_fractionField_module (O E U : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] [AddCommGroup U]
    [Module E U] [Module O U] [IsScalarTower O E U] : Module.IsTorsionFree O U := by
  refine ⟨fun r hr x y h => ?_⟩
  have h0 : algebraMap O E r ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hr.ne_zero
  have h' : (algebraMap O E r) • x = (algebraMap O E r) • y := by
    simpa only [algebraMap_smul] using h
  exact smul_right_injective U h0 h'

def HasTorsionQuotient (Λ : Submodule O V) : Prop := ∀ v : V, ∃ c : O, c ≠ 0 ∧ c • v ∈ Λ

theorem comm_of {Λ Λ' : Submodule O V} (hf : Λ.FG) (hs : HasTorsionQuotient Λ') : ∃ c : O, c ≠ 0 ∧ ∀ x ∈ Λ, c • x ∈ Λ' := by
  refine Submodule.fg_induction (motive := fun L _ => ∃ c : O, c ≠ 0 ∧ ∀ x ∈ L, c • x ∈ Λ') (fun x => ?_) ?_ Λ hf
  · obtain ⟨c, h0, hc⟩ := hs x
    refine ⟨c, h0, fun y hy => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_comm]; exact Λ'.smul_mem a hc
  · rintro L₁ L₂ _ _ ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩
    refine ⟨c₁ * c₂, mul_ne_zero h₁ h₂, fun y hy => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [smul_add]
    refine Λ'.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact Λ'.smul_mem _ (e₁ a ha)
    · rw [mul_smul]; exact Λ'.smul_mem _ (e₂ b hb)

theorem fg_le {Λ S : Submodule O V} (hf : Λ.FG) (h : S ≤ Λ) : S.FG := by
  have : Module.Finite O Λ := Module.Finite.iff_fg.2 hf
  have := (IsNoetherian.noetherian (S.comap Λ.subtype)).map Λ.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 h] at this

def nnImg (W₁ W₂ : Submodule E V) (Λ : Submodule O V) : Submodule O (V ⧸ W₁) :=
  (Λ ⊓ W₂.restrictScalars O).map (W₁.mkQ.restrictScalars O)

theorem nn_fg (W₁ W₂ : Submodule E V) {Λ : Submodule O V} (hf : Λ.FG) : (nnImg W₁ W₂ Λ).FG :=
  (fg_le hf inf_le_left).map _

theorem nn_le (W₁ W₂ : Submodule E V) {Λ Λ' : Submodule O V} (hf' : Λ'.FG) {c : O} (h0 : c ≠ 0)
    (hc : ∀ x ∈ Λ, c • x ∈ Λ') :
    Module.finrank O (nnImg W₁ W₂ Λ) ≤ Module.finrank O (nnImg W₁ W₂ Λ') := by
  have := isTorsionFree_of_fractionField_module O E (V ⧸ W₁)
  have : Module.Finite O (nnImg W₁ W₂ Λ') := Module.Finite.iff_fg.2 (nn_fg W₁ W₂ hf')
  let m : nnImg W₁ W₂ Λ →ₗ[O] nnImg W₁ W₂ Λ' := ((c • LinearMap.id) ∘ₗ (nnImg W₁ W₂ Λ).subtype).codRestrict _ (by
    rintro ⟨_, x, ⟨hx, hw⟩, rfl⟩
    refine ⟨c • x, ⟨hc x hx, ?_⟩, ?_⟩
    · exact (W₂.restrictScalars O).smul_mem c hw
    · simp)
  refine LinearMap.finrank_le_finrank_of_injective (f := m) fun a b h => ?_
  have h' : c • (a : V ⧸ W₁) = c • (b : V ⧸ W₁) := congrArg Subtype.val h
  exact Subtype.ext (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero h0) h')

theorem nn_equiv (W₁ W₂ : Submodule E V) {Λ Λ' : Submodule O V} (hf : Λ.FG) (hf' : Λ'.FG) (hs : HasTorsionQuotient Λ)
    (hs' : HasTorsionQuotient Λ') : Nonempty (nnImg W₁ W₂ Λ ≃ₗ[O] nnImg W₁ W₂ Λ') := by
  have := isTorsionFree_of_fractionField_module O E (V ⧸ W₁)
  have : Module.Finite O (nnImg W₁ W₂ Λ) := Module.Finite.iff_fg.2 (nn_fg W₁ W₂ hf)
  have : Module.Finite O (nnImg W₁ W₂ Λ') := Module.Finite.iff_fg.2 (nn_fg W₁ W₂ hf')
  have : Module.Free O (nnImg W₁ W₂ Λ) := Module.free_of_finite_type_torsion_free'
  have : Module.Free O (nnImg W₁ W₂ Λ') := Module.free_of_finite_type_torsion_free'
  obtain ⟨c, h0, hc⟩ := comm_of hf hs'
  obtain ⟨c', h0', hc'⟩ := comm_of hf' hs
  exact ⟨LinearEquiv.ofFinrankEq _ _ (le_antisymm (nn_le W₁ W₂ hf' h0 hc) (nn_le W₁ W₂ hf h0' hc'))⟩

theorem trace_equiv {W₁ W₂ : Submodule E V} (h12 : W₁ ≤ W₂) {Λ Λ' : Submodule O V} (hf : Λ.FG) (hf' : Λ'.FG)
    (hs : HasTorsionQuotient Λ) (hs' : HasTorsionQuotient Λ') (h1 : ∀ x ∈ W₁, x ∈ Λ ↔ x ∈ Λ') :
    ∃ ψ : ↥(Λ ⊓ W₂.restrictScalars O) ≃ₗ[O] ↥(Λ' ⊓ W₂.restrictScalars O),
      ∀ x : ↥(Λ ⊓ W₂.restrictScalars O), (x : V) ∈ W₁ → (ψ x : V) = x := by
  obtain ⟨e⟩ := nn_equiv W₁ W₂ hf hf' hs hs'
  have := isTorsionFree_of_fractionField_module O E (V ⧸ W₁)
  have : Module.Finite O (nnImg W₁ W₂ Λ) := Module.Finite.iff_fg.2 (nn_fg W₁ W₂ hf)
  have : Module.Free O (nnImg W₁ W₂ Λ) := Module.free_of_finite_type_torsion_free'
  have hA : Λ ⊓ W₁.restrictScalars O ≤ Λ ⊓ W₂.restrictScalars O := inf_le_inf_left _ h12
  have hA' : Λ ⊓ W₁.restrictScalars O ≤ Λ' ⊓ W₂.restrictScalars O :=
    fun x hx => ⟨(h1 x hx.2).1 hx.1, h12 hx.2⟩
  let f : ↥(Λ ⊓ W₂.restrictScalars O) →ₗ[O] nnImg W₁ W₂ Λ :=
    (W₁.mkQ.restrictScalars O).submoduleMap _
  let f' : ↥(Λ' ⊓ W₂.restrictScalars O) →ₗ[O] nnImg W₁ W₂ Λ :=
    e.symm.toLinearMap ∘ₗ (W₁.mkQ.restrictScalars O).submoduleMap _
  have hv : ∀ x, ((W₁.mkQ.restrictScalars O).submoduleMap (Λ' ⊓ W₂.restrictScalars O) x : V ⧸ W₁) = W₁.mkQ x := fun _ => rfl
  have hsur : ∀ L : Submodule O V, Function.Surjective
      ((W₁.mkQ.restrictScalars O).submoduleMap L) := by
    rintro L ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ∀ x, f x = 0 ↔ x ∈ Set.range (Submodule.inclusion hA) := fun x => by
    constructor
    · intro h
      have h0 : W₁.mkQ (x : V) = 0 := congrArg Subtype.val h
      exact ⟨⟨x, x.2.1, by simpa using h0⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero W₁).2 k.2.2)
  have hk' : ∀ x, f' x = 0 ↔ x ∈ Set.range (Submodule.inclusion hA') := fun x => by
    constructor
    · intro h
      have h1' : (W₁.mkQ.restrictScalars O).submoduleMap _ x = 0 := e.symm.map_eq_zero_iff.1 h
      have h0 : W₁.mkQ (x : V) = 0 := congrArg Subtype.val h1'
      have hx : (x : V) ∈ W₁ := by simpa using h0
      exact ⟨⟨x, (h1 _ hx).2 x.2.1, hx⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      have h0 : (W₁.mkQ.restrictScalars O).submoduleMap (Λ' ⊓ W₂.restrictScalars O) (Submodule.inclusion hA' k) = 0 :=
        Subtype.ext ((Submodule.Quotient.mk_eq_zero W₁).2 k.2.2)
      exact e.symm.map_eq_zero_iff.2 h0
  obtain ⟨ψ, -, hψ⟩ := step f f' (hsur _) (e.symm.surjective.comp (hsur _))
    (Submodule.inclusion hA) (Submodule.inclusion hA') (Submodule.inclusion_injective _)
    (Submodule.inclusion_injective _) hk hk'
  refine ⟨ψ, fun x hx => ?_⟩
  exact congrArg Subtype.val (hψ ⟨x, x.2.1, hx⟩)

theorem adapted {W₁ W₂ : Submodule E V} (h12 : W₁ ≤ W₂) {Λ Λ' : Submodule O V} (hf : Λ.FG) (hf' : Λ'.FG)
    (hs : HasTorsionQuotient Λ) (hs' : HasTorsionQuotient Λ') (h1 : ∀ x ∈ W₁, x ∈ Λ ↔ x ∈ Λ') {t : E} (ht : t ≠ 0)
    (h2 : ∀ x ∈ Λ', ∃ y ∈ Λ, x - t • y ∈ W₂) (h3 : ∀ y ∈ Λ, ∃ x ∈ Λ', x - t • y ∈ W₂) :
    ∃ φ : Λ ≃ₗ[O] Λ', (∀ x : Λ, (x : V) ∈ W₁ → (φ x : V) = x) ∧ ∀ x : Λ, (φ x : V) - t • (x : V) ∈ W₂ := by
  obtain ⟨ψ, hψ⟩ := trace_equiv h12 hf hf' hs hs' h1
  have := isTorsionFree_of_fractionField_module O E (V ⧸ W₂)
  let Q : Submodule O (V ⧸ W₂) := Λ.map (W₂.mkQ.restrictScalars O)
  have : Module.Finite O Q := Module.Finite.iff_fg.2 (hf.map _)
  have : Module.Free O Q := Module.free_of_finite_type_torsion_free'
  have hm : ∀ x y : V, x - t • y ∈ W₂ → t⁻¹ • W₂.mkQ x = W₂.mkQ y := fun x y h => by
    have e : W₂.mkQ x = t • W₂.mkQ y := by
      rw [← map_smul]; exact (Submodule.Quotient.eq _).2 h
    rw [e, smul_smul, inv_mul_cancel₀ ht, one_smul]
  let f : Λ →ₗ[O] Q := (W₂.mkQ.restrictScalars O).submoduleMap Λ
  have hq : ∀ x : Λ', ((t⁻¹ • W₂.mkQ).restrictScalars O ∘ₗ Λ'.subtype) x ∈ Q := fun x => by
    obtain ⟨y, hy, e⟩ := h2 x x.2
    exact ⟨y, hy, (hm _ _ e).symm⟩
  let f' : Λ' →ₗ[O] Q := LinearMap.codRestrict Q _ hq
  have hfv : ∀ x : Λ, (f x : V ⧸ W₂) = W₂.mkQ x := fun _ => rfl
  have hfv' : ∀ x : Λ', (f' x : V ⧸ W₂) = t⁻¹ • W₂.mkQ x := fun _ => rfl
  have hsur : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hsur' : Function.Surjective f' := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := h3 y hy
    exact ⟨⟨x, hx⟩, Subtype.ext (hm _ _ e)⟩
  have hz : ∀ x : V, W₂.mkQ x = 0 ↔ x ∈ W₂ := fun x => by simp
  have hz' : ∀ x : V, t⁻¹ • W₂.mkQ x = 0 ↔ x ∈ W₂ := fun x => by
    rw [smul_eq_zero_iff_right (inv_ne_zero ht), hz]
  let i : ↥(Λ ⊓ W₂.restrictScalars O) →ₗ[O] Λ := Submodule.inclusion inf_le_left
  let i' : ↥(Λ ⊓ W₂.restrictScalars O) →ₗ[O] Λ' := Submodule.inclusion inf_le_left ∘ₗ ψ.toLinearMap
  have hi : Function.Injective i := Submodule.inclusion_injective _
  have hi' : Function.Injective i' := fun a b h => by
    have e : ((i' a : Λ') : V) = i' b := congrArg Subtype.val h
    exact ψ.injective (Subtype.ext e)
  have hk : ∀ x, f x = 0 ↔ x ∈ Set.range i := fun x => by
    rw [← Subtype.coe_inj, hfv]
    simp only [ZeroMemClass.coe_zero, hz]
    constructor
    · exact fun h => ⟨⟨x, x.2, h⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact k.2.2
  have hk' : ∀ x, f' x = 0 ↔ x ∈ Set.range i' := fun x => by
    rw [← Subtype.coe_inj, hfv']
    simp only [ZeroMemClass.coe_zero, hz']
    constructor
    · exact fun h => ⟨ψ.symm ⟨x, x.2, h⟩, by simp [i']; rfl⟩
    · rintro ⟨k, rfl⟩; exact (ψ k).2.2
  obtain ⟨φ, h4, h5⟩ := step f f' hsur hsur' i i' hi hi' hk hk'
  refine ⟨φ, fun x hx => ?_, fun x => ?_⟩
  · have e := congrArg Subtype.val (h5 ⟨x, x.2, h12 hx⟩)
    exact e.trans (hψ ⟨x, x.2, h12 hx⟩ hx)
  · have e : t⁻¹ • W₂.mkQ (φ x : V) = W₂.mkQ x := congrArg Subtype.val (h4 x)
    have e' : W₂.mkQ (φ x : V) = W₂.mkQ (t • (x : V)) := by
      rw [map_smul, ← e, smul_smul, mul_inv_cancel₀ ht, one_smul]
    exact (Submodule.Quotient.eq _).1 e'
end adapted

end AdaptedLatticeSplitting
end MiddleDegreeVanishing
end
end
section
open scoped Classical Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace LatticeDeterminantValuation
open AdaptedLatticeSplitting UnitarySimilitudeShimura.CC

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

def evInt (δ : LocalGL4 w) : (Fin 4 → LocalIntegerRing w) →ₗ[LocalIntegerRing w] VLf w :=
  (δ.val.mulVecLin.restrictScalars (LocalIntegerRing w)) ∘ₗ (Algebra.linearMap (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w)).compLeft (Fin 4)

def latticeSubmodule (δ : LocalGL4 w) : Submodule (LocalIntegerRing w) (VLf w) := LinearMap.range (evInt δ)

theorem mem_latticeSubmodule {δ : LocalGL4 w} {x : VLf w} : x ∈ latticeSubmodule δ ↔ x ∈ UnitarySimilitudeShimura.lat w 4 δ := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun i => (y i : DefiniteUnitaryGroup.Ew E w), fun i => mem_adicCompletionIntegers_iff_valuation_le_one.1 (y i).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => ⟨y i, mem_adicCompletionIntegers_iff_valuation_le_one.2 (hy i)⟩, rfl⟩

theorem latticeSubmodule_fg (δ : LocalGL4 w) : (latticeSubmodule δ).FG := by
  rw [latticeSubmodule, LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _

theorem mv_inv (δ : LocalGL4 w) (v : VLf w) : δ.val *ᵥ ((δ⁻¹).val *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem isTorsionSpanning_lattice (δ : LocalGL4 w) : HasTorsionQuotient (latticeSubmodule δ) := fun v => by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (LocalIntegerRing w)) ((δ⁻¹).val *ᵥ v)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, mem_latticeSubmodule.2 ⟨(b : LocalIntegerRing w) • ((δ⁻¹).val *ᵥ v), fun i => ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := hb i
    rw [Pi.smul_apply, ← hr]; exact mem_adicCompletionIntegers_iff_valuation_le_one.1 r.2
  · rw [Matrix.mulVec_smul, mv_inv]

theorem cancel {c : LocalIntegerRing w} (h0 : c ≠ 0) {u u' : VLf w} (e : c • u = c • u') : u = u' := by
  have := isTorsionFree_of_fractionField_module (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w) (VLf w)
  exact Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero h0) e

theorem mem_of_smul (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {c : LocalIntegerRing w} (h0 : c ≠ 0) {u : VLf w} (h : c • u ∈ W) : u ∈ W := by
  have h' : (algebraMap (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w) c) • u ∈ W := by rwa [algebraMap_smul]
  refine (W.smul_mem_iff ?_).1 h'
  rwa [Ne, IsFractionRing.to_map_eq_zero_iff]

theorem mat_of (δ : LocalGL4 w) (f : latticeSubmodule δ →ₗ[LocalIntegerRing w] VLf w) :
    ∃ G : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E w), ∀ x : latticeSubmodule δ, G *ᵥ (x : VLf w) = f x := by
  let h : (Fin 4 → LocalIntegerRing w) →ₗ[LocalIntegerRing w] VLf w := f ∘ₗ (evInt δ).rangeRestrict
  let D : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E w) := Matrix.of fun i j => h (Pi.single j 1) i
  have hD : (D.mulVecLin.restrictScalars (LocalIntegerRing w)) ∘ₗ (Algebra.linearMap (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w)).compLeft (Fin 4) = h := by
    refine (Pi.basisFun (LocalIntegerRing w) (Fin 4)).ext fun j => ?_
    have e : (Algebra.linearMap (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w)).compLeft (Fin 4) (Pi.single j 1) = Pi.single j 1 := by
      funext i
      show algebraMap (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w) ((Pi.single j 1 : Fin 4 → LocalIntegerRing w) i) = _
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [Pi.basisFun_apply, LinearMap.comp_apply, e]
    funext i
    simp [D]
  refine ⟨D * (δ⁻¹).val, fun x => ?_⟩
  obtain ⟨_, y, rfl⟩ := x
  have e := LinearMap.congr_fun hD y
  show _ *ᵥ (δ.val *ᵥ _) = f _
  rw [Matrix.mulVec_mulVec, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  exact e

theorem eq_of_lat {M M' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E w)} (δ : LocalGL4 w) (h : ∀ x ∈ latticeSubmodule δ, M *ᵥ x = M' *ᵥ x) :
    M = M' := by
  refine Matrix.mulVec_injective (funext fun v => ?_)
  obtain ⟨c, h0, hc⟩ := isTorsionSpanning_lattice δ v
  have e := h _ hc
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at e
  exact cancel h0 e

theorem gl_of_equiv {δ δ' : LocalGL4 w} (φ : latticeSubmodule δ ≃ₗ[LocalIntegerRing w] latticeSubmodule δ') :
    ∃ g : LocalGL4 w, ∀ x : latticeSubmodule δ, g.val *ᵥ (x : VLf w) = φ x := by
  obtain ⟨G, hG⟩ := mat_of δ ((latticeSubmodule δ').subtype ∘ₗ φ.toLinearMap)
  obtain ⟨G', hG'⟩ := mat_of δ' ((latticeSubmodule δ).subtype ∘ₗ φ.symm.toLinearMap)
  have e1 : G * G' = 1 := eq_of_lat δ' fun x hx => by
    have a : G' *ᵥ x = (φ.symm ⟨x, hx⟩ : VLf w) := hG' ⟨x, hx⟩
    have b : G *ᵥ (φ.symm ⟨x, hx⟩ : VLf w) = (φ (φ.symm ⟨x, hx⟩) : VLf w) := hG _
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, a, b, φ.apply_symm_apply]
  have e2 : G' * G = 1 := eq_of_lat δ fun x hx => by
    have a : G *ᵥ x = (φ ⟨x, hx⟩ : VLf w) := hG ⟨x, hx⟩
    have b : G' *ᵥ (φ ⟨x, hx⟩ : VLf w) = (φ.symm (φ ⟨x, hx⟩) : VLf w) := hG' _
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, a, b, φ.symm_apply_apply]
  exact ⟨⟨G, G', e1, e2⟩, hG⟩

theorem exists_g {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (h12 : W₁ ≤ W₂) {δ δ' : LocalGL4 w}
    (h1 : UnitarySimilitudeShimura.lat w 4 δ ∩ W₁ = UnitarySimilitudeShimura.lat w 4 δ' ∩ W₁) {t : DefiniteUnitaryGroup.Ew E w} (ht : t ≠ 0)
    (h2 : ∀ x ∈ UnitarySimilitudeShimura.lat w 4 δ', ∃ y ∈ UnitarySimilitudeShimura.lat w 4 δ, x - t • y ∈ W₂)
    (h3 : ∀ y ∈ UnitarySimilitudeShimura.lat w 4 δ, ∃ x ∈ UnitarySimilitudeShimura.lat w 4 δ', x - t • y ∈ W₂) :
    ∃ g : LocalGL4 w, (∀ x ∈ W₁, g.val *ᵥ x = x) ∧ (∀ x, g.val *ᵥ x - t • x ∈ W₂) ∧
      ((δ' : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = ((g * δ : LocalGL4 w) : LocalGL4 w ⧸ KLf w) := by
  have hA : ∀ x ∈ W₁, x ∈ latticeSubmodule δ ↔ x ∈ latticeSubmodule δ' := fun x hx => by
    have e := Set.ext_iff.1 h1 x
    rw [mem_latticeSubmodule, mem_latticeSubmodule]
    exact ⟨fun h => (e.1 ⟨h, hx⟩).1, fun h => (e.2 ⟨h, hx⟩).1⟩
  obtain ⟨φ, f1, f2⟩ := adapted (O := LocalIntegerRing w) h12 (latticeSubmodule_fg δ) (latticeSubmodule_fg δ') (isTorsionSpanning_lattice δ) (isTorsionSpanning_lattice δ') hA ht
    (fun x hx => by
      obtain ⟨y, hy, e⟩ := h2 x (mem_latticeSubmodule.1 hx)
      exact ⟨y, mem_latticeSubmodule.2 hy, e⟩)
    (fun y hy => by
      obtain ⟨x, hx, e⟩ := h3 y (mem_latticeSubmodule.1 hy)
      exact ⟨x, mem_latticeSubmodule.2 hx, e⟩)
  obtain ⟨g, hg⟩ := gl_of_equiv φ
  refine ⟨g, fun x hx => ?_, fun x => ?_, ?_⟩
  · obtain ⟨c, h0, hc⟩ := isTorsionSpanning_lattice δ x
    have hcw : c • x ∈ W₁ := (W₁.restrictScalars (LocalIntegerRing w)).smul_mem c hx
    have e : g.val *ᵥ (c • x) = c • x := (hg ⟨_, hc⟩).trans (f1 ⟨_, hc⟩ hcw)
    rw [Matrix.mulVec_smul] at e
    exact cancel h0 e
  · obtain ⟨c, h0, hc⟩ := isTorsionSpanning_lattice δ x
    have e : g.val *ᵥ (c • x) - t • (c • x) ∈ W₂ := by
      have := f2 ⟨_, hc⟩
      rwa [← hg ⟨_, hc⟩] at this
    refine mem_of_smul W₂ h0 ?_
    rwa [smul_sub, ← Matrix.mulVec_smul, smul_comm c t x]
  · rw [mk_eq_iff]
    refine lat_inj ?_
    rw [lat_mul]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have e : g.val *ᵥ y = φ ⟨y, mem_latticeSubmodule.2 hy⟩ := hg ⟨y, mem_latticeSubmodule.2 hy⟩
      show g.val *ᵥ y ∈ _
      rw [e]; exact mem_latticeSubmodule.1 (φ _).2
    · intro hx
      refine ⟨_, mem_latticeSubmodule.1 (φ.symm ⟨x, mem_latticeSubmodule.2 hx⟩).2, ?_⟩
      have := hg (φ.symm ⟨x, mem_latticeSubmodule.2 hx⟩)
      rw [φ.apply_symm_apply] at this
      exact this

theorem mv_inj (g : LocalGL4 w) {a b : VLf w} (h : g.val *ᵥ a = g.val *ᵥ b) : a = b := by
  have := congrArg ((g⁻¹).val *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec] using this

theorem trace_of {g : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (hg : ∀ x ∈ W, g.val *ᵥ x = x) (y : LocalGL4 w) :
    UnitarySimilitudeShimura.lat w 4 (g * y) ∩ W = UnitarySimilitudeShimura.lat w 4 y ∩ W := by
  rw [lat_mul]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hw⟩
    have e : g.val *ᵥ z = z := mv_inj g (hg _ hw)
    simp only at hw ⊢
    rw [e] at hw ⊢
    exact ⟨hz, hw⟩
  · rintro ⟨hx, hw⟩
    exact ⟨⟨x, hx, hg x hw⟩, hw⟩

theorem img_of {g : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (hg : ∀ x, g.val *ᵥ x - x ∈ W) (y : LocalGL4 w) :
    W.mkQ '' UnitarySimilitudeShimura.lat w 4 (g * y) = W.mkQ '' UnitarySimilitudeShimura.lat w 4 y := by
  rw [lat_mul, Set.image_image]
  exact Set.image_congr fun z _ => (Submodule.Quotient.eq W).2 (hg z)

theorem det_g {g : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (hf : ∀ x ∈ W, g.val *ᵥ x = x)
    (hm : ∀ x, g.val *ᵥ x - x ∈ W) : g.val.det = 1 := by
  have e : (g.val - 1) * (g.val - 1) = 0 := by
    refine Matrix.mulVec_injective (funext fun v => ?_)
    have h1 : ∀ u, (g.val - 1) *ᵥ u = g.val *ᵥ u - u := fun u => by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, h1 v, h1, hf _ (hm v), sub_self, Matrix.zero_mulVec]
  have nil : IsNilpotent (1 - g.val) := ⟨2, by rw [pow_two, ← neg_sub, neg_mul_neg, e]⟩
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil
  have h' := sub_eq_zero.1 (IsNilpotent.eq_zero h)
  have e2 := Matrix.eval_charpoly (1 - g.val) 1
  rw [h'] at e2
  simpa using e2.symm

theorem v_det_cls {a b : LocalGL4 w} (h : ((a : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = (b : LocalGL4 w)) :
    Valued.v a.val.det = Valued.v b.val.det := by
  have hk := v_det_K (mk_eq_iff.1 h)
  have e : b = a * (a⁻¹ * b) := by group
  conv_rhs => rw [e]
  rw [Units.val_mul, Matrix.det_mul, map_mul, hk, mul_one]

theorem sub_of_img {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {A B : Set (VLf w)} (h : W.mkQ '' A = W.mkQ '' B) :
    ∀ x ∈ B, ∃ y ∈ A, x - (1 : DefiniteUnitaryGroup.Ew E w) • y ∈ W := fun x hx => by
  have : W.mkQ x ∈ W.mkQ '' A := h ▸ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := this
  exact ⟨y, hy, by rw [one_smul]; exact (Submodule.Quotient.eq W).1 e.symm⟩

theorem sub_of_img' {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {A B : Set (VLf w)} (h : W.mkQ '' A = W.mkQ '' B) :
    ∀ y ∈ A, ∃ x ∈ B, x - (1 : DefiniteUnitaryGroup.Ew E w) • y ∈ W := fun y hy => by
  have : W.mkQ y ∈ W.mkQ '' B := h ▸ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, e⟩ := this
  exact ⟨x, hx, by rw [one_smul]; exact (Submodule.Quotient.eq W).1 e⟩

theorem v_det_eq {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {δ δ' : LocalGL4 w} (h1 : UnitarySimilitudeShimura.lat w 4 δ ∩ W = UnitarySimilitudeShimura.lat w 4 δ' ∩ W)
    (h2 : W.mkQ '' UnitarySimilitudeShimura.lat w 4 δ = W.mkQ '' UnitarySimilitudeShimura.lat w 4 δ') : Valued.v δ.val.det = Valued.v δ'.val.det := by
  obtain ⟨g, hf, hm, hc⟩ := exists_g le_rfl h1 one_ne_zero (sub_of_img h2) (sub_of_img' h2)
  have hm' : ∀ x, g.val *ᵥ x - x ∈ W := fun x => by simpa using hm x
  have hd := det_g hf hm'
  rw [v_det_cls hc, Units.val_mul, Matrix.det_mul, hd, one_mul]

end LatticeDeterminantValuation
end MiddleDegreeVanishing
end
end
section
open scoped Classical Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeLeftInvariance
open AdaptedLatticeSplitting LatticeDeterminantValuation OrdinaryNonOrdinaryFamilies UnitarySimilitudeShimura.CC

theorem hecke_single_smul_eq_mapDomain {Γ : Type} [Group Γ] {K : Subgroup Γ} {φ : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (g : Γ) (x : Γ ⧸ K) :
    CosetHeckeOperator K φ (Finsupp.single (g • x) 1) = Finsupp.mapDomain (g • ·) (CosetHeckeOperator K φ (Finsupp.single x 1)) := by
  ext z
  obtain ⟨u, rfl⟩ : ∃ u, z = g • u := ⟨g⁻¹ • z, by simp⟩
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g), Hk_single_one_apply hφ, Hk_single_one_apply hφ]
  obtain ⟨k, hk, e⟩ := out_smul g x
  obtain ⟨k', hk', e'⟩ := out_smul g u
  rw [e, e']
  have h : (g * x.out * k)⁻¹ * (g * u.out * k') = k⁻¹ * (x.out⁻¹ * u.out) * k' := by group
  rw [h, (hφ.1 _ hk' _).2, (hφ.1 _ (inv_mem hk) _).1]

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem push_left (g : LocalGL4 w) {α : Type} (π ρ : LocalGL4 w ⧸ KLf w → α) (h : ∀ u, π (g • u) = ρ u) (j : ℕ)
    (x : LocalGL4 w ⧸ KLf w) : Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single (g • x) 1)) =
      Finsupp.lmapDomain ℤ ℤ ρ (hkT w j (Finsupp.single x 1)) := by
  simp only [Finsupp.lmapDomain_apply]
  rw [show hkT w j (Finsupp.single (g • x) 1) = Finsupp.mapDomain (g • ·) (hkT w j (Finsupp.single x 1)) from
    hecke_single_smul_eq_mapDomain (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) g x, ← Finsupp.mapDomain_comp]
  congr 1
  exact funext h

theorem smul_out (g : LocalGL4 w) (u : LocalGL4 w ⧸ KLf w) : g • u = ((g * u.out : LocalGL4 w) : LocalGL4 w ⧸ KLf w) := by
  conv_lhs => rw [← QuotientGroup.out_eq' u]
  rfl

theorem lat_smul {a : LocalGL4 w} {c : DefiniteUnitaryGroup.Ew E w} (hc : Valued.v c ≤ 1) {q : VLf w} (hq : q ∈ UnitarySimilitudeShimura.lat w 4 a) :
    c • q ∈ UnitarySimilitudeShimura.lat w 4 a :=
  mem_latticeSubmodule.1 ((latticeSubmodule a).smul_mem (⟨c, mem_adicCompletionIntegers_iff_valuation_le_one.2 hc⟩ : LocalIntegerRing w) (mem_latticeSubmodule.2 hq))

theorem lat_add {a : LocalGL4 w} {p q : VLf w} (hp : p ∈ UnitarySimilitudeShimura.lat w 4 a) (hq : q ∈ UnitarySimilitudeShimura.lat w 4 a) : p + q ∈ UnitarySimilitudeShimura.lat w 4 a :=
  mem_latticeSubmodule.1 ((latticeSubmodule a).add_mem (mem_latticeSubmodule.2 hp) (mem_latticeSubmodule.2 hq))

theorem lat_zero (a : LocalGL4 w) : (0 : VLf w) ∈ UnitarySimilitudeShimura.lat w 4 a := mem_latticeSubmodule.1 (latticeSubmodule a).zero_mem

theorem valuation_uniformiser_lt_one : Valued.v (pw w).val < 1 := by
  rw [valuation_uniformizer₃]; decide

theorem v_div {c : DefiniteUnitaryGroup.Ew E w} (hc : Valued.v c < 1) : Valued.v (c * (pw w).val⁻¹) ≤ 1 := by
  rw [map_mul, map_inv₀, valuation_uniformizer₃]
  rcases eq_or_ne (Valued.v c) 0 with h | h
  · simp [h]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v c = WithZero.exp n := ⟨WithZero.log _, (WithZero.exp_log h).symm⟩
  rw [hn] at hc ⊢
  have h0 : n < 0 := by
    rwa [← WithZero.exp_zero, WithZero.exp_lt_exp] at hc
  rw [← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

variable {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {a b a' b' : LocalGL4 w}

theorem flat_trace (h : IsFLat W a b) : UnitarySimilitudeShimura.lat w 4 b ∩ W = UnitarySimilitudeShimura.lat w 4 a ∩ W := by
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨p, ⟨hp, -⟩, q, hq, c, hc, rfl⟩ := (h x).1 hx
    exact ⟨lat_add hp (lat_smul hc.le hq), hw⟩
  · rintro ⟨hx, hw⟩
    exact ⟨(h x).2 ⟨x, ⟨hx, hw⟩, 0, lat_zero a, 0, by simp, by simp⟩, hw⟩

theorem flat_img (hF : IsFLat W a b) (hF' : IsFLat W a' b') (h : W.mkQ '' UnitarySimilitudeShimura.lat w 4 a = W.mkQ '' UnitarySimilitudeShimura.lat w 4 a') :
    W.mkQ '' UnitarySimilitudeShimura.lat w 4 b ⊆ W.mkQ '' UnitarySimilitudeShimura.lat w 4 b' := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, ⟨hp, hpw⟩, q, hq, c, hc, rfl⟩ := (hF x).1 hx
  have hq' : W.mkQ q ∈ W.mkQ '' UnitarySimilitudeShimura.lat w 4 a' := h ▸ ⟨q, hq, rfl⟩
  obtain ⟨q', hq', e⟩ := hq'
  refine ⟨c • q', (hF' _).2 ⟨0, ⟨lat_zero a', W.zero_mem⟩, q', hq', c, hc, by simp⟩, ?_⟩
  have hp0 : W.mkQ p = 0 := by simpa using hpw
  rw [map_add, hp0, map_smul, map_smul, e, zero_add]

theorem uniformiser_smul_mem_lattice (hF : IsFLat W a b) {y : VLf w} (hy : y ∈ UnitarySimilitudeShimura.lat w 4 a) : (pw w).val • y ∈ UnitarySimilitudeShimura.lat w 4 b :=
  (hF _).2 ⟨0, ⟨lat_zero a, W.zero_mem⟩, y, hy, _, valuation_uniformiser_lt_one, by simp⟩

theorem flat_div (hF : IsFLat W a b) {x : VLf w} (hx : x ∈ UnitarySimilitudeShimura.lat w 4 b) :
    ∃ y ∈ UnitarySimilitudeShimura.lat w 4 a, x - (pw w).val • y ∈ W := by
  obtain ⟨p, ⟨-, hpw⟩, q, hq, c, hc, rfl⟩ := (hF x).1 hx
  refine ⟨(c * (pw w).val⁻¹) • q, lat_smul (v_div hc) hq, ?_⟩
  have e : (pw w).val • (c * (pw w).val⁻¹) • q = c • q := by
    rw [smul_smul, mul_comm c, ← mul_assoc, mul_inv_cancel₀ (pw w).ne_zero, one_mul]
  rwa [e, add_sub_cancel_right]

theorem mkQ_image_lattice_mul_eq {g : LocalGL4 w} (hF : IsFLat W a b) (hm : ∀ x, g.val *ᵥ x - (pw w).val • x ∈ W) :
    W.mkQ '' UnitarySimilitudeShimura.lat w 4 (g * a) = W.mkQ '' UnitarySimilitudeShimura.lat w 4 b := by
  rw [lat_mul]
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, uniformiser_smul_mem_lattice hF hz, ((Submodule.Quotient.eq W).2 (hm z)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := flat_div hF hx
    refine ⟨_, ⟨y, hy, rfl⟩, (Submodule.Quotient.eq W).2 ?_⟩
    have := W.sub_mem (hm y) e
    rwa [sub_sub_sub_cancel_right] at this

theorem facT : HeckeDescendsAlongInvariants := by
  intro E _ _ w W₁ W₂ α π h12 hπ j _ δ δ' ⟨h1, h2, h3⟩
  obtain ⟨g, hf, hm, hc⟩ := exists_g h12 h1 one_ne_zero (sub_of_img h2) (sub_of_img' h2)
  have hm' : ∀ x, g.val *ᵥ x - x ∈ W₂ := fun x => by simpa using hm x
  have hd : Valued.v g.val.det = 1 := by
    have e := v_det_cls hc
    rw [Units.val_mul, Matrix.det_mul, map_mul, ← h3] at e
    exact (mul_right_cancel₀ (UnitarySimilitudeShimura.CC.det_v_ne δ) (by rw [one_mul]; exact e)).symm
  have hp : ∀ u, π (g • u) = π u := fun u => by
    have e := hπ (g * u.out) u.out ⟨by rw [trace_of hf], img_of hm' _, by
      rw [Units.val_mul, Matrix.det_mul, map_mul, hd, one_mul]⟩
    rwa [← smul_out, QuotientGroup.out_eq'] at e
  have e2 : ((δ' : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = g • (δ : LocalGL4 w ⧸ KLf w) := hc
  rw [e2, push_left g π π hp]

theorem flatInv : FlatInv := by
  intro E _ _ w W δ δ' ε ε' ⟨h1, h2, _⟩ hF hF'
  have i1 : UnitarySimilitudeShimura.lat w 4 ε ∩ W = UnitarySimilitudeShimura.lat w 4 ε' ∩ W := by rw [flat_trace hF, flat_trace hF', h1]
  have i2 : W.mkQ '' UnitarySimilitudeShimura.lat w 4 ε = W.mkQ '' UnitarySimilitudeShimura.lat w 4 ε' :=
    (flat_img hF hF' h2).antisymm (flat_img hF' hF h2.symm)
  exact ⟨i1, i2, v_det_eq i1 i2⟩

theorem heckeFamilies_commute_holds : FrobeniusCommutesWithHecke := by
  intro E _ _ w W α π φ _ hπ hφ j _ x
  have hO : ∀ u : LocalGL4 w ⧸ KLf w, IsFLat W u.out (φ u).out := fun u => by
    have := hφ u.out
    rwa [QuotientGroup.out_eq'] at this
  obtain ⟨g, hf, hm, hc⟩ := exists_g le_rfl (flat_trace (hO x)).symm (pw w).ne_zero (fun _ hz => flat_div (hO x) hz)
    (fun y hy => ⟨_, uniformiser_smul_mem_lattice (hO x) hy, by simp⟩)
  have e : φ x = g • x := by rw [smul_out, ← hc, QuotientGroup.out_eq']
  have hp : ∀ u, π (g • u) = (π ∘ φ) u := fun u => by
    have i1 : UnitarySimilitudeShimura.lat w 4 (g * u.out) ∩ W = UnitarySimilitudeShimura.lat w 4 (φ u).out ∩ W := (trace_of hf _).trans (flat_trace (hO u)).symm
    have i2 := mkQ_image_lattice_mul_eq (hO u) hm
    have e' := hπ _ _ ⟨i1, i2, v_det_eq i1 i2⟩
    rwa [← smul_out, QuotientGroup.out_eq'] at e'
  rw [e, push_left g π (π ∘ φ) hp]
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.mapDomain_comp]

end HeckeLeftInvariance
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeFamilyCases
open HeckePolynomialEvalZero HeckeEvalZeroVanishing OrdinaryNonOrdinaryFamilies

section
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)

theorem ordinaryFamily_cases (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w) (k : ℕ) :
    (k ≤ 4 ∧ ordinaryHeckeFamily w φ k = hkT w k) ∨ ordinaryHeckeFamily w φ k = Finsupp.lmapDomain ℤ ℤ φ ∨ ordinaryHeckeFamily w φ k = 0 := by
  unfold ordinaryHeckeFamily; split_ifs <;> simp_all

theorem nonOrdinaryFamily_cases (k : ℕ) : (k ≤ 4 ∧ truncatedHeckeFamily w k = hkT w k) ∨ truncatedHeckeFamily w k = 0 := by
  unfold truncatedHeckeFamily; split_ifs <;> simp_all

theorem heckeOperator_apply_comm (i j : ℕ) (y : CosetFreeModule w) : hkT w i (hkT w j y) = hkT w j (hkT w i y) :=
  LinearMap.congr_fun (UnitarySimilitudeShimura.CC.Hk_Tj_comm (w := w) (n := 4) i j) y

theorem out_coe (x : LocalGL4 w ⧸ KLf w) : ((x.out : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = x := QuotientGroup.out_eq' x
end

theorem hkOrd (hF : HeckeDescendsAlongInvariants) (hL : FlatInv) (hC : FrobeniusCommutesWithHecke) (hV : OrdinaryHeckeProductVanishing) : HeckeOrdinaryExactFibres := by
  intro E _ _ w W α π φ hW hπ hπ' hφ
  have hS : ∀ x x' : LocalGL4 w ⧸ KLf w, π x = π x' → SameInv W W x.out x'.out := fun x x' h =>
    hπ' _ _ (by rw [out_coe, out_coe]; exact h)
  have hf : ∀ j x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (ordinaryHeckeFamily w φ j (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (ordinaryHeckeFamily w φ j (Finsupp.single x' 1)) := by
    intro j x x' h
    rcases ordinaryFamily_cases w φ j with ⟨hj, e⟩ | e | e <;> rw [e]
    · have := hF E w W W α π le_rfl hπ j hj _ _ (hS x x' h)
      rwa [out_coe, out_coe] at this
    · simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have := hπ _ _ (hL E w W _ _ _ _ (hS x x' h) (hφ x.out) (hφ x'.out))
      rw [out_coe, out_coe, out_coe, out_coe] at this
      rw [this]
    · simp only [LinearMap.zero_apply]
  have hTF : ∀ i, i ≤ 4 → ∀ x, Finsupp.lmapDomain ℤ ℤ π (hkT w i (Finsupp.lmapDomain ℤ ℤ φ (Finsupp.single x 1))) =
      Finsupp.lmapDomain ℤ ℤ π (Finsupp.lmapDomain ℤ ℤ φ (hkT w i (Finsupp.single x 1))) := fun i hi x => by
    rw [Finsupp.lmapDomain_apply ℤ ℤ φ (Finsupp.single x 1), Finsupp.mapDomain_single]
    exact hC E w W α π φ hW hπ hφ i hi x
  have hc : ∀ i j x, Finsupp.lmapDomain ℤ ℤ π (ordinaryHeckeFamily w φ i (ordinaryHeckeFamily w φ j (Finsupp.single x 1))) =
      Finsupp.lmapDomain ℤ ℤ π (ordinaryHeckeFamily w φ j (ordinaryHeckeFamily w φ i (Finsupp.single x 1))) := by
    intro i j x
    rcases ordinaryFamily_cases w φ i with ⟨hi, ei⟩ | ei | ei <;> rcases ordinaryFamily_cases w φ j with ⟨hj, ej⟩ | ej | ej <;>
      rw [ei, ej] <;>
      first | simp only [LinearMap.zero_apply, map_zero] | rw [heckeOperator_apply_comm] | exact hTF i hi x | exact (hTF j hj x).symm
  have h0 : ordinaryHeckeFamily w φ 0 = 1 := by rw [ordinaryHeckeFamily, if_pos (by norm_num), heckeOperator_zero_eq_one]
  obtain ⟨θ, h1, h2, h3⟩ := genTheta π (ordinaryHeckeFamily w φ) h0 hf hc _ (evZero_hlp_eq_zero _) (hV E w W α π φ hW hπ hπ' hφ)
  refine ⟨θ, fun j hj => ?_, ?_, h2, h3⟩
  · rw [← h1 j, ordinaryHeckeFamily, if_pos hj]
  · rw [← h1 5, ordinaryHeckeFamily, if_neg (by norm_num), if_pos rfl]

theorem hkNon (hF : HeckeDescendsAlongInvariants) (hV : HeckeResultantVanishing) : HeckeNonOrdinaryExactFibres := by
  intro E _ _ w W₁ W₂ α π h12 h1 h2 hπ hπ'
  have hf : ∀ j x x', π x = π x' → Finsupp.lmapDomain ℤ ℤ π (truncatedHeckeFamily w j (Finsupp.single x 1)) =
      Finsupp.lmapDomain ℤ ℤ π (truncatedHeckeFamily w j (Finsupp.single x' 1)) := by
    intro j x x' h
    rcases nonOrdinaryFamily_cases w j with ⟨hj, e⟩ | e <;> rw [e]
    · have := hF E w W₁ W₂ α π h12 hπ j hj _ _ (hπ' x.out x'.out (by rw [out_coe, out_coe]; exact h))
      rwa [out_coe, out_coe] at this
    · simp only [LinearMap.zero_apply]
  have hc : ∀ i j x, Finsupp.lmapDomain ℤ ℤ π (truncatedHeckeFamily w i (truncatedHeckeFamily w j (Finsupp.single x 1))) =
      Finsupp.lmapDomain ℤ ℤ π (truncatedHeckeFamily w j (truncatedHeckeFamily w i (Finsupp.single x 1))) := by
    intro i j x
    rcases nonOrdinaryFamily_cases w i with ⟨hi, ei⟩ | ei <;> rcases nonOrdinaryFamily_cases w j with ⟨hj, ej⟩ | ej <;>
      rw [ei, ej] <;> first | simp only [LinearMap.zero_apply, map_zero] | rw [heckeOperator_apply_comm]
  have h0 : truncatedHeckeFamily w 0 = 1 := by rw [truncatedHeckeFamily, if_pos (by norm_num), heckeOperator_zero_eq_one]
  obtain ⟨θ, h1', h2', h3'⟩ := genTheta π (truncatedHeckeFamily w) h0 hf hc _ (evZero_pres _) (hV E w W₁ W₂ α π h12 h1 h2 hπ hπ')
  exact ⟨θ, fun j hj => by rw [← h1' j, truncatedHeckeFamily, if_pos hj], h2', h3'⟩

end HeckeFamilyCases
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace LatticeQuotientShift

theorem mkQ_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (A B : Set V) :
    W.mkQ '' A = W.mkQ '' B ↔ (∀ a ∈ A, ∃ b ∈ B, a - b ∈ W) ∧ ∀ b ∈ B, ∃ a ∈ A, b - a ∈ W := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨b, hb, e⟩ : W.mkQ a ∈ W.mkQ '' B := h ▸ ⟨a, ha, rfl⟩
      exact ⟨b, hb, (Submodule.Quotient.eq W).1 e.symm⟩
    · obtain ⟨a, ha, e⟩ : W.mkQ b ∈ W.mkQ '' A := h.symm ▸ ⟨b, hb, rfl⟩
      exact ⟨a, ha, (Submodule.Quotient.eq W).1 e.symm⟩
  · rintro ⟨h1, h2⟩
    ext u
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, e⟩ := h1 a ha
      exact ⟨b, hb, ((Submodule.Quotient.eq W).2 e).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, e⟩ := h2 b hb
      exact ⟨a, ha, ((Submodule.Quotient.eq W).2 e).symm⟩

theorem mkQ_shift {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (f : V →ₗ[K] V)
    (A B : Set V) : W.mkQ '' (f '' A) = W.mkQ '' (f '' B) ↔ (W.comap f).mkQ '' A = (W.comap f).mkQ '' B := by
  rw [mkQ_iff, mkQ_iff]
  simp only [Set.forall_mem_image, Set.exists_mem_image, Submodule.mem_comap, map_sub]

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem lat_bot (g h : LocalGL4 w) : UnitarySimilitudeShimura.lat w 4 g ∩ ((⊥ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : Set (VLf w)) =
    UnitarySimilitudeShimura.lat w 4 h ∩ ((⊥ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : Set (VLf w)) := by
  have z : ∀ k : LocalGL4 w, (0 : VLf w) ∈ UnitarySimilitudeShimura.lat w 4 k := fun k => ⟨0, fun i => by simp, by simp⟩
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot]
  constructor <;> rintro ⟨-, rfl⟩ <;> exact ⟨z _, rfl⟩

def linearEquivOfLocalGL (γ : LocalGL4 w) : VLf w ≃ₗ[DefiniteUnitaryGroup.Ew E w] VLf w :=
  LinearEquiv.ofLinearMap γ.val.mulVecLin (γ⁻¹).val.mulVecLin
    (LinearMap.ext fun x => by
      show γ.val *ᵥ ((γ⁻¹).val *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
    (LinearMap.ext fun x => by
      show (γ⁻¹).val *ᵥ (γ.val *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])

theorem finrank_comap (γ : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) :
    Module.finrank (DefiniteUnitaryGroup.Ew E w) (W.comap γ.val.mulVecLin) = Module.finrank (DefiniteUnitaryGroup.Ew E w) W := by
  have : W.comap γ.val.mulVecLin = W.comap ((linearEquivOfLocalGL γ : VLf w ≃ₗ[DefiniteUnitaryGroup.Ew E w] VLf w) : VLf w →ₗ[DefiniteUnitaryGroup.Ew E w] VLf w) := rfl
  rw [this, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end LatticeQuotientShift
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeClassCondition
open HeckeFamilyCases LatticeQuotientShift

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem cond_iff (W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {α : Type} (π : LocalGL4 w ⧸ KLf w → α)
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv ⊥ W₂ δ δ' → π δ = π δ') (hπ' : ∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv ⊥ W₂ δ δ')
    (γ : LocalGL4 w) (z₀ δ : LocalGL4 w ⧸ KLf w) :
    π (γ • δ) = π z₀ ↔ ((W₂.comap γ.val.mulVecLin).mkQ '' UnitarySimilitudeShimura.lat w 4 δ.out =
      (W₂.comap γ.val.mulVecLin).mkQ '' UnitarySimilitudeShimura.lat w 4 (γ⁻¹ * z₀.out) ∧
      Valued.v δ.out.val.det = Valued.v (γ⁻¹ * z₀.out).val.det) := by
  obtain ⟨k, hk, hout⟩ := UnitarySimilitudeShimura.CC.out_smul γ δ
  have l1 : UnitarySimilitudeShimura.lat w 4 (γ • δ).out = (γ.val.mulVecLin) '' UnitarySimilitudeShimura.lat w 4 δ.out := by
    rw [hout, UnitarySimilitudeShimura.CC.lat_mul_K _ hk, UnitarySimilitudeShimura.CC.lat_mul]; rfl
  have l2 : UnitarySimilitudeShimura.lat w 4 z₀.out = (γ.val.mulVecLin) '' UnitarySimilitudeShimura.lat w 4 (γ⁻¹ * z₀.out) := by
    rw [← mul_inv_cancel_left γ z₀.out, UnitarySimilitudeShimura.CC.lat_mul, mul_inv_cancel_left]; rfl
  have d1 : Valued.v (γ • δ).out.val.det = Valued.v γ.val.det * Valued.v δ.out.val.det := by
    rw [hout, Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, UnitarySimilitudeShimura.CC.v_det_K hk, mul_one]
  have d2 : Valued.v z₀.out.val.det = Valued.v γ.val.det * Valued.v (γ⁻¹ * z₀.out).val.det := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
  have e : π (γ • δ) = π z₀ ↔ SameInv ⊥ W₂ (γ • δ).out z₀.out := by
    constructor
    · intro h; exact hπ' _ _ (by rw [out_coe, out_coe]; exact h)
    · intro h; have := hπ _ _ h; rwa [out_coe, out_coe] at this
  rw [e, SameInv, l1, l2, d1, d2, mkQ_shift, mul_right_inj' (UnitarySimilitudeShimura.CC.det_v_ne γ)]
  exact and_iff_right (by rw [← l1, ← l2]; exact lat_bot _ _)

end HeckeClassCondition
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace NonOrdinaryVanishing
open HeckePolynomialEvalZero OrdinaryNonOrdinaryFamilies HeckeFamilyCases LatticeQuotientShift HeckeClassCondition

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem push_res (W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (h2 : 3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂) {α : Type}
    (π : LocalGL4 w ⧸ KLf w → α)
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv ⊥ W₂ δ δ' → π δ = π δ') (hπ' : ∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv ⊥ W₂ δ δ')
    (x : LocalGL4 w ⧸ KLf w) :
    Finsupp.lmapDomain ℤ ℤ π ((UnitarySimilitudeShimura.CC.cU w 4).val (MvPolynomial.aeval (UnitarySimilitudeShimura.CC.tU w 4) (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)))
      (Finsupp.single x 1)) = 0 := by
  have hs : Finsupp.single x 1 = UnitarySimilitudeShimura.CC.lam x.out (UnitarySimilitudeShimura.CC.e1 w 4) := by
    rw [UnitarySimilitudeShimura.CC.e1, UnitarySimilitudeShimura.CC.lam, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    show x = ((x.out * 1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w)
    rw [mul_one, out_coe]
  rw [hs, UnitarySimilitudeShimura.CC.val_lam]
  set Y := (UnitarySimilitudeShimura.CC.cU w 4).val (MvPolynomial.aeval (UnitarySimilitudeShimura.CC.tU w 4) (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w))) (UnitarySimilitudeShimura.CC.e1 w 4) with hY
  ext a
  rw [Finsupp.zero_apply, UnitarySimilitudeShimura.CC.lam, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  by_cases ha : a ∈ Set.range π
  · obtain ⟨z₀, rfl⟩ := ha
    have hd := UnitarySimilitudeShimura.CC.KillW_Dres (w := w) (N := 4) (W₂.comap (x.out).val.mulVecLin)
      (by rw [finrank_comap]; omega) (x.out⁻¹ * z₀.out)
    rw [← hd, Finsupp.mapDomain, Finsupp.sum_apply]
    trans (Y.sum fun δ c => c * (if π (x.out • δ) = π z₀ then (1 : ℤ) else 0))
    · refine Finsupp.sum_congr fun δ _ => ?_
      rw [Finsupp.single_apply]
      simp only [Function.comp_apply]
      split_ifs <;> simp
    rw [UnitarySimilitudeShimura.CC.sum_eq_finsum]
    refine finsum_congr fun δ => ?_
    rw [cond_iff W₂ π hπ hπ' x.out z₀ δ]
    split_ifs <;> simp [UnitarySimilitudeShimura.CC.ResultantHeckeFunction, UnitarySimilitudeShimura.CC.fn, hY]
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨δ, rfl⟩
    exact ha ⟨_, rfl⟩


theorem nonOrdinaryVanishing_bot (W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (h2 : 3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂) {α : Type}
    (π : LocalGL4 w ⧸ KLf w → α)
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv ⊥ W₂ δ δ' → π δ = π δ') (hπ' : ∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv ⊥ W₂ δ δ') :
    VanishesOnDescendedFamilies π (truncatedHeckeFamily w) (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) := by
  intro c τ hint x
  have hTU : ∀ j y, (Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom ((UnitarySimilitudeShimura.CC.cU w 4).val (UnitarySimilitudeShimura.CC.tU w 4 j) y) =
      c.val (τ j) ((Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom y) := by
    intro j y
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [← hint]
    congr 2
    unfold UnitarySimilitudeShimura.CC.tU truncatedHeckeFamily
    split_ifs
    · rfl
    · exact map_zero _
  have key := UnitarySimilitudeShimura.CC.inter (UnitarySimilitudeShimura.CC.cU w 4) c (Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom (UnitarySimilitudeShimura.CC.tU w 4) τ hTU
    (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) (Finsupp.single x 1)
  simp only [LinearMap.toAddMonoidHom_coe] at key
  rw [← key]
  exact push_res W₂ h2 π hπ hπ' x

def NonOrdinaryVanishingLine : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α), W₁ ≤ W₂ → Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ = 1 →
  3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ →
  (∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W₁ W₂ δ δ') →
  VanishesOnDescendedFamilies π (truncatedHeckeFamily w) (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w))

theorem nonOrdinaryVanishing_of_line (h : NonOrdinaryVanishingLine) : HeckeResultantVanishing := by
  intro E _ _ w W₁ W₂ α π h12 h1 h2 hπ hπ'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1'
  · obtain rfl : W₁ = ⊥ := Submodule.finrank_eq_zero.1 h0
    exact nonOrdinaryVanishing_bot W₂ h2 π hπ hπ'
  · exact h E w W₁ W₂ α π h12 h1' h2 hπ hπ'

end NonOrdinaryVanishing
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace EichlerShimuraSatake

section
variable {R : Type} [Ring R] (q : ℕ) (u₁ u₂ v₁ v₂ : R)
def tSat : ℕ → R
  | 0 => 1
  | 1 => (q : R) ^ 2 * u₁ + v₁
  | 2 => (q : R) ^ 4 * u₂ + (q : R) * u₁ * v₁ + v₂
  | 3 => (q : R) ^ 2 * u₂ * v₁ + u₁ * v₂
  | 4 => u₂ * v₂
  | _ => 0

def sSat (j : ℕ) : R := if j = 5 then v₂ else tSat q u₁ u₂ v₁ v₂ j
end

section
variable {R : Type} [CommRing R] (q : ℕ) (u₁ u₂ v₁ v₂ : R)

theorem aeval_sSat_hlp_eq_zero : MvPolynomial.aeval (sSat q u₁ u₂ v₁ v₂) (hlp q) = 0 := by
  simp only [hlp, hev, hod, satakeElementarySymmetric, map_add, map_mul, map_sub, map_neg, map_pow, map_natCast, MvPolynomial.aeval_X,
    sSat, tSat]
  norm_num
  ring
end

end EichlerShimuraSatake
end MiddleDegreeVanishing
end
end
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace EichlerShimuraLattice
open HeckePolynomialEvalZero HeckeEvalZeroVanishing OrdinaryNonOrdinaryFamilies EichlerShimuraSatake

def EichlerShimuraLatticeDecomp : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') →
  (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∃ u₁ u₂ v₁ v₂ : Module.End ℤ (α →₀ ℤ), (∀ a ∈ ({u₁, u₂, v₁, v₂} : Set _), ∀ b ∈ ({u₁, u₂, v₁, v₂} : Set _),
    a * b = b * a) ∧
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ y, Finsupp.lmapDomain ℤ ℤ π (hkT w j y) =
      tSat (UnitarySimilitudeShimura.qw w) u₁ u₂ v₁ v₂ j (Finsupp.lmapDomain ℤ ℤ π y)) ∧
    ∀ y, Finsupp.lmapDomain ℤ ℤ π (Finsupp.lmapDomain ℤ ℤ φ y) = v₂ (Finsupp.lmapDomain ℤ ℤ π y)

section
variable {M : Type} [AddCommGroup M]

theorem agree (c₁ c₂ : UnitarySimilitudeShimura.CC.CommutingSubset ℤ (Module.End ℤ M)) (τ₁ : ℕ → c₁.A) (τ₂ : ℕ → c₂.A) (N : AddSubgroup M)
    (h : ∀ j, ∀ y ∈ N, c₁.val (τ₁ j) y = c₂.val (τ₂ j) y ∧ c₁.val (τ₁ j) y ∈ N) (Q : MvPolynomial ℕ ℤ) :
    ∀ y ∈ N, c₁.val (MvPolynomial.aeval τ₁ Q) y = c₂.val (MvPolynomial.aeval τ₂ Q) y := by
  induction Q using MvPolynomial.induction_on with
  | C a => intro y _; rw [UnitarySimilitudeShimura.CC.val_aeval_C, UnitarySimilitudeShimura.CC.val_aeval_C]
  | add p r hp hr => intro y hy; simp only [map_add, LinearMap.add_apply, hp y hy, hr y hy]
  | mul_X p j hp =>
    intro y hy
    simp only [map_mul, MvPolynomial.aeval_X, Module.End.mul_apply]
    rw [← (h j y hy).1, hp _ (h j y hy).2]
end

theorem map_satakeCoefficient {R S : Type} [CommRing R] [Ring S] (f : R →+* S) (q : ℕ) (u₁ u₂ v₁ v₂ : R) (j : ℕ) :
    f (sSat q u₁ u₂ v₁ v₂ j) = sSat q (f u₁) (f u₂) (f v₁) (f v₂) j := by
  unfold sSat
  split_ifs
  · rfl
  · rcases j with _ | _ | _ | _ | _ | j <;> simp [tSat]

theorem ordinaryVanishing_of_heckeTensorDecomp (hE : EichlerShimuraLatticeDecomp) : OrdinaryHeckeProductVanishing := by
  intro E _ _ w W α π φ hW hπ hπ' hφ
  obtain ⟨u₁, u₂, v₁, v₂, hc, hT, hF⟩ := hE E w W α π φ hW hπ hπ' hφ
  intro c τ hint x
  let c₁ : UnitarySimilitudeShimura.CC.CommutingSubset ℤ (Module.End ℤ (α →₀ ℤ)) := { s := {u₁, u₂, v₁, v₂}, comm := hc }
  let mk : ∀ y ∈ ({u₁, u₂, v₁, v₂} : Set (Module.End ℤ (α →₀ ℤ))), c₁.A :=
    fun y hy => c₁.mkA y (Algebra.subset_adjoin hy)
  let τ₁ : ℕ → c₁.A := sSat (UnitarySimilitudeShimura.qw w) (mk u₁ (by simp)) (mk u₂ (by simp)) (mk v₁ (by simp)) (mk v₂ (by simp))
  have hv : ∀ j, c₁.val (τ₁ j) = sSat (UnitarySimilitudeShimura.qw w) u₁ u₂ v₁ v₂ j := fun j => map_satakeCoefficient c₁.val _ _ _ _ _ j
  have hfam : ∀ j z, Finsupp.lmapDomain ℤ ℤ π (ordinaryHeckeFamily w φ j z) =
      sSat (UnitarySimilitudeShimura.qw w) u₁ u₂ v₁ v₂ j (Finsupp.lmapDomain ℤ ℤ π z) := by
    intro j z
    unfold ordinaryHeckeFamily sSat
    by_cases h4 : j ≤ 4
    · rw [if_pos h4, if_neg (by omega)]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [heckeOperator_zero_eq_one]; rfl
      · exact hT j hj h4 z
    · rw [if_neg h4]
      by_cases h5 : j = 5
      · rw [if_pos h5, if_pos h5]; exact hF z
      · rw [if_neg h5, if_neg h5]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
        simp [tSat]
  have key := agree c c₁ τ τ₁ (LinearMap.range (Finsupp.lmapDomain ℤ ℤ π)).toAddSubgroup (fun j y hy => ?_)
    (hlp (UnitarySimilitudeShimura.qw w)) _ (LinearMap.mem_range_self _ (Finsupp.single x 1))
  · rw [key, show MvPolynomial.aeval τ₁ (hlp (UnitarySimilitudeShimura.qw w)) = 0 from aeval_sSat_hlp_eq_zero _ _ _ _ _, map_zero, LinearMap.zero_apply]
  · obtain ⟨z, rfl⟩ := hy
    rw [← hint, hv, ← hfam]
    exact ⟨rfl, LinearMap.mem_range_self _ _⟩

end EichlerShimuraLattice
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagInvariantInjectivity
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators FlagLatticeDeterminant FlagQuotientOperator FlagDeterminantColumn
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem inter0 (g g' : GLw w 4) (hd : Valued.v g.val.det = Valued.v g'.val.det)
    (hv : dv w (Fin.tail '' lat w 4 g) = dv w (Fin.tail '' lat w 4 g')) {x : Fin 4 → DefiniteUnitaryGroup.Ew E w}
    (hx : Fin.tail x = 0) : x ∈ lat w 4 g ↔ x ∈ lat w 4 g' := by
  obtain ⟨κ, hκ, hc⟩ := exists_integral_mul_first_column_succ_eq_zero (n := 3) g
  obtain ⟨κ', hκ', hc'⟩ := exists_integral_mul_first_column_succ_eq_zero (n := 3) g'
  rw [← lat_mul_K g hκ, ← lat_mul_K g' hκ'] at hv ⊢
  rw [mem_lattice_iff_of_tail_eq_zero _ hc hx, mem_lattice_iff_of_tail_eq_zero _ hc' hx]
  have e1 : Valued.v (g * κ).val.det = Valued.v (g' * κ').val.det := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, v_det_K hκ, v_det_K hκ', hd]
  rw [det_col _ hc, det_col _ hc', map_mul, map_mul] at e1
  rw [tail_lat _ hc, tail_lat _ hc', detValuation_lattice, detValuation_lattice] at hv
  rw [hv] at e1
  rw [mul_right_cancel₀ (det_v_ne _) e1]

theorem mkQ_image3 {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {γ : GLw w 4}
    (hγ : ∀ x : Fin 4 → DefiniteUnitaryGroup.Ew E w, Fin.tail (Fin.tail (Fin.tail x)) = 0 → γ.val *ᵥ x ∈ W)
    {A B : Set (Fin 4 → DefiniteUnitaryGroup.Ew E w)}
    (h : Fin.tail '' (Fin.tail '' (Fin.tail '' A)) = Fin.tail '' (Fin.tail '' (Fin.tail '' B))) :
    W.mkQ '' ((γ.val *ᵥ ·) '' A) ⊆ W.mkQ '' ((γ.val *ᵥ ·) '' B) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have : Fin.tail (Fin.tail (Fin.tail x)) ∈ Fin.tail '' (Fin.tail '' (Fin.tail '' B)) := by
    rw [← h]; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, e⟩ := this
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  have h0 : Fin.tail (Fin.tail (Fin.tail (y - x))) = 0 := by
    funext i
    have := congrFun e i
    simp only [Fin.tail, Pi.sub_apply, Pi.zero_apply] at this ⊢
    rw [this, sub_self]
  have := hγ _ h0
  rw [Matrix.mulVec_sub] at this
  simpa only [Submodule.mkQ_apply] using (Submodule.Quotient.eq W).2 this

variable (w) in
def keyG (h : GLw w 4) : WithZero (Multiplicative ℤ) × Cls w 1 :=
  (dv w (Fin.tail '' lat w 4 h), Valued.v h.val.det, Fin.tail '' (Fin.tail '' (Fin.tail '' lat w 4 h)))

theorem mulVec_inj (γ : GLw w 4) {a b : Fin 4 → DefiniteUnitaryGroup.Ew E w} (e : γ.val *ᵥ a = γ.val *ᵥ b) : a = b := by
  have := congrArg (γ⁻¹.val *ᵥ ·) e
  simpa [Matrix.mulVec_mulVec] using this

theorem same_of_key {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {γ : GLw w 4}
    (h1 : ∀ z, z ∈ W₁ ↔ ∃ x, Fin.tail x = 0 ∧ z = γ.val *ᵥ x)
    (h2 : ∀ x : Fin 4 → DefiniteUnitaryGroup.Ew E w, Fin.tail (Fin.tail (Fin.tail x)) = 0 → γ.val *ᵥ x ∈ W₂)
    {h h' g₀ : GLw w 4} (hs : SameInv W₁ W₂ (γ * h) g₀) (hk : keyG w h = keyG w h') :
    SameInv W₁ W₂ (γ * h') g₀ := by
  obtain ⟨s1, s2, s3⟩ := hs
  simp only [keyG, Prod.mk.injEq] at hk
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · rw [← s1, lat_mul, lat_mul]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      obtain ⟨x', hx', e⟩ := (h1 _).1 hz
      obtain rfl := mulVec_inj γ e
      exact ⟨⟨x, (inter0 h h' k2 k1 hx').2 hx, rfl⟩, hz⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      obtain ⟨x', hx', e⟩ := (h1 _).1 hz
      obtain rfl := mulVec_inj γ e
      exact ⟨⟨x, (inter0 h h' k2 k1 hx').1 hx, rfl⟩, hz⟩
  · rw [← s2, lat_mul, lat_mul]
    exact (mkQ_image3 h2 k3.symm).antisymm (mkQ_image3 h2 k3)
  · rw [← s3, Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, k2]

end FlagInvariantInjectivity
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagNonOrdinaryVanishing
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC FlagLatticeOperators FlagLatticeDeterminant FlagQuotientOperator FlagDeterminantColumn FlagInvariantInjectivity HeckePolynomialEvalZero OrdinaryNonOrdinaryFamilies HeckeFamilyCases
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

def FlagEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)),
  W₁ ≤ W₂ → Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ = 1 → 3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ →
  ∃ γ : GLw w 4, (∀ z, z ∈ W₁ ↔ ∃ x, Fin.tail x = 0 ∧ z = γ.val *ᵥ x) ∧
    ∀ x : Fin 4 → DefiniteUnitaryGroup.Ew E w, Fin.tail (Fin.tail (Fin.tail x)) = 0 → γ.val *ᵥ x ∈ W₂

theorem sameInvariants_mul_integral_iff {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (a g₀ : GLw w 4) {κ : GLw w 4} (hκ : κ ∈ KOs w 4) :
    SameInv W₁ W₂ (a * κ) g₀ ↔ SameInv W₁ W₂ a g₀ := by
  unfold SameInv
  rw [lat_mul_K _ hκ, Units.val_mul, det_mul, map_mul, v_det_K hκ, mul_one]

theorem kill {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {γ : GLw w 4}
    (h1 : ∀ z, z ∈ W₁ ↔ ∃ x, Fin.tail x = 0 ∧ z = γ.val *ᵥ x)
    (h2 : ∀ x : Fin 4 → DefiniteUnitaryGroup.Ew E w, Fin.tail (Fin.tail (Fin.tail x)) = 0 → γ.val *ᵥ x ∈ W₂) (g g₀ : GLw w 4) :
    ∑ᶠ δ : GLw w 4 ⧸ KOs w 4, (if SameInv W₁ W₂ δ.out g₀ then
      lam g ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w))) (e1 w 4)) δ else 0) = 0 := by
  let B : WithZero (Multiplicative ℤ) × Cls w 1 → Prop := fun p =>
    ∃ h : GLw w 4, keyG w h = p ∧ SameInv W₁ W₂ (γ * h) g₀
  have hC : ∀ y : GLw w 4 ⧸ KOs w 4, SameInv W₁ W₂ (γ • y).out g₀ ↔ B (key w y) := fun y => by
    obtain ⟨κ, hκ, e⟩ := out_smul (K := KOs w 4) γ y
    rw [e, sameInvariants_mul_integral_iff _ _ hκ]
    exact ⟨fun hs => ⟨y.out, rfl, hs⟩, fun ⟨h, hk, hs⟩ => same_of_key h1 h2 hs hk⟩
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm (GLw w 4 ⧸ KOs w 4))]
  simp only [MulAction.toPerm_apply, hC]
  set Z := lam γ⁻¹ (lam g ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w))) (e1 w 4))) with hZ
  have e2 : ∀ y, lam g ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w))) (e1 w 4)) (γ • y) = Z y :=
    fun y => by rw [hZ, lam_apply γ⁻¹, inv_inv]
  simp only [e2]
  rw [finsum_eq_sum_of_support_subset (s := Z.support) _ (fun x h => by
    simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff] at h ⊢
    intro h0; apply h; rw [h0]; simp)]
  have hQ : FlagProjectionMap w Z = 0 := by rw [hZ, ← val_lam, ← val_lam]; exact Qm_aeval_tU_Pres_eq_zero _
  have := ell B Z
  rw [hQ, map_zero] at this
  exact_mod_cast this.symm

theorem push_res1 {W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {γ : GLw w 4}
    (h1 : ∀ z, z ∈ W₁ ↔ ∃ x, Fin.tail x = 0 ∧ z = γ.val *ᵥ x)
    (h2 : ∀ x : Fin 4 → DefiniteUnitaryGroup.Ew E w, Fin.tail (Fin.tail (Fin.tail x)) = 0 → γ.val *ᵥ x ∈ W₂) {α : Type}
    (π : LocalGL4 w ⧸ KLf w → α)
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') (hπ' : ∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W₁ W₂ δ δ')
    (x : LocalGL4 w ⧸ KLf w) :
    Finsupp.lmapDomain ℤ ℤ π ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w)))
      (Finsupp.single x 1)) = 0 := by
  have hs : Finsupp.single x 1 = lam x.out (e1 w 4) := by
    rw [e1, lam, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    show x = ((x.out * 1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w)
    rw [mul_one, out_coe]
  rw [hs, val_lam]
  ext a
  rw [Finsupp.zero_apply, Finsupp.lmapDomain_apply]
  by_cases ha : a ∈ Set.range π
  · obtain ⟨z₀, rfl⟩ := ha
    rw [← kill h1 h2 x.out z₀.out, Finsupp.mapDomain, Finsupp.sum_apply]
    trans ((lam x.out ((cU w 4).val (MvPolynomial.aeval (tU w 4) (Pres 4 (qw w))) (e1 w 4))).sum
      fun δ c => c * (if π δ = π z₀ then (1 : ℤ) else 0))
    · refine Finsupp.sum_congr fun δ _ => ?_
      rw [Finsupp.single_apply]
      split_ifs <;> simp
    rw [sum_eq_finsum]
    refine finsum_congr fun δ => ?_
    have c : π δ = π z₀ ↔ SameInv W₁ W₂ δ.out z₀.out := by
      constructor
      · intro h; exact hπ' _ _ (by rw [out_coe, out_coe]; exact h)
      · intro h; have := hπ _ _ h; rwa [out_coe, out_coe] at this
    rw [c]
    split_ifs <;> simp
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨δ, rfl⟩
    exact ha ⟨_, rfl⟩

theorem nonOrdinaryVanishingLine_of_flag (hF : FlagEx) : NonOrdinaryVanishing.NonOrdinaryVanishingLine := by
  intro E _ _ w W₁ W₂ α π h12 h1 h2 hπ hπ'
  obtain ⟨γ, g1, g2⟩ := hF E w W₁ W₂ h12 h1 h2
  intro c τ hint x
  have hTU : ∀ j y, (Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom ((cU w 4).val (tU w 4 j) y) =
      c.val (τ j) ((Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom y) := by
    intro j y
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [← hint]
    congr 2
    unfold tU truncatedHeckeFamily
    split_ifs
    · rfl
    · exact map_zero _
  have key := inter (cU w 4) c (Finsupp.lmapDomain ℤ ℤ π).toAddMonoidHom (tU w 4) τ hTU
    (Pres 4 (qw w)) (Finsupp.single x 1)
  simp only [LinearMap.toAddMonoidHom_coe] at key
  rw [← key]
  exact push_res1 g1 g2 π hπ hπ' x

end FlagNonOrdinaryVanishing
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace FlagExistence
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC

theorem flag_equiv {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S₀ T₀ S T : Submodule K V) (h₀ : S₀ ≤ T₀) (h : S ≤ T) (hS : Module.finrank K S₀ = Module.finrank K S)
    (hT : Module.finrank K T₀ = Module.finrank K T) :
    ∃ e : V ≃ₗ[K] V, S₀.map e.toLinearMap = S ∧ T₀.map e.toLinearMap = T := by
  obtain ⟨e₁, he₁⟩ := exists_equiv' T₀ T hT
  set S' := S.comap e₁.toLinearMap with hS'd
  have hS'T : S' ≤ T₀ := fun x hx => by
    have hx' : e₁ x ∈ T := h hx
    rw [← he₁] at hx'
    obtain ⟨y, hy, e⟩ := hx'
    rwa [e₁.injective e] at hy
  have hS' : Module.finrank K S' = Module.finrank K S := by
    rw [hS'd, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have fA₀ := (Submodule.comapSubtypeEquivOfLe h₀).finrank_eq
  have fA := (Submodule.comapSubtypeEquivOfLe hS'T).finrank_eq
  obtain ⟨f, hf⟩ := exists_equiv' (S₀.comap T₀.subtype) (S'.comap T₀.subtype) (by rw [fA₀, fA, hS, hS'])
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl T₀
  let e₂ : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl T₀ C hC).symm ≪≫ₗ (f.prodCongr (LinearEquiv.refl K C)) ≪≫ₗ
    Submodule.prodEquivOfIsCompl T₀ C hC
  have key : ∀ t : T₀, e₂ (t : V) = (f t : V) := fun t => by simp [e₂]
  refine ⟨e₂ ≪≫ₗ e₁, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      show e₁ (e₂ x) ∈ S
      rw [show x = ((⟨x, h₀ hx⟩ : T₀) : V) from rfl, key]
      have hm : f ⟨x, h₀ hx⟩ ∈ S'.comap T₀.subtype := by rw [← hf]; exact ⟨⟨x, h₀ hx⟩, hx, rfl⟩
      exact hm
    · intro hz
      have hy : e₁.symm z ∈ S' := by show e₁ (e₁.symm z) ∈ S; simpa using hz
      have hyA : (⟨e₁.symm z, hS'T hy⟩ : T₀) ∈ S'.comap T₀.subtype := hy
      rw [← hf] at hyA
      obtain ⟨t, ht, e⟩ := hyA
      refine ⟨t, ht, ?_⟩
      show e₁ (e₂ t) = z
      rw [key, show f t = ⟨e₁.symm z, hS'T hy⟩ from e]; simp
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      show e₁ (e₂ x) ∈ T
      rw [show x = ((⟨x, hx⟩ : T₀) : V) from rfl, key, ← he₁]
      exact ⟨_, (f _).2, rfl⟩
    · intro hz
      rw [← he₁] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨(f.symm ⟨y, hy⟩ : V), (f.symm ⟨y, hy⟩).2, ?_⟩
      show e₁ (e₂ _) = e₁ y
      rw [key]; simp

theorem flagEx : FlagNonOrdinaryVanishing.FlagEx := by
  intro E _ _ w W₁ W₂ h12 h1 h2
  have hle : Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ ≤ 4 := by
    have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
  have hW1 : Module.finrank (DefiniteUnitaryGroup.Ew E w) (FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E w) 4 1) = Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ := by
    rw [finrank_Wd (by norm_num), h1]
  have wd : FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E w) 4 1 ≤ FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E w) 4 3 := fun x hx => mem_Wd.2 fun i hi => mem_Wd.1 hx i (by omega)
  obtain ⟨e, he1, he3⟩ : ∃ e : VLf w ≃ₗ[DefiniteUnitaryGroup.Ew E w] VLf w, (FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E w) 4 1).map e.toLinearMap = W₁ ∧
      (FirstCoordsSubspace (DefiniteUnitaryGroup.Ew E w) 4 3).map e.toLinearMap ≤ W₂ := by
    rcases (show Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ = 3 ∨ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ = 4 by omega) with h3 | h4
    · obtain ⟨e, a, b⟩ := flag_equiv _ _ W₁ W₂ wd h12 hW1 (by rw [finrank_Wd (by norm_num), h3])
      exact ⟨e, a, b.le⟩
    · obtain ⟨e, a⟩ := exists_equiv' _ W₁ hW1
      have : W₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4, Module.finrank_fin_fun])
      exact ⟨e, a, this ▸ le_top⟩
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu.ne_zero, fun z => ?_, fun x hx => ?_⟩
  · show z ∈ W₁ ↔ ∃ x, Fin.tail x = 0 ∧ z = LinearMap.toMatrix' e.toLinearMap *ᵥ x
    simp only [LinearMap.toMatrix'_mulVec]
    rw [← he1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, funext fun i => mem_Wd.1 hx i.succ (by simp), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, mem_Wd.2 fun i hi => ?_, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = j.succ := ⟨⟨i.val - 1, by omega⟩, by ext; simp; omega⟩
      exact congrFun hx j
  · show LinearMap.toMatrix' e.toLinearMap *ᵥ x ∈ W₂
    rw [LinearMap.toMatrix'_mulVec]
    refine he3 ⟨x, mem_Wd.2 fun i hi => ?_, rfl⟩
    obtain rfl : i = 3 := by ext; simp; omega
    exact congrFun hx 0

theorem nonOrdinaryVanishingLine_holds : NonOrdinaryVanishing.NonOrdinaryVanishingLine := FlagNonOrdinaryVanishing.nonOrdinaryVanishingLine_of_flag flagEx

theorem nonOrdinaryVanishing_holds : OrdinaryNonOrdinaryFamilies.HeckeResultantVanishing := NonOrdinaryVanishing.nonOrdinaryVanishing_of_line nonOrdinaryVanishingLine_holds

end FlagExistence
end MiddleDegreeVanishing
end
end
