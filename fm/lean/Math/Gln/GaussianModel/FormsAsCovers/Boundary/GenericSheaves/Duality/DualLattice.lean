import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Chain NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open Matrix hiding vec diag
open FinitePlaceVanishing (sight density density_pos)
open Grand.Cusp (dual)

variable {n N : ℕ}

theorem dualGL_adelic (x : Global.Frame n) : dualGL (adelic x) = adelic (dual x.1, dual x.2) := by
  refine GeneralLinearGroup.ext fun i j => ?_
  change (adelic x)⁻¹.1 j i = (adelic _).1 i j
  rw [← map_inv, adelic_apply, adelic_apply]; rfl

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {c : Chain n} {x : Global.Frame n}

variable (n) in
theorem exists_gram : ∃ U : GL (Fin n) ℤ, ∀ v, U.1 *ᵥ (coords n).vec v = (coords n).covec v :=
  let e := ((coords n).vec.symm.trans (coords n).covec).toIntLinearEquiv
  ⟨(mulVec_surjective_iff_isUnit (A := LinearMap.toMatrix' e.toLinearMap) |>.1 fun v => ⟨e.symm v, by simp⟩).unit, by simp [e]⟩

variable (n) in
@[irreducible] def gram : GL (Fin n) ℤ := (exists_gram n).choose

theorem gram_vec (v) : (gram n).1 *ᵥ (coords n).vec v = (coords n).covec v := by rw [gram]; exact (exists_gram n).choose_spec v

theorem dual_gram : dual (gram n) = (gram n)⁻¹ := by
  rw [← _root_.inv_inj, inv_inv]
  refine Units.ext <| mulVec_injective <| funext <| (coords n).vec.surjective.forall.2 fun w => dotProduct_eq _ _ <| (coords n).vec.surjective.forall.2 fun v => ?_
  change ((gram n).1ᵀ *ᵥ _) ⬝ᵥ _ = _
  rw [mulVec_transpose, ← dotProduct_mulVec, gram_vec, gram_vec, dotProduct_comm, Coords.pair, Coords.pair, dotProduct_comm]

variable (n) in
def gramFrame : Global.Frame n := (intCastGL ℝ (gram n), intCastGL Zhat (gram n))

def flip (x : Global.Frame n) : Global.Frame n := (gramFrame n)⁻¹ * (dual x.1, dual x.2) * gramFrame n

@[simp] theorem flip_flip : flip (flip x) = x := by
  have (R : Type) [CommRing R] : dual (intCastGL R (gram n)) = (intCastGL R (gram n))⁻¹ := by rw [intCastGL, ← Grand.Cusp.map_dual, dual_gram, map_inv]
  simp [flip, gramFrame, this, mul_assoc]

theorem val_flip : (flip x).1⁻¹.1 = (gramFrame n).1⁻¹.1 * x.1.1ᵀ * (gramFrame n).1.1 := by
  rw [flip, Prod.fst_mul, Prod.fst_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc]; rfl

theorem density_flip : density (flip x).1 = (density x.1)⁻¹ := by
  have : GeneralLinearGroup.det (flip x).1 = (GeneralLinearGroup.det x.1)⁻¹ := by simp [flip]
  have := congrArg Units.val this
  simp only [GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] at this
  simp [density, this]

variable (n) in
theorem exists_scalar : ∃ a, twist n * dualGL (ratGL (coords n).mat) * adelic (gramFrame n) = multGL n a * ratGL (coords n).mat := by
  obtain ⟨a, e⟩ : ∃ a, ∀ x : 𝓞 (Fld n), fieldLinearForm n (a * x) = (coords n).tr x := by
    obtain ⟨a, e⟩ := ((Algebra.traceForm ℚ (Fld n)).toDual (traceForm_nondegenerate _ _)).surjective
      ((integralBasis (Fld n)).constr ℚ fun i => ((coords n).tr (RingOfIntegers.basis _ i) : ℚ))
    refine ⟨(fdiff n).1⁻¹ * a, fun x => ?_⟩
    rw [fieldLinearForm_eq_trace, mul_assoc, mul_inv_cancel_left₀ (fdiff n).ne_zero]
    refine (LinearMap.congr_fun e x).trans ?_
    conv_rhs => rw [← (RingOfIntegers.basis _).sum_repr x]; simp only [map_sum, map_zsmul]
    simp [Module.Basis.constr_apply_fintype, integralBasis_repr_apply]
  have key : (intCastGL ℚ (gram n)).1 = (coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1 := by
    have (w v : Fin n → ℤ) : ((w ⬝ᵥ (gram n).1 *ᵥ v : ℤ) : ℚ) =
        (fun i => (w i : ℚ)) ⬝ᵥ ((coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1) *ᵥ fun i => (v i : ℚ) := by
      obtain ⟨v, rfl⟩ := (coords n).vec.surjective v
      obtain ⟨w, rfl⟩ := (coords n).vec.surjective w
      simp only [← mulVec_mulVec]
      rw [gram_vec, dotProduct_mulVec, vecMul_transpose, Coords.mat_vec, Coords.mat_vec, mult_restrictionCoordinates, ← fieldLinearForm_dot, dotProduct_comm, Coords.pair, ← e,
        dotProduct_smul, dotProduct_comm]
      simp [dotProduct]
    generalize (coords n).mat.1ᵀ * (twistIn n ℚ).1 * mult n a * (coords n).mat.1 = A at this
    ext i j
    simpa [intCastGL, dotProduct, mulVec, Pi.single_apply] using this (Pi.single i 1) (Pi.single j 1)
  have := HasField.neZero n
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => (intCastGL ℚ (gram n)).ne_zero (by simp [key, z])
  have k : intCastGL ℚ (gram n) = (dual (coords n).mat)⁻¹ * twistIn n ℚ * unitsMulGL n a * (coords n).mat := Units.ext (by rw [key, ← val_unitsMulGL]; rfl)
  have t : ratGL (twistIn n ℚ) = twist n := GeneralLinearGroup.ext fun i j => by
    change algebraMap ℚ 𝔸 ((twistIn n ℚ).1 i j) = (twistIn n 𝔸).1 i j
    by_cases e : i = j <;> simp [twistIn, e]
  refine ⟨a, ?_⟩
  rw [gramFrame, Tests.Cusp.adelic_int, k, multGL_eq]
  simp only [map_mul, map_inv, t, show ratGL (dual (coords n).mat) = dualGL (ratGL (coords n).mat) from rfl]
  nth_rw 1 [← twist_inv]; group

theorem toGL_flip (m : x ∈ frames n) : Frame.toGL (flip x) = inverseTransposeOverField (Frame.toGL x) := by
  obtain ⟨a, e⟩ := exists_scalar n
  have comm : Commute (inverseTransposeOverField (Frame.toGL x)) (multGL n a) := mem_linearGL.1 (inverseTransposeOverField_mem m) a
  rw [← comm.symm.inv_mul_cancel, ← mul_inv_eq_of_eq_mul e]
  simp only [Frame.toGL, flip, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul adelic, map_inv adelic, ← dualGL_adelic, inverseTransposeOverField_eq, map_mul dualGL,
    map_inv dualGL]
  nth_rw 3 [← twist_inv]; group

theorem flip_mem (m : x ∈ frames n) : flip x ∈ frames n := Subgroup.mem_comap.2 (toGL_flip m ▸ inverseTransposeOverField_mem m)

theorem same_flip (f : c.IsFixed) : Same (look (FinitePlaceVanishing.turn x • c.fieldMirror) (gramFrame n)) (sight c.fieldMirror (flip x)) := by
  obtain ⟨a, e⟩ := exists_scalar n
  rw [FinitePlaceVanishing.sight_eq]
  convert (f.isFixed_fieldMirror.same a⁻¹).smul (ratGL (coords n).mat * adelic (flip x))⁻¹ using 1
  rw [look, smul_smul, smul_smul, map_inv, ← mul_inv_eq_of_eq_mul e]
  congr 1
  simp only [FinitePlaceVanishing.turn, flip, map_mul, map_inv, ← dualGL_adelic]
  nth_rw 1 [← twist_inv]; group

variable (f : c.IsFixed) (s : Stays (sight c x))
include f s

theorem stays_flip : Stays (sight c.fieldMirror (flip x)) ∧ duration (sight c.fieldMirror (flip x)) = density x.1 * duration (sight c x) ∧
    ∀ i, left (sight c.fieldMirror (flip x)) i = density x.1 * right (sight c x) i := by
  obtain ⟨s₁, d₁, a₁⟩ := FinitePlaceVanishing.stays_turn s
  obtain ⟨s₂, d₂, a₂, -⟩ := change_basis (c := FinitePlaceVanishing.turn x • c.fieldMirror) (x := 1) (y := gramFrame n) (γ := gram n) (by simpa [look] using s₁) (one_mul _).symm
  obtain ⟨s₃, -, -, -, -, d₃, a₃, -⟩ := same_data (same_flip (x := x) f)
  have one (c : Chain n) : look c 1 = c := by simp [look]
  exact ⟨s₃.1 s₂, by rw [← d₃, d₂, one, d₁], fun i => by rw [left, ← a₃, a₂, one, a₁, gram_vec]; rfl⟩

theorem right_flip (i) : right (sight c.fieldMirror (flip x)) i = density x.1 * left (sight c x) i := by
  have := (stays_flip f.isFixed_fieldMirror (stays_flip f s).1).2.2 i
  rw [flip_flip, Chain.fmirror_fmirror, density_flip] at this
  rw [this, mul_inv_cancel_left₀ (density_pos _).ne']

theorem accurate_flip [NeZero N] (a : Accurate (sight c x) N) (l : c.zp N < duration (sight c x)) :
    Accurate (sight c.fieldMirror (flip x)) N ∧ c.fieldMirror.zp N = density x.1 * c.zp N := by
  have one (c : Chain n) : look c 1 = c := by simp [look]
  rw [← FinitePlaceVanishing.zp_auxiliary_chain_eq (c := c) (y := x)] at l ⊢
  constructor
  · rw [← (same_data (same_flip (x := x) f)).2.2.2.2.2.2.2]
    refine (same_tube (x := 1) (Tests.Cusp.span_rat (γ := intCastGL ℚ (gram n)) (by rw [gramFrame, Tests.Cusp.adelic_int, map_one, one_mul])) ?_ ?_).2.1 <;> rw [one]
    exacts [(FinitePlaceVanishing.stays_turn s).1, FinitePlaceVanishing.accurate_congr s.mirror (FinitePlaceVanishing.stays_turn s).1 FinitePlaceVanishing.stab_turn (a.mirror s (NeZero.ne N) l)]
  rw [← s.mirror_zp_eq_of_min_lt_duration (NeZero.ne N) (min_lt_of_left_lt l), sight, ← view_toGL, view_mirror_zParameter, fmirror_zp_eq_mirror_zp, ← mul_assoc]
  have : absDet (Frame.toGL x) = |x.1.1.det| := by simpa [Frame.toGL] using! absDet_joinGL x.1 ⟨x.2, rfl⟩
  rw [this, density, inv_mul_cancel₀ (abs_ne_zero.2 x.1.det_ne_zero), one_mul]

end FormsAsCovers.Boundary.Long.Mirror
