import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.CongruentRoots
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.OrbitSum
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SmoothRepresentations.Admissibility
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.Admissibility
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.CommutingOperators
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
open ArtinGalois.Fam (gE ringZPow)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem integerPower_eq_zpow {K : Type} [Field K] (a : K) (e : ℤ) : ringZPow a e = a ^ e := by
  unfold ArtinGalois.Fam.ringZPow
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [Ring.inverse_eq_inv', inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

theorem rpow_eq_map_integerPower {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) {r : ℝ} (z : ℤ) (h : r = (z : ℝ)) :
    (((q : ℝ) ^ r : ℝ) : ℂ) = ι (ringZPow (q : Ql p) z) := by
  rw [integerPower_eq_zpow, map_zpow₀, map_natCast, h, Real.rpow_intCast]
  push_cast
  rfl

theorem triangular_exponent_cast (j b : ℕ) :
    ((j : ℝ) * (j - 1) / 2 - j * b) = (((((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * b : ℕ) : ℤ)) : ℤ) : ℝ) := by
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul j b,
    Nat.cast_div (Nat.even_mul_pred_self j).two_dvd (by norm_num)]
  rcases j with _ | k <;> simp

theorem eM_cast (j : ℕ) : ((j : ℝ) * (j + 1) / 2) = ((((j * (j + 1) / 2 : ℕ) : ℤ)) : ℝ) := by
  rw [Int.cast_natCast, Nat.cast_div (Nat.even_mul_succ_self j).two_dvd (by norm_num)]
  push_cast
  rfl

theorem mz {i : ℕ} (m : ℕ) : IsBlockPositivePredicate i (pz (n := N) m) := fun a b ha hb h => by
  simp only [pz] at h ⊢; omega

def EJs (σ : LocalCorrespondence.Irr x N) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Submodule ℂ σ.V where
  carrier := ParahoricEigenvectors σ i c ϖ χ
  add_mem' := fun {u w} hu hw g hg => by rw [map_add, hu g hg, hw g hg, smul_add]
  zero_mem' := fun g hg => by rw [map_zero, smul_zero]
  smul_mem' := fun r u hu g hg => by rw [map_smul, hu g hg, smul_comm]

instance finiteDimensional_parahoric_eigenspace (σ : LocalCorrespondence.Irr x N) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : FiniteDimensional ℂ (EJs σ i c ϖ χ) := by
  have := ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds x N i c σ ϖ χ
  rwa [show ParahoricEigenvectors σ i c ϖ χ = (EJs σ i c ϖ χ : Set σ.V) from rfl, Submodule.span_eq] at this

section
variable (σ : LocalCorrespondence.Irr x N) (i : ℕ) {c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)

def EigenspaceHeckeOperator (m : ℕ) : Module.End ℂ (EJs σ i c ϖ χ) :=
  (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m)).restrict fun v hv => by
    rw [← heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz m)]
    exact heckeOperator_diagonal_mem_eigenspace hχ hc (mz m) hv

def HeckeOnInvertiblePart (m : ℕ) : Module.End ℂ (InvertibleEigenSubmodule σ i c ϖ χ hχ.1) :=
  (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m)).restrict fun v hv => HJ_mem_invertiblePartEigenspace hχ hc (mz m) hv

theorem MI_le_EJs : InvertibleEigenSubmodule σ i c ϖ χ hχ.1 ≤ EJs σ i c ϖ χ := fun v hv => hv.1

theorem coe_HE_eq_HJ (m : ℕ) (v : EJs σ i c ϖ χ) : (EigenspaceHeckeOperator σ i hχ hc m v : σ.V) = LeviHeckeOnRepresentation σ i χ hχ.1 (pz m) v.1 := rfl

include hc in
theorem HJ_pz_zero_apply {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) : LeviHeckeOnRepresentation σ i χ hχ.1 (pz 0) v = v := by
  rw [← heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz 0), hsum hχ hc (mz 0) hv]
  have h1 : dg (n := N) ϖ (pz 0) = 1 := Units.ext (by rw [uniformizerDiagonal_val₂]; ext a b; simp [dv, pz, Matrix.one_apply, Matrix.diagonal_apply])
  have ho : MulAction.orbit (ParahoricCongruenceSubgroup (x := x) (n := N) i c ϖ) ((dg ϖ (pz 0) : GL (Fin N) x.K) : GL (Fin N) x.K ⧸ ParahoricCongruenceSubgroup (x := x) (n := N) i c ϖ) =
      {((1 : GL (Fin N) x.K) : GL (Fin N) x.K ⧸ ParahoricCongruenceSubgroup (x := x) (n := N) i c ϖ)} := by
    rw [h1]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨k, rfl⟩
    show ((k.1 * 1 : GL (Fin N) x.K) : GL (Fin N) x.K ⧸ ParahoricCongruenceSubgroup (x := x) (n := N) i c ϖ) = _
    refine (QuotientGroup.eq.2 ?_).symm
    simp [k.2]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (ParahoricCongruenceSubgroup (x := x) (n := N) i c ϖ) 1
  rw [ho, finsum_mem_singleton, hy, one_mul, hv _ y.2, smul_smul, inv_mul_cancel₀, one_smul]
  exact chi_ne fun e => by have := valuation_secondBlockDet_eq_one hχ.1 hc y.2; simp [e] at this

theorem HE_zero_eq_one : EigenspaceHeckeOperator σ i hχ hc 0 = 1 := LinearMap.ext fun v => Subtype.ext (HJ_pz_zero_apply σ i hχ hc v.2)

theorem HM_zero_eq_one : HeckeOnInvertiblePart σ i hχ hc 0 = 1 := LinearMap.ext fun v => Subtype.ext (HJ_pz_zero_apply σ i hχ hc v.2.1)

theorem commute_HM_of_generic (hF : InvertiblePartIsoJacquet) (hg : σ.Generic) (hi : i ≤ N) (m m' : ℕ) :
    Commute (HeckeOnInvertiblePart σ i hχ hc m) (HeckeOnInvertiblePart σ i hχ hc m') := by
  obtain ⟨T, hT, hTc⟩ := ArtinGalois.ParahoricJacquetModule.jacComm_holds x N i c σ hg hi ϖ χ hχ
  obtain ⟨hinj, himg, F3⟩ := hF x N i c σ hg hi hc ϖ χ hχ
  refine LinearMap.ext fun v => Subtype.ext (hinj (HeckeOnInvertiblePart σ i hχ hc m (HeckeOnInvertiblePart σ i hχ hc m' v)).2
    (HeckeOnInvertiblePart σ i hχ hc m' (HeckeOnInvertiblePart σ i hχ hc m v)).2 ?_)
  have hy : (Submodule.Quotient.mk v.1 : Jac σ i) ∈ JacquetModuleEigenspace σ i χ := by
    rw [← SetLike.mem_coe, ← himg]; exact ⟨v.1, v.2, rfl⟩
  let y : JacquetModuleEigenspace σ i χ := ⟨_, hy⟩
  have hQ : ∀ (k : ℕ) (z : JacquetModuleEigenspace σ i χ), (T (lp k ϖ) z : Jac σ i) = LeviHeckeOnJacquet σ i χ hχ.1 (pz k) z := fun k z => by
    rw [hT _ ⟨k, Or.inl rfl⟩, lp_eq, heckeOnJacquet_eq_leviHeckeOnJacquet]
  show (Submodule.Quotient.mk (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m) (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m') v.1)) : Jac σ i) =
    Submodule.Quotient.mk (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m') (LeviHeckeOnRepresentation σ i χ hχ.1 (pz m) v.1))
  rw [mk_leviHeckeOnRepresentation hχ.1 (mz m) F3, mk_leviHeckeOnRepresentation hχ.1 (mz m') F3, mk_leviHeckeOnRepresentation hχ.1 (mz m') F3, mk_leviHeckeOnRepresentation hχ.1 (mz m) F3]
  simp only [LinearMap.smul_apply, map_smul]
  rw [show (Submodule.Quotient.mk v.1 : Jac σ i) = y from rfl, ← hQ m', ← hQ m, ← hQ m, ← hQ m']
  rw [show T (lp m ϖ) (T (lp m' ϖ) y) = T (lp m' ϖ) (T (lp m ϖ) y) from
    LinearMap.congr_fun (hTc _ _ ⟨m, Or.inl rfl⟩ ⟨m', Or.inl rfl⟩) y]
  rw [smul_comm]

include hc in
theorem unit_le : ∀ v ∈ gE (EigenspaceHeckeOperator σ i hχ hc i) {a | a ≠ 0}, v.1 ∈ InvertiblePartEigenspace σ i c ϖ χ := by
  set Z := EigenspaceHeckeOperator σ i hχ hc i with hZ
  set R := gE Z {a : ℂ | a ≠ 0} with hR
  have hinv : ∀ w ∈ R, Z w ∈ R := fun w hw => by
    have hle : R ≤ R.comap Z := iSup₂_le fun a ha u hu =>
      mem_gE ha (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl Z) a hu)
    exact hle hw
  have hinj : Function.Injective (Z.restrict hinv) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact Subtype.ext (gE_single (a := 0) (by simp)
      (mem_maxGenEigenspace_iff_exists_pow.2 ⟨1, by simpa using congrArg Subtype.val hw⟩) w.2)
  have hs := LinearMap.injective_iff_surjective.1 hinj
  have hpow : ∀ (m : ℕ) (v : R), ∃ u : R, ((CentralHeckeEndomorphism σ i ϖ) ^ m) u.1.1 = v.1.1 := by
    intro m
    induction m with
    | zero => exact fun v => ⟨v, rfl⟩
    | succ k ih =>
      intro v
      obtain ⟨u, hu⟩ := ih v
      obtain ⟨u', rfl⟩ := hs u
      refine ⟨u', ?_⟩
      rw [pow_succ, Module.End.mul_apply, ← heckeOperator_eq_centralHeckeEndomorphism hχ hc u'.1.2, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz i)]
      exact hu
  intro v hv
  refine ⟨v.2, fun m => ?_⟩
  obtain ⟨u, hu⟩ := hpow m ⟨v, hv⟩
  exact ⟨u.1.1, u.1.2, by rw [zOp_eq hχ.1, ← Module.End.coe_pow]; exact hu⟩

theorem gEv_iff_mem_maxGenEigenspace_HM (m : ℕ) (a : ℂ) (v : InvertibleEigenSubmodule σ i c ϖ χ hχ.1) :
    GEv (⇑(LeviHeckeOnRepresentation σ i χ hχ.1 (pz m))) a v.1 ↔ v ∈ (HeckeOnInvertiblePart σ i hχ hc m).maxGenEigenspace a := by
  rw [genEigenvector_iff_exists_pow, ← mem_maxGenEigenspace_iff_exists_pow]
  exact map_mem_maxGenEigenspace_iff (InvertibleEigenSubmodule σ i c ϖ χ hχ.1).subtype Subtype.val_injective (fun w => rfl) a v

theorem genEigenvec_central_iff (a : ℂ) (v : InvertibleEigenSubmodule σ i c ϖ χ hχ.1) :
    GEv (centralBlockOperator σ i ϖ) a v.1 ↔ v ∈ (HeckeOnInvertiblePart σ i hχ hc i).maxGenEigenspace a := by
  rw [zOp_eq hχ.1, genEigenvector_iff_exists_pow, ← mem_maxGenEigenspace_iff_exists_pow]
  refine map_mem_maxGenEigenspace_iff (InvertibleEigenSubmodule σ i c ϖ χ hχ.1).subtype Subtype.val_injective (fun w => ?_) a v
  show CentralHeckeEndomorphism σ i ϖ w.1 = LeviHeckeOnRepresentation σ i χ hχ.1 (pz i) w.1
  rw [← heckeOperator_eq_centralHeckeEndomorphism hχ hc w.2.1, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz i)]

theorem parahoric_hecke_diagonal_eq (m : ℕ) : hkJ σ i χ (lp m ϖ) = ⇑(LeviHeckeOnRepresentation σ i χ hχ.1 (pz m)) :=
  funext fun v => by rw [lp_eq, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz m)]

theorem hkJ_lp_mul_lm_eq_HJ (j : ℕ) : hkJ σ i χ (lp i ϖ * lm i j ϖ) = ⇑(LeviHeckeOnRepresentation σ i χ hχ.1 (pz (i + j))) :=
  funext fun v => by rw [lp_eq, lm_eq, ← dg_central_mul_dg_eq, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz _)]

end

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
