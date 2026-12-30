import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (ez um IsComplexConjugation₄ SplC normOfPlaceUnder du md zO)
open scoped Classical Matrix Pointwise Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AbelianSurfaceModularity.LatticeRepresentationDictionary
variable {l : ℕ} [Fact l.Prime] {s : Rep 2 ℤ_[l]} {H : Subgroup G} {g : G}

lemma padicIntToAlgClosure_injective₂ : Function.Injective (zq l) := fun a b e => by
  have : algebraMap ℚ_[l] (Ql l) a = algebraMap ℚ_[l] (Ql l) b := e
  exact PadicInt.ext (by exact (algebraMap ℚ_[l] (Ql l)).injective this) 

lemma norm_padicIntToAlgClosure₂ (x : ℤ_[l]) : ‖zq l x‖ = ‖x‖ := by
  show ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ = _
  rw [norm_algebraMap']; rfl

lemma toZ_eq {x y : ℤ_[l]} (h : ‖zq l x - zq l y‖ < 1) : PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← map_sub, norm_padicIntToAlgClosure₂] at h
  have : x - y ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.2 h
  exact sub_eq_zero.1 (by simpa [RingHom.mem_ker] using this)

lemma up_val (g : G) : (up s g).val = (s g).val.map (zq l) := rfl
lemma generic_dualRep_val (g : G) : (gen (du s) g).val = ((s g)⁻¹.val)ᵀ.map (zq l) := rfl
lemma modReduction_val_eq_map (g : G) : (md s g).val = (s g).val.map PadicInt.toZMod := rfl

lemma up_one : up s g = 1 ↔ s g = 1 := by
  constructor
  · intro h
    apply Units.ext; ext i j
    apply padicIntToAlgClosure_injective₂
    have := congrArg (fun A : GL (Fin 2) (Ql l) => A.val i j) h
    simp only [up_val, Units.val_one] at this
    simpa [Matrix.one_apply, apply_ite (zq l)] using this
  · intro h; simp [up, h]

lemma hom_of (h : IsHom H (up s)) : IsHom H s := fun a ha b hb => by
  apply Units.ext; ext i j
  apply padicIntToAlgClosure_injective₂
  have := congrArg (fun A : GL (Fin 2) (Ql l) => A.val i j) (h a ha b hb)
  simpa [up_val, Matrix.mul_apply] using this

lemma isHom_modReduction_of_isHom (h : IsHom H s) : IsHom H (md s) := fun a ha b hb => by
  simp [md, h a ha b hb]

lemma up_hom (h : IsHom H s) : IsHom H (up s) := fun a ha b hb => by
  simp [up, h a ha b hb]

lemma dualRep_eq_one_iff : du s g = 1 ↔ s g = 1 := ((EllipticTateModule.du' l ⊤ s).1 g).2.2.symm

lemma unr {k : Fld} {P : Ideal Zb} (h : Unram k P (up s)) : Unram k P (du s) := fun g hg =>
  dualRep_eq_one_iff.2 (up_one.1 (h g hg))

lemma gen_inv (h : IsHom H s) (hg : g ∈ H) : (gen (du s) g).val = ((up s g⁻¹).val)ᵀ := by
  rw [generic_dualRep_val, up_val, EllipticTateModule.BigImagePersistence.hom_inv h hg]; rfl

lemma rep {k : Fld} (hh : IsHom (Gal k) (up s)) (hc : ContinuousOn (fun g => (up s g).val) (Gal k)) :
    IsRep (Gal k) (du s) := by
  have hs := hom_of hh
  refine ⟨EllipticTateModule.TorsionGaloisAction.isHom_dualRep hs, ?_⟩
  have c1 : ContinuousOn (fun g : G => ((up s g⁻¹).val)ᵀ) (Gal k) :=
    continuous_id.matrix_transpose.comp_continuousOn (hc.comp continuous_inv.continuousOn fun g hg => inv_mem hg)
  exact c1.congr fun g hg => gen_inv hs hg

lemma padicIntToAlgClosure_one_apply (i j : Fin 2) : zq l ((1 : SquareMatrix₄ 2 ℤ_[l]) i j) = (1 : SquareMatrix₄ 2 (Ql l)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

lemma fz (hh : IsHom H (up s)) (hc : ContinuousOn (fun g => (up s g).val) H) : EllipticTateModule.IsOpenKernelHom H (md s) := by
  have hs := hom_of hh
  refine ⟨isHom_modReduction_of_isHom hs, ?_⟩
  let O : Set (SquareMatrix₄ 2 (Ql l)) := ⋂ i, ⋂ j, {M | ‖M i j - (1 : SquareMatrix₄ 2 (Ql l)) i j‖ < 1}
  have oO : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt (((continuous_id.matrix_elem i j).sub continuous_const).norm) continuous_const
  have s1 : s 1 = 1 := by simpa using hs 1 H.one_mem 1 H.one_mem
  have m1 : (up s 1).val ∈ O := by
    rw [up_one.2 s1]; simp [O]
  obtain ⟨u, ou, hu, hi⟩ := mem_nhdsWithin.1 (hc 1 H.one_mem (oO.mem_nhds m1))
  obtain ⟨N, fN, hN⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (ou.mem_nhds hu)
  refine ⟨N, fN, fun g hg => ?_⟩
  have h0 : (up s g).val ∈ O := hi ⟨hN hg.2, hg.1⟩
  apply Units.ext; ext i j
  have h2 : ‖(up s g).val i j - (1 : SquareMatrix₄ 2 (Ql l)) i j‖ < 1 := Set.mem_iInter.1 (Set.mem_iInter.1 h0 i) j
  rw [← padicIntToAlgClosure_one_apply] at h2
  have := toZ_eq h2
  simp only [modReduction_val_eq_map, Matrix.map_apply, Units.val_one]
  rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

lemma conj_up (X : GL (Fin 2) ℤ_[l]) (g : G) (i j : Fin 2) :
    (Matrix.GeneralLinearGroup.map (zq l) X * up s g * (Matrix.GeneralLinearGroup.map (zq l) X)⁻¹).val i j =
      zq l ((X * s g * X⁻¹).val i j) := by
  have : Matrix.GeneralLinearGroup.map (zq l) X * up s g * (Matrix.GeneralLinearGroup.map (zq l) X)⁻¹ =
      Matrix.GeneralLinearGroup.map (zq l) (X * s g * X⁻¹) := by simp [up, map_mul, map_inv]
  rw [this]; rfl

lemma conj_modReduction_apply (X : GL (Fin 2) ℤ_[l]) (g : G) (i j : Fin 2) :
    (Matrix.GeneralLinearGroup.map PadicInt.toZMod X * md s g * (Matrix.GeneralLinearGroup.map PadicInt.toZMod X)⁻¹).val i j =
      PadicInt.toZMod ((X * s g * X⁻¹).val i j) := by
  have : Matrix.GeneralLinearGroup.map PadicInt.toZMod X * md s g * (Matrix.GeneralLinearGroup.map PadicInt.toZMod X)⁻¹ =
      Matrix.GeneralLinearGroup.map PadicInt.toZMod (X * s g * X⁻¹) := by simp [md, map_mul, map_inv]
  rw [this]; rfl

lemma frob_ex {k' : Fld} {P : Ideal Zb} (sp : SplC l k') (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ φ, IsFrob ⊥ P φ ∧ φ ∈ loc k' P := by
  obtain ⟨φ, h⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  have h1 := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hP h).1
  exact ⟨φ, h, h1.1, sp P hP hl h1.1⟩

lemma dual_red : TotallyRealModularity.DualRed H (du s) (md s) := ⟨EllipticTateModule.InertiaUnipotent.io l, 1, fun g _ => by
  simp [EllipticTateModule.InertiaUnipotent.red_eq, EllipticTateModule.InertiaUnipotent.transposeInverse_val]⟩

lemma det_res {k : Fld} (dt : ∀ g ∈ Gal k, (s g).val.det = EllipticTateModule.ez l g) {g : G} (hg : g ∈ Gal k) :
    eps l g * (gen (du s) g).val.det = 1 := by
  rw [EllipticTateModule.SolubleExtensionBadPlaces.det_gen_dual]
  show EllipticTateModule.SolubleExtensionBadPlaces.cO l (EllipticTateModule.ez l g : ℤ_[l]) * _ = 1
  rw [← map_mul, ← dt g hg, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]

lemma det_modReduction_eq_cyclotomic {k : Fld} (dt : ∀ g ∈ Gal k, (s g).val.det = EllipticTateModule.ez l g) {g : G} (hg : g ∈ Gal k) :
    (md s g).val.det = TotallyRealModularity.eb l g := by
  rw [modReduction_val_eq_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dt g hg]; rfl

lemma ord_d {k k' : Fld} {P : Ideal Zb} (kk : k ≤ k') (sp : SplC l k') (od : IsOrdinaryDistinguished₂ k s) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) : TotallyRealModularity.IsOrdinaryDistinguished k' P (md s) := by
  obtain ⟨X, a, b, c⟩ := od P hP hl
  obtain ⟨φ, h, h1⟩ := frob_ex sp hP hl
  refine ⟨Matrix.GeneralLinearGroup.map PadicInt.toZMod X, fun g hg => ?_, fun g hg => ?_, φ, h1, fun e => ?_⟩
  · rw [conj_modReduction_apply, a g (loc_mono kk hg), map_zero]
  · rw [conj_modReduction_apply, b g ⟨hg.1, Gal_anti kk hg.2⟩, map_one]
  · rw [conj_modReduction_apply] at e
    have u := (c φ h (Gal_anti kk h1.2)).map PadicInt.toZMod
    rw [map_sub, map_pow, map_one, e, sub_self] at u
    exact not_isUnit_zero u

lemma tri {k k' : Fld} {P : Ideal Zb} (kk : k ≤ k') (sp : SplC l k') (od : IsOrdinaryDistinguished₂ k s) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) : ∃ X : GL (Fin 2) (Ql l),
    (∀ g ∈ loc k' P, (X * gen (du s) g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal k', (X * gen (du s) g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ loc k' P, ¬ ‖(X * gen (du s) g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1 := by
  obtain ⟨X, a, b, c⟩ := od P hP hl
  obtain ⟨φ, h, h1⟩ := frob_ex sp hP hl
  refine TotallyRealModularity.Se.tri_of (ρ := up s) (Y := 1) (X₀ := Matrix.GeneralLinearGroup.map (zq l) X)
    (H := loc k' P) (I := Ine P ⊓ Gal k') (fun g hg => ⟨Ine_le_Dec P hg.1, hg.2⟩) (fun g _ => ?_) (fun g hg => ?_)
    (fun g hg => ?_) ⟨φ, h1, ?_⟩
  · have : (up s g)⁻¹ = Matrix.GeneralLinearGroup.map (zq l) (s g)⁻¹ := by simp [up, map_inv]
    rw [this]; simp only [Units.val_one, one_mul, inv_one, mul_one]; rfl
  · rw [conj_up, a g (loc_mono kk hg), map_zero]
  · rw [conj_up, b g ⟨hg.1, Gal_anti kk hg.2⟩, map_one]
  · rw [conj_up, ← map_pow, ← map_one (zq l), ← map_sub, norm_padicIntToAlgClosure₂,
      PadicInt.isUnit_iff.1 (c φ h (Gal_anti kk h1.2))]
    exact lt_irrefl _

end AbelianSurfaceModularity.LatticeRepresentationDictionary
