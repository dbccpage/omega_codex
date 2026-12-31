import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPowerBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorPowerSectionSmul
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ZeroCocyclesGlobalSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.SerreVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.IndependenceOfCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj

set_option autoImplicit false

universe u

open CategoryTheory Opposite AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace S1Sketch

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

noncomputable abbrev rM (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') : Γ(M, W') → Γ(M, W) :=
  fun x => M.presheaf.map (homOfLE h).op x

noncomputable abbrev rO {W W' : X.Opens} (h : W ≤ W') : Γ(X, W') → Γ(X, W) :=
  fun a => X.presheaf.map (homOfLE h).op a

theorem moduleRes_moduleRes (M : X.Modules) {W₁ W₂ W₃ : X.Opens} (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) (x : Γ(M, W₃)) :
    rM M h₁ (rM M h₂ x) = rM M (h₁.trans h₂) x := by
  show (M.presheaf.map _ ≫ M.presheaf.map _) x = _
  rw [← M.presheaf.map_comp]
  rfl

theorem moduleRes_proof_irrel (M : X.Modules) {W₁ W₂ : X.Opens} (h h' : W₁ ≤ W₂) (x : Γ(M, W₂)) : rM M h x = rM M h' x := rfl

theorem moduleRes_refl (M : X.Modules) {W : X.Opens} (h : W ≤ W) (x : Γ(M, W)) : rM M h x = x := by
  show (M.presheaf.map (homOfLE h).op) x = x
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op W)), M.presheaf.map_id]
  rfl

theorem rM_smul (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') (a : Γ(X, W')) (x : Γ(M, W')) :
    rM M h (a • x) = rO h a • rM M h x :=
  Scheme.Modules.map_smul M (homOfLE h) a x

theorem rM_add (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') (x y : Γ(M, W')) :
    rM M h (x + y) = rM M h x + rM M h y := map_add _ _ _

theorem moduleRes_bijective_of_ge (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') (h' : W' ≤ W) :
    Function.Bijective (rM M h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨rM M h', fun x => ?_, fun x => ?_⟩
  · show rM M h' (rM M h x) = x
    rw [moduleRes_moduleRes, moduleRes_refl]
  · show rM M h (rM M h' x) = x
    rw [moduleRes_moduleRes, moduleRes_refl]

theorem restrictionMap_restrictionMap {W₁ W₂ W₃ : X.Opens} (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) (a : Γ(X, W₃)) :
    rO h₁ (rO h₂ a) = rO (h₁.trans h₂) a := by
  show (X.presheaf.map _ ≫ X.presheaf.map _) a = _
  rw [← X.presheaf.map_comp]
  rfl

theorem restrictionMap_irrel {W₁ W₂ : X.Opens} (h h' : W₁ ≤ W₂) (a : Γ(X, W₂)) : rO h a = rO h' a := rfl

theorem structureRes_pow {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂) (a : Γ(X, W₂)) (n : ℕ) : rO h (a ^ n) = rO h a ^ n := by
  show (X.presheaf.map (homOfLE h).op) (a ^ n) = ((X.presheaf.map (homOfLE h).op) a) ^ n
  exact map_pow _ a n

theorem rO_mul {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂) (a b : Γ(X, W₂)) : rO h (a * b) = rO h a * rO h b := by
  show (X.presheaf.map (homOfLE h).op) (a * b) = (X.presheaf.map (homOfLE h).op) a * (X.presheaf.map (homOfLE h).op) b
  exact map_mul _ a b

noncomputable def coef {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (x : Γ(M, W)) : Γ(X, W) :=
  Classical.choose (hs.existsUnique hWU hWV x).exists

theorem coef_smul {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (x : Γ(M, W)) : coef hs hWU hWV x • rM M hWU s = x :=
  Classical.choose_spec (hs.existsUnique hWU hWV x).exists

theorem coef_unique {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (x : Γ(M, W)) (g : Γ(X, W)) (hg : g • rM M hWU s = x) : g = coef hs hWU hWV x :=
  (hs.existsUnique hWU hWV x).unique hg (coef_smul hs hWU hWV x)

theorem coef_eq_iff {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (x : Γ(M, W)) (g : Γ(X, W)) : coef hs hWU hWV x = g ↔ g • rM M hWU s = x :=
  ⟨fun h => h ▸ coef_smul hs hWU hWV x, fun h => (coef_unique hs hWU hWV x g h).symm⟩

theorem coef_add {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (x y : Γ(M, W)) : coef hs hWU hWV (x + y) = coef hs hWU hWV x + coef hs hWU hWV y := by
  rw [coef_eq_iff, add_smul, coef_smul, coef_smul]

theorem coef_mul_smul {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (a : Γ(X, W)) (x : Γ(M, W)) : coef hs hWU hWV (a • x) = a * coef hs hWU hWV x := by
  rw [coef_eq_iff, mul_smul, coef_smul]

theorem structureRes_frameCoeff {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {W W' : X.Opens} (hWU : W' ≤ U) (hWV : W' ≤ V)
    (h : W ≤ W') (x : Γ(M, W')) :
    rO h (coef hs hWU hWV x) = coef hs (h.trans hWU) (h.trans hWV) (rM M h x) := by
  apply coef_unique
  rw [← moduleRes_moduleRes M h hWU s, ← rM_smul, coef_smul]

theorem coef_eq_mul_coef {U U' V V' : X.Opens} {s : Γ(M, U)} {s' : Γ(M, U')} (hs : IsFrameOn s V) (hs' : IsFrameOn s' V')
    {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (hWU' : W ≤ U') (hWV' : W ≤ V') (u : Γ(X, W))
    (hu : rM M hWU' s' = u • rM M hWU s) (x : Γ(M, W)) :
    coef hs hWU hWV x = coef hs' hWU' hWV' x * u := by
  rw [coef_eq_iff, mul_smul, ← hu, coef_smul]

end S1Sketch

namespace S1Sketch

open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {L : X.Modules}
  (𝔓 : L.ProjPresentation f N) (m : ℕ)

noncomputable abbrev Uc (i : Fin (N + 1)) : X.Opens := pullbackChart 𝔓.toProj i

theorem isFrameOn_σ (i : Fin (N + 1)) : IsFrameOn (𝔓.σ i) (Uc 𝔓 i) :=
  fun W hWU hWV => 𝔓.frame i W hWV

noncomputable abbrev τ (i : Fin (N + 1)) : Γ(L.tensorPow m, ⊤) := tensorPowSection (𝔓.σ i) m

theorem isFrameOn_τ (i : Fin (N + 1)) : IsFrameOn (τ 𝔓 m i) (Uc 𝔓 i) :=
  (isFrameOn_σ 𝔓 i).tensorPowSection m

theorem σ_rel (i j : Fin (N + 1)) :
    rM L (le_top : Uc 𝔓 i ≤ ⊤) (𝔓.σ j) = frameUnit 𝔓.toProj i j • rM L (le_top : Uc 𝔓 i ≤ ⊤) (𝔓.σ i) :=
  (𝔓.app_ratio_smul i j).symm

theorem τ_rel (i j : Fin (N + 1)) :
    rM (L.tensorPow m) (le_top : Uc 𝔓 i ≤ ⊤) (τ 𝔓 m j) =
      frameUnit 𝔓.toProj i j ^ m • rM (L.tensorPow m) (le_top : Uc 𝔓 i ≤ ⊤) (τ 𝔓 m i) := by
  show (L.tensorPow m).presheaf.map (homOfLE le_top).op (tensorPowSection (𝔓.σ j) m) =
    frameUnit 𝔓.toProj i j ^ m • (L.tensorPow m).presheaf.map (homOfLE le_top).op (tensorPowSection (𝔓.σ i) m)
  rw [map_tensorPowSection, map_tensorPowSection, ← tensorPowSection_smul]
  exact congrArg (fun s => tensorPowSection s m) (σ_rel 𝔓 i j)

theorem τ_rel_on (i j : Fin (N + 1)) {W : X.Opens} (hW : W ≤ Uc 𝔓 i) :
    rM (L.tensorPow m) (le_top : W ≤ ⊤) (τ 𝔓 m j) =
      rO hW (frameUnit 𝔓.toProj i j) ^ m • rM (L.tensorPow m) (le_top : W ≤ ⊤) (τ 𝔓 m i) := by
  rw [← moduleRes_moduleRes (L.tensorPow m) hW le_top (τ 𝔓 m j), τ_rel, rM_smul, structureRes_pow, moduleRes_moduleRes]

noncomputable def gcoef (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) : Γ(X, U ⊓ Uc 𝔓 i) :=
  coef (isFrameOn_τ 𝔓 m i) (le_top : U ⊓ Uc 𝔓 i ≤ ⊤) inf_le_right (rM (L.tensorPow m) inf_le_left x)

theorem gcoef_spec (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    gcoef 𝔓 m U x i • rM (L.tensorPow m) (le_top : U ⊓ Uc 𝔓 i ≤ ⊤) (τ 𝔓 m i) = rM (L.tensorPow m) inf_le_left x :=
  coef_smul _ _ _ _

theorem structureRes_chartCoeff_eq (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i j : Fin (N + 1)) {W : X.Opens}
    (hi : W ≤ U ⊓ Uc 𝔓 i) (hj : W ≤ U ⊓ Uc 𝔓 j) :
    rO hi (gcoef 𝔓 m U x i) = rO (hi.trans inf_le_right) (frameUnit 𝔓.toProj i j) ^ m * rO hj (gcoef 𝔓 m U x j) := by
  rw [gcoef, gcoef, structureRes_frameCoeff, structureRes_frameCoeff, moduleRes_moduleRes, moduleRes_moduleRes, mul_comm]
  exact coef_eq_mul_coef (isFrameOn_τ 𝔓 m i) (isFrameOn_τ 𝔓 m j) _ _ _ _ _
    (τ_rel_on 𝔓 m i j (hi.trans inf_le_right)) _

theorem chartCoeff_twistCompatible (U : X.Opens) (x : Γ(L.tensorPow m, U)) : TwistCompatible 𝔓.toProj m U (gcoef 𝔓 m U x) :=
  fun i j => structureRes_chartCoeff_eq 𝔓 m U x i j _ _

theorem gcoef_add (U : X.Opens) (x y : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    gcoef 𝔓 m U (x + y) i = gcoef 𝔓 m U x i + gcoef 𝔓 m U y i := by
  rw [gcoef, rM_add, coef_add]; rfl

theorem gcoef_smul (U : X.Opens) (a : Γ(X, U)) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    gcoef 𝔓 m U (a • x) i = rO inf_le_left a * gcoef 𝔓 m U x i := by
  rw [gcoef, rM_smul, coef_mul_smul]; rfl

noncomputable def eMap (U : X.Opens) : Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] twistObj f 𝔓.toProj m U where
  toFun x := ⟨gcoef 𝔓 m U x, chartCoeff_twistCompatible 𝔓 m U x⟩
  map_add' x y := twistObj.ext (funext fun i => by
    show gcoef 𝔓 m U (x + y) i = gcoef 𝔓 m U x i + gcoef 𝔓 m U y i
    exact gcoef_add 𝔓 m U x y i)
  map_smul' a x := twistObj.ext (funext fun i => by
    show gcoef 𝔓 m U (a • x) i = restrictFun inf_le_left a * gcoef 𝔓 m U x i
    exact gcoef_smul 𝔓 m U a x i)

@[scoped simp] theorem eMap_val (U : X.Opens) (x : Γ(L.tensorPow m, U)) : (eMap 𝔓 m U x).val = gcoef 𝔓 m U x := rfl

theorem eMap_res (U U' : X.Opens) (h : U ≤ U') (x : Γ(L.tensorPow m, U')) :
    eMap 𝔓 m U (rM (L.tensorPow m) h x) = twistRes f 𝔓.toProj m h (eMap 𝔓 m U' x) := by
  refine twistObj.ext (funext fun i => ?_)
  rw [twistRes_val]
  show gcoef 𝔓 m U (rM (L.tensorPow m) h x) i = rO _ (gcoef 𝔓 m U' x i)
  rw [gcoef, gcoef, structureRes_frameCoeff, moduleRes_moduleRes, moduleRes_moduleRes]

theorem eMap_bijective (U : X.Opens) (i₀ : Fin (N + 1)) (hU : U ≤ Uc 𝔓 i₀) : Function.Bijective (eMap 𝔓 m U) := by
  have hUU : U ≤ U ⊓ Uc 𝔓 i₀ := le_inf le_rfl hU
  have hres := moduleRes_bijective_of_ge (L.tensorPow m) (inf_le_left : U ⊓ Uc 𝔓 i₀ ≤ U) hUU
  constructor
  · intro x y hxy
    have h0 : gcoef 𝔓 m U x i₀ = gcoef 𝔓 m U y i₀ := by
      have := congrArg (fun t => twistObj.val t i₀) hxy
      simpa using this
    apply hres.1
    show rM (L.tensorPow m) inf_le_left x = rM (L.tensorPow m) inf_le_left y
    rw [← gcoef_spec 𝔓 m U x i₀, ← gcoef_spec 𝔓 m U y i₀, h0]
  · intro t

    refine ⟨rM (L.tensorPow m) hUU (t.val i₀ • rM (L.tensorPow m) (le_top : U ⊓ Uc 𝔓 i₀ ≤ ⊤) (τ 𝔓 m i₀)), ?_⟩
    refine twistObj.ext (funext fun i => ?_)
    show gcoef 𝔓 m U _ i = t.val i

    have hW : U ⊓ Uc 𝔓 i ≤ (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ := le_inf le_rfl (inf_le_left.trans hU)
    have hinj := (moduleRes_bijective_of_ge (L.tensorPow m) (inf_le_left : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ U ⊓ Uc 𝔓 i) hW).1
    symm
    apply coef_unique
    apply hinj
    show rM (L.tensorPow m) inf_le_left (t.val i • rM (L.tensorPow m) le_top (τ 𝔓 m i)) =
      rM (L.tensorPow m) inf_le_left (rM (L.tensorPow m) inf_le_left
        (rM (L.tensorPow m) hUU (t.val i₀ • rM (L.tensorPow m) le_top (τ 𝔓 m i₀))))

    have h₁ : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ U ⊓ Uc 𝔓 i := inf_le_left
    have h₂ : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ U ⊓ Uc 𝔓 i₀ := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have hWi : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ Uc 𝔓 i := inf_le_left.trans inf_le_right
    have e1 : rM (L.tensorPow m) h₁ (t.val i • rM (L.tensorPow m) le_top (τ 𝔓 m i)) =
        rO h₁ (t.val i) • rM (L.tensorPow m) (le_top : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ ⊤) (τ 𝔓 m i) := by
      rw [rM_smul, moduleRes_moduleRes]
    have e2 : rM (L.tensorPow m) h₁ (rM (L.tensorPow m) inf_le_left
        (rM (L.tensorPow m) hUU (t.val i₀ • rM (L.tensorPow m) le_top (τ 𝔓 m i₀)))) =
        rO h₂ (t.val i₀) • rM (L.tensorPow m) (le_top : (U ⊓ Uc 𝔓 i) ⊓ Uc 𝔓 i₀ ≤ ⊤) (τ 𝔓 m i₀) := by
      rw [moduleRes_moduleRes, moduleRes_moduleRes, rM_smul, moduleRes_moduleRes]
    have e3 := τ_rel_on 𝔓 m i i₀ hWi
    have hc' : rO h₁ (t.val i) = rO hWi (frameUnit 𝔓.toProj i i₀) ^ m * rO h₂ (t.val i₀) := t.compat i i₀
    rw [e1, e2, e3, ← mul_smul, hc', mul_comm]

theorem main :
    ∃ e : ∀ U : X.Opens, Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] twistObj f 𝔓.toProj m U,
      (∀ (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)),
          ((e U x).val i) •
              (L.tensorPow m).presheaf.map (homOfLE (le_top : U ⊓ pullbackChart 𝔓.toProj i ≤ ⊤)).op
                (tensorPowSection (𝔓.σ i) m) =
            (L.tensorPow m).presheaf.map (homOfLE (inf_le_left : U ⊓ pullbackChart 𝔓.toProj i ≤ U)).op x) ∧
      (∀ (U U' : X.Opens) (h : U ≤ U') (x : Γ(L.tensorPow m, U')),
          e U ((L.tensorPow m).presheaf.map (homOfLE h).op x) = twistRes f 𝔓.toProj m h (e U' x)) ∧
      (∀ (U : X.Opens) (i : Fin (N + 1)), U ≤ pullbackChart 𝔓.toProj i → Function.Bijective (e U)) :=
  ⟨eMap 𝔓 m, fun U x i => gcoef_spec 𝔓 m U x i, fun U U' h x => eMap_res 𝔓 m U U' h x,
    fun U i hU => eMap_bijective 𝔓 m U i hU⟩

end S1Sketch
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj.S1Sketch"

open S1Sketch in
theorem solution
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {L : X.Modules}
    (𝔓 : L.ProjPresentation f N) (m : ℕ) :
    ∃ e : ∀ U : X.Opens, Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] ProjSpace.twistObj f 𝔓.toProj m U,
      (∀ (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)),
          ((e U x).val i) •
              (L.tensorPow m).presheaf.map (homOfLE (le_top : U ⊓ ProjSpace.pullbackChart 𝔓.toProj i ≤ ⊤)).op
                (Scheme.Modules.tensorPowSection (𝔓.σ i) m) =
            (L.tensorPow m).presheaf.map (homOfLE (inf_le_left : U ⊓ ProjSpace.pullbackChart 𝔓.toProj i ≤ U)).op x) ∧
      (∀ (U U' : X.Opens) (h : U ≤ U') (x : Γ(L.tensorPow m, U')),
          e U ((L.tensorPow m).presheaf.map (homOfLE h).op x) = ProjSpace.twistRes f 𝔓.toProj m h (e U' x)) ∧
      (∀ (U : X.Opens) (i : Fin (N + 1)), U ≤ ProjSpace.pullbackChart 𝔓.toProj i → Function.Bijective (e U)) :=
  main 𝔓 m
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj
end FermatProofs
end
section

universe u

open CategoryTheory Opposite AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_linearMap_sections_tensorPow_twistObj
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {L : X.Modules}
    (𝔓 : L.ProjPresentation f N) (m : ℕ) :
    ∃ e : ∀ U : X.Opens, Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] ProjSpace.twistObj f 𝔓.toProj m U,
      (∀ (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)),
          ((e U x).val i) •
              (L.tensorPow m).presheaf.map (homOfLE (le_top : U ⊓ ProjSpace.pullbackChart 𝔓.toProj i ≤ ⊤)).op
                (Scheme.Modules.tensorPowSection (𝔓.σ i) m) =
            (L.tensorPow m).presheaf.map (homOfLE (inf_le_left : U ⊓ ProjSpace.pullbackChart 𝔓.toProj i ≤ U)).op x) ∧
      (∀ (U U' : X.Opens) (h : U ≤ U') (x : Γ(L.tensorPow m, U')),
          e U ((L.tensorPow m).presheaf.map (homOfLE h).op x) = ProjSpace.twistRes f 𝔓.toProj m h (e U' x)) ∧
      (∀ (U : X.Opens) (i : Fin (N + 1)), U ≤ ProjSpace.pullbackChart 𝔓.toProj i → Function.Bijective (e U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq PresheafOfModules.freeεIso_hom_app
attribute [-simp] PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry Function Polynomial AlgebraicGeometry.Polynomial"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

namespace TensorPowH0LowerBound

section PartA

variable {k : Type*} [CommRing k]

theorem transcendental_adjoin_of_map_eq_zero {B C : Type*} [CommRing B] [IsDomain B] [CommRing C]
    [Algebra k B] [Algebra k C] (ψ : B →ₐ[k] C) {ι : Type*} (x : ι → B)
    (hx : AlgebraicIndependent k (ψ ∘ x)) (a : B) (ha0 : a ≠ 0) (hψa : ψ a = 0) :
    Transcendental (Algebra.adjoin k (Set.range x)) a := by
  set S := Algebra.adjoin k (Set.range x) with hS
  have hinj : ∀ s : S, ψ (s : B) = 0 → s = 0 := by
    rintro ⟨s, hs⟩ h0
    rw [hS, Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨P, rfl⟩ := hs
    have h1 : ψ (MvPolynomial.aeval x P) = MvPolynomial.aeval (ψ ∘ x) P :=
      MvPolynomial.comp_aeval_apply (f := x) ψ P
    change ψ (MvPolynomial.aeval x P) = 0 at h0
    rw [h1] at h0
    have hP : P = 0 := (algebraicIndependent_iff_injective_aeval.mp hx) (by rw [h0, map_zero])
    refine Subtype.ext ?_
    change MvPolynomial.aeval x P = 0
    rw [hP, map_zero]
  rw [transcendental_iff]
  intro p hp
  by_contra hpne
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hpne 0
  rw [map_zero, sub_zero] at hpq hq
  have hq0 : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have haq : aeval a q = 0 := by
    have : aeval a p = a ^ (rootMultiplicity 0 p) * aeval a q := by
      conv_lhs => rw [hpq]
      rw [map_mul, map_pow, aeval_X]
    rw [hp] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ ha0)
  have hsum : ψ (aeval a q) = ψ ((q.coeff 0 : S) : B) := by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, Algebra.smul_def, mul_one]; rfl
    · intro i _ hi
      rw [Algebra.smul_def, map_mul, map_pow, hψa, zero_pow hi, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [haq, map_zero] at hsum
  exact hq0 (hinj _ hsum.symm)

theorem algebraicIndependent_cons {B C : Type*} [CommRing B] [IsDomain B] [CommRing C]
    [Algebra k B] [Algebra k C] (ψ : B →ₐ[k] C) {r : ℕ} (x : Fin r → B)
    (hx : AlgebraicIndependent k (ψ ∘ x)) (a : B) (ha0 : a ≠ 0) (hψa : ψ a = 0) :
    AlgebraicIndependent k (Fin.cons a x : Fin (r + 1) → B) := by
  have hxB : AlgebraicIndependent k x := AlgebraicIndependent.of_comp ψ hx
  have hopt : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim a x) :=
    (hxB.option_iff_transcendental a).mpr (transcendental_adjoin_of_map_eq_zero ψ x hx a ha0 hψa)
  have heq : (Fin.cons a x : Fin (r + 1) → B) = (fun o : Option (Fin r) => o.elim a x) ∘ (finSuccEquiv r) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [finSuccEquiv]
    · rw [Function.comp_apply, finSuccEquiv_succ, Fin.cons_succ]
      rfl
  rw [heq]
  exact hopt.comp _ (finSuccEquiv r).injective

private theorem _root_.TensorPowH0LowerBound.step {A : Type*} [CommRing A] [Algebra k A] (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hpq : p < q)
    {r : ℕ} (y : Fin r → A) (hy : AlgebraicIndependent k (Ideal.Quotient.mkₐ k q ∘ y)) :
    ∃ y' : Fin (r + 1) → A, AlgebraicIndependent k (Ideal.Quotient.mkₐ k p ∘ y') := by
  obtain ⟨a, haq, hap⟩ := Set.exists_of_ssubset hpq
  let ψ : (A ⧸ p) →ₐ[k] (A ⧸ q) := Ideal.Quotient.factorₐ k hpq.le
  have hψ : ∀ z : A, ψ (Ideal.Quotient.mkₐ k p z) = Ideal.Quotient.mkₐ k q z := fun z => rfl
  refine ⟨Fin.cons a y, ?_⟩
  have hx : AlgebraicIndependent k (ψ ∘ (Ideal.Quotient.mkₐ k p ∘ y)) := by
    have : ψ ∘ (Ideal.Quotient.mkₐ k p ∘ y) = Ideal.Quotient.mkₐ k q ∘ y := funext fun j => hψ (y j)
    rw [this]; exact hy
  have ha0 : Ideal.Quotient.mkₐ k p a ≠ 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hap
  have hψa : ψ (Ideal.Quotient.mkₐ k p a) = 0 := by
    rw [hψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact haq
  have key := algebraicIndependent_cons ψ (Ideal.Quotient.mkₐ k p ∘ y) hx _ ha0 hψa
  have heq : (Fin.cons (Ideal.Quotient.mkₐ k p a) (Ideal.Quotient.mkₐ k p ∘ y) : Fin (r + 1) → A ⧸ p) =
      Ideal.Quotient.mkₐ k p ∘ Fin.cons a y := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rwa [heq] at key

p2m_export "TensorPowH0LowerBound" "step"

theorem exists_algebraicIndependent_of_ltSeries {A : Type*} [CommRing A] [Algebra k A]
    (l : LTSeries (PrimeSpectrum A))
    (hinj : Function.Injective (algebraMap k (A ⧸ l.last.asIdeal))) :
    ∃ y : Fin l.length → A, AlgebraicIndependent k y := by
  have claim : ∀ i : ℕ, ∀ hi : i ≤ l.length, ∃ y : Fin i → A,
      AlgebraicIndependent k (Ideal.Quotient.mkₐ k (l ⟨l.length - i, by omega⟩).asIdeal ∘ y) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨Fin.elim0, ?_⟩
      rw [algebraicIndependent_empty_type_iff]
      have hlast : (l ⟨l.length - 0, by omega⟩) = l.last := by
        rw [RelSeries.last]; congr 1
      rw [hlast]
      exact hinj
    | succ i ih =>
      intro hi
      obtain ⟨y, hy⟩ := ih (by omega)
      have hlt : (l ⟨l.length - (i + 1), by omega⟩).asIdeal < (l ⟨l.length - i, by omega⟩).asIdeal :=
        l.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact step _ _ hlt y hy
  obtain ⟨y, hy⟩ := claim l.length le_rfl
  exact ⟨y, AlgebraicIndependent.of_comp _ hy⟩

end PartA

section PartB

variable {k : Type*} [Field k] {R A : Type*} [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]

theorem exists_algebraicIndependent_aeval (ψ : R →ₐ[k] A) (hψ : ψ.toRingHom.Finite) {ι : Type*} (r : ι → R)
    (hr : Algebra.adjoin k (Set.range r) = ⊤) (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ ringKrullDim A) :
    ∃ z : Fin d → A, AlgebraicIndependent k z ∧ ∀ t, ∃ P : MvPolynomial ι k, MvPolynomial.aeval (ψ ∘ r) P = z t := by
  classical
  set B : Subalgebra k A := ψ.range with hB

  haveI : Algebra.IsIntegral B A := by
    refine ⟨fun a => ?_⟩
    have hint : ψ.toRingHom.IsIntegral := RingHom.IsIntegral.of_finite hψ
    obtain ⟨p, hp, hpa⟩ := hint a
    refine ⟨p.map (ψ.rangeRestrict : R →+* B), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap B A).comp (ψ.rangeRestrict : R →+* B) = ψ.toRingHom := by
      ext x; rfl
    rw [this]
    exact hpa

  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hd

  let c : PrimeSpectrum A → PrimeSpectrum B := fun q => ⟨q.asIdeal.comap (algebraMap B A), inferInstance⟩
  have hc : StrictMono c := by
    intro q q' hqq'
    change (c q).asIdeal < (c q').asIdeal
    exact Ideal.IsIntegral.comap_lt_comap hqq'
  let l' : LTSeries (PrimeSpectrum B) := l.map c hc
  have hl' : l'.length = d := hl

  haveI : Nontrivial (B ⧸ l'.last.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr l'.last.2.ne_top
  have hinj : Function.Injective (algebraMap k (B ⧸ l'.last.asIdeal)) := (algebraMap k _).injective
  obtain ⟨y, hy⟩ := exists_algebraicIndependent_of_ltSeries l' hinj
  refine ⟨fun t => (y (Fin.cast hl'.symm t) : A), ?_, fun t => ?_⟩
  · have h1 : AlgebraicIndependent k (fun t : Fin d => y (Fin.cast hl'.symm t)) :=
      hy.comp _ (fun a b hab => by simpa using hab)
    exact h1.map (f := B.val) Subtype.val_injective.injOn
  · obtain ⟨x, hx⟩ : ((y (Fin.cast hl'.symm t) : B) : A) ∈ ψ.range := (y _).2
    have hx' : x ∈ (⊤ : Subalgebra k R) := Algebra.mem_top
    rw [← hr, Algebra.adjoin_range_eq_range_aeval] at hx'
    obtain ⟨P, rfl⟩ := hx'
    refine ⟨P, ?_⟩
    change _ = ((y (Fin.cast hl'.symm t) : B) : A)
    rw [← hx]
    exact (MvPolynomial.comp_aeval_apply (f := r) ψ P).symm

end PartB

section PartC

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (u : ι → A)

def wordProd : (n : ℕ) → (Fin n → ι) → A
  | 0, _ => 1
  | n + 1, w => wordProd n (Fin.init w) * u (w (Fin.last n))

@[scoped simp] theorem wordProd_zero (w : Fin 0 → ι) : wordProd u 0 w = 1 := rfl

theorem wordProd_succ (n : ℕ) (w : Fin (n + 1) → ι) :
    wordProd u (n + 1) w = wordProd u n (Fin.init w) * u (w (Fin.last n)) := rfl

theorem wordProd_snoc (n : ℕ) (w : Fin n → ι) (j : ι) :
    wordProd u (n + 1) (Fin.snoc w j) = wordProd u n w * u j := by
  rw [wordProd_succ, Fin.init_snoc, Fin.snoc_last]

def wordSpan (n : ℕ) : Submodule k A := Submodule.span k (Set.range (wordProd u n))

theorem wordProd_mem (n : ℕ) (w : Fin n → ι) : wordProd u n w ∈ wordSpan (k := k) u n :=
  Submodule.subset_span ⟨w, rfl⟩

scoped instance wordSpan_finite [Finite ι] (n : ℕ) : Module.Finite k (wordSpan (k := k) u n) :=
  Module.Finite.span_of_finite k (Set.finite_range _)

theorem mul_mem_wordSpan_succ (n : ℕ) (j : ι) {e : A} (he : e ∈ wordSpan (k := k) u n) :
    e * u j ∈ wordSpan (k := k) u (n + 1) := by
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [← wordProd_snoc]
    exact wordProd_mem u (n + 1) _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

theorem mul_pow_mem_wordSpan (n : ℕ) (j : ι) {e : A} (he : e ∈ wordSpan (k := k) u n) (b : ℕ) :
    e * u j ^ b ∈ wordSpan (k := k) u (n + b) := by
  induction b with
  | zero => simpa using he
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact mul_mem_wordSpan_succ u (n + b) j ih

variable {i₀ : ι} (hu : u i₀ = 1)
include hu

theorem one_mem_wordSpan (n : ℕ) : (1 : A) ∈ wordSpan (k := k) u n := by
  induction n with
  | zero => exact wordProd_mem u 0 Fin.elim0
  | succ n ih => simpa [hu] using mul_mem_wordSpan_succ u n i₀ ih

theorem prod_pow_mem_wordSpan (β : ι →₀ ℕ) :
    ∀ n : ℕ, β.degree ≤ n → (β.prod fun j m => u j ^ m) ∈ wordSpan (k := k) u n := by
  induction β using Finsupp.induction with
  | zero => intro n _; rw [Finsupp.prod_zero_index]; exact one_mem_wordSpan u hu n
  | single_add j b β hj hb ih =>
    intro n hn
    rw [map_add, Finsupp.degree_single] at hn
    have hβ : β.degree ≤ n - b := by omega
    have key := mul_pow_mem_wordSpan u (n - b) j (ih (n - b) hβ) b
    rw [Nat.sub_add_cancel (by omega)] at key
    rw [Finsupp.prod_add_index', Finsupp.prod_single_index, mul_comm]
    · exact key
    · exact pow_zero _
    · intro a; exact pow_zero _
    · intro a m m'; exact pow_add _ _ _

theorem aeval_mem_wordSpan (Q : MvPolynomial ι k) (n : ℕ) (hQ : Q.totalDegree ≤ n) :
    MvPolynomial.aeval u Q ∈ wordSpan (k := k) u n := by
  rw [MvPolynomial.as_sum Q, map_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (prod_pow_mem_wordSpan u hu β n ?_)
  exact (MvPolynomial.le_totalDegree hβ).trans hQ

omit hu in

theorem pow_le_finrank_wordSpan [Finite ι] (hu : u i₀ = 1) {d : ℕ} (z : Fin d → A)
    (hz : AlgebraicIndependent k z)
    (P : Fin d → MvPolynomial ι k) (hP : ∀ t, MvPolynomial.aeval u (P t) = z t) (e : ℕ)
    (he : ∀ t, (P t).totalDegree ≤ e) (m n : ℕ) (hmn : d * m * e ≤ n) :
    (m + 1) ^ d ≤ Module.finrank k (wordSpan (k := k) u n) := by
  classical

  let ex : (Fin d → Fin (m + 1)) → (Fin d →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm fun t => (α t : ℕ)
  have hex : Function.Injective ex := by
    intro α α' h
    funext t
    have := congrArg (fun f : Fin d →₀ ℕ => f t) h
    exact Fin.ext (by simpa [ex] using this)
  let v : (Fin d → Fin (m + 1)) → A :=
    (MvPolynomial.aeval z).toLinearMap ∘ (fun s : Fin d →₀ ℕ => MvPolynomial.monomial s (1 : k)) ∘ ex

  have hv : LinearIndependent k v := by
    have h1 : LinearIndependent k (fun s : Fin d →₀ ℕ => MvPolynomial.monomial s (1 : k)) :=
      (MvPolynomial.basisMonomials (Fin d) k).linearIndependent
    have h2 := h1.comp ex hex
    have h3 := h2.map' (MvPolynomial.aeval z).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hz))
    exact h3

  have hmem : ∀ α, v α ∈ wordSpan (k := k) u n := by
    intro α
    have hvα : v α = MvPolynomial.aeval u (∏ t, P t ^ (α t : ℕ)) := by
      simp only [v, Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial, map_one, one_mul,
        map_prod, map_pow, hP]
      rw [Finsupp.prod_fintype _ _ (fun t => pow_zero (z t))]
      rfl
    rw [hvα]
    refine aeval_mem_wordSpan u hu _ n ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ t, ((P t) ^ (α t : ℕ)).totalDegree ≤ ∑ _t : Fin d, m * e := by
            refine Finset.sum_le_sum fun t _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
            exact Nat.mul_le_mul (Nat.lt_succ_iff.mp (α t).2) (he t)
      _ = d * m * e := by simp [mul_assoc]
      _ ≤ n := hmn

  let v' : (Fin d → Fin (m + 1)) → wordSpan (k := k) u n := fun α => ⟨v α, hmem α⟩
  have hv' : LinearIndependent k v' := LinearIndependent.of_comp (wordSpan (k := k) u n).subtype hv
  have := hv'.fintype_card_le_finrank
  simpa [Fintype.card_fun] using this

end PartC

section Charts

variable {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k))

abbrev PP (k : Type u) [Field k] (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)

abbrev DD (k : Type u) [Field k] (N : ℕ) (i : Fin (N + 1)) : (PP k N).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)

abbrev AwayX (k : Type u) [Field k] (N : ℕ) (i : Fin (N + 1)) : Type u :=
  HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) k)

theorem iSup_standardOpen_eq_top : ⨆ i, DD k N i = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ (fun i => MvPolynomial.X i) (ProjSpace.irrelevant_le_span_X k N)

theorem iSup_pullbackChart : ⨆ i, ProjSpace.pullbackChart φ i = ⊤ := by
  change ⨆ i, φ ⁻¹ᵁ DD k N i = ⊤
  rw [← Scheme.Hom.preimage_iSup, iSup_standardOpen_eq_top]
  rfl

theorem exists_mem_pullbackChart (x : X) : ∃ i, x ∈ ProjSpace.pullbackChart φ i := by
  have hx : x ∈ (⨆ i, ProjSpace.pullbackChart φ i) := by rw [iSup_pullbackChart]; trivial
  exact Opens.mem_iSup.mp hx

def chartMap (i : Fin (N + 1)) : AwayX k N i →+* Γ(X, ProjSpace.pullbackChart φ i) :=
  (φ.app (DD k N i)).hom.comp (Proj.awayToSection _ (MvPolynomial.X i)).hom

theorem chartMap_ratio (i j : Fin (N + 1)) : chartMap φ i (ProjSpace.ratio k N i j) = ProjSpace.frameUnit φ i j := rfl

theorem chartMap_finite [IsFinite φ] (i : Fin (N + 1)) : (chartMap φ i).Finite := by
  have h1 : (φ.app (DD k N i)).hom.Finite :=
    IsFinite.finite_app φ _ (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one k N i) one_pos)
  have h2 : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)).hom.Finite := by
    apply RingHom.Finite.of_surjective
    have : IsIso (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) := by
      rw [← Proj.basicOpenIsoAway_hom _ _ (ProjSpace.X_mem_one k N i) one_pos]
      infer_instance
    exact ((ConcreteCategory.isIso_iff_bijective _).mp this).2
  exact h1.comp h2

theorem π_appLE_eq (i : Fin (N + 1)) :
    (Scheme.ΓSpecIso (.of k)).inv ≫ (ProjSpace.π k N).appLE ⊤ (DD k N i) le_top =
      CommRingCat.ofHom (algebraMap k (AwayX k N i)) ≫
        Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
  let e := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
    (ProjSpace.X_mem_one k N i) one_pos

  have hpre : (⊤ : (Spec (.of (AwayX k N i))).Opens) ≤ (e.inv ≫ (DD k N i).ι) ⁻¹ᵁ DD k N i := by
    rintro x -
    show (DD k N i).ι (e.inv x) ∈ DD k N i
    rw [Scheme.Opens.ι_apply]
    exact (e.inv x).2
  have h₁ : (⊤ : (DD k N i : Scheme.{u}).Opens) ≤ (DD k N i).ι ⁻¹ᵁ DD k N i := by
    rintro x -
    show (DD k N i).ι x ∈ DD k N i
    rw [Scheme.Opens.ι_apply]
    exact x.2

  have key : (Scheme.ΓSpecIso (.of k)).inv ≫ (ProjSpace.π k N).appLE ⊤ (DD k N i) le_top ≫
        (e.inv ≫ (DD k N i).ι).appLE (DD k N i) ⊤ hpre =
      CommRingCat.ofHom (algebraMap k (AwayX k N i)) ≫ (Scheme.ΓSpecIso (.of (AwayX k N i))).inv := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hc : (e.inv ≫ (DD k N i).ι) ≫ ProjSpace.π k N =
        Spec.map (CommRingCat.ofHom (algebraMap k (AwayX k N i))) := ProjSpace.awayι_comp_π k N i
    rw [hc]
    have happ : ∀ p, (Spec.map (CommRingCat.ofHom (algebraMap k (AwayX k N i)))).appLE ⊤ ⊤ p =
        (Spec.map (CommRingCat.ofHom (algebraMap k (AwayX k N i)))).appTop :=
      fun _ => (Scheme.Hom.app_eq_appLE _).symm
    rw [happ, ← Scheme.ΓSpecIso_inv_naturality]

  have hιapp : (e.inv ≫ (DD k N i).ι).appLE (DD k N i) ⊤ hpre = (DD k N i).topIso.inv ≫ e.inv.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE e.inv (DD k N i).ι (DD k N i) ⊤ ⊤ h₁ le_top]
    rfl

  have key2 : Proj.awayToSection _ (MvPolynomial.X i) ≫ (e.inv ≫ (DD k N i).ι).appLE (DD k N i) ⊤ hpre =
      (Scheme.ΓSpecIso (.of (AwayX k N i))).inv := by
    rw [hιapp]
    have h3 : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection _ (MvPolynomial.X i) ≫ (DD k N i).topIso.inv :=
      Proj.basicOpenToSpec_app_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
    rw [← Iso.inv_comp_eq] at h3
    rw [← Category.assoc, ← h3, Category.assoc, ← Scheme.Hom.comp_appTop, e.inv_hom_id,
      Scheme.Hom.id_appTop, Category.comp_id]
  haveI : IsIso e.inv.appTop := by
    change IsIso (e.inv.app ⊤); infer_instance
  haveI : IsIso ((e.inv ≫ (DD k N i).ι).appLE (DD k N i) ⊤ hpre) := by
    rw [hιapp]; infer_instance
  rw [← cancel_mono ((e.inv ≫ (DD k N i).ι).appLE (DD k N i) ⊤ hpre), Category.assoc, key, Category.assoc, key2]

theorem algebraMap_chart_eq (f : X ⟶ Spec (.of k)) (hφ : φ ≫ ProjSpace.π k N = f) (i : Fin (N + 1)) (c : k) :
    (Scheme.TwoAffineOpenCover.algebraOfHom f (ProjSpace.pullbackChart φ i)).algebraMap c =
      chartMap φ i (algebraMap k (AwayX k N i) c) := by
  subst hφ
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  have h1 : (φ ≫ ProjSpace.π k N).appLE ⊤ (ProjSpace.pullbackChart φ i) le_top =
      (ProjSpace.π k N).appLE ⊤ (DD k N i) le_top ≫ φ.app (DD k N i) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  rw [h1]
  have h2 := congrArg (fun g => (g ≫ φ.app (DD k N i)).hom c) (π_appLE_eq (k := k) (N := N) i)
  first
    | simpa using h2
    | (have h' := h2; simp at h' ⊢; exact h')
    | (have h' := h2; simp at h'; exact h')
    | exact h2

def chartAlgHom (f : X ⟶ Spec (.of k)) (hφ : φ ≫ ProjSpace.π k N = f) (i : Fin (N + 1)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f (ProjSpace.pullbackChart φ i)
    AwayX k N i →ₐ[k] Γ(X, ProjSpace.pullbackChart φ i) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f (ProjSpace.pullbackChart φ i)
  { chartMap φ i with
    commutes' := fun c => (algebraMap_chart_eq φ f hφ i c).symm }

theorem chartAlgHom_apply (f : X ⟶ Spec (.of k)) (hφ : φ ≫ ProjSpace.π k N = f) (i : Fin (N + 1)) (a : AwayX k N i) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f (ProjSpace.pullbackChart φ i)
    chartAlgHom φ f hφ i a = chartMap φ i a := rfl

theorem exists_le_ringKrullDim_chart [IsAffineHom φ] (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ i, (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, ProjSpace.pullbackChart φ i) := by
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := IrreducibleCloseds X)).mp hd
  obtain ⟨x, hx⟩ := (l.head).2.nonempty
  obtain ⟨i, hi⟩ := exists_mem_pullbackChart φ x
  refine ⟨i, ?_⟩
  set U := ProjSpace.pullbackChart φ i
  have hU : IsAffineOpen U := ProjSpace.isAffineOpen_pullbackChart φ i

  have hemb : Topology.IsOpenEmbedding (Subtype.val : ↥(U : Set X) → X) := U.2.isOpenEmbedding_subtypeVal
  let eU := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : ↥(U : Set X) → X) hemb
  have hmeet : ∀ j : Fin (l.length + 1), ((Subtype.val : ↥(U : Set X) → X) ⁻¹' (l j : Set X)).Nonempty := by
    intro j
    refine ⟨⟨x, hi⟩, ?_⟩
    show x ∈ (l j : Set X)
    exact (l.strictMono.monotone (Fin.zero_le j)) hx
  let l₁ : LTSeries {V : IrreducibleCloseds X | ((Subtype.val : ↥(U : Set X) → X) ⁻¹' V).Nonempty} :=
    { length := l.length
      toFun := fun j => ⟨l j, hmeet j⟩
      step := fun j => l.step j }
  let l₂ : LTSeries (IrreducibleCloseds ↥(U : Set X)) := l₁.map eU.symm eU.symm.strictMono
  have hlen : l₂.length = d := hl
  have hdimU : (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(U : Set X) := by
    rw [← hlen]; exact Order.LTSeries.length_le_krullDim l₂

  have hSpec : topologicalKrullDim ↥(U : Set X) = topologicalKrullDim (Spec Γ(X, U)) :=
    IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph
  rw [hSpec] at hdimU
  change (d : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum Γ(X, U)) at hdimU
  rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hdimU

end Charts

section Words

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {𝓛 : X.Modules} {N : ℕ}
  (𝔓 : 𝓛.ProjPresentation f N)

theorem map_homOfLE_refl {M : X.Modules} {W : X.Opens} (s : Γ(M, W)) :
    M.presheaf.map (homOfLE (le_refl W)).op s = s := by
  have : (homOfLE (le_refl W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

abbrev chart (i : Fin (N + 1)) : X.Opens := ProjSpace.pullbackChart 𝔓.toProj i

theorem isFrameOn_σ (i : Fin (N + 1)) : Scheme.Modules.IsFrameOn (𝔓.σ i) (chart 𝔓 i) :=
  fun _ _ hWV => 𝔓.frame i _ hWV

def sChart (i : Fin (N + 1)) : Γ(𝓛, chart 𝔓 i) := 𝓛.presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (𝔓.σ i)

theorem isFrameOn_sChart (i : Fin (N + 1)) : Scheme.Modules.IsFrameOn (sChart 𝔓 i) (chart 𝔓 i) :=
  (isFrameOn_σ 𝔓 i).map (homOfLE le_top)

def frameN (i : Fin (N + 1)) (n : ℕ) : Γ(𝓛.tensorPow n, chart 𝔓 i) := Scheme.Modules.tensorPowSection (sChart 𝔓 i) n

theorem isFrameOn_frameN (i : Fin (N + 1)) : ∀ n : ℕ, Scheme.Modules.IsFrameOn (frameN 𝔓 i n) (chart 𝔓 i)
  | 0 => Scheme.Modules.isFrameOn_unitSection _
  | n + 1 => (isFrameOn_frameN i n).tensorSections (isFrameOn_sChart 𝔓 i)

theorem smul_frameN_injective (i : Fin (N + 1)) (n : ℕ) :
    Function.Injective fun g : Γ(X, chart 𝔓 i) => g • frameN 𝔓 i n := by
  have h := ((isFrameOn_frameN 𝔓 i n) (le_refl _) (le_refl _)).1
  simpa only [map_homOfLE_refl] using h

abbrev uChart (i : Fin (N + 1)) : Fin (N + 1) → Γ(X, chart 𝔓 i) := fun j => ProjSpace.frameUnit 𝔓.toProj i j

theorem uChart_smul_sChart (i j : Fin (N + 1)) :
    uChart 𝔓 i j • sChart 𝔓 i = 𝓛.presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (𝔓.σ j) :=
  𝔓.app_ratio_smul i j

def tw : (n : ℕ) → (Fin n → Fin (N + 1)) → Γ(𝓛.tensorPow n, (⊤ : X.Opens))
  | 0, _ => Scheme.Modules.unitSection ⊤
  | n + 1, w => Scheme.Modules.tensorSections (L := 𝓛.tensorPow n) (M := 𝓛) (tw n (Fin.init w)) (𝔓.σ (w (Fin.last n)))

theorem map_tw (i : Fin (N + 1)) :
    ∀ (n : ℕ) (w : Fin n → Fin (N + 1)),
      (𝓛.tensorPow n).presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (tw 𝔓 n w) =
        wordProd (uChart 𝔓 i) n w • frameN 𝔓 i n
  | 0, w => by
    change (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (Scheme.Modules.unitSection ⊤) =
      (1 : Γ(X, chart 𝔓 i)) • Scheme.Modules.unitSection (chart 𝔓 i)
    rw [Scheme.Modules.map_unitSection, one_smul]
  | n + 1, w => by
    change (𝓛.tensorPow n ⊗ 𝓛).presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op
        (Scheme.Modules.tensorSections (tw 𝔓 n (Fin.init w)) (𝔓.σ (w (Fin.last n)))) =
      (wordProd (uChart 𝔓 i) n (Fin.init w) * uChart 𝔓 i (w (Fin.last n))) •
        Scheme.Modules.tensorSections (frameN 𝔓 i n) (sChart 𝔓 i)
    rw [Scheme.Modules.map_homOfLE_tensorSections, map_tw i n (Fin.init w), ← uChart_smul_sChart,
      Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right, smul_smul]

end Words

section H0

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (M : X.Modules) (𝒦 : X.OrderedAffineCover)

def toCochain : (OModulePresheaf.ofModules f M).obj ⊤ →ₗ[k] (OModulePresheaf.ofModules f M).cochain 𝒦 0 :=
  LinearMap.pi fun s => (OModulePresheaf.ofModules f M).res (le_top : 𝒦.inter s ≤ ⊤)

theorem toCochain_apply (x : (OModulePresheaf.ofModules f M).obj ⊤) (s : 𝒦.Idx 0) :
    toCochain f M 𝒦 x s = (OModulePresheaf.ofModules f M).res (le_top : 𝒦.inter s ≤ ⊤) x := rfl

theorem d_toCochain (x : (OModulePresheaf.ofModules f M).obj ⊤) :
    (OModulePresheaf.ofModules f M).d 𝒦 0 (toCochain f M 𝒦 x) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [toCochain_apply, OModulePresheaf.res_res, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, Pi.zero_apply]
  exact add_neg_cancel _

theorem toCochain_injective : Function.Injective (toCochain f M 𝒦) := by
  intro x y hxy
  have hx := (OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique f M 𝒦 _).mp (d_toCochain f M 𝒦 x)
  exact hx.unique (fun s => rfl) (fun s => by rw [hxy]; rfl)

def toH0 : (OModulePresheaf.ofModules f M).obj ⊤ →ₗ[k] (OModulePresheaf.ofModules f M).H0 𝒦 :=
  LinearMap.codRestrict _ (toCochain f M 𝒦) fun x => LinearMap.mem_ker.mpr (d_toCochain f M 𝒦 x)

theorem toH0_injective : Function.Injective (toH0 f M 𝒦) := by
  intro x y hxy
  apply toCochain_injective f M 𝒦
  exact congrArg Subtype.val hxy

theorem isInvertible_tensorPow {𝓛 : X.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∀ n : ℕ, Scheme.Modules.IsInvertible (𝓛.tensorPow n)
  | 0 => Scheme.Modules.isInvertible_unit X
  | n + 1 => (isInvertible_tensorPow h𝓛 n).tensor h𝓛

theorem finite_H0 [IsProper f] (hM : Scheme.Modules.IsInvertible M) :
    Module.Finite k ((OModulePresheaf.ofModules f M).H0 𝒦) :=
  (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f M hM.1 𝒦).1

end H0

section Main

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {𝓛 : X.Modules} {N : ℕ}

theorem finrank_wordSpan_le (𝔓 : 𝓛.ProjPresentation f N) [IsFinite 𝔓.toProj]
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (i : Fin (N + 1)) (n : ℕ) (𝒦 : X.OrderedAffineCover) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f (chart 𝔓 i)
    Module.finrank k (wordSpan (k := k) (uChart 𝔓 i) n) ≤
      Module.finrank k ((OModulePresheaf.ofModules f (𝓛.tensorPow n)).H0 𝒦) := by
  letI alg := Scheme.TwoAffineOpenCover.algebraOfHom f (chart 𝔓 i)
  haveI : IsProper f := by rw [← 𝔓.toProj_π]; infer_instance
  set F := OModulePresheaf.ofModules f (𝓛.tensorPow n) with hF
  haveI : Module.Finite k (F.H0 𝒦) := finite_H0 f _ 𝒦 (isInvertible_tensorPow h𝓛 n)
  haveI : Module.Finite k (F.obj ⊤) := Module.Finite.of_injective (toH0 f _ 𝒦) (toH0_injective f _ 𝒦)

  let ρ : F.obj ⊤ →ₗ[k] F.obj (chart 𝔓 i) := F.res le_top
  haveI := F.isScalarTower (chart 𝔓 i)
  let fr : (Γ(X, chart 𝔓 i) : Type u) →ₗ[k] F.obj (chart 𝔓 i) :=
    { toFun := fun g => (show F.obj (chart 𝔓 i) from g • frameN 𝔓 i n)
      map_add' := fun g g' => add_smul g g' (frameN 𝔓 i n)
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        exact smul_assoc c g (show F.obj (chart 𝔓 i) from frameN 𝔓 i n) }
  have hfr : Function.Injective fr := smul_frameN_injective 𝔓 i n
  let V : Submodule k (F.obj ⊤) := Submodule.span k (Set.range fun w => (show F.obj ⊤ from tw 𝔓 n w))
  haveI : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range _)
  have hVρ : V.map ρ = (wordSpan (k := k) (uChart 𝔓 i) n).map fr := by
    have hfun : (⇑ρ ∘ fun w => (show F.obj ⊤ from tw 𝔓 n w)) = (⇑fr ∘ wordProd (uChart 𝔓 i) n) :=
      funext fun w => map_tw 𝔓 i n w
    change Submodule.map ρ (Submodule.span k _) = Submodule.map fr (Submodule.span k _)
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, hfun]
  calc Module.finrank k (wordSpan (k := k) (uChart 𝔓 i) n)
        = Module.finrank k ((wordSpan (k := k) (uChart 𝔓 i) n).map fr) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective fr hfr _)
    _ = Module.finrank k (V.map ρ) := by rw [hVρ]
    _ ≤ Module.finrank k V := Submodule.finrank_map_le ρ V
    _ ≤ Module.finrank k (F.obj ⊤) := Submodule.finrank_le V
    _ ≤ Module.finrank k (F.H0 𝒦) := LinearMap.finrank_le_finrank_of_injective (toH0_injective f _ 𝒦)

theorem main (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (𝔓 : 𝓛.ProjPresentation f N) (hfin : IsFinite 𝔓.toProj) :
    ∃ c : ℚ, 0 < c ∧ ∀ (n : ℕ) (𝒦 : X.OrderedAffineCover),
      c * (n : ℚ) ^ d ≤ ((OModulePresheaf.ofModules f (𝓛.tensorPow n)).cechFinrank 𝒦 0 : ℚ) := by
  haveI := hfin

  obtain ⟨i, hi⟩ := exists_le_ringKrullDim_chart 𝔓.toProj d hd
  letI alg := Scheme.TwoAffineOpenCover.algebraOfHom f (chart 𝔓 i)

  obtain ⟨z, hz, hP⟩ := exists_algebraicIndependent_aeval (chartAlgHom 𝔓.toProj f 𝔓.toProj_π i)
    (chartMap_finite 𝔓.toProj i) (ProjSpace.ratio k N i) (ProjSpace.adjoin_range_ratio k N i) d hi
  choose P hP using hP
  have hP' : ∀ t, MvPolynomial.aeval (uChart 𝔓 i) (P t) = z t := hP

  let e : ℕ := Finset.univ.sup fun t => (P t).totalDegree
  have he : ∀ t, (P t).totalDegree ≤ e := fun t =>
    Finset.le_sup (f := fun t => (P t).totalDegree) (Finset.mem_univ t)
  let B : ℕ := max 1 d * max 1 e
  have hB : 0 < B := Nat.mul_pos (lt_max_iff.2 (Or.inl one_pos)) (lt_max_iff.2 (Or.inl one_pos))
  refine ⟨1 / (B : ℚ) ^ d, by positivity, fun n 𝒦 => ?_⟩

  set m := n / B with hm
  have hmn : d * m * e ≤ n :=
    calc d * m * e ≤ max 1 d * m * max 1 e :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_right _ _)) (le_max_right _ _)
      _ = m * B := by ring
      _ ≤ n := Nat.div_mul_le_self n B
  have hcount := pow_le_finrank_wordSpan (uChart 𝔓 i) (ProjSpace.frameUnit_self 𝔓.toProj i) z hz P hP' e he
    m n hmn
  have hnat : (m + 1) ^ d ≤ (OModulePresheaf.ofModules f (𝓛.tensorPow n)).cechFinrank 𝒦 0 :=
    hcount.trans (finrank_wordSpan_le 𝔓 h𝓛 i n 𝒦)

  have hnB : n ≤ (m + 1) * B := by
    have h := Nat.lt_div_mul_add (a := n) hB
    rw [add_mul, one_mul]
    exact h.le
  have hq : (n : ℚ) / B ≤ ((m + 1 : ℕ) : ℚ) := by
    rw [div_le_iff₀ (by exact_mod_cast hB)]
    exact_mod_cast hnB
  calc 1 / (B : ℚ) ^ d * (n : ℚ) ^ d = ((n : ℚ) / B) ^ d := by rw [div_pow, one_div_mul_eq_div]
    _ ≤ ((m + 1 : ℕ) : ℚ) ^ d := pow_le_pow_left₀ (by positivity) hq d
    _ ≤ ((OModulePresheaf.ofModules f (𝓛.tensorPow n)).cechFinrank 𝒦 0 : ℚ) := by exact_mod_cast hnat

end Main

end TensorPowH0LowerBound
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow.TensorPowH0LowerBound"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow.TensorPowH0LowerBound"

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsIntegral X]
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X)
    {𝓛 : X.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N)
    (hfin : IsFinite 𝔓.toProj) :
    ∃ c : ℚ, 0 < c ∧ ∀ (n : ℕ) (𝒦 : X.OrderedAffineCover),
      c * (n : ℚ) ^ d ≤ ((OModulePresheaf.ofModules f (𝓛.tensorPow n)).cechFinrank 𝒦 0 : ℚ) :=
  TensorPowH0LowerBound.main d hd h𝓛 𝔓 hfin
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR
attribute [-instance] DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_forall_mul_pow_le_cechFinrank_zero_tensorPow
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsIntegral X]
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X)
    {𝓛 : X.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N)
    (hfin : IsFinite 𝔓.toProj) :
    ∃ c : ℚ, 0 < c ∧ ∀ (n : ℕ) (𝒦 : X.OrderedAffineCover),
      c * (n : ℚ) ^ d ≤ ((OModulePresheaf.ofModules f (𝓛.tensorPow n)).cechFinrank 𝒦 0 : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Filter"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace EulerCharPolynomialPositive

section Transfer

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

variable (F G : OModulePresheaf π) (K : V.OrderedAffineCover)
  (e : ∀ U : V.Opens, F.obj U →+ G.obj U)
  (hnat : ∀ (U U' : V.Opens) (h : U ≤ U') (x : F.obj U'), e U (F.res h x) = G.res h (e U' x))

def ec (i : ℕ) : F.cochain K i →+ G.cochain K i where
  toFun c s := e (K.inter s) (c s)
  map_zero' := funext fun s => by simp
  map_add' c c' := funext fun s => by simp

theorem cochainTransport_apply (i : ℕ) (c : F.cochain K i) (s : K.Idx i) : ec F G K e i c s = e (K.inter s) (c s) := rfl

include hnat in
theorem differential_cochainTransport (i : ℕ) (c : F.cochain K i) : G.d K i (ec F G K e i c) = ec F G K e (i + 1) (F.d K i c) := by
  funext s
  rw [OModulePresheaf.d_apply, cochainTransport_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, cochainTransport_apply, hnat]

include hnat in

theorem subsingleton_HSucc_of_bijective (hbij : ∀ (i : ℕ) (s : K.Idx i), Function.Bijective (e (K.inter s)))
    (i : ℕ) [hG : Subsingleton (G.HSucc K i)] : Subsingleton (F.HSucc K i) := by
  rw [Submodule.Quotient.subsingleton_iff] at hG ⊢
  rw [eq_top_iff]
  rintro ⟨c, hc⟩ -
  rw [LinearMap.mem_ker] at hc

  have hc' : G.d K (i + 1) (ec F G K e (i + 1) c) = 0 := by
    rw [differential_cochainTransport F G K e hnat, hc, map_zero]
  have hmem : (⟨ec F G K e (i + 1) c, LinearMap.mem_ker.mpr hc'⟩ : LinearMap.ker (G.d K (i + 1))) ∈
      (LinearMap.range (G.d K i)).comap (LinearMap.ker (G.d K (i + 1))).subtype := by
    rw [hG]; exact Submodule.mem_top
  rw [Submodule.mem_comap, LinearMap.mem_range] at hmem
  obtain ⟨b', hb'⟩ := hmem
  change G.d K i b' = ec F G K e (i + 1) c at hb'

  let b : F.cochain K i := fun s => (Equiv.ofBijective _ (hbij i s)).symm (b' s)
  have hb : ec F G K e i b = b' := funext fun s => Equiv.ofBijective_apply_symm_apply _ (hbij i s) (b' s)
  refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨b, ?_⟩)
  change F.d K i b = c
  have hinj : Function.Injective (ec F G K e (i + 1)) := by
    intro x y hxy
    funext s
    exact (hbij (i + 1) s).1 (congrFun hxy s)
  apply hinj
  rw [← differential_cochainTransport F G K e hnat, hb, hb']

end Transfer

section Chi

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem eulerChar_congr {M M' : X.Modules} (e : M ≅ M') (𝒦 : X.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 = (OModulePresheaf.ofModules f M').eulerChar 𝒦 := by
  obtain ⟨⟨e0⟩, hS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso f e 𝒦
  have h : ∀ i, (OModulePresheaf.ofModules f M).cechFinrank 𝒦 i = (OModulePresheaf.ofModules f M').cechFinrank 𝒦 i := by
    intro i
    cases i with
    | zero => exact e0.finrank_eq
    | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq
  rw [OModulePresheaf.eulerChar_def, OModulePresheaf.eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem supportedIn_top (M : X.Modules) : (OModulePresheaf.ofModules f M).SupportedIn ⊤ := by
  intro V hV
  have hV' : ((V : X.Opens) : Set X) = ∅ := by simpa using hV
  have hbot : (V : X.Opens) = ⊥ := TopologicalSpace.Opens.ext (by simpa using hV')
  haveI : Subsingleton Γ(X, (V : X.Opens)) := by rw [hbot]; infer_instance
  exact Module.subsingleton Γ(X, (V : X.Opens)) _

theorem isInvertible_tensorPow {𝓛 : X.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∀ n : ℕ, Scheme.Modules.IsInvertible (𝓛.tensorPow n)
  | 0 => Scheme.Modules.isInvertible_unit X
  | n + 1 => (isInvertible_tensorPow h𝓛 n).tensor h𝓛

end Chi

section Alg

theorem coeff_pos_of_eventually_le (q : Polynomial ℚ) (d : ℕ) (hq : q.natDegree ≤ d) (c : ℚ) (hc : 0 < c)
    (m₀ : ℕ) (h : ∀ m : ℕ, m₀ ≤ m → c * (m : ℚ) ^ d ≤ q.eval (m : ℚ)) : 0 < q.coeff d := by
  by_contra hle'
  have hle : q.coeff d ≤ 0 := not_lt.mp hle'

  set r : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ d - q with hr
  have hrm : ∀ m : ℕ, m₀ ≤ m → r.eval (m : ℚ) ≤ 0 := fun m hm => by
    have := h m hm
    simp only [hr, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linarith
  have hcoeff : r.coeff d = c - q.coeff d := by
    simp [hr, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hcpos : 0 < r.coeff d := by rw [hcoeff]; linarith
  have hrdeg_le : r.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hq)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le d)
  have hrdeg : r.natDegree = d := le_antisymm hrdeg_le (Polynomial.le_natDegree_of_ne_zero hcpos.ne')
  have hlead : r.leadingCoeff = r.coeff d := by rw [Polynomial.leadingCoeff, hrdeg]
  rcases Nat.eq_zero_or_pos d with hd | hd
  ·
    subst hd
    have hr0 : r.eval (m₀ : ℚ) = r.coeff 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg, Polynomial.eval_C, Polynomial.coeff_C_zero]
    have := hrm m₀ le_rfl
    rw [hr0] at this
    exact absurd this (not_le.mpr hcpos)
  · have hdeg : 0 < r.degree := by
      have hr0 : r ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcpos; exact lt_irrefl _ hcpos
      rw [Polynomial.degree_eq_natDegree hr0, hrdeg]
      exact_mod_cast hd
    have ht : Tendsto (fun x : ℚ => r.eval x) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r hdeg (by rw [hlead]; exact hcpos.le)
    have ht' : Tendsto (fun m : ℕ => r.eval (m : ℚ)) atTop atTop := ht.comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := (ht'.eventually_gt_atTop 0).exists_forall_of_atTop
    have h1 := hM (max M m₀) (le_max_left _ _)
    have h2 := hrm (max M m₀) (le_max_right _ _)
    exact absurd h2 (not_le.mpr h1)

end Alg

section Main

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem isProper {𝓛 : X.Modules} {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N) [IsFinite 𝔓.toProj] : IsProper f := by
  rw [← 𝔓.toProj_π]; infer_instance

theorem exists_forall_subsingleton_HSucc_std (𝓛 : X.Modules) {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N)
    [IsFinite 𝔓.toProj] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ,
      Subsingleton ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).HSucc (ProjSpace.stdCoverPullback 𝔓.toProj) i) := by
  obtain ⟨m₀, hm₀⟩ := ProjSpace.exists_forall_subsingleton_HSucc_twist 𝔓.toProj f 𝔓.toProj_π
  refine ⟨m₀, fun m hm i => ?_⟩
  haveI := hm₀ m hm i
  obtain ⟨e, -, hnat, hbij⟩ := Scheme.Modules.ProjPresentation.exists_linearMap_sections_tensorPow_twistObj 𝔓 m
  refine subsingleton_HSucc_of_bijective (OModulePresheaf.ofModules f (𝓛.tensorPow m))
    (ProjSpace.twist f 𝔓.toProj m) (ProjSpace.stdCoverPullback 𝔓.toProj)
    (fun U => (e U).toAddMonoidHom) (fun U U' h x => hnat U U' h x) (fun i s => ?_) i

  exact hbij _ (s.1 0).down ((ProjSpace.stdCoverPullback 𝔓.toProj).inter_le s 0)

theorem exists_forall_subsingleton_HSucc [IsIntegral X] (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N) [IsFinite 𝔓.toProj] (𝒦 : X.OrderedAffineCover) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ,
      Subsingleton ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).HSucc 𝒦 i) := by
  haveI : IsProper f := isProper f 𝔓
  obtain ⟨m₀, hm₀⟩ := exists_forall_subsingleton_HSucc_std f 𝓛 𝔓
  refine ⟨m₀, fun m hm i => ?_⟩
  haveI := hm₀ m hm i
  obtain ⟨-, hS⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated f (𝓛.tensorPow m)
    (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial f _ (isInvertible_tensorPow h𝓛 m).1)
    𝒦 (ProjSpace.stdCoverPullback 𝔓.toProj)
  obtain ⟨e⟩ := hS i
  exact e.toEquiv.subsingleton

theorem exists_forall_eulerChar_eq_cechFinrank_zero [IsIntegral X] (𝓛 : X.Modules)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N) [IsFinite 𝔓.toProj]
    (𝒦 : X.OrderedAffineCover) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 =
        (OModulePresheaf.ofModules f (𝓛.tensorPow m)).cechFinrank 𝒦 0 := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_subsingleton_HSucc f 𝓛 h𝓛 𝔓 𝒦
  refine ⟨m₀, fun m hm => ?_⟩
  have hvan : ∀ i, (OModulePresheaf.ofModules f (𝓛.tensorPow m)).cechFinrank 𝒦 (i + 1) = 0 := fun i => by
    haveI := hm₀ m hm i
    rw [OModulePresheaf.cechFinrank_succ]
    exact Module.finrank_zero_of_subsingleton
  rw [OModulePresheaf.eulerChar_def]

  have hcard : 0 < Fintype.card 𝒦.ι := by
    rw [Fintype.card_pos_iff]
    by_contra hι
    rw [not_nonempty_iff] at hι
    have htop : (⊤ : X.Opens) = ⊥ := by
      rw [← 𝒦.iSup_eq_top]; exact iSup_of_empty _
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx : x ∈ (⊤ : X.Opens) := trivial
    rw [htop] at hx
    exact hx
  rw [← Nat.sub_add_cancel hcard, Finset.sum_range_succ']
  simp only [hvan, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, pow_zero, one_mul]

theorem main [IsIntegral X] (d : ℕ) (hd : topologicalKrullDim X = d)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {N : ℕ} (𝔓 : 𝓛.ProjPresentation f N)
    [hfin : IsFinite 𝔓.toProj] (𝒦 : X.OrderedAffineCover) :
    ∃ q : Polynomial ℚ, 0 < q.coeff d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  haveI : IsProper f := isProper f 𝔓

  have hunit := Scheme.Modules.isInvertible_unit X
  obtain ⟨q, hqdeg, hq⟩ :=
    OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq f 𝒦 (𝟙_ X.Modules)
      (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial f _ hunit.1)
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial f _ hunit.1)
      ⊤ (supportedIn_top f _) d ((topologicalKrullDim_subspace_le X _).trans hd.le) 𝓛 h𝓛.1
  have hq' : ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
    intro m
    rw [← hq m, eulerChar_congr f (λ_ (𝓛.tensorPow m))]
  refine ⟨q, ?_, hq'⟩

  obtain ⟨c, hc, hlow⟩ :=
    Scheme.Modules.ProjPresentation.exists_forall_mul_pow_le_cechFinrank_zero_tensorPow (f := f) d hd.ge h𝓛 𝔓 hfin

  obtain ⟨m₀, hm₀⟩ := exists_forall_eulerChar_eq_cechFinrank_zero f 𝓛 h𝓛 𝔓 𝒦
  refine coeff_pos_of_eventually_le q d hqdeg c hc m₀ fun m hm => ?_
  rw [← hq' m, hm₀ m hm]
  exact_mod_cast hlow m 𝒦

end Main

end EulerCharPolynomialPositive

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
    (d : ℕ) (hd : topologicalKrullDim X = d)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f)
    (𝒦 : X.OrderedAffineCover) :
    ∃ q : Polynomial ℚ, 0 < q.coeff d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  obtain ⟨N, 𝔓, hfin⟩ := hfs
  haveI := hfin
  exact EulerCharPolynomialPositive.main f d hd 𝓛 h𝓛 𝔓 𝒦
end
end S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.prod_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
    (d : ℕ) (hd : topologicalKrullDim X = d)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f)
    (𝒦 : X.OrderedAffineCover) :
    ∃ q : Polynomial ℚ, 0 < q.coeff d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq.solution
end
