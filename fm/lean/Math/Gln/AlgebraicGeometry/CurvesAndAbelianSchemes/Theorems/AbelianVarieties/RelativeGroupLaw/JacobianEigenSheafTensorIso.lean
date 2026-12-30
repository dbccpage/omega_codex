import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.MultiplicationEigensections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.AffineCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_tensor_app_tensorSections_eq_of_bilinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_tensor_app_tensorSections_eq_of_bilinear.AlgebraicGeometry Opposite TensorProduct"
p2m_open "CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.app Scheme.Modules Scheme.Modules.tensorSections"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Hom Γ Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.app Hom.comp_app Modules Opens PresheafOfModules evaluation Modules.sheafify Modules.tensorSections"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "presheaf Hom.comp_app Hom Hom.app tensor sheafify tensorIsoSheafify tensorSections"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace TensorDescV2

abbrev adj (Z : Scheme.{u}) := SheafOfModules.sheafifyAdj Z.sheaf.obj Z.ringCatSheaf.property

abbrev ι (Z : Scheme.{u}) := SheafOfModules.toPMod Z.sheaf.obj Z.ringCatSheaf.property

def shUnit {Z : Scheme.{u}} (A : Z.PresheafOfModules) (W : Z.Opens) (a : A.obj (op W)) :
    Γ((Modules.sheafify Z).obj A, W) :=
  ((adj Z).unit.app A).app (op W) a

lemma sheafify_map_app_shUnit {Z : Scheme.{u}} {A A' : Z.PresheafOfModules} (g : A ⟶ A') (W : Z.Opens)
    (z : A.obj (op W)) :
    Scheme.Modules.Hom.app ((Modules.sheafify Z).map g) W (shUnit A W z) = shUnit A' W (g.app (op W) z) := by
  have h := (adj Z).unit.naturality g
  exact (congr($(h.symm).app (op W) z) :)

variable {Y : Scheme.{u}}

lemma counit_app_shUnit (P : Y.Modules) (W : Y.Opens) (y : ((ι Y).obj P).obj (op W)) :
    Scheme.Modules.Hom.app ((adj Y).counit.app P) W (shUnit ((ι Y).obj P) W y) = y := by
  have h := (adj Y).right_triangle_components P
  exact (congr($(h).app (op W) y) :)

def cmpIso (L M : Y.Modules) : (Modules.sheafify Y).obj ((ι Y).obj L ⊗ (ι Y).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M)).symm ≪≫
    ((asIso (adj Y).counit).app L ⊗ᵢ (asIso (adj Y).counit).app M)

lemma tensorSections_eq (L M : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) (t : Γ(M, V)) :
    Modules.tensorSections s t = Scheme.Modules.Hom.app (cmpIso L M).hom V
      (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V)))) := rfl

section Beta

variable (L M P : Y.Modules)
  (B : ∀ U : Y.Opens, Γ(L, U) →ₗ[Γ(Y, U)] Γ(M, U) →ₗ[Γ(Y, U)] Γ(P, U))

def Bι (V : (Y.Opens)ᵒᵖ) :
    ((ι Y).obj L).obj V →ₗ[((Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj V)]
      ((ι Y).obj M).obj V →ₗ[((Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj V)] ((ι Y).obj P).obj V :=
  B V.unop

def βapp (V : (Y.Opens)ᵒᵖ) : ((ι Y).obj L ⊗ (ι Y).obj M).obj V ⟶ ((ι Y).obj P).obj V :=
  ModuleCat.ofHom (TensorProduct.lift (Bι L M P B V))

lemma βapp_tmul (V : (Y.Opens)ᵒᵖ) (s : ((ι Y).obj L).obj V) (t : ((ι Y).obj M).obj V) :
    (βapp L M P B V).hom (s ⊗ₜ t) = Bι L M P B V s t :=
  TensorProduct.lift.tmul s t

omit B in

lemma ιtensor_map_tmul {V W : (Y.Opens)ᵒᵖ} (i : V ⟶ W) (s : ((ι Y).obj L).obj V) (t : ((ι Y).obj M).obj V) :
    DFunLike.coe (α := (((ι Y).obj L).obj V ⊗ ((ι Y).obj M).obj V :))
      (β := fun _ => (ModuleCat.restrictScalars ((Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat).map i).hom).obj
        (((ι Y).obj L).obj W ⊗ ((ι Y).obj M).obj W))
      (ModuleCat.Hom.hom (((ι Y).obj L ⊗ (ι Y).obj M).map i)) (s ⊗ₜ t)
      = ((ι Y).obj L).map i s ⊗ₜ ((ι Y).obj M).map i t :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul i s t

variable (hB : ∀ {U V : Y.Opens} (i : V ⟶ U) (s : Γ(L, U)) (t : Γ(M, U)),
      P.presheaf.map i.op (B U s t) = B V (L.presheaf.map i.op s) (M.presheaf.map i.op t))

include hB in
set_option maxHeartbeats 6400000 in

def β : (ι Y).obj L ⊗ (ι Y).obj M ⟶ (ι Y).obj P where
  app V := βapp L M P B V
  naturality {V W} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    exact (hB i.unop s t).symm

lemma β_app_tmul (V : Y.Opens) (s : Γ(L, V)) (t : Γ(M, V)) :
    (β L M P B hB).app (op V) ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))) = B V s t :=
  βapp_tmul L M P B (op V) s t

def ν : L ⊗ M ⟶ P :=
  (cmpIso L M).inv ≫ ((adj Y).homEquiv _ _).symm (β L M P B hB)

lemma cmpIso_hom_ν : (cmpIso L M).hom ≫ ν L M P B hB = ((adj Y).homEquiv _ _).symm (β L M P B hB) := by
  rw [ν, Iso.hom_inv_id_assoc]

lemma ν_app_tensorSections (V : Y.Opens) (s : Γ(L, V)) (t : Γ(M, V)) :
    Scheme.Modules.Hom.app (ν L M P B hB) V (Modules.tensorSections s t) = B V s t := by
  rw [tensorSections_eq]
  change Scheme.Modules.Hom.app ((cmpIso L M).hom ≫ ν L M P B hB) V
      (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V)))) = B V s t
  rw [cmpIso_hom_ν, Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app]
  change Scheme.Modules.Hom.app ((adj Y).counit.app P) V
      (Scheme.Modules.Hom.app ((Modules.sheafify Y).map (β L M P B hB)) V
        (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))) = B V s t
  rw [sheafify_map_app_shUnit]
  exact (congrArg (fun y => Scheme.Modules.Hom.app ((adj Y).counit.app P) V (shUnit ((ι Y).obj P) V y))
    (β_app_tmul L M P B hB V s t)).trans (counit_app_shUnit P V _)

end Beta

end TensorDescV2

end AlgebraicGeometry.Scheme.Modules

end

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_tensor_app_tensorSections_eq_of_bilinear.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {X : Scheme.{u}} (L M P : X.Modules)
    (B : ∀ U : X.Opens, Γ(L, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(P, U))
    (hB : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (t : Γ(M, U)),
      P.presheaf.map i.op (B U s t) = B V (L.presheaf.map i.op s) (M.presheaf.map i.op t)) :
    ∃ ν : L ⊗ M ⟶ P, ∀ (U : X.Opens) (s : Γ(L, U)) (t : Γ(M, U)),
      ν.app U (Scheme.Modules.tensorSections s t) = B U s t :=
  ⟨TensorDescV2.ν L M P B hB, fun U s t => TensorDescV2.ν_app_tensorSections L M P B hB U s t⟩
end S_AlgebraicGeometry_Scheme_Modules_exists_hom_tensor_app_tensorSections_eq_of_bilinear
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_hom_tensor_app_tensorSections_eq_of_bilinear
    {X : Scheme.{u}} (L M P : X.Modules)
    (B : ∀ U : X.Opens, Γ(L, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(P, U))
    (hB : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (t : Γ(M, U)),
      P.presheaf.map i.op (B U s t) = B V (L.presheaf.map i.op s) (M.presheaf.map i.op t)) :
    ∃ ν : L ⊗ M ⟶ P, ∀ (U : X.Opens) (s : Γ(L, U)) (t : Γ(M, U)),
      ν.app U (Scheme.Modules.tensorSections s t) = B U s t := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_tensor_app_tensorSections_eq_of_bilinear.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_tensor_iso_of_hom_eigenSubdatum_of_forall_exists_bijective_smul

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace EigenSheafTensor

p2m_open "AlgebraicGeometry.OModulePresheaf Opposite"

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (n : ℕ)
  (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)

section EigenMul

variable {χ ψ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f → R} {U : A.Opens}

theorem eigenMul_add_left (s s' : (L.eigenSubpresheaf n hG χ).obj U) (t : (L.eigenSubpresheaf n hG ψ).obj U) :
    L.eigenMul n hG (s + s') t = L.eigenMul n hG s t + L.eigenMul n hG s' t :=
  Subtype.ext (add_mul (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from s.1) (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from s'.1)
    (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from t.1))

theorem eigenMul_add_right (s : (L.eigenSubpresheaf n hG χ).obj U) (t t' : (L.eigenSubpresheaf n hG ψ).obj U) :
    L.eigenMul n hG s (t + t') = L.eigenMul n hG s t + L.eigenMul n hG s t' :=
  Subtype.ext (mul_add (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from s.1) (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from t.1)
    (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from t'.1))

theorem eigenMul_smul_left (a : Γ(A, U)) (s : (L.eigenSubpresheaf n hG χ).obj U) (t : (L.eigenSubpresheaf n hG ψ).obj U) :
    L.eigenMul n hG (a • s) t = a • L.eigenMul n hG s t :=
  Subtype.ext (mul_assoc (((L.schemeNsmul n).appLE U ((L.schemeNsmul n) ⁻¹ᵁ U) le_rfl).hom a)
    (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from s.1) (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from t.1))

theorem eigenMul_smul_right (a : Γ(A, U)) (s : (L.eigenSubpresheaf n hG χ).obj U) (t : (L.eigenSubpresheaf n hG ψ).obj U) :
    L.eigenMul n hG s (a • t) = a • L.eigenMul n hG s t :=
  Subtype.ext (mul_left_comm (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from s.1)
    (((L.schemeNsmul n).appLE U ((L.schemeNsmul n) ⁻¹ᵁ U) le_rfl).hom a) (show Γ(A, (L.schemeNsmul n) ⁻¹ᵁ U) from t.1))

theorem eigenMul_res {U V : A.Opens} (h : V ≤ U) (s : (L.eigenSubpresheaf n hG χ).obj U) (t : (L.eigenSubpresheaf n hG ψ).obj U) :
    (L.eigenSubpresheaf n hG (χ * ψ)).res h (L.eigenMul n hG s t) =
      L.eigenMul n hG ((L.eigenSubpresheaf n hG χ).res h s) ((L.eigenSubpresheaf n hG ψ).res h t) :=
  Subtype.ext (map_mul (A.presheaf.map
    (homOfLE ((TopologicalSpace.Opens.map (L.schemeNsmul n).base).monotone h)).op).hom _ _)

end EigenMul

section Pairing

variable {χ ψ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f → R}
  (N₁ N₂ N₃ : A.Modules)
  (φ₁ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₁) (L.eigenSubpresheaf n hG χ))
  (φ₂ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₂) (L.eigenSubpresheaf n hG ψ))
  (ψ₃ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG (χ * ψ)) (OModulePresheaf.ofModules f N₃))

noncomputable def pairing (U : A.Opens) : Γ(N₁, U) →ₗ[Γ(A, U)] Γ(N₂, U) →ₗ[Γ(A, U)] Γ(N₃, U) :=
  LinearMap.mk₂ Γ(A, U)
    (fun s t => (ψ₃.app U (L.eigenMul n hG (φ₁.app U s) (φ₂.app U t)) : Γ(N₃, U)))
    (fun s s' t => by
      show ψ₃.app U _ = ψ₃.app U _ + ψ₃.app U _
      rw [← map_add, ← eigenMul_add_left, ← map_add]; rfl)
    (fun a s t => by
      show ψ₃.app U _ = a • ψ₃.app U _
      rw [← ψ₃.app_smul, ← eigenMul_smul_left, ← φ₁.app_smul]; rfl)
    (fun s t t' => by
      show ψ₃.app U _ = ψ₃.app U _ + ψ₃.app U _
      rw [← map_add, ← eigenMul_add_right, ← map_add]; rfl)
    (fun a s t => by
      show ψ₃.app U _ = a • ψ₃.app U _
      rw [← ψ₃.app_smul, ← eigenMul_smul_right, ← φ₂.app_smul]; rfl)

theorem pairing_apply (U : A.Opens) (s : Γ(N₁, U)) (t : Γ(N₂, U)) :
    pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ U s t = ψ₃.app U (L.eigenMul n hG (φ₁.app U s) (φ₂.app U t)) := rfl

theorem map_pairing_le {U V : A.Opens} (hVU : V ≤ U) (s : Γ(N₁, U)) (t : Γ(N₂, U)) :
    N₃.presheaf.map (homOfLE hVU).op (pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ U s t) =
      pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ V (N₁.presheaf.map (homOfLE hVU).op s) (N₂.presheaf.map (homOfLE hVU).op t) := by
  rw [pairing_apply, pairing_apply]
  have h3 := ψ₃.naturality_apply hVU (L.eigenMul n hG (φ₁.app U s) (φ₂.app U t))
  rw [eigenMul_res, ← φ₁.naturality_apply, ← φ₂.naturality_apply] at h3
  exact h3.symm

theorem map_pairing {U V : A.Opens} (i : V ⟶ U) (s : Γ(N₁, U)) (t : Γ(N₂, U)) :
    N₃.presheaf.map i.op (pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ U s t) =
      pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ V (N₁.presheaf.map i.op s) (N₂.presheaf.map i.op t) :=
  map_pairing_le L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ i.le s t

end Pairing

section Frames

variable {χ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f → R} (N : A.Modules)
  (φ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N) (L.eigenSubpresheaf n hG χ))
  (ψ' : OModulePresheaf.Hom (L.eigenSubpresheaf n hG χ) (OModulePresheaf.ofModules f N))
  (h : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG χ).obj U), φ.app U (ψ'.app U s) = s)
  (h' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N).obj U), ψ'.app U (φ.app U s) = s)

noncomputable def secOf (V : A.Opens) (s : (L.eigenSubpresheaf n hG χ).obj V) : Γ(N, V) := ψ'.app V s

theorem map_secOf {V W : A.Opens} (hW : W ≤ V) (s : (L.eigenSubpresheaf n hG χ).obj V) :
    N.presheaf.map (homOfLE hW).op (secOf L n hG N ψ' V s) = secOf L n hG N ψ' W ((L.eigenSubpresheaf n hG χ).res hW s) :=
  (ψ'.naturality_apply hW s).symm

theorem smul_secOf (V : A.Opens) (a : Γ(A, V)) (s : (L.eigenSubpresheaf n hG χ).obj V) :
    a • secOf L n hG N ψ' V s = secOf L n hG N ψ' V (a • s) :=
  (ψ'.app_smul V a s).symm

include h h' in

theorem isFrameOn_of_eigen (V : A.Opens) (s : (L.eigenSubpresheaf n hG χ).obj V)
    (hs : ∀ (W : A.affineOpens) (hW : W.1 ≤ V),
      Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG χ).res hW s)) :
    Scheme.Modules.IsFrameOn (secOf L n hG N ψ' V s) V := by
  apply AlgebraicGeometry.Scheme.Modules.isFrameOn_of_forall_affineOpens_bijective_smul
  intro W hW
  have e := map_secOf L n hG N ψ' hW s
  simp only [e]
  have hψ : Function.Bijective (ψ'.app W.1) :=
    Function.bijective_iff_has_inverse.2 ⟨φ.app W.1, fun x => h W.1 x, fun x => h' W.1 x⟩
  have hcomp : (fun a : Γ(A, W.1) => a • secOf L n hG N ψ' W.1 ((L.eigenSubpresheaf n hG χ).res hW s)) =
      (ψ'.app W.1) ∘ (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG χ).res hW s) := by
    funext a
    exact smul_secOf L n hG N ψ' W.1 a _
  rw [hcomp]
  exact hψ.comp (hs W hW)

end Frames

end EigenSheafTensor

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ)
    (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)
    (χ ψ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f → R)
    (N₁ N₂ N₃ : A.Modules)
    (φ₁ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₁) (L.eigenSubpresheaf n hG χ))
    (ψ₁ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG χ) (OModulePresheaf.ofModules f N₁))
    (h₁ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG χ).obj U), φ₁.app U (ψ₁.app U s) = s)
    (h₁' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₁).obj U), ψ₁.app U (φ₁.app U s) = s)
    (φ₂ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₂) (L.eigenSubpresheaf n hG ψ))
    (ψ₂ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG ψ) (OModulePresheaf.ofModules f N₂))
    (h₂ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG ψ).obj U), φ₂.app U (ψ₂.app U s) = s)
    (h₂' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₂).obj U), ψ₂.app U (φ₂.app U s) = s)
    (φ₃ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₃) (L.eigenSubpresheaf n hG (χ * ψ)))
    (ψ₃ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG (χ * ψ)) (OModulePresheaf.ofModules f N₃))
    (h₃ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG (χ * ψ)).obj U), φ₃.app U (ψ₃.app U s) = s)
    (h₃' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₃).obj U), ψ₃.app U (φ₃.app U s) = s)
    (hfr : ∀ y : A, ∃ V : A.affineOpens, y ∈ V.1 ∧
      ∃ (s : (L.eigenSubpresheaf n hG χ).obj V.1) (t : (L.eigenSubpresheaf n hG ψ).obj V.1),
        ∀ (W : A.affineOpens) (hW : W.1 ≤ V.1),
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG χ).res hW s) ∧
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG ψ).res hW t) ∧
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG (χ * ψ)).res hW (L.eigenMul n hG s t))) :
    Nonempty (N₁ ⊗ N₂ ≅ N₃) := by
  classical

  obtain ⟨ν, hν⟩ := AlgebraicGeometry.Scheme.Modules.exists_hom_tensor_app_tensorSections_eq_of_bilinear N₁ N₂ N₃
    (EigenSheafTensor.pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃) (fun i s t => EigenSheafTensor.map_pairing L n hG N₁ N₂ N₃ φ₁ φ₂ ψ₃ i s t)

  choose V hV s t hst using hfr
  haveI : IsIso ν := by
    refine AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 ν (fun y : A => (V y).1) ?_
      (fun y => Scheme.Modules.tensorSections (EigenSheafTensor.secOf L n hG N₁ ψ₁ (V y).1 (s y)) (EigenSheafTensor.secOf L n hG N₂ ψ₂ (V y).1 (t y)))
      (fun y => EigenSheafTensor.secOf L n hG N₃ ψ₃ (V y).1 (L.eigenMul n hG (s y) (t y))) ?_ ?_ ?_
    · exact eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩
    · intro y
      exact AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2
        (EigenSheafTensor.isFrameOn_of_eigen L n hG N₁ φ₁ ψ₁ h₁ h₁' (V y).1 (s y) fun W hW => (hst y W hW).1)
        (EigenSheafTensor.isFrameOn_of_eigen L n hG N₂ φ₂ ψ₂ h₂ h₂' (V y).1 (t y) fun W hW => (hst y W hW).2.1)
    · intro y
      exact EigenSheafTensor.isFrameOn_of_eigen L n hG N₃ φ₃ ψ₃ h₃ h₃' (V y).1 (L.eigenMul n hG (s y) (t y))
        fun W hW => (hst y W hW).2.2
    · intro y
      rw [hν, EigenSheafTensor.pairing_apply]
      show ψ₃.app (V y).1 _ = ψ₃.app (V y).1 _
      rw [EigenSheafTensor.secOf, EigenSheafTensor.secOf, h₁, h₂]
  exact ⟨asIso ν⟩
end S_GoodReductionJacobian_RelativeGroupLaw_nonempty_tensor_iso_of_hom_eigenSubdatum_of_forall_exists_bijective_smul
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.nonempty_tensor_iso_of_hom_eigenSubpresheaf_of_forall_exists_bijective_smul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ)
    (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)
    (χ ψ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f → R)
    (N₁ N₂ N₃ : A.Modules)
    (φ₁ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₁) (L.eigenSubpresheaf n hG χ))
    (ψ₁ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG χ) (OModulePresheaf.ofModules f N₁))
    (h₁ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG χ).obj U), φ₁.app U (ψ₁.app U s) = s)
    (h₁' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₁).obj U), ψ₁.app U (φ₁.app U s) = s)
    (φ₂ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₂) (L.eigenSubpresheaf n hG ψ))
    (ψ₂ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG ψ) (OModulePresheaf.ofModules f N₂))
    (h₂ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG ψ).obj U), φ₂.app U (ψ₂.app U s) = s)
    (h₂' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₂).obj U), ψ₂.app U (φ₂.app U s) = s)
    (φ₃ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N₃) (L.eigenSubpresheaf n hG (χ * ψ)))
    (ψ₃ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG (χ * ψ)) (OModulePresheaf.ofModules f N₃))
    (h₃ : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG (χ * ψ)).obj U), φ₃.app U (ψ₃.app U s) = s)
    (h₃' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N₃).obj U), ψ₃.app U (φ₃.app U s) = s)
    (hfr : ∀ y : A, ∃ V : A.affineOpens, y ∈ V.1 ∧
      ∃ (s : (L.eigenSubpresheaf n hG χ).obj V.1) (t : (L.eigenSubpresheaf n hG ψ).obj V.1),
        ∀ (W : A.affineOpens) (hW : W.1 ≤ V.1),
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG χ).res hW s) ∧
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG ψ).res hW t) ∧
          Function.Bijective (fun a : Γ(A, W.1) => a • (L.eigenSubpresheaf n hG (χ * ψ)).res hW (L.eigenMul n hG s t))) :
    Nonempty (N₁ ⊗ N₂ ≅ N₃) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_tensor_iso_of_hom_eigenSubdatum_of_forall_exists_bijective_smul.solution
end
