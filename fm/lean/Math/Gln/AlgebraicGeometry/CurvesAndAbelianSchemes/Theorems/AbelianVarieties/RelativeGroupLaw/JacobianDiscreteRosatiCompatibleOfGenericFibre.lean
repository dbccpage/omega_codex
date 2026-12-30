import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Normalization.HartogsExtensionToAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfTrivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.UniformizerPrimeInStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.MorphismGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Stalks.KrullCodimensionOneOverDiscreteValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticCanonicalPolarization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.PullbackOfCommSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Equivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChangeIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk.AlgebraicGeometry TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian AffineSpace.toSpecMvPolyIntEquiv Scheme.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Spec Scheme AffineSpace.toSpecMvPolyIntEquiv_comp AffineSpace Scheme.Opens Scheme.Opens.ι_image_top Scheme.Opens.ι_appTop Scheme.Opens.opensRange_ι existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom Γ Hom.image_preimage_eq_opensRange_inf Opens Opens.ι_image_top Opens.ι_appTop Opens.opensRange_ι"
namespace HartogsSections
p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry"

noncomputable abbrev A1 : CommRingCat.{u} := CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))

theorem bijective_appTop {T : Scheme.{u}} [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    (V' : T.Opens) (hV' : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V') :
    Function.Bijective (V'.ι.appTop).hom := by
  have H := fun v => AlgebraicGeometry.existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
    (Y := Spec A1) hT V' hV' v
  let E : (T ⟶ Spec A1) ≃ (PUnit.{u + 1} → Γ(T, ⊤)) := AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}
  let E' : (V'.toScheme ⟶ Spec A1) ≃ (PUnit.{u + 1} → Γ(V'.toScheme, ⊤)) :=
    AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}
  have hcomp : ∀ φ : T ⟶ Spec A1, E' (V'.ι ≫ φ) PUnit.unit = (V'.ι.appTop).hom (E φ PUnit.unit) :=
    fun φ => AffineSpace.toSpecMvPolyIntEquiv_comp _ _ _ _
  constructor
  · intro r₁ r₂ hr
    let φ₁ := E.symm (fun _ => r₁)
    let φ₂ := E.symm (fun _ => r₂)
    have h1 : E φ₁ PUnit.unit = r₁ := by simp [φ₁]
    have h2 : E φ₂ PUnit.unit = r₂ := by simp [φ₂]
    have hv : V'.ι ≫ φ₁ = V'.ι ≫ φ₂ := by
      apply E'.injective
      funext i
      cases i
      rw [hcomp, hcomp, h1, h2, hr]
    obtain ⟨φ, -, huniq⟩ := H (V'.ι ≫ φ₂)
    have : φ₁ = φ₂ := (huniq φ₁ hv).trans (huniq φ₂ rfl).symm
    rw [← h1, ← h2, this]
  · intro s
    obtain ⟨φ, hφ, -⟩ := H (E'.symm (fun _ => s))
    refine ⟨E φ PUnit.unit, ?_⟩
    rw [← hcomp, hφ, Equiv.apply_symm_apply]

theorem bijective_transport {X : Scheme.{u}} {A A' B B' : X.Opens} (hA : A = A') (hB : B = B')
    (k : B ⟶ A) (h : B' ≤ A') (hb : Function.Bijective (X.presheaf.map k.op)) :
    Function.Bijective (X.presheaf.map (homOfLE h).op) := by
  subst hA hB
  have : k = homOfLE h := Subsingleton.elim _ _
  subst this
  exact hb

end AlgebraicGeometry.Scheme.HartogsSections

p2m_open "AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk.AlgebraicGeometry.Scheme"

theorem solution
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by

  let T : Scheme.{u} := V.toScheme
  let V' : T.Opens := V.ι ⁻¹ᵁ U
  have hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x) := by
    intro x
    let e : T.presheaf.stalk x ≃+* X.presheaf.stalk x.1 := (V.stalkIso x).commRingCatIsoToRingEquiv
    obtain ⟨h1, h2⟩ := hV x.1 x.2
    haveI : IsDomain (T.presheaf.stalk x) := MulEquiv.isDomain (X.presheaf.stalk x.1) e.toMulEquiv
    exact ⟨this, IsIntegrallyClosed.of_equiv e.symm⟩
  have hV' : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V' := by
    intro x hx
    have e : T.presheaf.stalk x ≃+* X.presheaf.stalk x.1 := (V.stalkIso x).commRingCatIsoToRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e] at hx
    exact hU x.1 x.2 hx
  have hb := HartogsSections.bijective_appTop hT V' hV'

  rw [Scheme.Opens.ι_appTop] at hb
  change Function.Bijective (X.presheaf.map (V.ι.opensFunctor.map
    (homOfLE (le_top : V'.ι ''ᵁ ⊤ ≤ ⊤))).op) at hb
  refine HartogsSections.bijective_transport ?_ ?_ _ _ hb
  · exact V.ι_image_top
  · change V.ι ''ᵁ (V'.ι ''ᵁ ⊤) = V ⊓ U
    rw [Scheme.Opens.ι_image_top, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
end S_AlgebraicGeometry_Scheme_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk"

theorem AlgebraicGeometry.Scheme.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Scheme Scheme.Modules Scheme.Modules.map_smul Scheme.Modules.IsInvertible Scheme.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Γ Modules Opens Modules.map_smul restrict Modules.IsInvertible bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "presheaf isSheaf restrict map_smul IsInvertible IsFrameOn exists_isFrameOn_of_pullback_iso_unit"
namespace HartogsLineBundle
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

lemma map_map {M : X.Modules} {U V V' : X.Opens} (i : V ⟶ U) (j : V' ⟶ V) (s : Γ(M, U)) :
    M.presheaf.map j.op (M.presheaf.map i.op s) = M.presheaf.map (j ≫ i).op s := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

lemma map_congr {M : X.Modules} {U V : X.Opens} (i j : V ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i.op s = M.presheaf.map j.op s := by
  rw [Subsingleton.elim i j]

lemma rmap_map {U V V' : X.Opens} (i : V ⟶ U) (j : V' ⟶ V) (g : Γ(X, U)) :
    X.presheaf.map j.op (X.presheaf.map i.op g) = X.presheaf.map (j ≫ i).op g := by
  rw [← CategoryTheory.comp_apply, ← X.presheaf.map_comp]
  rfl

lemma rmap_congr {U V : X.Opens} (i j : V ⟶ U) (g : Γ(X, U)) :
    X.presheaf.map i.op g = X.presheaf.map j.op g := by
  rw [Subsingleton.elim i j]

noncomputable def auxiliaryTransform (M : X.Modules) : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩

lemma map_smul_frame {M : X.Modules} {O W W' : X.Opens} (hWO : W ≤ O) (hW'W : W' ≤ W) (e : Γ(M, O))
    (g : Γ(X, W)) :
    M.presheaf.map (homOfLE hW'W).op (g • M.presheaf.map (homOfLE hWO).op e) =
      X.presheaf.map (homOfLE hW'W).op g • M.presheaf.map (homOfLE (hW'W.trans hWO)).op e := by
  rw [Scheme.Modules.map_smul, map_map]
  rfl

section Main

variable [IsLocallyNoetherian X] (V U : X.Opens)
  (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
  (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
  {L : X.Modules}

include hV hU in

lemma bijective_fun (W : X.Opens) (hWV : W ≤ V) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) :=
  Scheme.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk W U (fun x hx => hV x (hWV hx))
    (fun x hx hdim => hU x (hWV hx) hdim)

include hV hU in

lemma injective_of_frames (O : X → X.Opens) (e : ∀ x, Γ(L, O x)) (hxO : ∀ x, x ∈ O x)
    (he : ∀ x, IsFrameOn (e x) (O x)) (W : X.Opens) (hWV : W ≤ V) :
    Function.Injective (L.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) := by
  intro s t hst
  rw [← sub_eq_zero] at hst ⊢
  rw [← map_sub] at hst
  set d := s - t with hd
  have hcov : W ≤ ⨆ x : X, W ⊓ O x := fun y hy => Opens.mem_iSup.mpr ⟨y, ⟨hy, hxO y⟩⟩
  apply (auxiliaryTransform L).eq_of_locally_eq' (fun x : X => W ⊓ O x) W (fun x => homOfLE inf_le_left) hcov
  intro x
  change L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op d =
    L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op 0
  rw [map_zero]

  obtain ⟨g, hg⟩ := ((he x) (inf_le_right : W ⊓ O x ≤ O x) inf_le_right).2
    (L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op d)
  change g • L.presheaf.map (homOfLE (inf_le_right : W ⊓ O x ≤ O x)).op (e x) = _ at hg

  have hA : (W ⊓ O x) ⊓ U ≤ W ⊓ U := inf_le_inf_right U inf_le_left
  have h1 : L.presheaf.map (homOfLE (inf_le_left : (W ⊓ O x) ⊓ U ≤ W ⊓ O x)).op
      (L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op d) = 0 := by
    rw [map_map, map_congr _ (homOfLE hA ≫ homOfLE (inf_le_left : W ⊓ U ≤ W)), ← map_map, hst, map_zero]
  rw [← hg, map_smul_frame] at h1

  have hB : (W ⊓ O x) ⊓ U ≤ O x := inf_le_left.trans inf_le_right
  have hg0 : X.presheaf.map (homOfLE (inf_le_left : (W ⊓ O x) ⊓ U ≤ W ⊓ O x)).op g = 0 := by
    apply ((he x) hB hB).1
    change _ • _ = (0 : Γ(X, (W ⊓ O x) ⊓ U)) • _
    rw [zero_smul]
    exact h1
  have hg00 : g = 0 := by
    apply (bijective_fun V U hV hU (W ⊓ O x) (inf_le_left.trans hWV)).1
    rw [hg0, map_zero]
  rw [← hg, hg00, zero_smul]

include hV hU in

theorem bijective (hL : IsInvertible L) :
    Function.Bijective (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by

  have hfr : ∀ x : X, ∃ (O : X.Opens) (e : Γ(L, O)), x ∈ O ∧ IsFrameOn e O := fun x => by
    obtain ⟨O, hxO, ⟨eO⟩⟩ := hL.exists_trivialization x
    obtain ⟨e, he⟩ := exists_isFrameOn_of_pullback_iso_unit O eO
    exact ⟨O, e, hxO, he⟩
  choose O e hxO he using hfr
  refine ⟨injective_of_frames V U hV hU O e hxO he V le_rfl, ?_⟩
  intro σ

  have hloc : ∀ x : X, ∃ ĝ : Γ(X, V ⊓ O x),
      L.presheaf.map (homOfLE (inf_le_inf_right U inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ U)).op σ =
        X.presheaf.map (homOfLE (inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ O x)).op ĝ •
          L.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : (V ⊓ O x) ⊓ U ≤ O x)).op (e x) := by
    intro x
    obtain ⟨g, hg⟩ := ((he x) (inf_le_left.trans inf_le_right : (V ⊓ O x) ⊓ U ≤ O x)
      (inf_le_left.trans inf_le_right : (V ⊓ O x) ⊓ U ≤ O x)).2
      (L.presheaf.map (homOfLE (inf_le_inf_right U inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ U)).op σ)
    obtain ⟨ĝ, hĝ⟩ := (bijective_fun V U hV hU (V ⊓ O x) inf_le_left).2 g
    exact ⟨ĝ, by rw [hĝ]; exact hg.symm⟩
  choose ĝ hĝ using hloc

  let s : ∀ x : X, Γ(L, V ⊓ O x) := fun x =>
    ĝ x • L.presheaf.map (homOfLE (inf_le_right : V ⊓ O x ≤ O x)).op (e x)

  have hsσ : ∀ x, L.presheaf.map (homOfLE (inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ O x)).op (s x) =
      L.presheaf.map (homOfLE (inf_le_inf_right U inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ U)).op σ := by
    intro x
    simp only [s]
    rw [map_smul_frame, hĝ]

  have hcompat : TopCat.Presheaf.IsCompatible L.presheaf (fun x : X => V ⊓ O x) s := by
    intro x y
    apply injective_of_frames V U hV hU O e hxO he ((V ⊓ O x) ⊓ (V ⊓ O y)) (inf_le_left.trans inf_le_left)
    change L.presheaf.map _ (L.presheaf.map _ (s x)) = L.presheaf.map _ (L.presheaf.map _ (s y))
    have hx' : ((V ⊓ O x) ⊓ (V ⊓ O y)) ⊓ U ≤ (V ⊓ O x) ⊓ U := inf_le_inf_right U inf_le_left
    have hy' : ((V ⊓ O x) ⊓ (V ⊓ O y)) ⊓ U ≤ (V ⊓ O y) ⊓ U := inf_le_inf_right U inf_le_right
    rw [map_map, map_map,
      map_congr _ (homOfLE hx' ≫ homOfLE (inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ O x)) (s x),
      map_congr _ (homOfLE hy' ≫ homOfLE (inf_le_left : (V ⊓ O y) ⊓ U ≤ V ⊓ O y)) (s y),
      ← map_map, ← map_map, hsσ, hsσ, map_map, map_map]
    exact map_congr _ _ σ

  have hcov : V ≤ ⨆ x : X, V ⊓ O x := fun y hy => Opens.mem_iSup.mpr ⟨y, ⟨hy, hxO y⟩⟩
  obtain ⟨t, ht, -⟩ := (auxiliaryTransform L).existsUnique_gluing' (fun x : X => V ⊓ O x) V (fun x => homOfLE inf_le_left)
    hcov s hcompat
  refine ⟨t, ?_⟩

  have hcovU : V ⊓ U ≤ ⨆ x : X, (V ⊓ O x) ⊓ U :=
    fun y hy => Opens.mem_iSup.mpr ⟨y, ⟨⟨hy.1, hxO y⟩, hy.2⟩⟩
  apply (auxiliaryTransform L).eq_of_locally_eq' (fun x : X => (V ⊓ O x) ⊓ U) (V ⊓ U)
    (fun x => homOfLE (inf_le_inf_right U inf_le_left)) hcovU
  intro x
  change L.presheaf.map _ (L.presheaf.map _ t) = L.presheaf.map _ σ
  rw [map_map, map_congr _ (homOfLE (inf_le_left : (V ⊓ O x) ⊓ U ≤ V ⊓ O x) ≫ homOfLE inf_le_left) t,
    ← map_map]
  have htx : L.presheaf.map (homOfLE (inf_le_left : V ⊓ O x ≤ V)).op t = s x := ht x
  rw [htx, hsσ]

end Main

end AlgebraicGeometry.Scheme.Modules.HartogsLineBundle

theorem solution
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Function.Bijective (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) :=
  AlgebraicGeometry.Scheme.Modules.HartogsLineBundle.bijective V U hV hU hL
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ
set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Function.Bijective (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Scheme.Modules.pullback Scheme.Modules.Hom Scheme Scheme.Modules.Hom.isIso_iff_isIso_app Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforward Modules.pullback Hom Γ Modules.Hom Modules.Hom.isIso_iff_isIso_app Modules.pullbackPushforwardAdjunction Modules Opens Opens.opensRange_ι Modules.IsInvertible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback presheaf Hom isSheaf Hom.isIso_iff_isIso_app pullbackPushforwardAdjunction IsInvertible IsFrameOn pullbackLocalSection pullbackLocalSection_zero pullbackLocalSection_sub pullbackLocalSection_smul map_homOfLE_pullbackLocalSection IsInvertible.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk exists_isFrameOn_of_pullback_iso_unit"
namespace NormalS2
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

lemma map_map {M : X.Modules} {A B C : X.Opens} (i : B ⟶ A) (j : C ⟶ B) (s : Γ(M, A)) :
    M.presheaf.map j.op (M.presheaf.map i.op s) = M.presheaf.map (j ≫ i).op s := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

lemma map_congr {M : X.Modules} {A B : X.Opens} (i j : B ⟶ A) (s : Γ(M, A)) :
    M.presheaf.map i.op s = M.presheaf.map j.op s := by
  rw [Subsingleton.elim i j]

lemma map_id' {M : X.Modules} {A : X.Opens} (i : A ⟶ A) (s : Γ(M, A)) : M.presheaf.map i.op s = s := by
  rw [Subsingleton.elim i (𝟙 A), op_id, M.presheaf.map_id]
  rfl

lemma bijective_map_of_eq {M : X.Modules} {A B : X.Opens} (h : B = A) :
    Function.Bijective (M.presheaf.map (homOfLE h.le).op) := by
  subst h
  have : (fun s : Γ(M, B) => M.presheaf.map (homOfLE le_rfl).op s) = id := funext fun s => map_id' _ s
  change Function.Bijective (fun s : Γ(M, B) => M.presheaf.map (homOfLE le_rfl).op s)
  rw [this]
  exact Function.bijective_id

noncomputable def auxiliaryTransform (M : X.Modules) : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩

lemma bijective_smul_of_isFrameOn {M : X.Modules} {A : X.Opens} {e : Γ(M, A)} (he : IsFrameOn e A) :
    Function.Bijective fun g : Γ(X, A) => g • e := by
  have hb := he le_rfl le_rfl
  have hid : (fun g : Γ(X, A) => g • M.presheaf.map (homOfLE le_rfl).op e) = fun g => g • e :=
    funext fun g => by rw [map_id']
  rwa [hid] at hb

section InsideU

variable (U : X.Opens) {L : X.Modules}

lemma preimage_inf_eq (W : X.Opens) : U.ι ⁻¹ᵁ (W ⊓ U) = U.ι ⁻¹ᵁ W := by
  ext x
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, x.2⟩

lemma bijective_pullbackLocalSection_of_isFrameOn {O W : X.Opens} (e : Γ(L, O)) (he : IsFrameOn e O) (hWO : W ≤ O) (hWU : W ≤ U) :
    Function.Bijective (fun s : Γ(L, W) => pullbackLocalSection U.ι s) := by
  have heW : IsFrameOn (L.presheaf.map (homOfLE hWO).op e) W := (he.map _).mono hWO
  have heι : IsFrameOn (pullbackLocalSection U.ι (L.presheaf.map (homOfLE hWO).op e)) (U.ι ⁻¹ᵁ W) :=
    heW.pullbackLocalSection U.ι
  have hB1 := bijective_smul_of_isFrameOn heW
  have hB2 := bijective_smul_of_isFrameOn heι
  have hι : Function.Bijective (U.ι.app W) := by
    haveI := U.ι.isIso_app W (by rw [Scheme.Opens.opensRange_ι]; exact hWU)
    exact ConcreteCategory.bijective_of_isIso (U.ι.app W)
  have hcomp : (fun s : Γ(L, W) => pullbackLocalSection U.ι s) ∘
      (fun g : Γ(X, W) => g • L.presheaf.map (homOfLE hWO).op e) =
      (fun h : Γ(U, U.ι ⁻¹ᵁ W) => h • pullbackLocalSection U.ι (L.presheaf.map (homOfLE hWO).op e)) ∘
        (fun g => U.ι.app W g) := by
    funext g
    simp only [Function.comp_apply, pullbackLocalSection_smul]
  rw [← Function.Bijective.of_comp_iff _ hB1, hcomp]
  exact hB2.comp hι

lemma injective_pullbackLocalSection_of_frames (O : X → X.Opens) (e : ∀ x, Γ(L, O x)) (hxO : ∀ x, x ∈ O x)
    (he : ∀ x, IsFrameOn (e x) (O x)) (W : X.Opens) (hWU : W ≤ U) :
    Function.Injective (fun s : Γ(L, W) => pullbackLocalSection U.ι s) := by
  intro s t hst
  rw [← sub_eq_zero] at hst ⊢
  change pullbackLocalSection U.ι s - pullbackLocalSection U.ι t = 0 at hst
  rw [← pullbackLocalSection_sub] at hst
  set d := s - t
  have hcov : W ≤ ⨆ x : X, W ⊓ O x := fun y hy => Opens.mem_iSup.mpr ⟨y, ⟨hy, hxO y⟩⟩
  apply (auxiliaryTransform L).eq_of_locally_eq' (fun x : X => W ⊓ O x) W (fun x => homOfLE inf_le_left) hcov
  intro x
  change L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op d =
    L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op 0
  rw [map_zero]
  apply (bijective_pullbackLocalSection_of_isFrameOn U (e x) (he x) (inf_le_right : W ⊓ O x ≤ O x) (inf_le_left.trans hWU)).1
  change pullbackLocalSection U.ι _ = pullbackLocalSection U.ι _
  rw [pullbackLocalSection_zero, ← map_homOfLE_pullbackLocalSection, hst, map_zero]

lemma bijective_pullbackLocalSection_of_isInvertible (hL : IsInvertible L) (W : X.Opens) (hWU : W ≤ U) :
    Function.Bijective (fun s : Γ(L, W) => pullbackLocalSection U.ι s) := by
  have hfr : ∀ x : X, ∃ (O : X.Opens) (e : Γ(L, O)), x ∈ O ∧ IsFrameOn e O := fun x => by
    obtain ⟨O, hxO, ⟨eO⟩⟩ := hL.exists_trivialization x
    obtain ⟨e, he⟩ := exists_isFrameOn_of_pullback_iso_unit O eO
    exact ⟨O, e, hxO, he⟩
  choose O e hxO he using hfr
  refine ⟨injective_pullbackLocalSection_of_frames U O e hxO he W hWU, ?_⟩
  intro τ

  have hloc : ∀ x : X, ∃ t : Γ(L, W ⊓ O x), pullbackLocalSection U.ι t =
      ((Modules.pullback U.ι).obj L).presheaf.map
        (homOfLE (U.ι.preimage_mono (inf_le_left : W ⊓ O x ≤ W))).op τ :=
    fun x => (bijective_pullbackLocalSection_of_isFrameOn U (e x) (he x) (inf_le_right : W ⊓ O x ≤ O x) (inf_le_left.trans hWU)).2 _
  choose t ht using hloc

  have hcompat : TopCat.Presheaf.IsCompatible L.presheaf (fun x : X => W ⊓ O x) t := by
    intro x y
    apply injective_pullbackLocalSection_of_frames U O e hxO he ((W ⊓ O x) ⊓ (W ⊓ O y)) (inf_le_left.trans (inf_le_left.trans hWU))
    change pullbackLocalSection U.ι (L.presheaf.map _ (t x)) = pullbackLocalSection U.ι (L.presheaf.map _ (t y))
    rw [map_congr _ (homOfLE (inf_le_left : (W ⊓ O x) ⊓ (W ⊓ O y) ≤ W ⊓ O x)) (t x),
      map_congr _ (homOfLE (inf_le_right : (W ⊓ O x) ⊓ (W ⊓ O y) ≤ W ⊓ O y)) (t y),
      ← map_homOfLE_pullbackLocalSection, ← map_homOfLE_pullbackLocalSection, ht, ht, map_map, map_map]
    rfl

  have hcov : W ≤ ⨆ x : X, W ⊓ O x := fun y hy => Opens.mem_iSup.mpr ⟨y, ⟨hy, hxO y⟩⟩
  obtain ⟨s, hs, -⟩ := (auxiliaryTransform L).existsUnique_gluing' (fun x : X => W ⊓ O x) W (fun x => homOfLE inf_le_left)
    hcov t hcompat
  refine ⟨s, ?_⟩

  have hcovι : U.ι ⁻¹ᵁ W ≤ ⨆ x : X, U.ι ⁻¹ᵁ (W ⊓ O x) :=
    fun y hy => Opens.mem_iSup.mpr ⟨U.ι.base y, ⟨hy, hxO _⟩⟩
  apply (auxiliaryTransform ((Modules.pullback U.ι).obj L)).eq_of_locally_eq' (fun x : X => U.ι ⁻¹ᵁ (W ⊓ O x)) (U.ι ⁻¹ᵁ W)
    (fun x => homOfLE (U.ι.preimage_mono inf_le_left)) hcovι
  intro x
  change ((Modules.pullback U.ι).obj L).presheaf.map _ (pullbackLocalSection U.ι s) =
    ((Modules.pullback U.ι).obj L).presheaf.map _ τ
  rw [map_homOfLE_pullbackLocalSection U.ι (inf_le_left : W ⊓ O x ≤ W)]
  have hsx : L.presheaf.map (homOfLE (inf_le_left : W ⊓ O x ≤ W)).op s = t x := hs x
  rw [hsx, ht]

end InsideU

section Unit

variable [IsLocallyNoetherian X]
  (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
  (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)

include hX hU in
theorem isIso_unit {L : X.Modules} (hL : IsInvertible L) :
    IsIso ((pullbackPushforwardAdjunction U.ι).unit.app L) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun s : Γ(L, W) => pullbackLocalSection U.ι s)

  have hH : Function.Bijective (L.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) :=
    IsInvertible.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk W U (fun x _ => hX x)
      (fun x _ hdim => hU x hdim) hL
  have hI := bijective_pullbackLocalSection_of_isInvertible U hL (W ⊓ U) inf_le_right
  have hr : Function.Bijective (((Modules.pullback U.ι).obj L).presheaf.map
      (homOfLE (U.ι.preimage_mono (inf_le_left : W ⊓ U ≤ W))).op) := by
    have h := bijective_map_of_eq (M := (Modules.pullback U.ι).obj L) (preimage_inf_eq U W)
    exact h
  have hfac : (fun s' => ((Modules.pullback U.ι).obj L).presheaf.map
      (homOfLE (U.ι.preimage_mono (inf_le_left : W ⊓ U ≤ W))).op s') ∘
      (fun s : Γ(L, W) => pullbackLocalSection U.ι s) =
      (fun s : Γ(L, W ⊓ U) => pullbackLocalSection U.ι s) ∘
        (fun s => L.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op s) := by
    funext s
    simp only [Function.comp_apply]
    exact map_homOfLE_pullbackLocalSection U.ι inf_le_left s
  rw [← Function.Bijective.of_comp_iff' hr, hfac]
  exact hI.comp hH

end Unit

section Main

variable [IsLocallyNoetherian X]
  (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
  (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
  {L L' : X.Modules} (hL : IsInvertible L) (hL' : IsInvertible L')
  (φ : (Modules.pullback U.ι).obj L ⟶ (Modules.pullback U.ι).obj L')

include hX hU hL hL' in
theorem main :
    (∃! ψ : L ⟶ L', (Modules.pullback U.ι).map ψ = φ) ∧
      ∀ ψ : L ⟶ L', (Modules.pullback U.ι).map ψ = φ → IsIso φ → IsIso ψ := by

  obtain ⟨θ', hθ'₁, hθ'₂⟩ := (isIso_unit hX U hU hL').out
  obtain ⟨θ, hθ₁, hθ₂⟩ := (isIso_unit hX U hU hL).out
  let ηL' : L' ≅ (Modules.pushforward U.ι).obj ((Modules.pullback U.ι).obj L') :=
    { hom := (pullbackPushforwardAdjunction U.ι).unit.app L'
      inv := θ'
      hom_inv_id := hθ'₁
      inv_hom_id := hθ'₂ }
  let ηL : L ≅ (Modules.pushforward U.ι).obj ((Modules.pullback U.ι).obj L) :=
    { hom := (pullbackPushforwardAdjunction U.ι).unit.app L
      inv := θ
      hom_inv_id := hθ₁
      inv_hom_id := hθ₂ }

  set φb : L ⟶ (Modules.pushforward U.ι).obj ((Modules.pullback U.ι).obj L') :=
    (pullbackPushforwardAdjunction U.ι).homEquiv _ _ φ with hφb

  have hnat : ∀ ψ : L ⟶ L',
      (pullbackPushforwardAdjunction U.ι).homEquiv _ _ ((Modules.pullback U.ι).map ψ) = ψ ≫ ηL'.hom := by
    intro ψ
    rw [Adjunction.homEquiv_unit]
    have h := (pullbackPushforwardAdjunction U.ι).unit.naturality ψ
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
    exact h.symm
  have key : ∀ ψ : L ⟶ L', (Modules.pullback U.ι).map ψ = φ ↔ ψ ≫ ηL'.hom = φb := by
    intro ψ
    constructor
    · intro h
      rw [← hnat, h]
    · intro h
      apply ((pullbackPushforwardAdjunction U.ι).homEquiv _ _).injective
      rw [hnat, h]

  have hψ₀ : (φb ≫ ηL'.inv) ≫ ηL'.hom = φb := by
    rw [Category.assoc, ηL'.inv_hom_id, Category.comp_id]
  have huniq : ∀ ψ : L ⟶ L', (Modules.pullback U.ι).map ψ = φ → ψ = φb ≫ ηL'.inv := by
    intro ψ h
    calc ψ = ψ ≫ (ηL'.hom ≫ ηL'.inv) := by rw [ηL'.hom_inv_id, Category.comp_id]
      _ = (ψ ≫ ηL'.hom) ≫ ηL'.inv := (Category.assoc _ _ _).symm
      _ = φb ≫ ηL'.inv := by rw [(key ψ).mp h]
  refine ⟨⟨φb ≫ ηL'.inv, (key _).mpr hψ₀, huniq⟩, ?_⟩

  intro ψ h hφ
  haveI := hφ
  have hφb' : φb = ηL.hom ≫ (Modules.pushforward U.ι).map φ := Adjunction.homEquiv_unit _ _ _ _
  rw [huniq ψ h, hφb', Category.assoc]
  refine ⟨⟨ηL'.hom ≫ (Modules.pushforward U.ι).map (inv φ) ≫ ηL.inv, ?_, ?_⟩⟩
  · simp only [Category.assoc]
    rw [ηL'.inv_hom_id_assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ηL.hom_inv_id]
  · simp only [Category.assoc]
    rw [ηL.inv_hom_id_assoc, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ηL'.hom_inv_id]

end Main

end AlgebraicGeometry.Scheme.Modules.NormalS2

theorem solution
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (φ : (Scheme.Modules.pullback U.ι).obj L ⟶ (Scheme.Modules.pullback U.ι).obj L') :
    (∃! ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ) ∧
      ∀ ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ → IsIso φ → IsIso ψ :=
  AlgebraicGeometry.Scheme.Modules.NormalS2.main hX U hU hL hL' φ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (φ : (Scheme.Modules.pullback U.ι).obj L ⟶ (Scheme.Modules.pullback U.ι).obj L') :
    (∃! ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ) ∧
      ∀ ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ → IsIso φ → IsIso ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_basicOpen_iso_of_nonempty_pullback_iso_of_isFractionRing

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem solution
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {X XK : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (fK : XK ⟶ Spec (CommRingCat.of KK)) (gK : XK ⟶ X) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (M M' : X.Modules) (h : Nonempty ((Scheme.Modules.pullback gK).obj M ≅ (Scheme.Modules.pullback gK).obj M')) :
    (∀ x : X, x ∈ X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) ↔ f.base x ≠ IsLocalRing.closedPoint R) ∧
      Nonempty ((Scheme.Modules.pullback (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))).ι).obj M ≅
        (Scheme.Modules.pullback (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))).ι).obj M') := by
  classical
  have hϖirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ
  have hϖ0 : ϖ ≠ 0 := hϖirr.ne_zero

  haveI : IsLocalization.Away ϖ KK := by
    have hle : Submonoid.powers ϖ ≤ nonZeroDivisors R := by
      rintro y ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hϖ0)
    refine (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers ϖ) (nonZeroDivisors R) hle ?_).mpr inferInstance
    intro m hm
    have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hm0 hϖirr
    refine ⟨ϖ ^ n, ⟨n, rfl⟩, ⟨↑u⁻¹, ?_⟩⟩
    rw [hu, mul_assoc, mul_comm (ϖ ^ n), ← mul_assoc, Units.mul_inv, one_mul]
  let ι := Spec.map (CommRingCat.ofHom (algebraMap R KK))
  haveI hιo : IsOpenImmersion ι := IsOpenImmersion.of_isLocalization ϖ (S := KK)
  haveI : IsOpenImmersion gK := MorphismProperty.of_isPullback hgK.flip hιo

  let r : Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ
  have hb : (Spec (CommRingCat.of R)).basicOpen r = PrimeSpectrum.basicOpen (R := (CommRingCat.of R)) ϖ :=
    basicOpen_eq_of_affine (R := CommRingCat.of R) ϖ
  have hU : X.basicOpen (f.appTop r) = f ⁻¹ᵁ ((Spec (CommRingCat.of R)).basicOpen r) :=
    (Scheme.preimage_basicOpen f r).symm
  have hbset : ((f ⁻¹ᵁ ((Spec (CommRingCat.of R)).basicOpen r) : X.Opens) : Set X) =
      f.base ⁻¹' {p | ϖ ∉ p.asIdeal} := by
    rw [hb]; rfl
  have hmem : ∀ x : X, x ∈ X.basicOpen (f.appTop r) ↔ f.base x ≠ IsLocalRing.closedPoint R := by
    intro x
    rw [hU, ← SetLike.mem_coe, hbset, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro hx heq
      apply hx
      rw [heq]
      show ϖ ∈ IsLocalRing.maximalIdeal R
      rw [hϖ]; exact Ideal.mem_span_singleton_self ϖ
    · intro hne hmemϖ
      apply hne
      apply PrimeSpectrum.ext
      show (f.base x).asIdeal = IsLocalRing.maximalIdeal R
      have hle : IsLocalRing.maximalIdeal R ≤ (f.base x).asIdeal := by
        rw [hϖ, Ideal.span_singleton_le_iff_mem]; exact hmemϖ
      exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (f.base x).isPrime.ne_top hle).symm
  refine ⟨hmem, ?_⟩
  obtain ⟨φ⟩ := h

  have hrange : Set.range gK.base = Set.range (X.basicOpen (f.appTop r)).ι.base := by
    rw [Scheme.Opens.range_ι, hU, hbset]
    have h1 : gK = hgK.isoPullback.hom ≫ pullback.fst f ι := (hgK.isoPullback_hom_fst).symm
    have hsurj : Function.Surjective hgK.isoPullback.hom.base := by
      intro y
      refine ⟨hgK.isoPullback.inv.base y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [h1, Scheme.Hom.comp_base, TopCat.coe_comp, hsurj.range_comp, Scheme.Pullback.range_fst]
    congr 1
    change Set.range (PrimeSpectrum.comap (algebraMap R KK)) = _
    rw [PrimeSpectrum.localization_away_comap_range KK ϖ]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq gK (X.basicOpen (f.appTop r)).ι hrange
  have he : e.inv ≫ gK = (X.basicOpen (f.appTop r)).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have cmp : ∀ N : X.Modules, (Scheme.Modules.pullback (X.basicOpen (f.appTop r)).ι).obj N ≅
      (Scheme.Modules.pullback e.inv).obj ((Scheme.Modules.pullback gK).obj N) := fun N =>
    (Scheme.Modules.pullbackCongr he.symm).app N ≪≫ ((Scheme.Modules.pullbackComp e.inv gK).app N).symm
  exact ⟨cmp M ≪≫ (Scheme.Modules.pullback e.inv).mapIso φ ≪≫ (cmp M').symm⟩
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_basicOpen_iso_of_nonempty_pullback_iso_of_isFractionRing
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.nonempty_pullback_basicOpen_iso_of_nonempty_pullback_iso_of_isFractionRing
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {X XK : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (fK : XK ⟶ Spec (CommRingCat.of KK)) (gK : XK ⟶ X) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (M M' : X.Modules) (h : Nonempty ((Scheme.Modules.pullback gK).obj M ≅ (Scheme.Modules.pullback gK).obj M')) :
    (∀ x : X, x ∈ X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) ↔ f.base x ≠ IsLocalRing.closedPoint R) ∧
      Nonempty ((Scheme.Modules.pullback (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))).ι).obj M ≅
        (Scheme.Modules.pullback (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))).ι).obj M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_basicOpen_iso_of_nonempty_pullback_iso_of_isFractionRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_specializes_isLocalization_atPrime_stalk

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {X : Scheme.{u}} (y : X) (P : Ideal (X.presheaf.stalk y)) [P.IsPrime] :
    ∃ (x : X) (h : x ⤳ y),
      letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
      IsLocalization.AtPrime (X.presheaf.stalk x) P := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  letI algy := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have hLy := hU.isLocalization_stalk ⟨y, hyU⟩
  set q := hU.primeIdealOf ⟨y, hyU⟩ with hq

  let p₀ : PrimeSpectrum Γ(X, U) := ⟨P.comap (X.presheaf.germ U y hyU).hom, Ideal.comap_isPrime _ _⟩
  have hPle : P ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have hp₀q : p₀ ≤ q := by
    intro a ha
    have ha' : (X.presheaf.germ U y hyU).hom a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := hPle ha
    have := (@IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ (X.presheaf.stalk y) _ _ q.asIdeal _ hLy a _).mp ha'
    exact this

  let x : X := hU.fromSpec.base p₀
  have hxU : x ∈ (U : Set X) := by
    rw [← hU.range_fromSpec]; exact ⟨p₀, rfl⟩
  have hyq : hU.fromSpec.base q = y := hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  have h : x ⤳ y := by
    rw [← hyq]
    exact ((PrimeSpectrum.le_iff_specializes p₀ q).mp hp₀q).map hU.fromSpec.base.hom.continuous
  refine ⟨x, h, ?_⟩

  have hLx : @IsLocalization.AtPrime _ _ (X.presheaf.stalk x) _ (X.presheaf.algebra_section_stalk ⟨x, hxU⟩) p₀.asIdeal _ :=
    hU.isLocalization_stalk' p₀ hxU
  letI algx := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have htower : ∀ a : Γ(X, U), algebraMap (X.presheaf.stalk y) (X.presheaf.stalk x) (algebraMap Γ(X, U) (X.presheaf.stalk y) a) =
      algebraMap Γ(X, U) (X.presheaf.stalk x) a := by
    intro a
    change (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ U y hyU).hom a) = (X.presheaf.germ U x hxU).hom a
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  haveI : IsScalarTower Γ(X, U) (X.presheaf.stalk y) (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq (fun a => (htower a).symm)
  have hcompl : q.asIdeal.primeCompl ≤ p₀.asIdeal.primeCompl := fun s hs hs' => hs (hp₀q hs')
  have hN := IsLocalization.isLocalization_of_submonoid_le (S := X.presheaf.stalk y) (T := X.presheaf.stalk x)
    q.asIdeal.primeCompl p₀.asIdeal.primeCompl hcompl

  refine @IsLocalization.of_le _ _ _ (X.presheaf.stalk x) _ _ hN P.primeCompl ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ha
  · intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl z
    dsimp only at hz ⊢

    have ha : a ∉ p₀.asIdeal := by
      intro ha
      apply hz
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ ha
    have hs : (s : Γ(X, U)) ∉ p₀.asIdeal := fun hs => s.2 (hp₀q hs)

    have hspec := IsLocalization.mk'_spec (X.presheaf.stalk y) a s
    have himg : algebraMap (X.presheaf.stalk y) (X.presheaf.stalk x) (IsLocalization.mk' (X.presheaf.stalk y) a s) *
        algebraMap Γ(X, U) (X.presheaf.stalk x) s = algebraMap Γ(X, U) (X.presheaf.stalk x) a := by
      rw [← htower s, ← map_mul, hspec, htower]
    have hua : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) a) :=
      (@IsLocalization.AtPrime.isUnit_to_map_iff _ _ (X.presheaf.stalk x) _ _ p₀.asIdeal _ hLx a).mpr ha
    rw [← himg] at hua
    exact isUnit_of_mul_isUnit_left hua
end S_AlgebraicGeometry_Scheme_exists_specializes_isLocalization_atPrime_stalk
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_specializes_isLocalization_atPrime_stalk
    {X : Scheme.{u}} (y : X) (P : Ideal (X.presheaf.stalk y)) [P.IsPrime] :
    ∃ (x : X) (h : x ⤳ y),
      letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
      IsLocalization.AtPrime (X.presheaf.stalk x) P := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_specializes_isLocalization_atPrime_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem solution
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (hirr : IsIrreducible (f.base ⁻¹' {IsLocalRing.closedPoint R})) :
    ∃ ξ : X, f.base ξ = IsLocalRing.closedPoint R ∧
      (∀ Z ∈ irreducibleComponents {x : X // f.base x = IsLocalRing.closedPoint R}, ∃ z ∈ Z, z.1 = ξ) ∧
      ∃ _ : IsDomain (X.presheaf.stalk ξ), IsDiscreteValuationRing (X.presheaf.stalk ξ) ∧
        IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) =
          Ideal.span {X.presheaf.Γgerm ξ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))} := by
  classical

  have hSc : IsClosed (f.base ⁻¹' {IsLocalRing.closedPoint R}) :=
    (IsLocalRing.isClosed_singleton_closedPoint R).preimage f.base.hom.continuous
  have hgen : IsGenericPoint hirr.genericPoint (f.base ⁻¹' {IsLocalRing.closedPoint R}) :=
    hirr.isGenericPoint_genericPoint hSc
  obtain ⟨ξ, rfl⟩ : ∃ ξ : X, ξ = hirr.genericPoint := ⟨_, rfl⟩
  have hξ : f.base hirr.genericPoint = IsLocalRing.closedPoint R := by
    have h__af := hgen.mem
    simp at h__af
    exact h__af
  have hspec : ∀ x : X, f.base x = IsLocalRing.closedPoint R → hirr.genericPoint ⤳ x :=
    fun x hx => hgen.specializes (by simp at hx; exact hx)
  refine ⟨hirr.genericPoint, hξ, ?_, ?_⟩
  ·
    intro Z hZ
    have hcl : closure ({⟨hirr.genericPoint, hξ⟩} : Set {x : X // f.base x = IsLocalRing.closedPoint R}) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rw [closure_subtype, Set.image_singleton, ← specializes_iff_mem_closure]
      exact hspec z.1 z.2
    have hirr' : IsIrreducible (closure ({⟨hirr.genericPoint, hξ⟩} : Set {x : X // f.base x = IsLocalRing.closedPoint R})) :=
      isIrreducible_singleton.closure
    have hle : Z ⊆ closure {⟨hirr.genericPoint, hξ⟩} := by rw [hcl]; exact Set.subset_univ _
    have hZle := hZ.2 hirr' hle
    exact ⟨⟨hirr.genericPoint, hξ⟩, hZle (subset_closure (Set.mem_singleton _)), rfl⟩
  ·
    set ξ := hirr.genericPoint with hξdef
    letI alg : Algebra R (X.presheaf.stalk ξ) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ ξ trivial).hom.toAlgebra
    have halg : X.fromSpecStalk ξ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ))) := by
      calc X.fromSpecStalk ξ ≫ f
          = X.fromSpecStalk ξ ≫ (f ≫ (Spec (CommRingCat.of R)).toSpecΓ) ≫ (Spec (CommRingCat.of R)).isoSpec.inv := by
            rw [Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
        _ = (X.fromSpecStalk ξ ≫ X.toSpecΓ) ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
            rw [Scheme.toSpecΓ_naturality, Scheme.isoSpec_Spec_inv, Category.assoc, Category.assoc]
        _ = Spec.map (X.presheaf.germ ⊤ ξ trivial) ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
            rw [Scheme.fromSpecStalk_toSpecΓ]
        _ = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ ξ trivial) := by
            rw [Spec.map_comp, Spec.map_comp, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ))) := rfl
    obtain ⟨hne, hprime⟩ :=
      AlgebraicGeometry.Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint ϖ hϖ f ξ hξ halg
    set tξ : X.presheaf.stalk ξ := algebraMap R (X.presheaf.stalk ξ) ϖ with htξ
    have hdom : IsDomain (X.presheaf.stalk ξ) :=
      (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R f ξ).1
    haveI := hdom
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f

    have hgerm : ∀ (x : X) (hx : x ⤳ ξ), (X.presheaf.stalkSpecializes hx) tξ =
        (X.presheaf.germ ⊤ x trivial) (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) := by
      intro x hx
      show (X.presheaf.germ ⊤ ξ trivial ≫ X.presheaf.stalkSpecializes hx)
          (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) = _
      rw [TopCat.Presheaf.germ_stalkSpecializes]

    have exists_place_above₆ : ∀ x : X, ¬ IsUnit ((X.presheaf.germ ⊤ x trivial) (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))) →
        f.base x = IsLocalRing.closedPoint R := by
      intro x hx
      by_contra hne'
      apply hx
      rw [← Scheme.mem_basicOpen]
      have hU : X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) =
          f ⁻¹ᵁ ((Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) :=
        (Scheme.preimage_basicOpen f _).symm
      have hb : (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ) =
          PrimeSpectrum.basicOpen (R := (CommRingCat.of R)) ϖ := basicOpen_eq_of_affine (R := CommRingCat.of R) ϖ
      have hbset : ((f ⁻¹ᵁ ((Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) : X.Opens) :
          Set X) = f.base ⁻¹' {p | ϖ ∉ p.asIdeal} := by
        rw [hb]; rfl
      rw [hU, ← SetLike.mem_coe, hbset, Set.mem_preimage, Set.mem_setOf_eq]
      intro hmemϖ
      apply hne'
      apply PrimeSpectrum.ext
      show (f.base x).asIdeal = IsLocalRing.maximalIdeal R
      have hle : IsLocalRing.maximalIdeal R ≤ (f.base x).asIdeal := by
        rw [hϖ, Ideal.span_singleton_le_iff_mem]; exact hmemϖ
      exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (f.base x).isPrime.ne_top hle).symm

    have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {tξ} := by
      haveI := hprime
      obtain ⟨x, hx, hloc⟩ := AlgebraicGeometry.Scheme.exists_specializes_isLocalization_atPrime_stalk ξ (Ideal.span {tξ})
      letI algx := (X.presheaf.stalkSpecializes hx).hom.toAlgebra
      haveI := hloc
      have hnu : ¬ IsUnit ((X.presheaf.stalkSpecializes hx) tξ) := by
        intro hu
        have h1 := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) (Ideal.span {tξ}) tξ).mp hu
        exact h1 (Ideal.subset_span (Set.mem_singleton tξ))
      have hfx : f.base x = IsLocalRing.closedPoint R := exists_place_above₆ x (by rw [← hgerm x hx]; exact hnu)
      have hxξ : x = ξ := (hx.antisymm (hspec x hfx)).eq
      subst hxξ
      have hid : X.presheaf.stalkSpecializes hx = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
      apply le_antisymm
      · intro s hs
        by_contra hns
        have hu : IsUnit ((algebraMap (X.presheaf.stalk hirr.genericPoint) (X.presheaf.stalk hirr.genericPoint)) s) :=
          (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk hirr.genericPoint) (Ideal.span {tξ}) s).mpr hns
        have hu' : IsUnit s := by
          have : (algebraMap (X.presheaf.stalk hirr.genericPoint) (X.presheaf.stalk hirr.genericPoint)) s = s := by
            show (X.presheaf.stalkSpecializes hx) s = s
            rw [hid]; rfl
          rwa [this] at hu
        exact (IsLocalRing.mem_maximalIdeal _).mp hs hu'
      · exact IsLocalRing.le_maximalIdeal hprime.ne_top

    have hnf : ¬ IsField (X.presheaf.stalk ξ) := by
      intro hF
      apply hne
      have h0 := IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
      have : tξ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
        rw [hmax]; exact Ideal.subset_span (Set.mem_singleton tξ)
      rw [h0] at this
      simpa using this
    have hprinc : (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ)).IsPrincipal := ⟨⟨tξ, by rw [hmax]⟩⟩
    have hdvr : IsDiscreteValuationRing (X.presheaf.stalk ξ) :=
      ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk ξ) hnf).out 1 5).mpr hprinc
    exact ⟨hdom, hdvr, hmax⟩
end S_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Smooth.exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (hirr : IsIrreducible (f.base ⁻¹' {IsLocalRing.closedPoint R})) :
    ∃ ξ : X, f.base ξ = IsLocalRing.closedPoint R ∧
      (∀ Z ∈ irreducibleComponents {x : X // f.base x = IsLocalRing.closedPoint R}, ∃ z ∈ Z, z.1 = ξ) ∧
      ∃ _ : IsDomain (X.presheaf.stalk ξ), IsDiscreteValuationRing (X.presheaf.stalk ξ) ∧
        IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) =
          Ideal.span {X.presheaf.Γgerm ξ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isUnit_mul_pow_eq_mul_pow_of_isDiscreteValuationRing_stalk

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace UnitUniformizerFactorization

variable {X : Scheme.{0}}

theorem res_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) = X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_gen {U V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (s : Γ(X, U)) :
    X.presheaf.map j.op (X.presheaf.map i.op s) = X.presheaf.map (j ≫ i).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

end UnitUniformizerFactorization

open UnitUniformizerFactorization in
theorem solution
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (W : X.Opens) (hξ : ξ ∈ W) (u : Γ(X, W ⊓ X.basicOpen t)) (hu : IsUnit u) :
    ∃ (W' : X.Opens) (hW' : W' ≤ W) (_ : ξ ∈ W') (a b : ℕ) (v : Γ(X, W')), IsUnit v ∧
      X.presheaf.map (homOfLE (inf_le_inf_right (X.basicOpen t) hW')).op u *
          X.presheaf.map (homOfLE (le_top (a := W' ⊓ X.basicOpen t))).op t ^ a =
        X.presheaf.map (homOfLE (inf_le_left (a := W') (b := X.basicOpen t))).op v *
          X.presheaf.map (homOfLE (le_top (a := W' ⊓ X.basicOpen t))).op t ^ b := by
  classical

  obtain ⟨_, ⟨W₁, hW₁aff, rfl⟩, hξW₁, hW₁W⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hξ W.isOpen
  set tW : Γ(X, W₁) := X.presheaf.map (homOfLE (le_top (a := W₁))).op t with htW
  have hbo : X.basicOpen tW = W₁ ⊓ X.basicOpen t := by
    rw [htW]; exact X.basicOpen_res t (homOfLE (le_top (a := W₁))).op
  haveI : IsLocalization.Away tW Γ(X, X.basicOpen tW) := hW₁aff.isLocalization_basicOpen tW
  have hle : X.basicOpen tW ≤ W ⊓ X.basicOpen t := by rw [hbo]; exact inf_le_inf_right _ hW₁W
  set u₁ : Γ(X, X.basicOpen tW) := X.presheaf.map (homOfLE hle).op u with hu₁
  have hu₁u : IsUnit u₁ := hu.map _

  obtain ⟨a, c, hca⟩ := IsLocalization.Away.surj tW u₁
  obtain ⟨a', c', hca'⟩ := IsLocalization.Away.surj tW (↑(hu₁u.unit⁻¹) : Γ(X, X.basicOpen tW))
  have hcc' : algebraMap Γ(X, W₁) Γ(X, X.basicOpen tW) (c * c') =
      algebraMap Γ(X, W₁) Γ(X, X.basicOpen tW) (tW ^ (a + a')) := by
    rw [map_mul, ← hca, ← hca', map_pow, pow_add]
    have : u₁ * (↑(hu₁u.unit⁻¹) : Γ(X, X.basicOpen tW)) = 1 := hu₁u.mul_val_inv
    calc u₁ * algebraMap _ _ tW ^ a * (↑(hu₁u.unit⁻¹) * algebraMap _ _ tW ^ a')
        = (u₁ * ↑(hu₁u.unit⁻¹)) * (algebraMap _ _ tW ^ a * algebraMap _ _ tW ^ a') := by ring
      _ = algebraMap _ _ tW ^ a * algebraMap _ _ tW ^ a' := by rw [this, one_mul]
  obtain ⟨⟨_, ⟨N, rfl⟩⟩, hN⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers tW) _).mp hcc'

  let γ := X.presheaf.germ W₁ ξ hξW₁
  set ϖ := X.presheaf.Γgerm ξ t with hϖ
  have hγt : γ tW = ϖ := by
    rw [htW, hϖ]
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top (a := W₁))) ξ hξW₁ t
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field (X.presheaf.stalk ξ)
    rw [hmax, h0, Ideal.span_singleton_eq_bot]
  have hirr : Irreducible ϖ := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0 hmax
  have hγcc' : γ c * γ c' = ϖ ^ (a + a') := by
    have h1 := congrArg γ hN
    simp only [map_mul, map_pow, hγt] at h1
    exact mul_left_cancel₀ (pow_ne_zero N hϖ0) h1
  have hγc : γ c ≠ 0 := by
    intro h0
    apply pow_ne_zero (a + a') hϖ0
    rw [← hγcc', h0, zero_mul]
  obtain ⟨b, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hγc hirr

  obtain ⟨Uw, hξUw, sw, hsw⟩ := TopCat.Presheaf.germ_exist (x := ξ) X.presheaf (↑w)
  obtain ⟨Uw', iw, hξUw', hswu⟩ := RingedSpace.isUnit_res_of_isUnit_germ X.toLocallyRingedSpace.toRingedSpace Uw sw ξ hξUw
    (by rw [hsw]; exact Units.isUnit w)

  have hgerm : X.presheaf.germ W₁ ξ hξW₁ c =
      X.presheaf.germ (W₁ ⊓ Uw') ξ ⟨hξW₁, hξUw'⟩
        (X.presheaf.map (homOfLE inf_le_right).op (X.presheaf.map iw.op sw) *
          X.presheaf.map (homOfLE inf_le_left).op tW ^ b) := by
    rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply]
    change γ c = _ * γ tW ^ b
    rw [hw, hγt]
    congr 1
    exact hsw.symm
  obtain ⟨W₂, hξW₂, i₁, i₂, heq⟩ := TopCat.Presheaf.germ_eq (U := W₁) (V := W₁ ⊓ Uw') X.presheaf ξ hξW₁ ⟨hξW₁, hξUw'⟩ _ _ hgerm

  have hW₂W₁ : W₂ ≤ W₁ := i₁.le
  have hW₂W : W₂ ≤ W := fun x hx => hW₁W (hW₂W₁ hx)
  refine ⟨W₂, hW₂W, hξW₂, a, b,
    X.presheaf.map (homOfLE (i₂.le.trans inf_le_right)).op (X.presheaf.map iw.op sw), ?_, ?_⟩
  · exact hswu.map _
  ·
    have hsub : W₂ ⊓ X.basicOpen t ≤ X.basicOpen tW := by
      rw [hbo]; exact inf_le_inf_right _ hW₂W₁
    have h1 := congrArg (X.presheaf.map (homOfLE hsub).op) hca
    rw [map_mul, map_pow] at h1

    have e1 : X.presheaf.map (homOfLE hsub).op u₁ =
        X.presheaf.map (homOfLE (inf_le_inf_right (X.basicOpen t) hW₂W)).op u := by
      rw [hu₁, res_res]
    have e2 : X.presheaf.map (homOfLE hsub).op (algebraMap Γ(X, W₁) Γ(X, X.basicOpen tW) tW) =
        X.presheaf.map (homOfLE (le_top (a := W₂ ⊓ X.basicOpen t))).op t := by
      show X.presheaf.map (homOfLE hsub).op (X.presheaf.map (homOfLE (X.basicOpen_le tW)).op
        (X.presheaf.map (homOfLE (le_top (a := W₁))).op t)) = _
      rw [res_res, res_res]
    have e3 : X.presheaf.map (homOfLE hsub).op (algebraMap Γ(X, W₁) Γ(X, X.basicOpen tW) c) =
        X.presheaf.map (homOfLE (inf_le_left (a := W₂) (b := X.basicOpen t))).op (X.presheaf.map i₁.op c) := by
      show X.presheaf.map (homOfLE hsub).op (X.presheaf.map (homOfLE (X.basicOpen_le tW)).op c) = _
      rw [res_res, res_gen]
      rfl

    simp only [map_mul, map_pow, res_gen] at heq
    have e4 : X.presheaf.map (i₂ ≫ homOfLE (inf_le_left : W₁ ⊓ Uw' ≤ W₁)).op tW =
        X.presheaf.map (homOfLE (le_top (a := W₂))).op t := by
      show X.presheaf.map _ (X.presheaf.map _ t) = _
      rw [res_gen]
      rfl
    rw [e4] at heq
    rw [e1, e2, e3, heq] at h1
    simp only [map_mul, map_pow, res_gen] at h1 ⊢
    exact h1
end S_AlgebraicGeometry_Scheme_exists_isUnit_mul_pow_eq_mul_pow_of_isDiscreteValuationRing_stalk
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.exists_isUnit_mul_pow_eq_mul_pow_of_isDiscreteValuationRing_stalk
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (W : X.Opens) (hξ : ξ ∈ W) (u : Γ(X, W ⊓ X.basicOpen t)) (hu : IsUnit u) :
    ∃ (W' : X.Opens) (hW' : W' ≤ W) (_ : ξ ∈ W') (a b : ℕ) (v : Γ(X, W')), IsUnit v ∧
      X.presheaf.map (homOfLE (inf_le_inf_right (X.basicOpen t) hW')).op u *
          X.presheaf.map (homOfLE (le_top (a := W' ⊓ X.basicOpen t))).op t ^ a =
        X.presheaf.map (homOfLE (inf_le_left (a := W') (b := X.basicOpen t))).op v *
          X.presheaf.map (homOfLE (le_top (a := W' ⊓ X.basicOpen t))).op t ^ b := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isUnit_mul_pow_eq_mul_pow_of_isDiscreteValuationRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Opposite

namespace LineBundleIsoGluing

theorem exists_iso_forall_app_eq_of_iSup_eq_top
    {X : Scheme.{0}} (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (f : ∀ (W : X.Opens), (∃ i, W ≤ U i) → (Γ(M, W) ≃ₗ[Γ(X, W)] Γ(N, W)))
    (hf : ∀ (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (x : Γ(M, W)),
      N.presheaf.map (homOfLE h).op (f W hW x) = f W' (hW.imp fun _ hi => h.trans hi) (M.presheaf.map (homOfLE h).op x)) :
    ∃ F : M ≅ N, ∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)), F.hom.app W x = f W hW x := by
  classical

  obtain ⟨F, hF, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top M N U hU
    (fun W hW => (f W hW).toLinearMap) (fun W W' hW h x => hf W W' hW h x)

  have hg : ∀ (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (y : Γ(N, W)),
      M.presheaf.map (homOfLE h).op ((f W hW).symm y) =
        (f W' (hW.imp fun _ hi => h.trans hi)).symm (N.presheaf.map (homOfLE h).op y) := by
    intro W W' hW h y
    apply (f W' (hW.imp fun _ hi => h.trans hi)).injective
    rw [LinearEquiv.apply_symm_apply, ← hf W W' hW h, LinearEquiv.apply_symm_apply]
  obtain ⟨G, hG, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top N M U hU
    (fun W hW => (f W hW).symm.toLinearMap) hg

  have uM := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top M M U hU
    (fun W _ => LinearMap.id) (fun W W' hW h x => rfl)
  have uN := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top N N U hU
    (fun W _ => LinearMap.id) (fun W W' hW h x => rfl)
  have h1 : F ≫ G = 𝟙 M := by
    apply uM.unique
    · intro W hW x
      rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
      simp only [LinearMap.id_coe, id_eq]
      rw [hG W hW (F.app W x), hF W hW x]
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    · intro W hW x
      rfl
  have h2 : G ≫ F = 𝟙 N := by
    apply uN.unique
    · intro W hW y
      rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
      simp only [LinearMap.id_coe, id_eq]
      rw [hF W hW (G.app W y), hG W hW y]
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    · intro W hW y
      rfl
  refine ⟨⟨F, G, h1, h2⟩, ?_⟩
  intro W hW x
  exact hF W hW x

end LineBundleIsoGluing

namespace LineBundleIsoGluing

section transport

variable {X : Scheme.{0}} (P : X.Modules)

theorem map_op_congr {A B : X.Opens} (i j : A ⟶ B) (x : Γ(P, B)) :
    P.presheaf.map i.op x = P.presheaf.map j.op x := by
  rw [Subsingleton.elim i j]

theorem map_op_self {A : X.Opens} (i : A ⟶ A) (x : Γ(P, A)) : P.presheaf.map i.op x = x := by
  rw [Subsingleton.elim i (𝟙 A), op_id, P.presheaf.map_id]; rfl

theorem map_op_map_op {A B C : X.Opens} (i : A ⟶ B) (j : B ⟶ C) (x : Γ(P, C)) :
    P.presheaf.map i.op (P.presheaf.map j.op x) = P.presheaf.map (i ≫ j).op x := by
  rw [op_comp, P.presheaf.map_comp]; rfl

theorem sheaf_map_op_self {A : X.Opens} (i : A ⟶ A) (r : Γ(X, A)) : X.presheaf.map i.op r = r := by
  rw [Subsingleton.elim i (𝟙 A), op_id, X.presheaf.map_id]; rfl

theorem sheaf_map_op_map_op {A B C : X.Opens} (i : A ⟶ B) (j : B ⟶ C) (r : Γ(X, C)) :
    X.presheaf.map i.op (X.presheaf.map j.op r) = X.presheaf.map (i ≫ j).op r := by
  rw [op_comp, X.presheaf.map_comp]; rfl

end transport

section restrictIso

variable {X : Scheme.{0}} (U : X.Opens) (M N : X.Modules)

def castM (A : U.toScheme.Opens) (m : Γ(M.restrict U.ι, A)) : Γ(M, U.ι ''ᵁ A) := m

def castR (A : U.toScheme.Opens) (m : Γ(M, U.ι ''ᵁ A)) : Γ(M.restrict U.ι, A) := m

@[scoped simp] theorem ofRestrictSection_toRestrictSection (A : U.toScheme.Opens) (m : Γ(M, U.ι ''ᵁ A)) : castM U M A (castR U M A m) = m := rfl
@[scoped simp] theorem toRestrictSection_ofRestrictSection (A : U.toScheme.Opens) (m : Γ(M.restrict U.ι, A)) : castR U M A (castM U M A m) = m := rfl
theorem ofRestrictSection_add (A : U.toScheme.Opens) (a b : Γ(M.restrict U.ι, A)) : castM U M A (a + b) = castM U M A a + castM U M A b := rfl
theorem toRestrictSection_add (A : U.toScheme.Opens) (a b : Γ(M, U.ι ''ᵁ A)) : castR U M A (a + b) = castR U M A a + castR U M A b := rfl

theorem castM_smul (A : U.toScheme.Opens) (s : Γ(U.toScheme, A)) (m : Γ(M.restrict U.ι, A)) :
    castM U M A (s • m) = (U.ι.appIso A).inv s • castM U M A m := rfl

variable (φ : M.restrict U.ι ⟶ N.restrict U.ι)

theorem cast_app_map {A B : U.toScheme.Opens} (k : A ⟶ B) (m : Γ(M, U.ι ''ᵁ B)) :
    castM U N A (φ.app A (castR U M A (M.presheaf.map (U.ι.opensFunctor.map k).op m))) =
      N.presheaf.map (U.ι.opensFunctor.map k).op (castM U N B (φ.app B (castR U M B m))) := by
  have h := φ.mapPresheaf.naturality k.op
  have h2 := congrArg (fun g => g (castR U M B m)) h
  simp [Scheme.Modules.mapPresheaf_app] at h2
  exact h2

theorem cast_app_smul (A : U.toScheme.Opens) (t : Γ(X, U.ι ''ᵁ A)) (m : Γ(M, U.ι ''ᵁ A)) :
    castM U N A (φ.app A (castR U M A (t • m))) = t • castM U N A (φ.app A (castR U M A m)) := by
  have h := Scheme.Modules.Hom.app_smul φ ((U.ι.appIso A).hom t) (castR U M A m)
  have e1 : ((U.ι.appIso A).hom t • castR U M A m) = castR U M A (t • m) := by
    show castR U M A ((U.ι.appIso A).inv ((U.ι.appIso A).hom t) • m) = castR U M A (t • m)
    rw [Iso.hom_inv_id_apply]
  rw [e1] at h
  rw [h]
  show (U.ι.appIso A).inv ((U.ι.appIso A).hom t) • castM U N A (φ.app A (castR U M A m)) = _
  rw [Iso.hom_inv_id_apply]

end restrictIso

theorem exists_linearEquiv_forall_app_eq_of_restrict_iso
    {X : Scheme.{0}} (U : X.Opens) (M N : X.Modules) (ψ : M.restrict U.ι ≅ N.restrict U.ι) :
    ∃ f : ∀ O : X.Opens, O ≤ U → (Γ(M, O) ≃ₗ[Γ(X, O)] Γ(N, O)),
      (∀ (O O' : X.Opens) (hO : O ≤ U) (h : O' ≤ O) (x : Γ(M, O)),
          N.presheaf.map (homOfLE h).op (f O hO x) = f O' (h.trans hO) (M.presheaf.map (homOfLE h).op x)) ∧
      (∀ (O'' : U.toScheme.Opens) (h : U.ι ''ᵁ O'' ≤ U) (x : Γ(M, U.ι ''ᵁ O'')),
          f (U.ι ''ᵁ O'') h x = ψ.hom.app O'' x) := by
  classical
  have hEq : ∀ (O : X.Opens), O ≤ U → U.ι ''ᵁ (U.ι ⁻¹ᵁ O) = O := fun O hO => by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hO]
  have hinvhom : ∀ (A : U.toScheme.Opens) (m : Γ(M.restrict U.ι, A)), ψ.inv.app A (ψ.hom.app A m) = m := by
    intro A m
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  have hhominv : ∀ (A : U.toScheme.Opens) (n : Γ(N.restrict U.ι, A)), ψ.hom.app A (ψ.inv.app A n) = n := by
    intro A n
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

  let gfun : ∀ O : X.Opens, O ≤ U → Γ(M, O) → Γ(N, O) := fun O hO x =>
    N.presheaf.map (homOfLE (hEq O hO).ge).op
      (castM U N _ (ψ.hom.app (U.ι ⁻¹ᵁ O) (castR U M _ (M.presheaf.map (homOfLE (hEq O hO).le).op x))))
  let ginv : ∀ O : X.Opens, O ≤ U → Γ(N, O) → Γ(M, O) := fun O hO y =>
    M.presheaf.map (homOfLE (hEq O hO).ge).op
      (castM U M _ (ψ.inv.app (U.ι ⁻¹ᵁ O) (castR U N _ (N.presheaf.map (homOfLE (hEq O hO).le).op y))))
  have gadd : ∀ O hO (x y : Γ(M, O)), gfun O hO (x + y) = gfun O hO x + gfun O hO y := by
    intro O hO x y
    simp only [gfun]
    rw [map_add, toRestrictSection_add, map_add, ofRestrictSection_add, map_add]
  have gsmul : ∀ O hO (r : Γ(X, O)) (x : Γ(M, O)), gfun O hO (r • x) = r • gfun O hO x := by
    intro O hO r x
    simp only [gfun]
    rw [Scheme.Modules.map_smul, cast_app_smul, Scheme.Modules.map_smul, sheaf_map_op_map_op, sheaf_map_op_self]
  have gleft : ∀ O hO (x : Γ(M, O)), ginv O hO (gfun O hO x) = x := by
    intro O hO x
    simp only [gfun, ginv]
    rw [map_op_map_op N, map_op_self N, toRestrictSection_ofRestrictSection, hinvhom, ofRestrictSection_toRestrictSection, map_op_map_op M, map_op_self M]
  have gright : ∀ O hO (y : Γ(N, O)), gfun O hO (ginv O hO y) = y := by
    intro O hO y
    simp only [gfun, ginv]
    rw [map_op_map_op M, map_op_self M, toRestrictSection_ofRestrictSection, hhominv, ofRestrictSection_toRestrictSection, map_op_map_op N, map_op_self N]
  let f : ∀ O : X.Opens, O ≤ U → (Γ(M, O) ≃ₗ[Γ(X, O)] Γ(N, O)) := fun O hO =>
    { toFun := gfun O hO
      map_add' := gadd O hO
      map_smul' := gsmul O hO
      invFun := ginv O hO
      left_inv := gleft O hO
      right_inv := gright O hO }
  refine ⟨f, ?_, ?_⟩
  · intro O O' hO h x
    show N.presheaf.map (homOfLE h).op (gfun O hO x) = gfun O' (h.trans hO) (M.presheaf.map (homOfLE h).op x)
    simp only [gfun]
    have hk : U.ι ⁻¹ᵁ O' ≤ U.ι ⁻¹ᵁ O := Scheme.Hom.preimage_mono _ h
    rw [map_op_map_op N, map_op_map_op M,
      map_op_congr M ((homOfLE (hEq O' (h.trans hO)).le) ≫ homOfLE h)
        (U.ι.opensFunctor.map (homOfLE hk) ≫ homOfLE (hEq O hO).le),
      ← map_op_map_op M, cast_app_map, map_op_map_op N]
    exact map_op_congr N _ _ _
  · intro O'' h x
    show gfun (U.ι ''ᵁ O'') h x = ψ.hom.app O'' x
    simp only [gfun]
    have hk : U.ι ⁻¹ᵁ (U.ι ''ᵁ O'') = O'' := Scheme.Hom.preimage_image_eq _ O''
    rw [map_op_congr M (homOfLE (hEq _ h).le) (U.ι.opensFunctor.map (eqToHom hk)), cast_app_map, map_op_map_op N,
      map_op_self N]
    rfl

end LineBundleIsoGluing
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.LineBundleIsoGluing"

namespace TrivializingSection

variable {X : Scheme.{0}} (W : X.Opens)

noncomputable abbrev RU₁ : (W : Scheme.{0}).Modules :=
  Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf : X.Modules) W.ι
noncomputable abbrev RU₂ : (W : Scheme.{0}).Modules :=
  (SheafOfModules.unit (W : Scheme.{0}).ringCatSheaf : (W : Scheme.{0}).Modules)

noncomputable def φ₁₂ : (RU₁ W).val.presheaf ⟶ (RU₂ W).val.presheaf where
  app O := AddCommGrpCat.ofHom
    { toFun := fun s => (s : Γ(X, W.ι ''ᵁ O.unop))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality U V f := by
    ext x
    rfl

noncomputable def φ₂₁ : (RU₂ W).val.presheaf ⟶ (RU₁ W).val.presheaf where
  app O := AddCommGrpCat.ofHom
    { toFun := fun s => (s : Γ(X, W.ι ''ᵁ O.unop))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality U V f := by
    ext x
    rfl

theorem smul_eq (O : ((W : Scheme.{0}).Opens)ᵒᵖ) (r : Γ(X, W.ι ''ᵁ O.unop)) (m : Γ(X, W.ι ''ᵁ O.unop)) :
    (W.ι.appIso O.unop).inv.hom r * m = r * m := by
  rw [Scheme.Opens.ι_appIso]
  rfl

noncomputable def hom₁₂ : RU₁ W ⟶ RU₂ W :=
  ⟨PresheafOfModules.homMk (φ₁₂ W) (fun O r m => smul_eq W O r m)⟩

noncomputable def hom₂₁ : RU₂ W ⟶ RU₁ W :=
  ⟨PresheafOfModules.homMk (φ₂₁ W) (fun O r m => (smul_eq W O r m).symm)⟩

noncomputable def restrictUnitIso : RU₁ W ≅ RU₂ W where
  hom := hom₁₂ W
  inv := hom₂₁ W
  hom_inv_id := by
    apply Scheme.Modules.hom_ext; intro U; ext x; rfl
  inv_hom_id := by
    apply Scheme.Modules.hom_ext; intro U; ext x; rfl

theorem exists_restrict_unit_iso_unit {X : Scheme.{0}} (W : X.Opens) :
    ∃ ρ : Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf : X.Modules) W.ι ≅
        (SheafOfModules.unit (W : Scheme.{0}).ringCatSheaf : (W : Scheme.{0}).Modules),
      ∀ (O : (W : Scheme.{0}).Opens)
        (s : Γ(Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf : X.Modules) W.ι, O)),
        ρ.hom.app O s = (s : Γ(X, W.ι ''ᵁ O)) :=
  ⟨restrictUnitIso W, fun _ _ => rfl⟩

end TrivializingSection
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.LineBundleIsoGluing"

namespace TrivializingSection

theorem exists_trivSec {X : Scheme.{0}} (W : X.Opens) (M : X.Modules)
    (e : (Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit (W : Scheme.{0}).ringCatSheaf) :
    ∃ f : ∀ O : X.Opens, O ≤ W → (Γ(M, O) ≃ₗ[Γ(X, O)] Γ(X, O)),
      ∀ (O O' : X.Opens) (hO : O ≤ W) (h : O' ≤ O) (x : Γ(M, O)),
          X.presheaf.map (homOfLE h).op (f O hO x) = f O' (h.trans hO) (M.presheaf.map (homOfLE h).op x) := by
  obtain ⟨ρ, -⟩ := exists_restrict_unit_iso_unit W
  let ψ : M.restrict W.ι ≅ Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf : X.Modules) W.ι :=
    (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M ≪≫ e ≪≫ ρ.symm
  obtain ⟨f, hf, -⟩ := LineBundleIsoGluing.exists_linearEquiv_forall_app_eq_of_restrict_iso W M _ ψ
  exact ⟨f, hf⟩

theorem eq_smul_gen {X : Scheme.{0}} {M : X.Modules} {O : X.Opens} (f : Γ(M, O) ≃ₗ[Γ(X, O)] Γ(X, O))
    (s : Γ(M, O)) : s = f s • f.symm 1 := by
  apply f.injective
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end TrivializingSection
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.LineBundleIsoGluing"

theorem solution
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (L L' : X.Modules) (W : X.Opens) (hξ : ξ ∈ W)
    (hLW : Nonempty ((Scheme.Modules.pullback W.ι).obj L ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (hL'W : Nonempty ((Scheme.Modules.pullback W.ι).obj L' ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (h : Nonempty ((Scheme.Modules.pullback (X.basicOpen t).ι).obj L ≅ (Scheme.Modules.pullback (X.basicOpen t).ι).obj L')) :
    ∃ V : X.Opens, X.basicOpen t ≤ V ∧ ξ ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj L ≅ (Scheme.Modules.pullback V.ι).obj L') := by
  classical
  obtain ⟨eW⟩ := hLW
  obtain ⟨eW'⟩ := hL'W
  obtain ⟨φ⟩ := h
  set U : X.Opens := X.basicOpen t with hUdef

  let φr : L.restrict U.ι ≅ L'.restrict U.ι :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L ≪≫ φ ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L').symm
  obtain ⟨fφ, hfφ, -⟩ := LineBundleIsoGluing.exists_linearEquiv_forall_app_eq_of_restrict_iso U L L' φr
  obtain ⟨fe, hfe⟩ := TrivializingSection.exists_trivSec W L eW
  obtain ⟨fe', hfe'⟩ := TrivializingSection.exists_trivSec W L' eW'

  have hfe_symm : ∀ (O O' : X.Opens) (hO : O ≤ W) (hh : O' ≤ O) (r : Γ(X, O)),
      L.presheaf.map (homOfLE hh).op ((fe O hO).symm r) =
        (fe O' (hh.trans hO)).symm (X.presheaf.map (homOfLE hh).op r) := by
    intro O O' hO hh r
    apply (fe O' (hh.trans hO)).injective
    rw [LinearEquiv.apply_symm_apply, ← hfe O O' hO hh, LinearEquiv.apply_symm_apply]
  have hfe'_symm : ∀ (O O' : X.Opens) (hO : O ≤ W) (hh : O' ≤ O) (r : Γ(X, O)),
      L'.presheaf.map (homOfLE hh).op ((fe' O hO).symm r) =
        (fe' O' (hh.trans hO)).symm (X.presheaf.map (homOfLE hh).op r) := by
    intro O O' hO hh r
    apply (fe' O' (hh.trans hO)).injective
    rw [LinearEquiv.apply_symm_apply, ← hfe' O O' hO hh, LinearEquiv.apply_symm_apply]

  let uO : ∀ O : X.Opens, O ≤ W ⊓ U → Γ(X, O) := fun O hO =>
    fe' O (hO.trans inf_le_left) (fφ O (hO.trans inf_le_right) ((fe O (hO.trans inf_le_left)).symm 1))
  have huO_res : ∀ (O O' : X.Opens) (hO : O ≤ W ⊓ U) (hh : O' ≤ O),
      X.presheaf.map (homOfLE hh).op (uO O hO) = uO O' (hh.trans hO) := by
    intro O O' hO hh
    simp only [uO]
    rw [hfe', hfφ, hfe_symm, map_one]
  have huO_unit : ∀ (O : X.Opens) (hO : O ≤ W ⊓ U), IsUnit (uO O hO) := by
    intro O hO
    set u' : Γ(X, O) := fe O (hO.trans inf_le_left)
      ((fφ O (hO.trans inf_le_right)).symm ((fe' O (hO.trans inf_le_left)).symm 1)) with hu'
    refine isUnit_iff_exists_inv.mpr ⟨u', ?_⟩

    have h1 := TrivializingSection.eq_smul_gen (fe O (hO.trans inf_le_left))
      ((fφ O (hO.trans inf_le_right)).symm ((fe' O (hO.trans inf_le_left)).symm 1))
    rw [← hu'] at h1
    have h2 := congrArg (fun s => fe' O (hO.trans inf_le_left) (fφ O (hO.trans inf_le_right) s)) h1
    simp only [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul] at h2
    rw [mul_comm]; exact h2.symm
  set u := uO (W ⊓ U) le_rfl with hudef

  obtain ⟨W', hW'W, hξ', a, b, v, hv, hE⟩ :=
    AlgebraicGeometry.Scheme.exists_isUnit_mul_pow_eq_mul_pow_of_isDiscreteValuationRing_stalk
      t ξ hmax W hξ u (huO_unit _ le_rfl)

  have presheaf_res_res : ∀ {O₁ O₂ O₃ : X.Opens} (h₁₂ : O₂ ≤ O₁) (h₂₃ : O₃ ≤ O₂) (x : Γ(X, O₁)),
      X.presheaf.map (homOfLE h₂₃).op (X.presheaf.map (homOfLE h₁₂).op x) =
        X.presheaf.map (homOfLE (h₂₃.trans h₁₂)).op x := by
    intro O₁ O₂ O₃ h₁₂ h₂₃ x
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
  have resirr : ∀ {O₁ O₂ : X.Opens} (h h' : O₂ ≤ O₁) (x : Γ(X, O₁)),
      X.presheaf.map (homOfLE h).op x = X.presheaf.map (homOfLE h').op x := fun _ _ _ => rfl
  have resresL' : ∀ {O₁ O₂ O₃ : X.Opens} (h₁₂ : O₂ ≤ O₁) (h₂₃ : O₃ ≤ O₂) (x : Γ(L', O₁)),
      L'.presheaf.map (homOfLE h₂₃).op (L'.presheaf.map (homOfLE h₁₂).op x) =
        L'.presheaf.map (homOfLE (h₂₃.trans h₁₂)).op x := by
    intro O₁ O₂ O₃ h₁₂ h₂₃ x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

  have htU : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) := RingedSpace.isUnit_res_basicOpen _ t
  let tU : Γ(X, U)ˣ := htU.unit
  let g : Γ(X, U)ˣ := tU ^ a * (tU ^ b)⁻¹
  let resU : ∀ (O : X.Opens), O ≤ U → (Γ(X, U) →* Γ(X, O)) := fun O hO =>
    (X.presheaf.map (homOfLE hO).op).hom.toMonoidHom

  let fφ' : ∀ O : X.Opens, O ≤ U → (Γ(L, O) ≃ₗ[Γ(X, O)] Γ(L', O)) := fun O hO =>
    (fφ O hO).trans (LinearEquiv.smulOfUnit (Units.map (resU O hO) g))
  have fφ'_apply : ∀ (O : X.Opens) (hO : O ≤ U) (y : Γ(L, O)),
      fφ' O hO y = X.presheaf.map (homOfLE hO).op (g : Γ(X, U)) • fφ O hO y := fun _ _ _ => rfl
  have hfφ' : ∀ (O O' : X.Opens) (hO : O ≤ U) (hh : O' ≤ O) (x : Γ(L, O)),
      L'.presheaf.map (homOfLE hh).op (fφ' O hO x) = fφ' O' (hh.trans hO) (L.presheaf.map (homOfLE hh).op x) := by
    intro O O' hO hh x
    rw [fφ'_apply, fφ'_apply, ← hfφ O O' hO hh]
    rw [show L'.presheaf.map (homOfLE hh).op (X.presheaf.map (homOfLE hO).op (g : Γ(X, U)) • fφ O hO x) =
      X.presheaf.map (homOfLE hh).op (X.presheaf.map (homOfLE hO).op (g : Γ(X, U))) •
        L'.presheaf.map (homOfLE hh).op (fφ O hO x) from L'.val.map_smul _ _ _]
    rw [presheaf_res_res]

  let resW' : ∀ (O : X.Opens), O ≤ W' → (Γ(X, W') →* Γ(X, O)) := fun O hO =>
    (X.presheaf.map (homOfLE hO).op).hom.toMonoidHom
  let fv : ∀ O : X.Opens, O ≤ W' → (Γ(L, O) ≃ₗ[Γ(X, O)] Γ(L', O)) := fun O hO =>
    ((fe O (hO.trans hW'W)).trans (LinearEquiv.smulOfUnit (Units.map (resW' O hO) hv.unit))).trans
      (fe' O (hO.trans hW'W)).symm
  have fv_apply : ∀ (O : X.Opens) (hO : O ≤ W') (y : Γ(L, O)),
      fv O hO y = (fe' O (hO.trans hW'W)).symm (X.presheaf.map (homOfLE hO).op v • fe O (hO.trans hW'W) y) :=
    fun _ _ _ => rfl
  have hfv : ∀ (O O' : X.Opens) (hO : O ≤ W') (hh : O' ≤ O) (x : Γ(L, O)),
      L'.presheaf.map (homOfLE hh).op (fv O hO x) = fv O' (hh.trans hO) (L.presheaf.map (homOfLE hh).op x) := by
    intro O O' hO hh x
    rw [fv_apply, fv_apply, hfe'_symm O O' (hO.trans hW'W) hh, smul_eq_mul, smul_eq_mul, map_mul, presheaf_res_res,
      hfe O O' (hO.trans hW'W) hh]

  have hagree : ∀ (O : X.Opens) (hOU : O ≤ U) (hOW' : O ≤ W') (y : Γ(L, O)), fφ' O hOU y = fv O hOW' y := by
    intro O hOU hOW' y
    have hOW : O ≤ W := hOW'.trans hW'W

    rw [TrivializingSection.eq_smul_gen (fe O hOW) y, map_smul, map_smul]
    congr 1
    rw [fφ'_apply, fv_apply, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    apply (fe' O hOW).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]

    have h1 : fe' O hOW (fφ O hOU ((fe O hOW).symm 1)) = uO O (le_inf hOW hOU) := rfl
    rw [h1, ← huO_res (W ⊓ U) O le_rfl (le_inf hOW hOU)]

    have hO₁ : O ≤ W' ⊓ X.basicOpen t := le_inf hOW' hOU
    have hE' := congrArg (X.presheaf.map (homOfLE hO₁).op) hE
    simp only [map_mul, map_pow, presheaf_res_res] at hE'

    have htO : X.presheaf.map (homOfLE (hO₁.trans (le_top))).op t = X.presheaf.map (homOfLE hOU).op (tU : Γ(X, U)) := by
      show _ = X.presheaf.map (homOfLE hOU).op (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t)
      rw [presheaf_res_res]
    have hgO : X.presheaf.map (homOfLE hOU).op (g : Γ(X, U)) =
        (Units.map (resU O hOU) tU ^ a * (Units.map (resU O hOU) tU ^ b)⁻¹ : Γ(X, O)ˣ) := by
      rw [← map_pow, ← map_pow, ← map_inv, ← map_mul]
      rfl
    rw [hgO]
    have htO' : (Units.map (resU O hOU) tU : Γ(X, O)) = X.presheaf.map (homOfLE (hO₁.trans le_top)).op t := by
      rw [htO]; rfl

    set τ : Γ(X, O)ˣ := Units.map (resU O hOU) tU with hτ
    rw [htO'.symm] at hE'
    rw [resirr (hO₁.trans (inf_le_inf_right (X.basicOpen t) hW'W)) (le_inf hOW hOU)] at hE'
    rw [resirr (hO₁.trans inf_le_left) hOW'] at hE'

    rw [Units.val_mul, mul_comm, ← mul_assoc, Units.val_pow_eq_pow_val, hE', mul_assoc,
      ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one]

  let V : X.Opens := U ⊔ W'
  let S : Scheme.{0} := V
  let Uc : Bool → S.Opens := fun i => if i then V.ι ⁻¹ᵁ U else V.ι ⁻¹ᵁ W'
  have hUc : ⨆ i, Uc i = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    rw [Opens.mem_iSup]
    have hxV : V.ι.base x ∈ (V : X.Opens) := by
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
    rcases hxV with hx | hx
    · exact ⟨true, by simp only [Uc, if_true]; exact hx⟩
    · exact ⟨false, by simp only [Uc]; exact hx⟩
  have himU : ∀ O : S.Opens, O ≤ Uc true → V.ι ''ᵁ O ≤ U := by
    intro O hO
    rintro _ ⟨x, hx, rfl⟩
    have := hO hx
    simp [Uc] at this
    exact this
  have himW : ∀ O : S.Opens, O ≤ Uc false → V.ι ''ᵁ O ≤ W' := by
    intro O hO
    rintro _ ⟨x, hx, rfl⟩
    have := hO hx
    simp [Uc] at this
    exact this
  have hcase : ∀ O : S.Opens, (∃ i, O ≤ Uc i) → ¬ V.ι ''ᵁ O ≤ U → V.ι ''ᵁ O ≤ W' := by
    rintro O ⟨i, hi⟩ hnot
    cases i with
    | true => exact absurd (himU O hi) hnot
    | false => exact himW O hi

  let conv : ∀ (O : S.Opens), (Γ(L, V.ι ''ᵁ O) ≃ₗ[Γ(X, V.ι ''ᵁ O)] Γ(L', V.ι ''ᵁ O)) →
      (Γ(L.restrict V.ι, O) ≃ₗ[Γ(S, O)] Γ(L'.restrict V.ι, O)) := fun O e =>
    { toFun := e, invFun := e.symm, map_add' := e.map_add,
      map_smul' := fun r m => e.map_smul ((V.ι.appIso O).inv.hom r) m,
      left_inv := e.left_inv, right_inv := e.right_inv }
  have conv_apply : ∀ (O : S.Opens) (e : Γ(L, V.ι ''ᵁ O) ≃ₗ[Γ(X, V.ι ''ᵁ O)] Γ(L', V.ι ''ᵁ O))
      (x : Γ(L, V.ι ''ᵁ O)), conv O e x = e x := fun _ _ _ => rfl
  let f : ∀ (O : S.Opens), (∃ i, O ≤ Uc i) → (Γ(L.restrict V.ι, O) ≃ₗ[Γ(S, O)] Γ(L'.restrict V.ι, O)) :=
    fun O hO => conv O (if hOU : V.ι ''ᵁ O ≤ U then fφ' (V.ι ''ᵁ O) hOU else fv (V.ι ''ᵁ O) (hcase O hO hOU))
  have hf : ∀ (O O' : S.Opens) (hO : ∃ i, O ≤ Uc i) (hh : O' ≤ O) (x : Γ(L.restrict V.ι, O)),
      (L'.restrict V.ι).presheaf.map (homOfLE hh).op (f O hO x) =
        f O' (hO.imp fun _ hi => hh.trans hi) ((L.restrict V.ι).presheaf.map (homOfLE hh).op x) := by
    intro O O' hO hh x
    have hh' : V.ι ''ᵁ O' ≤ V.ι ''ᵁ O := Scheme.Hom.image_mono V.ι hh
    show L'.presheaf.map (homOfLE hh').op (conv O _ x) = conv O' _ (L.presheaf.map (homOfLE hh').op x)
    rw [conv_apply, conv_apply]
    by_cases hOU : V.ι ''ᵁ O ≤ U
    · have hO'U : V.ι ''ᵁ O' ≤ U := hh'.trans hOU
      rw [dif_pos hOU, dif_pos hO'U, hfφ']
    · by_cases hO'U : V.ι ''ᵁ O' ≤ U
      · rw [dif_neg hOU, dif_pos hO'U, hfv _ _ (hcase O hO hOU) hh',
          ← hagree _ hO'U (hh'.trans (hcase O hO hOU))]
      · rw [dif_neg hOU, dif_neg hO'U, hfv]
  obtain ⟨F, -⟩ := LineBundleIsoGluing.exists_iso_forall_app_eq_of_iSup_eq_top (L.restrict V.ι) (L'.restrict V.ι) Uc hUc f hf

  refine ⟨V, le_sup_left, le_sup_right (α := X.Opens) hξ', ⟨?_⟩⟩
  exact ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L).symm ≪≫ F ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app L'
end S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (L L' : X.Modules) (W : X.Opens) (hξ : ξ ∈ W)
    (hLW : Nonempty ((Scheme.Modules.pullback W.ι).obj L ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (hL'W : Nonempty ((Scheme.Modules.pullback W.ι).obj L' ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (h : Nonempty ((Scheme.Modules.pullback (X.basicOpen t).ι).obj L ≅ (Scheme.Modules.pullback (X.basicOpen t).ι).obj L')) :
    ∃ V : X.Opens, X.basicOpen t ≤ V ∧ ξ ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj L ≅ (Scheme.Modules.pullback V.ι).obj L') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_basicOpen_le_mem_nonempty_pullback_iso_of_isDiscreteValuationRing_stalk

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem solution
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (h : Nonempty ((Scheme.Modules.pullback (X.basicOpen t).ι).obj L ≅ (Scheme.Modules.pullback (X.basicOpen t).ι).obj L')) :
    ∃ V : X.Opens, X.basicOpen t ≤ V ∧ ξ ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj L ≅ (Scheme.Modules.pullback V.ι).obj L') := by

  obtain ⟨W₁, hξ₁, ⟨e₁⟩⟩ := hL.exists_trivialization ξ
  obtain ⟨W₂, hξ₂, ⟨e₂⟩⟩ := hL'.exists_trivialization ξ
  let W : X.Opens := W₁ ⊓ W₂

  have restr : ∀ (N : X.Modules) (W₀ : X.Opens) (hle : W ≤ W₀),
      ((Scheme.Modules.pullback W₀.ι).obj N ≅ SheafOfModules.unit W₀.toScheme.ringCatSheaf) →
      Nonempty ((Scheme.Modules.pullback W.ι).obj N ≅ SheafOfModules.unit W.toScheme.ringCatSheaf) := by
    intro N W₀ hle e
    exact ⟨((Scheme.Modules.pullbackCongr (X.homOfLE_ι hle)).app N).symm ≪≫
      ((Scheme.Modules.pullbackComp (X.homOfLE hle) W₀.ι).app N).symm ≪≫
      (Scheme.Modules.pullback (X.homOfLE hle)).mapIso e ≪≫
      Scheme.Modules.pullbackUnitIso (X.homOfLE hle)⟩
  exact AlgebraicGeometry.Scheme.Modules.exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk
    t ξ hmax L L' W ⟨hξ₁, hξ₂⟩ (restr L W₁ inf_le_left e₁) (restr L' W₂ inf_le_right e₂) h
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_basicOpen_le_mem_nonempty_pullback_iso_of_isDiscreteValuationRing_stalk
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_basicOpen_le_mem_nonempty_pullback_iso_of_isDiscreteValuationRing_stalk
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (h : Nonempty ((Scheme.Modules.pullback (X.basicOpen t).ι).obj L ≅ (Scheme.Modules.pullback (X.basicOpen t).ι).obj L')) :
    ∃ V : X.Opens, X.basicOpen t ≤ V ∧ ξ ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj L ≅ (Scheme.Modules.pullback V.ι).obj L') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_basicOpen_le_mem_nonempty_pullback_iso_of_isDiscreteValuationRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_nonempty_pullback_iso_of_isDiscreteValuationRing
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {X XK : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (hsm : Smooth f) [QuasiCompact f]
    (hirr : ∀ s : ↥(Spec (CommRingCat.of R)), IsIrreducible (f.base ⁻¹' {s}))
    (fK : XK ⟶ Spec (CommRingCat.of KK)) (gK : XK ⟶ X) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (M M' : X.Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h : Nonempty ((Scheme.Modules.pullback gK).obj M ≅ (Scheme.Modules.pullback gK).obj M')) :
    Nonempty (M ≅ M') := by
  classical
  obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖirr.maximalIdeal_eq
  haveI : Smooth f := hsm

  obtain ⟨hmem, ⟨e₀⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.nonempty_pullback_basicOpen_iso_of_nonempty_pullback_iso_of_isFractionRing
      R ϖ hϖ KK f fK gK hgK M M' h

  obtain ⟨ξ, hξ, hcomp, hdom, hdvr, hmax⟩ :=
    AlgebraicGeometry.Smooth.exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre
      R ϖ hϖ f (hirr _)
  haveI := hdom
  haveI := hdvr

  obtain ⟨V, hUV, hξV, ⟨eV⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_basicOpen_le_mem_nonempty_pullback_iso_of_isDiscreteValuationRing_stalk
      _ ξ hmax M M' hM hM' ⟨e₀⟩

  have hdim : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V := by
    intro x hx
    refine AlgebraicGeometry.mem_of_ringKrullDim_stalk_le_one_of_isDiscreteValuationRing R f V ?_ ?_ x hx
    · intro y hy
      exact hUV ((hmem y).mpr hy)
    · intro Z hZ
      obtain ⟨z, hzZ, hz⟩ := hcomp Z hZ
      refine ⟨z, hzZ, ?_⟩
      rw [hz]
      exact hξV

  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hX := fun x => AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R f x
  obtain ⟨⟨ψ, hψ, -⟩, hiso⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
      hX V hdim hM hM' eV.hom
  haveI : IsIso ψ := hiso ψ hψ inferInstance
  exact ⟨asIso ψ⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_nonempty_pullback_iso_of_isDiscreteValuationRing
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_nonempty_pullback_iso_of_isDiscreteValuationRing
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {X XK : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (hsm : Smooth f) [QuasiCompact f]
    (hirr : ∀ s : ↥(Spec (CommRingCat.of R)), IsIrreducible (f.base ⁻¹' {s}))
    (fK : XK ⟶ Spec (CommRingCat.of KK)) (gK : XK ⟶ X) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (M M' : X.Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h : Nonempty ((Scheme.Modules.pullback gK).obj M ≅ (Scheme.Modules.pullback gK).obj M')) :
    Nonempty (M ≅ M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_nonempty_pullback_iso_of_isDiscreteValuationRing.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

open scoped TensorProduct
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u v

noncomputable section

namespace CanonicalPolarisationBaseChange

theorem isPullback_of_lift {C : Type*} [Category C] {A A' B B' T T₁ : C} {f : A ⟶ B} {f' : A' ⟶ B'} {gA : A' ⟶ A}
    {b : B' ⟶ B} (hg : IsPullback gA f' f b) (ι'' : T ⟶ B') (ι₁ : T₁ ⟶ B) (j : T ⟶ T₁) (hbase : ι'' ≫ b = j ≫ ι₁)
    [HasPullback f' ι''] [HasPullback f ι₁]
    (u₁ : pullback f' ι'' ⟶ pullback f ι₁) (h1 : u₁ ≫ pullback.fst f ι₁ = pullback.fst f' ι'' ≫ gA)
    (h2 : u₁ ≫ pullback.snd f ι₁ = pullback.snd f' ι'' ≫ j) :
    IsPullback u₁ (pullback.snd f' ι'') (pullback.snd f ι₁) j := by
  have big := (IsPullback.of_hasPullback f' ι'').paste_horiz hg
  rw [← h1, hbase] at big
  exact IsPullback.of_right big h2 (IsPullback.of_hasPullback f ι₁)

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

theorem mul_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t P Q).1 = (L.mul t' P' Q').1 := by
  subst h
  obtain ⟨P, hP0⟩ := P; obtain ⟨Q, hQ0⟩ := Q; obtain ⟨P', hP1⟩ := P'; obtain ⟨Q', hQ1⟩ := Q'
  simp only at hP hQ
  subst hP; subst hQ
  rfl

theorem inv_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of S)} (hs : s = s')
    (P : SchemeHomOver s f) (Q : SchemeHomOver s' f) (hPQ : P.1 = Q.1) : (L.inv s P).1 = (L.inv s' Q).1 := by
  subst hs; cases Subtype.ext hPQ; rfl

theorem locIsoOnBase_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R))
    {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

def transitionHom (G : RelativeGroupLaw S f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (t'' : T' ⟶ Spec (CommRingCat.of S)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t'') :
    letI := G.pointGroup t; letI := G.pointGroup t''; SchemeHomOver t f →* SchemeHomOver t'' f :=
  letI := G.pointGroup t; letI := G.pointGroup t''
  { toFun := GoodReductionJacobian.schemeHomOverComp ψ hψ
    map_one' := G.one_natural t t'' ψ hψ
    map_mul' := fun x y => G.mul_natural t t'' ψ hψ x y }

theorem inv_natural (G : RelativeGroupLaw S f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (t'' : T' ⟶ Spec (CommRingCat.of S)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t'') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) =
      G.inv t'' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := G.pointGroup t; letI := G.pointGroup t''
  exact map_inv (transitionHom G t t'' ψ hψ) x

variable {S' : Type u} [CommRing S'] {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of S')}

def pushAlong (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') : SchemeHomOver (t' ≫ ψ) f :=
  ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩

@[scoped simp] theorem pushAlong_val (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A)
    (hu : u ≫ f = f' ≫ ψ) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') :
    (pushAlong ψ u hu t' P).1 = P.1 ≫ u := rfl

section Hom

variable (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
  (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
  (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ u =
      (L.mul (t' ≫ ψ)
        ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1)

def pushHom {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    letI := L'.pointGroup t'
    letI := L.pointGroup (t' ≫ ψ)
    SchemeHomOver t' f' →* SchemeHomOver (t' ≫ ψ) f :=
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  MonoidHom.mk' (fun P => pushAlong ψ u hu t' P) (fun P Q => Subtype.ext (hom T t' P Q))

include hom in
theorem pushAlong_mul {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f') :
    pushAlong ψ u hu t' (L'.mul t' P Q) = L.mul (t' ≫ ψ) (pushAlong ψ u hu t' P) (pushAlong ψ u hu t' Q) :=
  Subtype.ext (hom T t' P Q)

include hom in
theorem pushAlong_one {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    pushAlong ψ u hu t' (L'.one t') = L.one (t' ≫ ψ) := by
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  exact map_one (pushHom L L' ψ u hu hom t')

include hom in
theorem pushAlong_inv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') :
    pushAlong ψ u hu t' (L'.inv t' P) = L.inv (t' ≫ ψ) (pushAlong ψ u hu t' P) := by
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  exact map_inv (pushHom L L' ψ u hu hom t') P

include hom in

theorem one_val_comp {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    (L'.one t').1 ≫ u = (L.one (t' ≫ ψ)).1 :=
  congrArg Subtype.val (pushAlong_one L L' ψ u hu hom t')

include hom in

theorem negMor_comp : negMor f' L' ≫ u = u ≫ negMor f L := by
  have h1 : negMor f' L' ≫ u = (L.inv _ (pushAlong ψ u hu f' (idPt f'))).1 := by
    change (pushAlong ψ u hu f' (L'.inv f' (idPt f'))).1 = _
    rw [pushAlong_inv L L' ψ u hu hom]
  have h2 : u ≫ negMor f L = (L.inv (u ≫ f) (GoodReductionJacobian.schemeHomOverComp u rfl (idPt f))).1 := by
    change (GoodReductionJacobian.schemeHomOverComp u rfl (L.inv f (idPt f))).1 = _
    rw [inv_natural]
  rw [h1, h2]
  exact inv_val_congr L hu.symm _ _ (by simp [idPt])

include hom in

theorem addMor_comp :
    addMor f' L' ≫ u = pullback.map f' f' f f u u ψ hu.symm hu.symm ≫ addMor f L := by
  have lhs := hom _ (pullback.fst f' f' ≫ f') ⟨pullback.fst f' f', rfl⟩ ⟨pullback.snd f' f', pullback.condition.symm⟩
  have rhs := congrArg Subtype.val
    (L.mul_natural (pullback.fst f f ≫ f) (pullback.map f' f' f f u u ψ hu.symm hu.symm ≫ pullback.fst f f ≫ f)
      (pullback.map f' f' f f u u ψ hu.symm hu.symm) rfl ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at rhs
  rw [addMor, addMor, lhs, rhs]
  refine mul_val_congr L ?_ _ _ _ _ ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst_assoc, hu]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_fst]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_snd]

include hom in
theorem nonempty_mumfordBundleIso (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    Nonempty (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback (pullback.map f' f' f f u u ψ hu.symm hu.symm)).obj (mumfordBundle f L 𝓛)) := by
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm
  have hadd : addMor f' L' ≫ u = pp ≫ addMor f L := addMor_comp L L' ψ u hu hom
  have hfst : pullback.fst f' f' ≫ u = pp ≫ pullback.fst f f := by simp only [pp, pullback.lift_fst]
  have hsnd : pullback.snd f' f' ≫ u = pp ≫ pullback.snd f f := by simp only [pp, pullback.lift_snd]
  obtain ⟨D⟩ := hinv.pullback_dual_monoidalV2 u
  let J1 : (Scheme.Modules.pullback (addMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (addMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (addMor f' L') u).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hadd).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp pp (addMor f L)).app 𝓛).symm
  let J2 : (Scheme.Modules.pullback (pullback.fst f' f')).obj (Scheme.Modules.dual ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback (pullback.fst f' f')).mapIso D.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.fst f' f') u).app _ ≪≫ (Scheme.Modules.pullbackCongr hfst).app _ ≪≫
        ((Scheme.Modules.pullbackComp pp (pullback.fst f f)).app _).symm
  let J3 : (Scheme.Modules.pullback (pullback.snd f' f')).obj (Scheme.Modules.dual ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback (pullback.snd f' f')).mapIso D.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.snd f' f') u).app _ ≪≫ (Scheme.Modules.pullbackCongr hsnd).app _ ≪≫
        ((Scheme.Modules.pullbackComp pp (pullback.snd f f)).app _).symm
  exact ⟨(J1 ⊗ᵢ (J2 ⊗ᵢ J3)) ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso pp _ _).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso pp _ _).symm⟩

include hom in

theorem locIso_sliceAt_iff (hP : IsPullback u f' f ψ) (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)
    {R : Type u} [CommRing R] (t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S')) (x' : SchemeHomOver t' f') :
    LocIsoOnBase (pullback.snd f' t')
        ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)))
        (𝟙_ ((pullback f' t').Modules)) ↔
      LocIsoOnBase (pullback.snd f (t' ≫ ψ))
        ((Scheme.Modules.pullback (sliceAt f (pushAlong ψ u hu t' x'))).obj (mumfordBundle f L 𝓛))
        (𝟙_ ((pullback f (t' ≫ ψ)).Modules)) := by
  obtain ⟨ΛIso⟩ := nonempty_mumfordBundleIso L L' ψ u hu hom 𝓛 hinv
  let x : SchemeHomOver (t' ≫ ψ) f := pushAlong ψ u hu t' x'
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm

  let r : pullback f (t' ≫ ψ) ⟶ pullback f' t' :=
    pullback.lift
      (hP.lift (pullback.fst f (t' ≫ ψ)) (pullback.snd f (t' ≫ ψ) ≫ t')
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.snd f (t' ≫ ψ)) (by rw [IsPullback.lift_snd])
  let s : pullback f' t' ⟶ pullback f (t' ≫ ψ) :=
    pullback.lift (pullback.fst f' t' ≫ u) (pullback.snd f' t')
      (by rw [Category.assoc, hu, ← Category.assoc, pullback.condition, Category.assoc])
  have hr : r ≫ pullback.snd f' t' = pullback.snd f (t' ≫ ψ) ≫ 𝟙 _ := by
    simp only [r, pullback.lift_snd, Category.comp_id]
  have hs : s ≫ pullback.snd f (t' ≫ ψ) = pullback.snd f' t' ≫ 𝟙 _ := by
    simp only [s, pullback.lift_snd, Category.comp_id]
  have hslice_r : (r ≫ sliceAt f' x') ≫ pp = sliceAt f x := by
    apply pullback.hom_ext
    · simp only [r, pp, sliceAt, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.lift_fst]
    · simp only [r, pp, sliceAt, x, pushAlong, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hslice_s : s ≫ sliceAt f x = sliceAt f' x' ≫ pp := by
    apply pullback.hom_ext
    · simp only [s, pp, sliceAt, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [s, pp, sliceAt, x, pushAlong, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

  let I1r : (Scheme.Modules.pullback r).obj (𝟙_ (pullback f' t').Modules) ≅ 𝟙_ _ :=
    Scheme.Modules.pullbackTensorUnitObjIso r
  let I2r : (Scheme.Modules.pullback r).obj
        ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛))) ≅
      (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) :=
    (Scheme.Modules.pullback r).mapIso ((Scheme.Modules.pullback (sliceAt f' x')).mapIso ΛIso) ≪≫
      (Scheme.Modules.pullbackComp r (sliceAt f' x')).app _ ≪≫
        (Scheme.Modules.pullbackComp (r ≫ sliceAt f' x') pp).app _ ≪≫
          (Scheme.Modules.pullbackCongr hslice_r).app _

  let I1s : (Scheme.Modules.pullback s).obj (𝟙_ (pullback f (t' ≫ ψ)).Modules) ≅ 𝟙_ _ :=
    Scheme.Modules.pullbackTensorUnitObjIso s
  let I2s : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ≅
      (Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) :=
    (Scheme.Modules.pullbackComp s (sliceAt f x)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hslice_s).app _ ≪≫
        ((Scheme.Modules.pullbackComp (sliceAt f' x') pp).app _).symm ≪≫
          (Scheme.Modules.pullback (sliceAt f' x')).mapIso ΛIso.symm
  constructor
  · intro H'
    have Hr := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
      (g := pullback.snd f' t') (pullback.snd f (t' ≫ ψ)) r (𝟙 _) hr H'
    exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ I2r.symm)
      ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans Hr (locIsoOnBase_of_iso _ I1r))
  · intro H
    have Hs := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
      (g := pullback.snd f (t' ≫ ψ)) (pullback.snd f' t') s (𝟙 _) hs H
    exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ I2s.symm)
      ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans Hs (locIsoOnBase_of_iso _ I1s))

include hom in

theorem mul_self_eq_one_iff (hP : IsPullback u f' f ψ) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S'))
    (x' : SchemeHomOver t' f') :
    L'.mul t' x' x' = L'.one t' ↔
      L.mul (t' ≫ ψ) (pushAlong ψ u hu t' x') (pushAlong ψ u hu t' x') = L.one (t' ≫ ψ) := by
  constructor
  · intro h
    rw [← pushAlong_mul L L' ψ u hu hom, h, pushAlong_one L L' ψ u hu hom]
  · intro h
    apply Subtype.ext
    apply hP.hom_ext
    · rw [one_val_comp L L' ψ u hu hom t']
      exact (hom T t' x' x').trans (congrArg Subtype.val h)
    · rw [(L'.mul t' x' x').2, (L'.one t').2]

include hom in

theorem kernelTrivial_of_isPullback (hP : IsPullback u f' f ψ)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hker : KernelTrivial f L 𝓛) :
    KernelTrivial f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  intro R _ t' x' H'
  have hx : pushAlong ψ u hu t' x' = L.one (t' ≫ ψ) :=
    hker R (t' ≫ ψ) (pushAlong ψ u hu t' x') ((locIso_sliceAt_iff L L' ψ u hu hom hP 𝓛 hinv t' x').1 H')
  apply Subtype.ext
  apply hP.hom_ext
  · rw [one_val_comp L L' ψ u hu hom t']
    exact congrArg Subtype.val hx
  · rw [x'.2, (L'.one t').2]

include hom in

theorem kernelIsTwoTorsion_of_isPullback (hP : IsPullback u f' f ψ)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hK : KernelIsTwoTorsion f L 𝓛) :
    KernelIsTwoTorsion f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  intro R _ t' x'
  rw [locIso_sliceAt_iff L L' ψ u hu hom hP 𝓛 hinv t' x', hK R (t' ≫ ψ) (pushAlong ψ u hu t' x'),
    mul_self_eq_one_iff L L' ψ u hu hom hP t' x']

include hom in
theorem rosatiCompatible_of_comm {I : Type v} (act : I → (A ⟶ A)) (act_over : ∀ b : I, act b ≫ f = f)
    (act' : I → (A' ⟶ A')) (act'_over : ∀ b : I, act' b ≫ f' = f') (hact : ∀ b : I, act' b ≫ u = u ≫ act b)
    (star : I → I) (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)
    (hros : RosatiCompatible f L 𝓛 act act_over star) :
    RosatiCompatible f' L' ((Scheme.Modules.pullback u).obj 𝓛) act' act'_over star := by
  obtain ⟨ΛIso⟩ := nonempty_mumfordBundleIso L L' ψ u hu hom 𝓛 hinv
  intro b
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm
  have comm : pp ≫ (pullback.fst f f ≫ f) = (pullback.fst f' f' ≫ f') ≫ ψ := by
    simp only [pp, Category.assoc, pullback.lift_fst_assoc, hu]
  have H := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
    (g := pullback.fst f f ≫ f) (pullback.fst f' f' ≫ f') pp ψ comm (hros b)

  let m : pullback f f ⟶ pullback f f :=
    pullback.lift (pullback.fst f f) (pullback.snd f f ≫ act b) (by rw [Category.assoc, act_over]; exact pullback.condition)
  let m' : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ act' b)
      (by rw [Category.assoc, act'_over]; exact pullback.condition)
  let n : pullback f f ⟶ pullback f f :=
    pullback.lift (pullback.fst f f ≫ act (star b)) (pullback.snd f f)
      (by rw [Category.assoc, act_over]; exact pullback.condition)
  let n' : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f' ≫ act' (star b)) (pullback.snd f' f')
      (by rw [Category.assoc, act'_over]; exact pullback.condition)
  have hm : m' ≫ pp = pp ≫ m := by
    apply pullback.hom_ext
    · simp only [m, m', pp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [m, m', pp, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hact]
  have hn : n' ≫ pp = pp ≫ n := by
    apply pullback.hom_ext
    · simp only [n, n', pp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hact]
    · simp only [n, n', pp, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  let Im : (Scheme.Modules.pullback m').obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback m).obj (mumfordBundle f L 𝓛)) :=
    (Scheme.Modules.pullback m').mapIso ΛIso ≪≫ (Scheme.Modules.pullbackComp m' pp).app _ ≪≫
      (Scheme.Modules.pullbackCongr hm).app _ ≪≫ ((Scheme.Modules.pullbackComp pp m).app _).symm
  let In : (Scheme.Modules.pullback n').obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback n).obj (mumfordBundle f L 𝓛)) :=
    (Scheme.Modules.pullback n').mapIso ΛIso ≪≫ (Scheme.Modules.pullbackComp n' pp).app _ ≪≫
      (Scheme.Modules.pullbackCongr hn).app _ ≪≫ ((Scheme.Modules.pullbackComp pp n).app _).symm
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ Im)
    ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans H (locIsoOnBase_of_iso _ In.symm))

include hom in

theorem isSymmetric_of_comm (𝓛 : A.Modules) (hs : IsSymmetric f L 𝓛) :
    IsSymmetric f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  have h1 : LocIsoOnBase f' ((Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛))
      ((Scheme.Modules.pullback u).obj 𝓛) :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq (g := f) f' u ψ hu hs
  have e : (Scheme.Modules.pullback (negMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (negMor f' L') u).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (negMor_comp L L' ψ u hu hom)).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp u (negMor f L)).app 𝓛).symm
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f').trans (locIsoOnBase_of_iso f' e) h1

include hom in

theorem root_transport (hP : IsPullback u f' f ψ) (M 𝓛₀ : A.Modules) (h0inv : Scheme.Modules.IsInvertible 𝓛₀)
    (h0ker : KernelTrivial f L 𝓛₀)
    (h0loc : LocIsoOnBase f M (𝓛₀ ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛₀)) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback u).obj 𝓛₀) ∧
      KernelTrivial f' L' ((Scheme.Modules.pullback u).obj 𝓛₀) ∧
      LocIsoOnBase f' ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj 𝓛₀ ⊗
          (Scheme.Modules.pullback (negMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛₀)) := by
  refine ⟨h0inv.pullback u, kernelTrivial_of_isPullback L L' ψ u hu hom hP 𝓛₀ h0inv h0ker, ?_⟩
  have H : LocIsoOnBase f' ((Scheme.Modules.pullback u).obj M)
      ((Scheme.Modules.pullback u).obj (𝓛₀ ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛₀)) :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq (g := f) f' u ψ hu h0loc
  refine (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f').trans H (locIsoOnBase_of_iso f' ?_)
  exact Scheme.Modules.pullbackTensorObjIso u _ _ ≪≫
    whiskerLeftIso _
      ((Scheme.Modules.pullbackComp u (negMor f L)).app 𝓛₀ ≪≫
        (Scheme.Modules.pullbackCongr (negMor_comp L L' ψ u hu hom).symm).app 𝓛₀ ≪≫
        ((Scheme.Modules.pullbackComp (negMor f' L') u).app 𝓛₀).symm)

end Hom

theorem pos_of_isPullback {φ : S →+* S'} {gA : A' ⟶ A} (hg : IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    {𝓛 : A.Modules}
    (hpos : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k), 0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk)
    (k : Type u) [Field k] [IsAlgClosed k] (sk : S' →+* k) :
    0 < Scheme.Modules.geomFibreH0Finrank f' ((Scheme.Modules.pullback gA).obj 𝓛) k sk := by
  rw [← Scheme.Modules.geomFibreH0Finrank_comp_eq_of_isPullback_of_iso φ f f' gA hg 𝓛 _ ⟨Iso.refl _⟩ k sk]
  exact hpos k (sk.comp φ)

theorem root_clause_transport (φ : S →+* S')
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (gA : A' ⟶ A) (hg : IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ gA =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (𝓛 : A.Modules)
    (S₁ : Type u) [CommRing S₁] [Algebra S S₁] (S₂ : Type u) [CommRing S₂] [Algebra S' S₂] (κ : S₁ →+* S₂)
    (hκ : (algebraMap S' S₂).comp φ = κ.comp (algebraMap S S₁))
    (hroot : ∀ (L₁ : RelativeGroupLaw S₁ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))),
        (∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S₁))
            (P Q : SchemeHomOver t' (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))),
            (L₁.mul t' P Q).1 ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))) =
              (L.mul (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))
                ⟨P.1 ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))),
                  by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
                ⟨Q.1 ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))),
                  by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1) →
        ∃ 𝓛₀ : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))).Modules,
          Scheme.Modules.IsInvertible 𝓛₀ ∧
          KernelTrivial (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))) L₁ 𝓛₀ ∧
          LocIsoOnBase (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))
            ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))).obj 𝓛)
            (𝓛₀ ⊗ (Scheme.Modules.pullback
              (negMor (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))) L₁)).obj 𝓛₀))
    (L₂ : RelativeGroupLaw S₂ (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)))))
    (hL₂ : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S₂))
        (P Q : SchemeHomOver t' (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))),
        (L₂.mul t' P Q).1 ≫ pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))) =
          (L'.mul (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))
            ⟨P.1 ≫ pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))),
              by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))),
              by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1) :
    ∃ 𝓛₀ : (pullback f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)))).Modules,
      Scheme.Modules.IsInvertible 𝓛₀ ∧
      KernelTrivial (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)))) L₂ 𝓛₀ ∧
      LocIsoOnBase (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))
        ((Scheme.Modules.pullback (pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))).obj
          ((Scheme.Modules.pullback gA).obj 𝓛))
        (𝓛₀ ⊗ (Scheme.Modules.pullback
          (negMor (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)))) L₂)).obj 𝓛₀) := by

  have hbase : Spec.map (CommRingCat.ofHom (algebraMap S' S₂)) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom κ) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₁)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hκ]

  obtain ⟨u₁, hu₁1, hu₁2⟩ :
      ∃ u₁ : pullback f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))) ⟶
          pullback f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))),
        u₁ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))) =
            pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))) ≫ gA ∧
          u₁ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))) =
            pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))) ≫ Spec.map (CommRingCat.ofHom κ) :=
    ⟨pullback.lift (pullback.fst f' _ ≫ gA) (pullback.snd f' _ ≫ Spec.map (CommRingCat.ofHom κ))
        (by rw [Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc, hbase, Category.assoc]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hP₁ : IsPullback u₁ (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))) (Spec.map (CommRingCat.ofHom κ)) :=
    isPullback_of_lift hg _ _ _ hbase u₁ hu₁1 hu₁2

  have hL₁ := fun (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S₁))
      (P Q : SchemeHomOver t' (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))) =>
    congrArg Subtype.val
      (RelativeGroupLaw.baseChangePointToBase_mul (Spec.map (CommRingCat.ofHom (algebraMap S S₁))) L t' P Q)
  obtain ⟨𝓛₀, h0inv, h0ker, h0loc⟩ := hroot (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))) hL₁

  have homU : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of S₂))
      (P Q : SchemeHomOver t (pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap S' S₂))))),
      (L₂.mul t P Q).1 ≫ u₁ =
        ((L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))).mul (t ≫ Spec.map (CommRingCat.ofHom κ))
          ⟨P.1 ≫ u₁, by rw [Category.assoc, hu₁2, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ u₁, by rw [Category.assoc, hu₁2, ← Category.assoc, Q.2]⟩).1 := by
    intro T t P Q
    apply pullback.hom_ext
    · conv_lhs => rw [Category.assoc, hu₁1, ← Category.assoc, hL₂ T t P Q, hom]
      conv_rhs => rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
      refine mul_val_congr L ?_ _ _ _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, hbase]
      · simp only [RelativeGroupLaw.baseChangePointToBase_coe, Category.assoc, hu₁1]
      · simp only [RelativeGroupLaw.baseChangePointToBase_coe, Category.assoc, hu₁1]
    · conv_lhs => rw [Category.assoc, hu₁2, ← Category.assoc, (L₂.mul t P Q).2]
      exact (((L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))).mul
        (t ≫ Spec.map (CommRingCat.ofHom κ)) _ _).2).symm
  obtain ⟨hI, hKer, hLoc⟩ := root_transport (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))) L₂
    (Spec.map (CommRingCat.ofHom κ)) u₁ hu₁2 homU hP₁
    ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S S₁))))).obj 𝓛)
    𝓛₀ h0inv h0ker h0loc
  refine ⟨(Scheme.Modules.pullback u₁).obj 𝓛₀, hI, hKer, ?_⟩
  refine (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ ?_) hLoc
  exact (Scheme.Modules.pullbackComp (pullback.fst f' _) gA).app 𝓛 ≪≫
    (Scheme.Modules.pullbackCongr hu₁1.symm).app 𝓛 ≪≫
    ((Scheme.Modules.pullbackComp u₁ (pullback.fst f _)).app 𝓛).symm

end CanonicalPolarisationBaseChange
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing.CanonicalPolarisationBaseChange"

namespace MumfordBundleInvertibility

p2m_open "CategoryTheory.MonoidalCategory"

noncomputable def isoOfTensorIsoUnit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {A B D : C}
    (eB : A ⊗ B ≅ 𝟙_ C) (eD : A ⊗ D ≅ 𝟙_ C) : B ≅ D :=
  (λ_ B).symm ≪≫ whiskerRightIso ((β_ D A ≪≫ eD).symm) B ≪≫ α_ D A B ≪≫ whiskerLeftIso D eB ≪≫ ρ_ D

theorem nonempty_dual_iso {X : Scheme.{0}} {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') (e : M ≅ M') : Nonempty (Scheme.Modules.dual M ≅ Scheme.Modules.dual M') := by
  obtain ⟨-, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  obtain ⟨-, ⟨eM'⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM'
  exact ⟨(isoOfTensorIsoUnit eM' ((e.symm ⊗ᵢ Iso.refl _) ≪≫ eM)).symm⟩

theorem isInvertible_mumfordBundle {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) {𝓛 : A.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) := by
  obtain ⟨hd, -⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛
  exact Scheme.Modules.IsInvertible.tensor_monoidalV2 (h𝓛.pullback _)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 (hd.pullback _) (hd.pullback _))

theorem nonempty_mumfordBundle_congr {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) {𝓛 𝓛' : A.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛' : Scheme.Modules.IsInvertible 𝓛')
    (e : 𝓛 ≅ 𝓛') : Nonempty (mumfordBundle f L 𝓛 ≅ mumfordBundle f L 𝓛') := by
  obtain ⟨eD⟩ := nonempty_dual_iso h𝓛 h𝓛' e
  exact ⟨(Scheme.Modules.pullback _).mapIso e ⊗ᵢ ((Scheme.Modules.pullback _).mapIso eD ⊗ᵢ (Scheme.Modules.pullback _).mapIso eD)⟩

end MumfordBundleInvertibility
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing.CanonicalPolarisationBaseChange"

section MainSolution

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"
theorem solution
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {A AK : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f)
    (fK : AK ⟶ Spec (CommRingCat.of KK)) (LK : RelativeGroupLaw KK fK) (gK : AK ⟶ A) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (hgK_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of KK)) (P Q : SchemeHomOver t' fK),
      (LK.mul t' P Q).1 ≫ gK =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R KK)))
          ⟨P.1 ≫ gK, by rw [Category.assoc, hgK.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gK, by rw [Category.assoc, hgK.w, ← Category.assoc, Q.2]⟩).1)
    {I : Type} (ι : I → (A ⟶ A)) (hι : ∀ b, ι b ≫ f = f) (ιK : I → (AK ⟶ AK)) (hιK : ∀ b, ιK b ≫ fK = fK)
    (hgι : ∀ b, ιK b ≫ gK = gK ≫ ι b) (star : I → I)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝓛K : AK.Modules) (hiso : Nonempty ((Scheme.Modules.pullback gK).obj 𝓛 ≅ 𝓛K))
    (hros : RosatiCompatible fK LK 𝓛K ιK hιK star) :
    RosatiCompatible f L 𝓛 ι hι star := by
  intro b

  let ψ := Spec.map (CommRingCat.ofHom (algebraMap R KK))
  have hu : gK ≫ f = fK ≫ ψ := hgK.w
  have hom : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of KK)) (P Q : SchemeHomOver t' fK),
      (LK.mul t' P Q).1 ≫ gK =
        (L.mul (t' ≫ ψ)
          ⟨P.1 ≫ gK, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gK, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1 :=
    fun T t' P Q => hgK_mul t' P Q
  let p₁ := pullback.fst f f
  let p₂ := pullback.snd f f
  let q₁ := pullback.fst fK fK
  let q₂ := pullback.snd fK fK
  let pp : pullback fK fK ⟶ pullback f f := pullback.map fK fK f f gK gK ψ hu.symm hu.symm
  let Λ := mumfordBundle f L 𝓛
  let ΛK := mumfordBundle fK LK 𝓛K
  let m : pullback f f ⟶ pullback f f :=
    pullback.lift p₁ (p₂ ≫ ι b) (by rw [Category.assoc, hι]; exact pullback.condition)
  let n : pullback f f ⟶ pullback f f :=
    pullback.lift (p₁ ≫ ι (star b)) p₂ (by rw [Category.assoc, hι]; exact pullback.condition)
  let m' : pullback fK fK ⟶ pullback fK fK :=
    pullback.lift q₁ (q₂ ≫ ιK b) (by rw [Category.assoc, hιK]; exact pullback.condition)
  let n' : pullback fK fK ⟶ pullback fK fK :=
    pullback.lift (q₁ ≫ ιK (star b)) q₂ (by rw [Category.assoc, hιK]; exact pullback.condition)
  have hm : m' ≫ pp = pp ≫ m := by
    apply pullback.hom_ext
    · simp only [m, m', pp, p₁, p₂, q₁, q₂, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [m, m', pp, p₁, p₂, q₁, q₂, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hgι]
  have hn : n' ≫ pp = pp ≫ n := by
    apply pullback.hom_ext
    · simp only [n, n', pp, p₁, p₂, q₁, q₂, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hgι]
    · simp only [n, n', pp, p₁, p₂, q₁, q₂, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

  have hΛ : Scheme.Modules.IsInvertible Λ := MumfordBundleInvertibility.isInvertible_mumfordBundle f L h𝓛
  have hgK𝓛 : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback gK).obj 𝓛) := h𝓛.pullback gK
  have h𝓛K : Scheme.Modules.IsInvertible 𝓛K := by
    obtain ⟨e⟩ := hiso
    exact ⟨fun x => by
      obtain ⟨U, hx, ⟨t⟩⟩ := hgK𝓛.exists_trivialization x
      exact ⟨U, hx, ⟨((Scheme.Modules.pullback U.ι).mapIso e).symm ≪≫ t⟩⟩⟩

  obtain ⟨eΛ1⟩ := MumfordBundleInvertibility.nonempty_mumfordBundle_congr fK LK h𝓛K hgK𝓛 hiso.some.symm
  obtain ⟨eΛ2⟩ := CanonicalPolarisationBaseChange.nonempty_mumfordBundleIso L LK ψ gK hu hom 𝓛 h𝓛
  let eΛ : ΛK ≅ (Scheme.Modules.pullback pp).obj Λ := eΛ1 ≪≫ eΛ2

  obtain ⟨e0⟩ := (AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field (q₁ ≫ fK) _ _).mp (hros b)
  let eM : (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback m).obj Λ) ≅ (Scheme.Modules.pullback m').obj ΛK :=
    (Scheme.Modules.pullbackComp pp m).app Λ ≪≫ (Scheme.Modules.pullbackCongr hm.symm).app Λ ≪≫
      ((Scheme.Modules.pullbackComp m' pp).app Λ).symm ≪≫ (Scheme.Modules.pullback m').mapIso eΛ.symm
  let eN : (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback n).obj Λ) ≅ (Scheme.Modules.pullback n').obj ΛK :=
    (Scheme.Modules.pullbackComp pp n).app Λ ≪≫ (Scheme.Modules.pullbackCongr hn.symm).app Λ ≪≫
      ((Scheme.Modules.pullbackComp n' pp).app Λ).symm ≪≫ (Scheme.Modules.pullback n').mapIso eΛ.symm
  have h : Nonempty ((Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback m).obj Λ) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback n).obj Λ)) := ⟨eM ≪≫ e0 ≪≫ eN.symm⟩

  have hPP₀ : IsPullback pp q₂ p₂ gK :=
    CanonicalPolarisationBaseChange.isPullback_of_lift hgK fK f gK hu.symm pp
      (by simp only [pp, pullback.lift_fst]) (by simp only [pp, pullback.lift_snd])
  have hPP : IsPullback pp (q₁ ≫ fK) (p₁ ≫ f) ψ := by
    rw [show q₁ ≫ fK = q₂ ≫ fK from pullback.condition, show p₁ ≫ f = p₂ ≫ f from pullback.condition]
    exact hPP₀.paste_vert hgK

  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  haveI : GeometricallyIrreducible f := by
    rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
    intro s
    have hAs := hA.baseChange_of_field ((Spec (CommRingCat.of R)).fromSpecResidueField s)
    haveI hGI : GeometricallyIntegral (pullback.snd f ((Spec (CommRingCat.of R)).fromSpecResidueField s)) :=
      hAs.geometricallyIntegral
    show GeometricallyIrreducible (pullback.snd f ((Spec (CommRingCat.of R)).fromSpecResidueField s))
    infer_instance
  haveI : GeometricallyIrreducible (p₁ ≫ f) := GeometricallyIrreducible.comp p₁ f
  have hirr : ∀ s : ↥(Spec (CommRingCat.of R)), IsIrreducible ((p₁ ≫ f).base ⁻¹' {s}) := fun s =>
    (p₁ ≫ f).isIrreducible_preimage (p₁ ≫ f).isOpenMap isIrreducible_singleton
  obtain ⟨eFinal⟩ := Scheme.Modules.IsInvertible.nonempty_iso_of_nonempty_pullback_iso_of_isDiscreteValuationRing
    R KK (p₁ ≫ f) inferInstance hirr (q₁ ≫ fK) pp hPP _ _ (hΛ.pullback m) (hΛ.pullback n) h
  exact CanonicalPolarisationBaseChange.locIsoOnBase_of_iso _ eFinal
end MainSolution
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing.CanonicalPolarisationBaseChange"
end
end S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing
end FermatProofs
end
section
attribute [-instance] CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite
attribute [-instance] CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.sizeOf_spec CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4
attribute [-simp] ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian open AlgebraicGeometry.Polarisation hiding locIsoOnBase_iff_nonempty_iso_of_field

theorem GoodReductionJacobian.RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {A AK : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f)
    (fK : AK ⟶ Spec (CommRingCat.of KK)) (LK : RelativeGroupLaw KK fK) (gK : AK ⟶ A) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (hgK_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of KK)) (P Q : SchemeHomOver t' fK),
      (LK.mul t' P Q).1 ≫ gK =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R KK)))
          ⟨P.1 ≫ gK, by rw [Category.assoc, hgK.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gK, by rw [Category.assoc, hgK.w, ← Category.assoc, Q.2]⟩).1)
    {I : Type} (ι : I → (A ⟶ A)) (hι : ∀ b, ι b ≫ f = f) (ιK : I → (AK ⟶ AK)) (hιK : ∀ b, ιK b ≫ fK = fK)
    (hgι : ∀ b, ιK b ≫ gK = gK ≫ ι b) (star : I → I)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝓛K : AK.Modules) (hiso : Nonempty ((Scheme.Modules.pullback gK).obj 𝓛 ≅ 𝓛K))
    (hros : RosatiCompatible fK LK 𝓛K ιK hιK star) :
    RosatiCompatible f L 𝓛 ι hι star := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing.solution
end
