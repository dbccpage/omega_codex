import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverOfOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayDoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactOnAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactDegreeZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.AugmentationInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FibreProductAffineSections
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_box_zigzag_of_d_eq_zero_of_isAffineOpen

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace BoxZigzagExistence

variable {P : Scheme.{u}}

noncomputable abbrev rr {O O' : P.Opens} (h : O ≤ O') : Γ(P, O') →+* Γ(P, O) :=
  (P.presheaf.map (homOfLE h).op).hom

theorem rr_rr {O O' O'' : P.Opens} (h : O ≤ O') (h' : O' ≤ O'') (x : Γ(P, O'')) :
    rr h (rr h' x) = rr (h.trans h') x := by
  change (P.presheaf.map (homOfLE h').op ≫ P.presheaf.map (homOfLE h).op).hom x = _
  rw [← Functor.map_comp]
  rfl

section Main

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  [IsSeparated fX] [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
  (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover) (U : X.Opens)

theorem isSeparated_fst (hP : IsPullback p₁ p₂ fX fY) : IsSeparated p₁ :=
  MorphismProperty.of_isPullback hP.flip (inferInstance : IsSeparated fY)

theorem isAffineOpen_strip (hP : IsPullback p₁ p₂ fX fY) (hU : IsAffineOpen U) {a : ℕ} (σ : 𝒱.Idx a) :
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) := by
  have hV : IsAffineOpen (𝒱.inter σ) := Scheme.OrderedAffineCover.isAffineOpen_inter fY 𝒱 σ
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : IsAffine _ := isAffineOpen_top (Spec (CommRingCat.of k))
  have hsq := Scheme.Hom.isPullback_resLE hP (US := ⊤) (UT := 𝒱.inter σ) (UX := U)
    (by simp) (by simp) (UY := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) rfl
  exact .of_isIso hsq.isoPullback.hom

theorem restrict_inter {R : Type u} [CommRing R] (π : P ⟶ Spec (.of R)) [IsSeparated π]
    {W : P.Opens} (hW : IsAffineOpen W) {b : ℕ} (t : (𝒲.restrict π hW).Idx b) :
    (𝒲.restrict π hW).inter t = 𝒲.inter t ⊓ W := by
  show (⨅ j, 𝒲.U (t.1 j) ⊓ W) = (⨅ j, 𝒲.U (t.1 j)) ⊓ W
  exact le_antisymm (le_inf (iInf_mono fun _ => inf_le_left) ((iInf_le _ 0).trans inf_le_right))
    (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

end Main

end BoxZigzagExistence

open BoxZigzagExistence in
theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
      (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)),
      (∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
        (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
                (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j))) ∧
      (∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
        (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
                ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t)) ∧
      (∀ ρ : 𝒱.Idx (1 + 1),
        ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e (𝒱.face ρ j)) = 0) := by
  classical

  haveI : IsSeparated p₁ := isSeparated_fst fX fY p₁ p₂ hP
  haveI hπ : IsSeparated (p₁ ≫ fX) := inferInstance
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)

  have hF : ∀ {a : ℕ} (σ : 𝒱.Idx a), IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ => isAffineOpen_strip fX fY p₁ p₂ 𝒱 U hP hU σ
  let K : ∀ {a : ℕ} (σ : 𝒱.Idx a), P.OrderedAffineCoverOf (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ => 𝒲.restrict (p₁ ≫ fX) (hF σ)
  have hKi : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      (K σ).inter t = 𝒲.inter t ⊓ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ t => restrict_inter 𝒲 (p₁ ≫ fX) (hF σ) t
  have hBK : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ (K σ).inter t :=
    fun σ t => by rw [hKi, inf_assoc]
  have hKB : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      (K σ).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ :=
    fun σ t => by rw [hKi, inf_assoc]
  have hKW : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b), (K σ).inter t ≤ 𝒲.inter t :=
    fun σ t => (hKB σ t).trans (inf_le_left.trans inf_le_left)

  have step1 : ∀ σ : 𝒱.Idx 0, ∃ g : (K σ).cochain 0,
      (K σ).d (p₁ ≫ fX) 0 g = fun t => rr (hKW σ t) (c t) := by
    intro σ
    have hmem : (fun t => rr (hKW σ t) (c t) : (K σ).cochain 1) ∈
        LinearMap.ker ((K σ).d (p₁ ≫ fX) 1) := by
      rw [LinearMap.mem_ker]
      funext s
      rw [Scheme.OrderedAffineCoverOf.d_apply, Pi.zero_apply]
      have h0' : (∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (OModulePresheaf.unit (p₁ ≫ fX)).res (𝒲.inter_le_inter_face s j) (c (𝒲.face s j))) = 0 := by
        have := congrFun hc s
        rwa [OModulePresheaf.d_apply] at this
      have h0 : (∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          rr (𝒲.inter_le_inter_face s j) (c (𝒲.face s j))) = 0 := h0'
      have h1 := congrArg (rr (hKW σ s)) h0
      rw [map_sum, map_zero] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      rw [map_zsmul]
      congr 1
      change rr _ (rr _ (c _)) = rr _ (rr _ (c _))
      simp only [rr_rr]
      try rfl
    obtain ⟨g, hg⟩ := AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen
      (p₁ ≫ fX) (K σ) (hF σ) 0 hmem
    exact ⟨g, hg⟩
  choose g hg using step1

  let γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ t => rr (hBK σ t) (g σ t)

  have hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      rr (inf_le_left.trans inf_le_left) (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))
              (γ σ (𝒲.face t j)) := by
    intro σ t
    have h1 := congrFun (hg σ) t
    rw [Scheme.OrderedAffineCoverOf.d_apply] at h1
    have h2 := congrArg (rr (hBK σ t)) h1
    rw [map_sum, rr_rr] at h2
    refine Eq.trans h2.symm (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_zsmul]
    congr 1
    change rr _ (rr _ (g σ _)) = rr _ (rr _ (g σ _))
    simp only [rr_rr]
    try rfl

  have step2 : ∀ σ : 𝒱.Idx 1, ∃ eσ : Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ),
      (K σ).aug (p₁ ≫ fX) eσ = fun t => ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        rr ((hKB σ t).trans (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
          ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))) (γ (𝒱.face σ j) t) := by
    intro σ
    set η : (K σ).cochain 0 := fun t => ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        rr ((hKB σ t).trans (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
          ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))) (γ (𝒱.face σ j) t) with hη
    have hmem : η ∈ LinearMap.ker ((K σ).d (p₁ ≫ fX) 0) := by
      rw [LinearMap.mem_ker]
      funext s
      rw [Scheme.OrderedAffineCoverOf.d_apply, Pi.zero_apply]
      have key : ∀ j : Fin (0 + 2),
          ∑ l : Fin (0 + 2), ((-1 : ℤ) ^ (l : ℕ)) •
            rr (((K σ).inter_le_inter_face s l).trans ((hKB σ ((K σ).face s l)).trans
              (inf_le_inf_left (𝒲.inter ((K σ).face s l) ⊓ p₁ ⁻¹ᵁ U)
                ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))))
              (γ (𝒱.face σ j) (𝒲.face s l))
          = rr (hKW σ s) (c s) := by
        intro j
        have hle : (K σ).inter s ≤ 𝒲.inter s ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face σ j) :=
          (hKB σ s).trans (inf_le_inf_left _ ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))
        have h3 := congrArg (rr hle) (hV (𝒱.face σ j) s)
        rw [rr_rr, map_sum] at h3
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h3.symm
        rw [map_zsmul]
        congr 1
        change rr _ (rr _ (g _ _)) = rr _ (rr _ (rr _ (g _ _)))
        simp only [rr_rr]
        try rfl
      calc ∑ l : Fin (0 + 2), ((-1 : ℤ) ^ (l : ℕ)) • rr ((K σ).inter_le_inter_face s l) (η ((K σ).face s l))
          = ∑ l : Fin (0 + 2), ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) • (((-1 : ℤ) ^ (l : ℕ)) •
              rr (((K σ).inter_le_inter_face s l).trans ((hKB σ ((K σ).face s l)).trans
                (inf_le_inf_left (𝒲.inter ((K σ).face s l) ⊓ p₁ ⁻¹ᵁ U)
                  ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))))
                (γ (𝒱.face σ j) (𝒲.face s l))) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hη, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_zsmul, smul_comm]
            congr 2
            change rr _ (rr _ (rr _ (g _ _))) = rr _ (rr _ (g _ _))
            simp only [rr_rr]
            try rfl
        _ = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) • rr (hKW σ s) (c s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.smul_sum, key j]
        _ = 0 := by
            rw [Fin.sum_univ_two]
            simp
    have hrange : η ∈ LinearMap.range ((K σ).aug (p₁ ≫ fX)) := by
      rw [← AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug]
      exact hmem
    obtain ⟨eσ, heσ⟩ := hrange
    exact ⟨eσ, heσ.trans hη⟩
  choose e he using step2

  have hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            rr (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j))) (γ (𝒱.face σ j) t) := by
    intro σ t
    have h1 := congrFun (he σ) t
    rw [Scheme.OrderedAffineCoverOf.aug_apply] at h1
    have h2 := congrArg (rr (hBK σ t)) h1
    change rr _ (rr _ (e σ)) = _ at h2
    rw [rr_rr, map_sum] at h2
    refine Eq.trans h2 (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_zsmul]
    congr 1
    change rr _ (rr _ (rr _ (g _ _))) = rr _ (rr _ (g _ _))
    simp only [rr_rr]
    try rfl
  refine ⟨γ, e, hV, hH, ?_⟩

  intro ρ
  have hbox : ∀ t : 𝒲.Idx 0,
      rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter ρ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter ρ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter ρ)
        (∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          rr (inf_le_inf_left (p₁ ⁻¹ᵁ U)
            ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j))) (e (𝒱.face ρ j)))
        = 0 := by
    intro t
    let G := OModulePresheaf.Leray.pullOpen p₂ fY (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
    have hdd := congrFun (LinearMap.congr_fun (OModulePresheaf.Leray.d_d G 𝒱 0)
      (fun σ => γ σ t : G.cochain 𝒱 0)) ρ
    rw [LinearMap.comp_apply, LinearMap.zero_apply, OModulePresheaf.d_apply] at hdd
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hdd
    rw [map_zsmul, OModulePresheaf.d_apply, rr_rr]
    congr 1
    have hle : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter ρ ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face ρ j) :=
      inf_le_inf_left _ ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j))
    have h5 := congrArg (rr hle) (hH (𝒱.face ρ j) t)
    rw [rr_rr, map_sum] at h5
    rw [map_sum]
    refine h5.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_zsmul, map_zsmul]
    congr 1
  apply AlgebraicGeometry.Scheme.OrderedAffineCoverOf.aug_injective (p₁ ≫ fX) (K ρ)
  rw [map_zero]
  funext t
  rw [Scheme.OrderedAffineCoverOf.aug_apply, Pi.zero_apply]
  change rr ((K ρ).inter_le_base t) _ = 0
  have hfac : rr ((K ρ).inter_le_base t)
      = (rr (hKB ρ t)).comp (rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter ρ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter ρ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter ρ)) := by
    ext x
    exact (rr_rr _ _ x).symm
  rw [hfac, RingHom.comp_apply, hbox t, map_zero]
end S_AlgebraicGeometry_OModulePresheaf_exists_box_zigzag_of_d_eq_zero_of_isAffineOpen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_box_zigzag_of_d_eq_zero_of_isAffineOpen
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
      (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)),
      (∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
        (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
                (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j))) ∧
      (∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
        (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
                ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t)) ∧
      (∀ ρ : 𝒱.Idx (1 + 1),
        ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e (𝒱.face ρ j)) = 0) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_box_zigzag_of_d_eq_zero_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace BoxZigzagSum

section Res
variable {P : Scheme.{u}}

theorem res_res {U V W : P.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(P, U)) :
    (P.presheaf.map (homOfLE h₁).op).hom ((P.presheaf.map (homOfLE h₂).op).hom x)
      = (P.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

end Res

section Cover

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  [IsSeparated fX] [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
  (U : X.Opens) (hU : IsAffineOpen U)

noncomputable def boxCover {n : ℕ} (t : 𝒲.Idx n) : P.OrderedAffineCoverOf (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) where
  ι := 𝒱.ι
  U i := (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) ⊓ p₂ ⁻¹ᵁ 𝒱.U i
  isAffineOpen i := by
    haveI : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip inferInstance
    haveI : IsSeparated (p₁ ≫ fX) := inferInstance
    have h1 : IsAffineOpen (𝒲.inter t) := Scheme.OrderedAffineCover.isAffineOpen_inter (p₁ ≫ fX) 𝒲 t
    have h2 : IsAffineOpen (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) :=
      Scheme.OrderedAffineCover.fiberAffineOpen p₁ fX h1 hU
    exact Scheme.OrderedAffineCover.fiberAffineOpen p₂ fY h2 (𝒱.isAffineOpen i)
  le _ := inf_le_left
  iSup_eq := by
    rw [← inf_iSup_eq, ← Scheme.Hom.preimage_iSup, 𝒱.iSup_eq_top]
    exact le_antisymm inf_le_left (le_inf le_rfl le_top)

variable {fX fY p₁ p₂ 𝒲 𝒱 U}

theorem boxCover_face {n m : ℕ} (t : 𝒲.Idx n) (σ : 𝒱.Idx (m + 1)) (j : Fin (m + 2)) :
    (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).face σ j = 𝒱.face σ j := rfl

theorem inter_le_box {n m : ℕ} (t : 𝒲.Idx n) (s : 𝒱.Idx m) :
    (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter s ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s := by
  refine le_inf (((boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter_le s 0).trans inf_le_left) ?_
  calc (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter s ≤ ⨅ j, p₂ ⁻¹ᵁ 𝒱.U (s.1 j) :=
        le_iInf fun j => ((boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter_le s j).trans inf_le_right
    _ = p₂ ⁻¹ᵁ 𝒱.inter s := (Scheme.OrderedAffineCover.preimage_iInf_fin p₂ _).symm

theorem box_le_inter {n m : ℕ} (t : 𝒲.Idx n) (s : 𝒱.Idx m) :
    𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s ≤ (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter s :=
  le_iInf fun j => le_inf inf_le_left (inf_le_right.trans (p₂.preimage_mono (𝒱.inter_le s j)))

theorem inter_le_inter {n n' m : ℕ} (t : 𝒲.Idx n) (t' : 𝒲.Idx n') (h : 𝒲.inter t ≤ 𝒲.inter t')
    (s : 𝒱.Idx m) :
    (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter s ≤ (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t').inter s :=
  le_iInf fun j => ((boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter_le s j).trans
    (inf_le_inf_right _ (inf_le_inf_right _ h))

end Cover

end BoxZigzagSum

open BoxZigzagSum in
theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t))
    (he : ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j))) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (𝒲.inter_le_inter_face t j))).op).hom (β (𝒲.face t j)) := by
  classical
  obtain ⟨g, hg⟩ := he
  haveI : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip inferInstance
  haveI : IsSeparated (p₁ ≫ fX) := inferInstance
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)

  let f : ∀ t : 𝒲.Idx 0, (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).cochain 0 := fun t s =>
    (P.presheaf.map (homOfLE (inter_le_box hP hU t s)).op).hom
      (γ s t - (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter s) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s)).op).hom (g s))

  have hf : ∀ t : 𝒲.Idx 0, (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).d (p₁ ≫ fX) 0 (f t) = 0 := by
    intro t
    funext σ
    rw [Scheme.OrderedAffineCoverOf.d_apply]
    have h1 := congrArg (fun x => (P.presheaf.map (homOfLE
      (inter_le_box hP hU t σ)).op).hom x) (hH σ t)
    have h2 := congrArg (fun x => (P.presheaf.map (homOfLE
      ((inter_le_box hP hU t σ).trans (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right))).op).hom x) (hg σ)
    simp only [map_sum, map_zsmul, map_sub, res_res, f] at h1 h2 ⊢
    rw [Fin.sum_univ_two] at h1 h2 ⊢
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h1 h2 ⊢
    dsimp only [boxCover_face] at h1 h2 ⊢
    show _ = (0 : Γ(P, _))
    linear_combination h2 - h1

  have hglue : ∀ t : 𝒲.Idx 0, ∃ w : Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).aug (p₁ ≫ fX) w = f t := by
    intro t
    have hmem : f t ∈ LinearMap.range ((boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).aug (p₁ ≫ fX)) := by
      rw [← Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug]
      exact LinearMap.mem_ker.mpr (hf t)
    exact LinearMap.mem_range.mp hmem
  choose β hβ using hglue
  have hβ' : ∀ (t : 𝒲.Idx 0) (s : 𝒱.Idx 0) {O : P.Opens}
      (h : O ≤ (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t).inter s)
      (h₁ : O ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) (h₂ : O ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s)
      (h₃ : O ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s),
      (P.presheaf.map (homOfLE h₁).op).hom (β t)
        = (P.presheaf.map (homOfLE h₂).op).hom (γ s t) - (P.presheaf.map (homOfLE h₃).op).hom (g s) := by
    intro t s O h h₁ h₂ h₃
    have := congrArg (fun x => (P.presheaf.map (homOfLE h).op).hom x) (congrFun (hβ t) s)
    simp only [Scheme.OrderedAffineCoverOf.aug_apply, map_sub, res_res, f] at this
    exact this
  refine ⟨β, fun t => ?_⟩
  apply Scheme.OrderedAffineCoverOf.aug_injective (p₁ ≫ fX) (boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t)
  funext s
  simp only [Scheme.OrderedAffineCoverOf.aug_apply, map_sum, map_zsmul, res_res]
  have h3 := congrArg (fun x => (P.presheaf.map (homOfLE (inter_le_box hP hU t s)).op).hom x) (hV s t)
  simp only [map_sum, map_zsmul, res_res] at h3
  rw [Fin.sum_univ_two] at h3 ⊢
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h3 ⊢
  have l0 := inter_le_inter hP hU t (𝒲.face t 0) (𝒲.inter_le_inter_face t 0) s
  have l1 := inter_le_inter hP hU t (𝒲.face t 1) (𝒲.inter_le_inter_face t 1) s
  rw [hβ' (𝒲.face t 0) s l0 _ (l0.trans (inter_le_box hP hU _ s))
      ((inter_le_box hP hU t s).trans (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter s) inf_le_right)),
    hβ' (𝒲.face t 1) s l1 _ (l1.trans (inter_le_box hP hU _ s))
      ((inter_le_box hP hU t s).trans (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter s) inf_le_right))]
  linear_combination h3
end S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t))
    (he : ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j))) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (𝒲.inter_le_inter_face t j))).op).hom (β (𝒲.face t j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace StripUniqueness

variable {P : Scheme.{u}}

noncomputable abbrev rr {O O' : P.Opens} (h : O ≤ O') : Γ(P, O') →+* Γ(P, O) :=
  (P.presheaf.map (homOfLE h).op).hom

theorem rr_rr {O O' O'' : P.Opens} (h : O ≤ O') (h' : O' ≤ O'') (x : Γ(P, O'')) :
    rr h (rr h' x) = rr (h.trans h') x := by
  change (P.presheaf.map (homOfLE h').op ≫ P.presheaf.map (homOfLE h).op).hom x = _
  rw [← Functor.map_comp]
  rfl

section Main

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  [IsSeparated fX] [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
  (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover) (U : X.Opens)

theorem isSeparated_fst (hP : IsPullback p₁ p₂ fX fY) : IsSeparated p₁ :=
  MorphismProperty.of_isPullback hP.flip (inferInstance : IsSeparated fY)

theorem isAffineOpen_strip (hP : IsPullback p₁ p₂ fX fY) (hU : IsAffineOpen U) {a : ℕ} (σ : 𝒱.Idx a) :
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) := by
  have hV : IsAffineOpen (𝒱.inter σ) := Scheme.OrderedAffineCover.isAffineOpen_inter fY 𝒱 σ
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : IsAffine _ := isAffineOpen_top (Spec (CommRingCat.of k))
  have hsq := Scheme.Hom.isPullback_resLE hP (US := ⊤) (UT := 𝒱.inter σ) (UX := U)
    (by simp) (by simp) (UY := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) rfl
  exact .of_isIso hsq.isoPullback.hom

theorem restrict_inter {R : Type u} [CommRing R] (π : P ⟶ Spec (.of R)) [IsSeparated π]
    {W : P.Opens} (hW : IsAffineOpen W) {b : ℕ} (t : (𝒲.restrict π hW).Idx b) :
    (𝒲.restrict π hW).inter t = 𝒲.inter t ⊓ W := by
  show (⨅ j, 𝒲.U (t.1 j) ⊓ W) = (⨅ j, 𝒲.U (t.1 j)) ⊓ W
  exact le_antisymm (le_inf (iInf_mono fun _ => inf_le_left) ((iInf_le _ 0).trans inf_le_right))
    (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

end Main

end StripUniqueness

open StripUniqueness in
theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t))
    (U' : X.Opens) (hU' : IsAffineOpen U') (hle : U' ≤ U)
    (γ' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e' : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U') (𝒲.inter_le_inter_face t j)))).op).hom (γ' σ (𝒲.face t j)))
    (hH' : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e' σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U')
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ' (𝒱.face σ j) t)) :
    ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ) - e' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U')
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)) := by
  classical
  haveI : IsSeparated p₁ := isSeparated_fst fX fY p₁ p₂ hP
  haveI hπ : IsSeparated (p₁ ≫ fX) := inferInstance
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)

  have hF : ∀ {a : ℕ} (σ : 𝒱.Idx a), IsAffineOpen (p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ => isAffineOpen_strip fX fY p₁ p₂ 𝒱 U' hP hU' σ
  let K : ∀ {a : ℕ} (σ : 𝒱.Idx a), P.OrderedAffineCoverOf (p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ => 𝒲.restrict (p₁ ≫ fX) (hF σ)
  have hKi : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      (K σ).inter t = 𝒲.inter t ⊓ (p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) :=
    fun σ t => restrict_inter 𝒲 (p₁ ≫ fX) (hF σ) t
  have hKB' : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      (K σ).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ :=
    fun σ t => by rw [hKi, inf_assoc]
  have hB'K : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ (K σ).inter t :=
    fun σ t => by rw [hKi, inf_assoc]
  have hB'B : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ :=
    fun σ t => inf_le_inf_right _ (inf_le_inf_left _ ((Opens.map p₁.base).monotone hle))
  have hKB : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b),
      (K σ).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ :=
    fun σ t => (hKB' σ t).trans (hB'B σ t)
  have hKW : ∀ {a b : ℕ} (σ : 𝒱.Idx a) (t : 𝒲.Idx b), (K σ).inter t ≤ 𝒲.inter t :=
    fun σ t => (hKB' σ t).trans (inf_le_left.trans inf_le_left)

  have step1 : ∀ i : 𝒱.Idx 0, ∃ gi : Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      (K i).aug (p₁ ≫ fX) gi = fun t => rr (hKB i t) (γ i t) - rr (hKB' i t) (γ' i t) := by
    intro i
    set δ : (K i).cochain 0 := fun t => rr (hKB i t) (γ i t) - rr (hKB' i t) (γ' i t) with hδ
    have hmem : δ ∈ LinearMap.ker ((K i).d (p₁ ≫ fX) 0) := by
      rw [LinearMap.mem_ker]
      funext s
      rw [Scheme.OrderedAffineCoverOf.d_apply, Pi.zero_apply]
      have h1 := congrArg (rr (hKB i s)) (hV i s)
      have h1' := congrArg (rr (hKB' i s)) (hV' i s)
      rw [rr_rr, map_sum] at h1 h1'
      have h2 : rr ((hKB i s).trans (inf_le_left.trans inf_le_left)) (c s)
          = rr ((hKB' i s).trans (inf_le_left.trans inf_le_left)) (c s) := rfl
      calc ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) • rr ((K i).inter_le_inter_face s j) (δ ((K i).face s j))
          = ∑ j : Fin (0 + 2), rr (hKB i s) (((-1 : ℤ) ^ (j : ℕ)) •
              rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter i) (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face s j)))
                (γ i (𝒲.face s j)))
            - ∑ j : Fin (0 + 2), rr (hKB' i s) (((-1 : ℤ) ^ (j : ℕ)) •
              rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter i) (inf_le_inf_right (p₁ ⁻¹ᵁ U') (𝒲.inter_le_inter_face s j)))
                (γ' i (𝒲.face s j))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hδ, map_sub, smul_sub, map_zsmul, map_zsmul]
            congr 2
            · change rr _ (rr _ (γ _ _)) = rr _ (rr _ (γ _ _))
              simp only [rr_rr]
              try rfl
            · change rr _ (rr _ (γ' _ _)) = rr _ (rr _ (γ' _ _))
              simp only [rr_rr]
              try rfl
        _ = 0 := by rw [← h1, ← h1', h2, sub_self]
    have hrange : δ ∈ LinearMap.range ((K i).aug (p₁ ≫ fX)) := by
      rw [← AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug]
      exact hmem
    obtain ⟨gi, hgi⟩ := hrange
    exact ⟨gi, hgi.trans hδ⟩
  choose g hg using step1
  refine ⟨g, fun σ => ?_⟩

  apply AlgebraicGeometry.Scheme.OrderedAffineCoverOf.aug_injective (p₁ ≫ fX) (K σ)
  funext t
  rw [Scheme.OrderedAffineCoverOf.aug_apply, Scheme.OrderedAffineCoverOf.aug_apply, map_sub, map_sum]
  change rr _ (rr _ (e σ)) - rr _ (e' σ) = ∑ j : Fin (0 + 2), rr _ (((-1 : ℤ) ^ (j : ℕ)) • rr _ (g (𝒱.face σ j)))
  have hHt := congrArg (rr (hKB σ t)) (hH σ t)
  have hHt' := congrArg (rr (hKB' σ t)) (hH' σ t)
  rw [rr_rr, map_sum] at hHt hHt'
  rw [rr_rr, hHt, hHt', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
  congr 1
  have hKK : (K σ).inter t ≤ (K (𝒱.face σ j)).inter t := by
    rw [hKi, hKi]
    exact inf_le_inf_left _ (inf_le_inf_left _ ((Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))
  have h3 := congrArg (rr hKK) (congrFun (hg (𝒱.face σ j)) t)
  rw [Scheme.OrderedAffineCoverOf.aug_apply] at h3
  change rr hKK (rr _ (g _)) = rr hKK (rr _ (γ _ _) - rr _ (γ' _ _)) at h3
  rw [rr_rr, map_sub, rr_rr, rr_rr] at h3
  change rr _ (rr _ (γ _ _)) - rr _ (rr _ (γ' _ _)) = rr _ (rr _ (g _))
  rw [rr_rr, rr_rr, rr_rr]
  exact h3.symm
end S_AlgebraicGeometry_OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ (𝒱.face σ j) t))
    (U' : X.Opens) (hU' : IsAffineOpen U') (hle : U' ≤ U)
    (γ' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e' : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U') (𝒲.inter_le_inter_face t j)))).op).hom (γ' σ (𝒲.face t j)))
    (hH' : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e' σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U')
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (γ' (𝒱.face σ j) t)) :
    ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ) - e' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U')
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace G3Body

variable {Y P : Scheme.{u}}

theorem res_res {U V W : Y.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(Y, U)) :
    (Y.presheaf.map (homOfLE h₁).op).hom ((Y.presheaf.map (homOfLE h₂).op).hom x)
      = (Y.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

theorem res_appLE (f : Y ⟶ P) {U : P.Opens} {V W : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (h : W ≤ V) (y : Γ(P, U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((f.appLE U V e).hom y) = (f.appLE U W (h.trans e)).hom y := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem appLE_res (f : Y ⟶ P) {U U' : P.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (h : U ≤ U') (y : Γ(P, U')) :
    (f.appLE U V e).hom ((P.presheaf.map (homOfLE h).op).hom y)
      = (f.appLE U' V (e.trans (f.preimage_mono h))).hom y := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem app_eq_appLE' (f : Y ⟶ P) (U : P.Opens) (y : Γ(P, U)) :
    (f.app U).hom y = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom y := by
  rw [Scheme.Hom.app_eq_appLE]

theorem res_app_eq_appLE (f : Y ⟶ P) (U : P.Opens) {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ U) (y : Γ(P, U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((f.app U).hom y) = (f.appLE U W h).hom y := by
  rw [app_eq_appLE', res_appLE]

end G3Body

open G3Body in
theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    (x₀ : Spec (CommRingCat.of k) ⟶ X)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.comap iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.comap iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE (𝒲.comap_inter_le iY s)).op).hom ((iY.app (𝒲.inter s)).hom (c s)))
    (U : X.Opens) (hU₀ : x₀ ⁻¹ᵁ U = ⊤)
    (γ : ∀ (σ : (𝒲.comap iY).Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
    (e : ∀ σ : (𝒲.comap iY).Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
    (hV : ∀ (σ : (𝒲.comap iY).Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : (𝒲.comap iY).Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone ((𝒲.comap iY).inter_le_inter_face σ j)))).op).hom (γ ((𝒲.comap iY).face σ j) t)) :
    ∃ g : ∀ i : (𝒲.comap iY).Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter i)),
      ∀ σ : (𝒲.comap iY).Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone ((𝒲.comap iY).inter_le_inter_face σ j))))).op).hom (g ((𝒲.comap iY).face σ j)) := by
  classical
  obtain ⟨b, hb⟩ := hcY
  have hpre2 : ∀ W : Y.Opens, iY ⁻¹ᵁ (p₂ ⁻¹ᵁ W) = W := fun W => by
    rw [← Scheme.Hom.comp_preimage, hiY₂]; rfl
  have hpre1 : iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hiY₁, Scheme.Hom.comp_preimage, hU₀]; rfl

  have L1 : ∀ {n : ℕ} (s : 𝒲.Idx n),
      iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter s) ≤ (𝒲.comap iY).inter s := fun s =>
    (iY.preimage_mono inf_le_right).trans (hpre2 _).le
  have LV : ∀ {n : ℕ} (s : 𝒲.Idx n), (𝒲.comap iY).inter s ≤ iY ⁻¹ᵁ 𝒲.inter s := fun s =>
    𝒲.comap_inter_le iY s

  have L2 : ∀ {n n' m : ℕ} (s : 𝒲.Idx n) (s' : 𝒲.Idx n') (t : 𝒲.Idx m),
      (𝒲.comap iY).inter s ≤ (𝒲.comap iY).inter s' →
      (𝒲.comap iY).inter s ≤ (𝒲.comap iY).inter t →
      iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter s)
        ≤ iY ⁻¹ᵁ (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter s') :=
    fun s s' t h1 h2 => by
      change iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U) ⊓ iY ⁻¹ᵁ (p₂ ⁻¹ᵁ (𝒲.comap iY).inter s)
          ≤ iY ⁻¹ᵁ 𝒲.inter t ⊓ iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U) ⊓ iY ⁻¹ᵁ (p₂ ⁻¹ᵁ (𝒲.comap iY).inter s')
      exact le_inf (le_inf ((L1 s).trans (h2.trans (LV t))) inf_le_left)
        (inf_le_right.trans (iY.preimage_mono (p₂.preimage_mono h1)))
  refine ⟨fun i => (iY.appLE _ _ (L2 i i i le_rfl le_rfl)).hom (γ i i)
      - (Y.presheaf.map (homOfLE (L1 i)).op).hom (b i), fun σ => ?_⟩
  have hσ₀ : (𝒲.comap iY).inter σ ≤ (𝒲.comap iY).inter (𝒲.face σ 0) :=
    (𝒲.comap iY).inter_le_inter_face σ 0
  have hσ₁ : (𝒲.comap iY).inter σ ≤ (𝒲.comap iY).inter (𝒲.face σ 1) :=
    (𝒲.comap iY).inter_le_inter_face σ 1

  have hE := congrArg
    (fun x => (iY.appLE _ (iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
      (L2 σ σ (𝒲.face σ 1) le_rfl hσ₁)).hom x) (hH σ (𝒲.face σ 1))
  simp only [map_sum, map_zsmul, appLE_res] at hE
  rw [Fin.sum_univ_two] at hE
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at hE

  have hC := congrArg
    (fun x => (iY.appLE _ (iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
      (L2 σ (𝒲.face σ 0) σ hσ₀ le_rfl)).hom x) (hV (𝒲.face σ 0) σ)
  simp only [map_sum, map_zsmul, appLE_res] at hC
  rw [Fin.sum_univ_two] at hC
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at hC

  have hD0 : ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (Y.presheaf.map (homOfLE ((𝒲.comap iY).inter_le_inter_face σ j)).op).hom
        (b ((𝒲.comap iY).face σ j))
      = (Y.presheaf.map (homOfLE (𝒲.comap_inter_le iY σ)).op).hom ((iY.app (𝒲.inter σ)).hom (c σ)) := by
    have := congrFun hb σ
    rw [OModulePresheaf.d_apply] at this
    exact this
  have hD := congrArg (fun x => (Y.presheaf.map (homOfLE (L1 σ)).op).hom x) hD0
  simp only [map_sum, map_zsmul, res_res, res_app_eq_appLE, res_appLE] at hD
  rw [Fin.sum_univ_two] at hD
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at hD

  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, map_sub,
    res_appLE, res_res, app_eq_appLE']
  dsimp only [Scheme.OrderedAffineCover.comap_face] at hE hC hD ⊢
  linear_combination hE + hC + hD
end S_AlgebraicGeometry_OModulePresheaf_exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    (x₀ : Spec (CommRingCat.of k) ⟶ X)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.comap iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.comap iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE (𝒲.comap_inter_le iY s)).op).hom ((iY.app (𝒲.inter s)).hom (c s)))
    (U : X.Opens) (hU₀ : x₀ ⁻¹ᵁ U = ⊤)
    (γ : ∀ (σ : (𝒲.comap iY).Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
    (e : ∀ σ : (𝒲.comap iY).Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ))
    (hV : ∀ (σ : (𝒲.comap iY).Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (𝒲.inter_le_inter_face t j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : (𝒲.comap iY).Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone ((𝒲.comap iY).inter_le_inter_face σ j)))).op).hom (γ ((𝒲.comap iY).face σ j) t)) :
    ∃ g : ∀ i : (𝒲.comap iY).Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter i)),
      ∀ σ : (𝒲.comap iY).Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.comap iY).inter σ)).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone ((𝒲.comap iY).inter_le_inter_face σ j))))).op).hom (g ((𝒲.comap iY).face σ j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_eq_appLE_of_forall_map_eq_of_bijective

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AffineFamilyConstant

variable {P : Scheme.{u}}

noncomputable abbrev rr {O O' : P.Opens} (h : O ≤ O') : Γ(P, O') →+* Γ(P, O) :=
  (P.presheaf.map (homOfLE h).op).hom

theorem rr_rr {O O' O'' : P.Opens} (h : O ≤ O') (h' : O' ≤ O'') (x : Γ(P, O'')) :
    rr h (rr h' x) = rr (h.trans h') x := by
  change (P.presheaf.map (homOfLE h').op ≫ P.presheaf.map (homOfLE h).op).hom x = _
  rw [← Functor.map_comp]
  rfl

theorem restrict_inter (𝒲 : P.OrderedAffineCover) {R : Type u} [CommRing R] (π : P ⟶ Spec (.of R))
    [IsSeparated π] {W : P.Opens} (hW : IsAffineOpen W) {b : ℕ} (t : (𝒲.restrict π hW).Idx b) :
    (𝒲.restrict π hW).inter t = 𝒲.inter t ⊓ W := by
  show (⨅ j, 𝒲.U (t.1 j) ⊓ W) = (⨅ j, 𝒲.U (t.1 j)) ⊓ W
  exact le_antisymm (le_inf (iInf_mono fun _ => inf_le_left) ((iInf_le _ 0).trans inf_le_right))
    (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

end AffineFamilyConstant

open AffineFamilyConstant in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    [QuasiCompact fX] [IsSeparated fX]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ fX.appTop).hom)
    (a : ∀ U : X.affineOpens, Γ(X, U.1))
    (ha : ∀ (U U' : X.affineOpens) (h : U'.1 ≤ U.1),
      (X.presheaf.map (homOfLE h).op).hom (a U) = a U') :
    ∃ c : R, ∀ U : X.affineOpens,
      a U = (fX.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  obtain ⟨𝒳⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace X
  letI := Scheme.OrderedAffineCoverOf.moduleSections fX

  have hKaff : ∀ {b : ℕ} (t : 𝒳.Idx b), IsAffineOpen (𝒳.toCoverOf.inter t) :=
    fun t => Scheme.OrderedAffineCover.isAffineOpen_inter fX 𝒳 t
  let A : ∀ {b : ℕ}, 𝒳.Idx b → X.affineOpens := fun t => ⟨𝒳.toCoverOf.inter t, hKaff t⟩
  have hRaff : ∀ (U : X.affineOpens) {b : ℕ} (t : (𝒳.restrict fX U.2).Idx b),
      IsAffineOpen ((𝒳.restrict fX U.2).inter t) := by
    intro U b t
    rw [restrict_inter]
    exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated fX
      (Scheme.OrderedAffineCover.isAffineOpen_inter fX 𝒳 t) U.2
  let A' : ∀ (U : X.affineOpens) {b : ℕ}, (𝒳.restrict fX U.2).Idx b → X.affineOpens :=
    fun U {b} t => ⟨(𝒳.restrict fX U.2).inter t, hRaff U t⟩

  have hmem : (fun t => a (A t) : 𝒳.toCoverOf.cochain 0) ∈ LinearMap.ker (𝒳.toCoverOf.d fX 0) := by
    rw [LinearMap.mem_ker]
    funext s
    rw [Scheme.OrderedAffineCoverOf.d_apply, Pi.zero_apply]
    have hj : ∀ j : Fin (0 + 2),
        rr (𝒳.toCoverOf.inter_le_inter_face s j) (a (A (𝒳.toCoverOf.face s j))) = a (A s) :=
      fun j => ha (A (𝒳.toCoverOf.face s j)) (A s) (𝒳.toCoverOf.inter_le_inter_face s j)
    calc ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          rr (𝒳.toCoverOf.inter_le_inter_face s j) (a (A (𝒳.toCoverOf.face s j)))
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) • a (A s) := Finset.sum_congr rfl fun j _ => by rw [hj]
      _ = 0 := by rw [Fin.sum_univ_two]; simp
  have hrange : (fun t => a (A t) : 𝒳.toCoverOf.cochain 0) ∈ LinearMap.range (𝒳.toCoverOf.aug fX) := by
    rw [← AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug]
    exact hmem
  obtain ⟨sec, hsec⟩ := hrange

  obtain ⟨c, hc⟩ := hX.2 sec
  refine ⟨c, fun U => ?_⟩
  have hsU : (fX.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
      = rr (le_top : U.1 ≤ ⊤) sec := by
    rw [← hc]
    rfl
  rw [hsU]

  apply AlgebraicGeometry.Scheme.OrderedAffineCoverOf.aug_injective fX (𝒳.restrict fX U.2)
  funext t
  rw [Scheme.OrderedAffineCoverOf.aug_apply, Scheme.OrderedAffineCoverOf.aug_apply]
  change rr _ (a U) = rr _ (rr _ sec)
  have hle1 : (𝒳.restrict fX U.2).inter t ≤ 𝒳.toCoverOf.inter t := by
    rw [restrict_inter]; exact inf_le_left
  have h1 : rr ((𝒳.restrict fX U.2).inter_le_base t) (a U) = a (A' U t) := ha U (A' U t) _
  have h2 : rr hle1 (a (A t)) = a (A' U t) := ha (A t) (A' U t) hle1
  have h3 : rr (𝒳.toCoverOf.inter_le_base t) sec = a (A t) := congrFun hsec t
  rw [h1, rr_rr, ← h2, ← h3, rr_rr]
end S_AlgebraicGeometry_Scheme_exists_forall_eq_appLE_of_forall_map_eq_of_bijective
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_forall_eq_appLE_of_forall_map_eq_of_bijective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    [QuasiCompact fX] [IsSeparated fX]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ fX.appTop).hom)
    (a : ∀ U : X.affineOpens, Γ(X, U.1))
    (ha : ∀ (U U' : X.affineOpens) (h : U'.1 ≤ U.1),
      (X.presheaf.map (homOfLE h).op).hom (a U) = a U') :
    ∃ c : R, ∀ U : X.affineOpens,
      a U = (fX.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_eq_appLE_of_forall_map_eq_of_bijective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct

universe u

namespace G5Body

section Alg

variable {k : Type u} [Field k]
  {C0 C1 C2 : Type u} [AddCommGroup C0] [Module k C0] [AddCommGroup C1] [Module k C1]
  [AddCommGroup C2] [Module k C2]
  (d0 : C0 →ₗ[k] C1) (d1 : C1 →ₗ[k] C2)

abbrev ZZ : Submodule k C1 := LinearMap.ker d1

abbrev BB : Submodule k (ZZ d1) := (LinearMap.range d0).comap (ZZ d1).subtype

abbrev HH : Type u := ZZ d1 ⧸ BB d0 d1

theorem exists_r : ∃ r : C1 →ₗ[k] HH d0 d1, r ∘ₗ (ZZ d1).subtype = (BB d0 d1).mkQ :=
  LinearMap.exists_extend _

variable (r : C1 →ₗ[k] HH d0 d1) (hr : r ∘ₗ (ZZ d1).subtype = (BB d0 d1).mkQ)
  (hdd : d1 ∘ₗ d0 = 0)
include hr in
theorem r_apply_of_mem (z : C1) (hz : z ∈ ZZ d1) : r z = (BB d0 d1).mkQ ⟨z, hz⟩ := by
  have := LinearMap.congr_fun hr ⟨z, hz⟩
  simpa using this

include hr hdd in
theorem r_comp_d0 : r ∘ₗ d0 = 0 := by
  ext c
  have hz : d0 c ∈ ZZ d1 := by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hdd, LinearMap.zero_apply]
  rw [LinearMap.comp_apply, LinearMap.zero_apply, r_apply_of_mem d0 d1 r hr _ hz,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨c, rfl⟩

variable (A : Type u) [AddCommGroup A] [Module k A]

abbrev cl : A ⊗[k] C1 →ₗ[k] A ⊗[k] HH d0 d1 := LinearMap.lTensor A r

include hr hdd in
theorem cl_lTensor_d0 (w : A ⊗[k] C0) : cl d0 d1 r A (LinearMap.lTensor A d0 w) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, r_comp_d0 d0 d1 r hr hdd,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

def d0' : C0 →ₗ[k] BB d0 d1 :=
  LinearMap.codRestrict (BB d0 d1)
    (LinearMap.codRestrict (ZZ d1) d0 (fun c => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hdd, LinearMap.zero_apply]))
    (fun c => ⟨c, rfl⟩)

theorem d0'_surjective : Function.Surjective (d0' d0 d1 hdd) := by
  rintro ⟨⟨z, hz⟩, ⟨c, hc⟩⟩
  exact ⟨c, Subtype.ext (Subtype.ext hc)⟩

theorem subtype_comp_subtype_comp_d0' :
    (ZZ d1).subtype ∘ₗ (BB d0 d1).subtype ∘ₗ d0' d0 d1 hdd = d0 := by
  ext c; rfl

include hr hdd in

theorem exists_of_cl_eq_zero (z : A ⊗[k] C1) (hz : LinearMap.lTensor A d1 z = 0)
    (hcl : cl d0 d1 r A z = 0) : ∃ w : A ⊗[k] C0, LinearMap.lTensor A d0 w = z := by

  have hex1 : Function.Exact (LinearMap.lTensor A (ZZ d1).subtype) (LinearMap.lTensor A d1) :=
    Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map d1)
  obtain ⟨ζ, rfl⟩ := (hex1 z).mp hz

  have hq : LinearMap.lTensor A (BB d0 d1).mkQ ζ = 0 := by
    rw [← hr, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact hcl
  have hex2 : Function.Exact (LinearMap.lTensor A (BB d0 d1).subtype)
      (LinearMap.lTensor A (BB d0 d1).mkQ) :=
    lTensor_exact A (LinearMap.exact_subtype_mkQ (BB d0 d1)) (Submodule.mkQ_surjective _)
  obtain ⟨β, rfl⟩ := (hex2 ζ).mp hq

  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective A (d0'_surjective d0 d1 hdd) β
  refine ⟨w, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp, LinearMap.comp_assoc, subtype_comp_subtype_comp_d0']

include hr in

theorem cl_tmul_of_mem (a : A) (z : C1) (hz : z ∈ ZZ d1) :
    cl d0 d1 r A (a ⊗ₜ[k] z) = a ⊗ₜ[k] (BB d0 d1).mkQ ⟨z, hz⟩ := by
  rw [LinearMap.lTensor_tmul, r_apply_of_mem d0 d1 r hr z hz]

theorem map_cl {A' : Type u} [AddCommGroup A'] [Module k A'] (φ : A →ₗ[k] A') (x : A ⊗[k] C1) :
    TensorProduct.map φ LinearMap.id (cl d0 d1 r A x) = cl d0 d1 r A' (TensorProduct.map φ LinearMap.id x) := by
  simp only [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
    LinearMap.comp_id]

end Alg

end G5Body

namespace G5Body

section Coord

variable {k : Type u} [Field k] {H : Type u} [AddCommGroup H] [Module k H]
  {Λ : Type u} (bH : Module.Basis Λ k H)

noncomputable def coord (A : Type u) [AddCommGroup A] [Module k A] : A ⊗[k] H ≃ₗ[k] (Λ →₀ A) := by
  classical
  exact (LinearEquiv.lTensor A bH.repr).trans (TensorProduct.finsuppScalarRight k k A Λ)

theorem coord_tmul (A : Type u) [AddCommGroup A] [Module k A] (a : A) (h : H) (l : Λ) :
    coord bH A (a ⊗ₜ[k] h) l = bH.repr h l • a := by
  classical
  simp only [coord, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_apply]
  rw [Finsupp.sum, Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [Finsupp.single_apply, if_neg hb]
  · intro hl; simp [Finsupp.notMem_support_iff.mp hl]

theorem coord_map {A A' : Type u} [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    (φ : A →ₗ[k] A') (x : A ⊗[k] H) (l : Λ) :
    coord bH A' (TensorProduct.map φ LinearMap.id x) l = φ (coord bH A x l) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a h => rw [TensorProduct.map_tmul, LinearMap.id_apply, coord_tmul, coord_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]

end Coord

end G5Body

namespace G5Body

section Generic

variable {P X : Scheme.{u}} (p₁ : P ⟶ X)

theorem res_res {U V W : P.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(P, U)) :
    (P.presheaf.map (homOfLE h₁).op).hom ((P.presheaf.map (homOfLE h₂).op).hom x)
      = (P.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

theorem res_self {U : P.Opens} (h : U ≤ U) (x : Γ(P, U)) :
    (P.presheaf.map (homOfLE h).op).hom x = x := by
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op U)), P.presheaf.map_id]; rfl

theorem res_any {U W : P.Opens} (i : op U ⟶ op W) (h : W ≤ U) (x : Γ(P, U)) :
    (P.presheaf.map i).hom x = (P.presheaf.map (homOfLE h).op).hom x := by
  rw [Subsingleton.elim i (homOfLE h).op]

theorem res_appLE {U : X.Opens} {V W : P.Opens} (e : V ≤ p₁ ⁻¹ᵁ U)
    (h : W ≤ V) (y : Γ(X, U)) :
    (P.presheaf.map (homOfLE h).op).hom ((p₁.appLE U V e).hom y) = (p₁.appLE U W (h.trans e)).hom y := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem appLE_res {U U' : X.Opens} {V : P.Opens} (e : V ≤ p₁ ⁻¹ᵁ U)
    (h : U ≤ U') (y : Γ(X, U')) :
    (p₁.appLE U V e).hom ((X.presheaf.map (homOfLE h).op).hom y)
      = (p₁.appLE U' V (e.trans (p₁.preimage_mono h))).hom y := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem appLE_of_eq_id (f : X ⟶ X) (hf : f = 𝟙 X) {U V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (h : V ≤ U) (y : Γ(X, U)) :
    (f.appLE U V e).hom y = (X.presheaf.map (homOfLE h).op).hom y := by
  subst hf
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change (X.presheaf.map (homOfLE e).op).hom ((𝟙 Γ(X, U) : Γ(X, U) ⟶ Γ(X, U)).hom y) = _
  rw [CommRingCat.id_apply]
  exact res_any _ h y

theorem appLE_top_congr {S : Scheme.{u}} (g g' : P ⟶ S) (hg : g = g') (W : P.Opens) (y : Γ(S, ⊤)) :
    (g.appLE ⊤ W le_top).hom y = (g'.appLE ⊤ W le_top).hom y := by
  subst hg; rfl

end Generic

section Strip

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y)

noncomputable def strip (hw : p₁ ≫ fX = p₂ ≫ fY) (U : X.Opens) : OModulePresheaf fY where
  obj V := Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V)
  addCommGroup _ := inferInstance
  module V := (Scheme.TwoAffineOpenCover.algebraOfHom (p₁ ≫ fX) (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V)).toModule
  moduleSections V := Module.compHom _ (p₂.appLE V (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_right).hom
  isScalarTower V := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom fY V
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (p₁ ≫ fX) (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V)
    letI : Module Γ(Y, V) Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) :=
      Module.compHom _ (p₂.appLE V (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_right).hom
    refine ⟨fun r a x => ?_⟩
    show (p₂.appLE V _ inf_le_right).hom
          ((fY.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) * a) * x
      = ((p₁ ≫ fX).appLE ⊤ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r)
          * ((p₂.appLE V _ inf_le_right).hom a * x)
    rw [map_mul, ← mul_assoc]
    congr 2
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      appLE_top_congr (p₂ ≫ fY) (p₁ ≫ fX) hw.symm]
  res h := (OModulePresheaf.unit (p₁ ≫ fX)).res (inf_le_inf_left _ (p₂.preimage_mono h))
  res_smul {V V'} h a x := by
    show (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U) (p₂.preimage_mono h))).op).hom
          ((p₂.appLE V' _ inf_le_right).hom a * x)
      = (p₂.appLE V _ inf_le_right).hom ((Y.presheaf.map (homOfLE h).op).hom a)
          * (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U) (p₂.preimage_mono h))).op).hom x
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := Y.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  res_refl V := (OModulePresheaf.unit (p₁ ≫ fX)).res_refl _
  res_comp h h' := (OModulePresheaf.unit (p₁ ≫ fX)).res_comp _ _

variable (hw : p₁ ≫ fX = p₂ ≫ fY)

theorem strip_obj (U : X.Opens) (V : Y.Opens) :
    (strip fX fY p₁ p₂ hw U).obj V = Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) := rfl

theorem strip_res_apply (U : X.Opens) {V V' : Y.Opens} (h : V ≤ V') (x : Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V')) :
    (strip fX fY p₁ p₂ hw U).res h (show (strip fX fY p₁ p₂ hw U).obj V' from x)
      = (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U) (p₂.preimage_mono h))).op).hom x := rfl

end Strip

end G5Body

namespace G5Body

section Phi

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (𝒱 : Y.OrderedAffineCover)

noncomputable def Φσ (U : X.affineOpens) {n : ℕ} (σ : 𝒱.Idx n) :
    (OModulePresheaf.unit fX).obj U.1 ⊗[k] (OModulePresheaf.unit fY).obj (𝒱.inter σ)
      ≃ₗ[k] (strip fX fY p₁ p₂ hP.w U.1).obj (𝒱.inter σ) :=
  (AlgebraicGeometry.Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback fX fY p₁ p₂ hP
    U.1 U.2 (𝒱.inter σ) (Scheme.OrderedAffineCover.isAffineOpen_inter fY 𝒱 σ)).2.choose

theorem Φσ_tmul (U : X.affineOpens) {n : ℕ} (σ : 𝒱.Idx n) (a : Γ(X, U.1)) (b : Γ(Y, 𝒱.inter σ)) :
    Φσ fX fY p₁ p₂ hP 𝒱 U σ (a ⊗ₜ[k] b)
      = (p₁.appLE U.1 (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_left).hom a *
          (p₂.appLE (𝒱.inter σ) (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right).hom b :=
  (AlgebraicGeometry.Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback fX fY p₁ p₂ hP
    U.1 U.2 (𝒱.inter σ) (Scheme.OrderedAffineCover.isAffineOpen_inter fY 𝒱 σ)).2.choose_spec a b

noncomputable def Φ (U : X.affineOpens) (n : ℕ) :
    (OModulePresheaf.unit fX).obj U.1 ⊗[k] (OModulePresheaf.unit fY).cochain 𝒱 n
      ≃ₗ[k] (strip fX fY p₁ p₂ hP.w U.1).cochain 𝒱 n := by
  classical
  exact (TensorProduct.piRight k k ((OModulePresheaf.unit fX).obj U.1)
    (fun σ : 𝒱.Idx n => (OModulePresheaf.unit fY).obj (𝒱.inter σ))).trans
      (LinearEquiv.piCongrRight (fun σ => Φσ fX fY p₁ p₂ hP 𝒱 U σ))

theorem Φ_tmul (U : X.affineOpens) (n : ℕ) (a : Γ(X, U.1)) (f : (OModulePresheaf.unit fY).cochain 𝒱 n)
    (σ : 𝒱.Idx n) :
    Φ fX fY p₁ p₂ hP 𝒱 U n ((show (OModulePresheaf.unit fX).obj U.1 from a) ⊗ₜ[k] f) σ
      = (p₁.appLE U.1 (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_left).hom a *
          (p₂.appLE (𝒱.inter σ) (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right).hom (f σ) := by
  classical
  simp only [Φ, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul]
  exact Φσ_tmul fX fY p₁ p₂ hP 𝒱 U σ a (f σ)

theorem Φ_lTensor_d (U : X.affineOpens) (n : ℕ)
    (w : (OModulePresheaf.unit fX).obj U.1 ⊗[k] (OModulePresheaf.unit fY).cochain 𝒱 n) :
    Φ fX fY p₁ p₂ hP 𝒱 U (n + 1) (LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 n) w)
      = (strip fX fY p₁ p₂ hP.w U.1).d 𝒱 n (Φ fX fY p₁ p₂ hP 𝒱 U n w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a f =>
    rw [LinearMap.lTensor_tmul]
    funext σ
    erw [Φ_tmul, OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (p₂.appLE (𝒱.inter σ) (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right).hom
        (((-1 : ℤ) ^ (j : ℕ)) • (OModulePresheaf.unit fY).res (𝒱.inter_le_inter_face σ j) (f (𝒱.face σ j)))
        = ((-1 : ℤ) ^ (j : ℕ)) • (p₂.appLE (𝒱.inter (𝒱.face σ j)) (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)
            (inf_le_right.trans (p₂.preimage_mono (𝒱.inter_le_inter_face σ j)))).hom (f (𝒱.face σ j)) := by
      erw [map_zsmul]
      exact congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) (appLE_res p₂ _ _ _)
    have h2 : (strip fX fY p₁ p₂ hP.w U.1).res (𝒱.inter_le_inter_face σ j)
        (Φ fX fY p₁ p₂ hP 𝒱 U n ((show (OModulePresheaf.unit fX).obj U.1 from a) ⊗ₜ[k] f) (𝒱.face σ j))
        = (p₁.appLE U.1 (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_left).hom a *
          (p₂.appLE (𝒱.inter (𝒱.face σ j)) (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)
            (inf_le_right.trans (p₂.preimage_mono (𝒱.inter_le_inter_face σ j)))).hom (f (𝒱.face σ j)) := by
      rw [Φ_tmul, strip_res_apply, map_mul, res_appLE, res_appLE]
    erw [h1, h2, mul_smul_comm]
    rfl

noncomputable def resS {U U' : X.affineOpens} (hle : U'.1 ≤ U.1) (n : ℕ)
    (x : (strip fX fY p₁ p₂ hP.w U.1).cochain 𝒱 n) : (strip fX fY p₁ p₂ hP.w U'.1).cochain 𝒱 n :=
  fun σ => (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) (p₁.preimage_mono hle) :
    p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (x σ)

theorem resS_apply {U U' : X.affineOpens} (hle : U'.1 ≤ U.1) (n : ℕ)
    (x : (strip fX fY p₁ p₂ hP.w U.1).cochain 𝒱 n) (σ : 𝒱.Idx n) :
    resS fX fY p₁ p₂ hP 𝒱 hle n x σ = (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
      (p₁.preimage_mono hle) : p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (x σ) :=
  rfl

theorem resS_Φ {U U' : X.affineOpens} (hle : U'.1 ≤ U.1) (n : ℕ)
    (x : (OModulePresheaf.unit fX).obj U.1 ⊗[k] (OModulePresheaf.unit fY).cochain 𝒱 n) :
    resS fX fY p₁ p₂ hP 𝒱 hle n (Φ fX fY p₁ p₂ hP 𝒱 U n x)
      = Φ fX fY p₁ p₂ hP 𝒱 U' n (TensorProduct.map ((OModulePresheaf.unit fX).res hle) LinearMap.id x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]; funext σ; rw [resS_apply, Pi.zero_apply, Pi.zero_apply]
    exact (P.presheaf.map _).hom.map_zero
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]; funext σ; simp only [resS_apply, Pi.add_apply]
    exact (P.presheaf.map _).hom.map_add _ _
  | tmul a f =>
    funext σ
    rw [resS_apply, TensorProduct.map_tmul, LinearMap.id_apply, OModulePresheaf.unit_res_apply, Φ_tmul, Φ_tmul,
      map_mul, res_appLE, res_appLE, appLE_res]

end Phi

end G5Body

namespace G5Body

section Eval

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated fY]
  (x₀ : Spec (CommRingCat.of k) ⟶ X)
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
  (𝒱 : Y.OrderedAffineCover) (U₀ : X.affineOpens) (hU₀ : x₀ ⁻¹ᵁ U₀.1 = ⊤)

include fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀

theorem le_preimage_slice_box (V : Y.Opens) : V ≤ iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U₀.1 ⊓ p₂ ⁻¹ᵁ V) := by
  intro y hy
  refine ⟨?_, ?_⟩
  · show y ∈ (iY ≫ p₁) ⁻¹ᵁ U₀.1
    rw [hiY₁, Scheme.Hom.comp_preimage, hU₀]; trivial
  · show y ∈ (iY ≫ p₂) ⁻¹ᵁ V
    rw [hiY₂]; exact hy

noncomputable def E (n : ℕ) (x : (strip fX fY p₁ p₂ hP.w U₀.1).cochain 𝒱 n) :
    (OModulePresheaf.unit fY).cochain 𝒱 n :=
  fun σ => (iY.appLE (p₁ ⁻¹ᵁ U₀.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) (𝒱.inter σ)
    (le_preimage_slice_box fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ (𝒱.inter σ))).hom (x σ)

theorem E_apply (n : ℕ) (x : (strip fX fY p₁ p₂ hP.w U₀.1).cochain 𝒱 n) (σ : 𝒱.Idx n) :
    E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n x σ
      = (iY.appLE (p₁ ⁻¹ᵁ U₀.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) (𝒱.inter σ)
          (le_preimage_slice_box fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ (𝒱.inter σ))).hom (x σ) := rfl

theorem E_sub (n : ℕ) (x y : (strip fX fY p₁ p₂ hP.w U₀.1).cochain 𝒱 n) :
    E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n (x - y)
      = E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n x - E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n y := by
  funext σ; simp only [E_apply, Pi.sub_apply]; exact map_sub _ _ _

theorem E_d (n : ℕ) (x : (strip fX fY p₁ p₂ hP.w U₀.1).cochain 𝒱 n) :
    E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ (n + 1) ((strip fX fY p₁ p₂ hP.w U₀.1).d 𝒱 n x)
      = (OModulePresheaf.unit fY).d 𝒱 n (E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n x) := by
  funext σ
  rw [E_apply, OModulePresheaf.d_apply, OModulePresheaf.d_apply]
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul]
  rw [strip_res_apply, appLE_res, E_apply, OModulePresheaf.unit_res_apply, res_appLE]
  rfl

theorem E_Φ_one_tmul (n : ℕ) (f : (OModulePresheaf.unit fY).cochain 𝒱 n) :
    E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ n
        (Φ fX fY p₁ p₂ hP 𝒱 U₀ n ((show (OModulePresheaf.unit fX).obj U₀.1 from (1 : Γ(X, U₀.1))) ⊗ₜ[k] f))
      = f := by
  funext σ
  rw [E_apply, Φ_tmul, map_one, one_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    appLE_of_eq_id _ hiY₂ _ le_rfl, res_self]

end Eval

end G5Body

namespace G5Body

section YRes
variable {Y : Scheme.{u}}
theorem presheaf_map_homOfLE_trans₂ {U V W : Y.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(Y, U)) :
    (Y.presheaf.map (homOfLE h₁).op).hom ((Y.presheaf.map (homOfLE h₂).op).hom x)
      = (Y.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
end YRes

section Assembly

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (𝒱 : Y.OrderedAffineCover)
  (r : (OModulePresheaf.unit fY).cochain 𝒱 1 →ₗ[k]
    HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1))
  {Λ : Type u} (bH : Module.Basis Λ k (HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1)))
  (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))

noncomputable def ζ (U : X.affineOpens) :
    (OModulePresheaf.unit fX).obj U.1 ⊗[k] (OModulePresheaf.unit fY).cochain 𝒱 1 :=
  (Φ fX fY p₁ p₂ hP 𝒱 U 1).symm (e U)

theorem Φ_ζ (U : X.affineOpens) : Φ fX fY p₁ p₂ hP 𝒱 U 1 (ζ fX fY p₁ p₂ hP 𝒱 e U) = e U :=
  LinearEquiv.apply_symm_apply _ _

noncomputable def sliceCocycleClass (U : X.affineOpens) :
    (OModulePresheaf.unit fX).obj U.1 ⊗[k] HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1) :=
  cl _ _ r _ (ζ fX fY p₁ p₂ hP 𝒱 e U)

noncomputable def acoord (U : X.affineOpens) (l : Λ) : (OModulePresheaf.unit fX).obj U.1 :=
  coord bH _ (sliceCocycleClass fX fY p₁ p₂ hP 𝒱 r e U) l

theorem lTensor_d_ζ (U : X.affineOpens)
    (heU : ∀ ρ : 𝒱.Idx (1 + 1),
      ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
            ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e U (𝒱.face ρ j)) = 0) :
    LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 1) (ζ fX fY p₁ p₂ hP 𝒱 e U) = 0 := by
  apply (Φ fX fY p₁ p₂ hP 𝒱 U 2).injective
  rw [Φ_lTensor_d, Φ_ζ, map_zero]
  funext ρ
  rw [OModulePresheaf.d_apply, Pi.zero_apply]
  exact heU ρ

theorem res_acoord (hr : r ∘ₗ (ZZ _).subtype = (BB ((OModulePresheaf.unit fY).d 𝒱 0) _).mkQ)
    {U U' : X.affineOpens} (hle : U'.1 ≤ U.1)
    (g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i))
    (hg : ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e U σ) - e U' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U'.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)))
    (l : Λ) :
    (OModulePresheaf.unit fX).res hle (acoord fX fY p₁ p₂ hP 𝒱 r bH e U l)
      = acoord fX fY p₁ p₂ hP 𝒱 r bH e U' l := by
  have hdd : (OModulePresheaf.unit fY).d 𝒱 1 ∘ₗ (OModulePresheaf.unit fY).d 𝒱 0 = 0 :=
    AlgebraicGeometry.OModulePresheaf.Leray.d_d _ 𝒱 0
  have hw : TensorProduct.map ((OModulePresheaf.unit fX).res hle) LinearMap.id (ζ fX fY p₁ p₂ hP 𝒱 e U)
      = ζ fX fY p₁ p₂ hP 𝒱 e U'
        + LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 0) ((Φ fX fY p₁ p₂ hP 𝒱 U' 0).symm g) := by
    apply (Φ fX fY p₁ p₂ hP 𝒱 U' 1).injective
    rw [← resS_Φ, Φ_ζ, map_add, Φ_ζ, Φ_lTensor_d, LinearEquiv.apply_symm_apply]
    funext σ
    change _ = (show (strip fX fY p₁ p₂ hP.w U'.1).obj (𝒱.inter σ) from e U' σ)
      + (strip fX fY p₁ p₂ hP.w U'.1).d 𝒱 0 g σ
    rw [resS_apply, OModulePresheaf.d_apply]
    erw [(sub_eq_iff_eq_add'.mp (hg σ)), add_comm]
  unfold acoord sliceCocycleClass
  rw [← coord_map, map_cl, hw, map_add, cl_lTensor_d0 _ _ r hr hdd, add_zero]

end Assembly

end G5Body

namespace G5Body

section Final

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated fY]
  (x₀ : Spec (CommRingCat.of k) ⟶ X)
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
  (𝒱 : Y.OrderedAffineCover)
  (r : (OModulePresheaf.unit fY).cochain 𝒱 1 →ₗ[k]
    HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1))
  (hr : r ∘ₗ (ZZ _).subtype = (BB ((OModulePresheaf.unit fY).d 𝒱 0) _).mkQ)
  {Λ : Type u} (bH : Module.Basis Λ k (HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1)))
  (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
  (c : Λ → k)
  (hc : ∀ (l : Λ) (U : X.affineOpens), acoord fX fY p₁ p₂ hP 𝒱 r bH e U l
    = (fX.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (c l)))
  (U₀ : X.affineOpens) (hU₀ : x₀ ⁻¹ᵁ U₀.1 = ⊤)

include hr hc hU₀ hiY₁ hiY₂

theorem c_eq_zero
    (hzU₀ : LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 1) (ζ fX fY p₁ p₂ hP 𝒱 e U₀) = 0)
    (g : ∀ i : 𝒱.Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U₀.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i)))
    (hg : ∀ σ : 𝒱.Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U₀.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).hom (e U₀ σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U₀.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j))))).op).hom (g (𝒱.face σ j)))
    (l : Λ) : c l = 0 := by
  classical
  have hdd : (OModulePresheaf.unit fY).d 𝒱 1 ∘ₗ (OModulePresheaf.unit fY).d 𝒱 0 = 0 :=
    AlgebraicGeometry.OModulePresheaf.Leray.d_d _ 𝒱 0

  haveI : Nontrivial Γ(Spec (CommRingCat.of k), x₀ ⁻¹ᵁ U₀.1) := by rw [hU₀]; infer_instance
  haveI : Nontrivial Γ(X, U₀.1) := RingHom.domain_nontrivial (x₀.app U₀.1).hom
  have hinj : Function.Injective
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appLE ⊤ U₀.1 le_top).hom :=
    RingHom.injective _
  have hc0 : ∀ l, acoord fX fY p₁ p₂ hP 𝒱 r bH e U₀ l = 0 → c l = 0 := by
    intro l hl
    apply hinj
    rw [CommRingCat.comp_apply, ← hc l U₀, hl]
    exact (map_zero _).symm

  let f₀ : Λ →₀ k := Finsupp.onFinset (coord bH _ (sliceCocycleClass fX fY p₁ p₂ hP 𝒱 r e U₀)).support (fun l => c l)
    (fun l hl => by
      by_contra h'
      exact hl (hc0 l (Finsupp.notMem_support_iff.mp h')))
  have hf₀ : ∀ l, f₀ l • (show (OModulePresheaf.unit fX).obj U₀.1 from (1 : Γ(X, U₀.1)))
      = acoord fX fY p₁ p₂ hP 𝒱 r bH e U₀ l := by
    intro l
    rw [Finsupp.onFinset_apply, hc l U₀]
    change (fX.appLE ⊤ U₀.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (c l)) * 1 = _
    rw [mul_one]
  have hm₀ : sliceCocycleClass fX fY p₁ p₂ hP 𝒱 r e U₀
      = (show (OModulePresheaf.unit fX).obj U₀.1 from (1 : Γ(X, U₀.1))) ⊗ₜ[k] bH.repr.symm f₀ := by
    apply (coord bH _).injective
    ext l
    rw [coord_tmul, LinearEquiv.apply_symm_apply, hf₀]
    rfl
  obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective
    (BB ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1)) (bH.repr.symm f₀)

  have hcl0 : cl ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1) r _
      (ζ fX fY p₁ p₂ hP 𝒱 e U₀ - (show (OModulePresheaf.unit fX).obj U₀.1 from (1 : Γ(X, U₀.1))) ⊗ₜ[k] z₀.1) = 0 := by
    rw [map_sub, cl_tmul_of_mem _ _ r hr _ _ z₀.1 z₀.2]
    change sliceCocycleClass fX fY p₁ p₂ hP 𝒱 r e U₀ - _ = 0
    rw [hm₀, ← hz₀, sub_eq_zero]
  have hz0 : LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 1)
      (ζ fX fY p₁ p₂ hP 𝒱 e U₀ - (show (OModulePresheaf.unit fX).obj U₀.1 from (1 : Γ(X, U₀.1))) ⊗ₜ[k] z₀.1) = 0 := by
    rw [map_sub, hzU₀, LinearMap.lTensor_tmul, LinearMap.mem_ker.mp z₀.2, TensorProduct.tmul_zero, sub_zero]
  obtain ⟨w₀, hw₀⟩ := exists_of_cl_eq_zero _ _ r hr hdd _ _ hz0 hcl0

  let ĝ : (OModulePresheaf.unit fY).cochain 𝒱 0 := fun i =>
    (Y.presheaf.map (homOfLE (le_preimage_slice_box fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ (𝒱.inter i))).op).hom (g i)
  have hE : E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ 1 (e U₀) = (OModulePresheaf.unit fY).d 𝒱 0 ĝ := by
    funext σ
    rw [E_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, hg σ, map_sum, OModulePresheaf.d_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, presheaf_map_homOfLE_trans₂, OModulePresheaf.unit_res_apply, presheaf_map_homOfLE_trans₂]
    rfl
  have hkey : z₀.1 = (OModulePresheaf.unit fY).d 𝒱 0
      (ĝ - E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ 0 (Φ fX fY p₁ p₂ hP 𝒱 U₀ 0 w₀)) := by
    have h1 := congrArg (Φ fX fY p₁ p₂ hP 𝒱 U₀ 1) hw₀
    rw [Φ_lTensor_d, map_sub, Φ_ζ] at h1
    have h2 := congrArg (E fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 U₀ hU₀ 1) h1
    rw [E_d, E_sub, hE, E_Φ_one_tmul] at h2
    rw [map_sub, h2, sub_sub_cancel]
  have hB : z₀ ∈ BB ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1) := ⟨_, hkey.symm⟩
  have hh₀ : bH.repr.symm f₀ = 0 := by rw [← hz₀]; exact (Submodule.Quotient.mk_eq_zero _).mpr hB
  have hf₀0 : f₀ = 0 := by
    have : bH.repr (bH.repr.symm f₀) = f₀ := LinearEquiv.apply_symm_apply _ _
    rw [← this, hh₀, map_zero]
  have : f₀ l = c l := Finsupp.onFinset_apply
  rw [← this, hf₀0, Finsupp.zero_apply]

end Final

end G5Body

namespace G5Body

theorem main
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒱 : Y.OrderedAffineCover)
    (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (he : ∀ U : X.affineOpens, ∀ ρ : 𝒱.Idx (1 + 1),
      ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
            ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e U (𝒱.face ρ j)) = 0)
    (hcompat : ∀ (U U' : X.affineOpens) (hle : U'.1 ≤ U.1),
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e U σ) - e U' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U'.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)))
    (hslice : ∀ U : X.affineOpens, x₀ ⁻¹ᵁ U.1 = ⊤ →
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i)),
      ∀ σ : 𝒱.Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).hom (e U σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j))))).op).hom (g (𝒱.face σ j))) :
    ∀ U : X.affineOpens, ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e U σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j))  := by
  classical
  obtain ⟨r, hr⟩ := exists_r ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1)
  have hdd : (OModulePresheaf.unit fY).d 𝒱 1 ∘ₗ (OModulePresheaf.unit fY).d 𝒱 0 = 0 :=
    AlgebraicGeometry.OModulePresheaf.Leray.d_d _ 𝒱 0
  let bH := Module.Free.chooseBasis k
    (HH ((OModulePresheaf.unit fY).d 𝒱 0) ((OModulePresheaf.unit fY).d 𝒱 1))
  have hz : ∀ U : X.affineOpens,
      LinearMap.lTensor _ ((OModulePresheaf.unit fY).d 𝒱 1) (ζ fX fY p₁ p₂ hP 𝒱 e U) = 0 :=
    fun U => lTensor_d_ζ fX fY p₁ p₂ hP 𝒱 e U (he U)
  have hcoord : ∀ (U U' : X.affineOpens) (hle : U'.1 ≤ U.1) (l : _),
      (OModulePresheaf.unit fX).res hle (acoord fX fY p₁ p₂ hP 𝒱 r bH e U l)
        = acoord fX fY p₁ p₂ hP 𝒱 r bH e U' l := by
    intro U U' hle l
    obtain ⟨g, hg⟩ := hcompat U U' hle
    exact res_acoord fX fY p₁ p₂ hP 𝒱 r bH e hr hle g hg l
  have hconst : ∀ l, ∃ c : k, ∀ U : X.affineOpens, acoord fX fY p₁ p₂ hP 𝒱 r bH e U l
      = (fX.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) :=
    fun l => AlgebraicGeometry.Scheme.exists_forall_eq_appLE_of_forall_map_eq_of_bijective fX hX
      (fun U => acoord fX fY p₁ p₂ hP 𝒱 r bH e U l) (fun U U' h => hcoord U U' h l)
  choose c hc using hconst

  let pt : ↥(Spec (CommRingCat.of k)) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U₀', hU₀'aff, hmem, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.Scheme.isBasis_affineOpens X))
      (show x₀.base pt ∈ (⊤ : X.Opens) from trivial)
  have hU₀ : x₀ ⁻¹ᵁ U₀' = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have : y = pt := Subsingleton.elim _ _
    rw [this]; exact hmem
  obtain ⟨g, hg⟩ := hslice ⟨U₀', hU₀'aff⟩ hU₀
  have hall : ∀ l, c l = 0 :=
    c_eq_zero fX fY x₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 r hr bH e c hc ⟨U₀', hU₀'aff⟩ hU₀ (hz _) g hg

  intro U
  have hmU : sliceCocycleClass fX fY p₁ p₂ hP 𝒱 r e U = 0 := by
    apply (coord bH _).injective
    ext l
    change acoord fX fY p₁ p₂ hP 𝒱 r bH e U l = _
    rw [map_zero, Finsupp.zero_apply, hc l U, hall l, map_zero, map_zero]
    rfl
  obtain ⟨w, hw⟩ := exists_of_cl_eq_zero _ _ r hr hdd _ (ζ fX fY p₁ p₂ hP 𝒱 e U) (hz U) hmU
  refine ⟨Φ fX fY p₁ p₂ hP 𝒱 U 0 w, fun σ => ?_⟩
  have h1 := congrArg (Φ fX fY p₁ p₂ hP 𝒱 U 1) hw
  rw [Φ_lTensor_d, Φ_ζ] at h1
  rw [← h1, OModulePresheaf.d_apply]
  rfl

end G5Body

theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒱 : Y.OrderedAffineCover)
    (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (he : ∀ U : X.affineOpens, ∀ ρ : 𝒱.Idx (1 + 1),
      ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
            ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e U (𝒱.face ρ j)) = 0)
    (hcompat : ∀ (U U' : X.affineOpens) (hle : U'.1 ≤ U.1),
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e U σ) - e U' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U'.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)))
    (hslice : ∀ U : X.affineOpens, x₀ ⁻¹ᵁ U.1 = ⊤ →
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i)),
      ∀ σ : 𝒱.Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).hom (e U σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j))))).op).hom (g (𝒱.face σ j))) :
    ∀ U : X.affineOpens, ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e U σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)) := by
  exact G5Body.main fX fY hX x₀ hx₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒱 e he hcompat hslice
end S_AlgebraicGeometry_OModulePresheaf_exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒱 : Y.OrderedAffineCover)
    (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (he : ∀ U : X.affineOpens, ∀ ρ : 𝒱.Idx (1 + 1),
      ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
            ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face ρ j)))).op).hom (e U (𝒱.face ρ j)) = 0)
    (hcompat : ∀ (U U' : X.affineOpens) (hle : U'.1 ≤ U.1),
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U'.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e U σ) - e U' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U'.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)))
    (hslice : ∀ U : X.affineOpens, x₀ ⁻¹ᵁ U.1 = ⊤ →
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i)),
      ∀ σ : 𝒱.Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).hom (e U σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j))))).op).hom (g (𝒱.face σ j))) :
    ∀ U : X.affineOpens, ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e U σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.1)
              ((TopologicalSpace.Opens.map p₂.base).monotone (𝒱.inter_le_inter_face σ j)))).op).hom (g (𝒱.face σ j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_d_comap_slice_eq_of_isAffineOpen
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.comap iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.comap iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE (𝒲.comap_inter_le iY s)).op).hom ((iY.app (𝒲.inter s)).hom (c s)))
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (𝒲.inter_le_inter_face t j))).op).hom (β (𝒲.face t j)) := by
  classical
  have h1 : ∀ U' : X.affineOpens, _ := fun U' =>
    AlgebraicGeometry.OModulePresheaf.exists_box_zigzag_of_d_eq_zero_of_isAffineOpen fX fY p₁ p₂ hP 𝒲 (𝒲.comap iY) c hc U'.1 U'.2
  choose γ e hV hH hZ using h1
  have h5 := AlgebraicGeometry.OModulePresheaf.exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective
    fX fY hX x₀ hx₀ p₁ p₂ hP iY hiY₁ hiY₂ (𝒲.comap iY) e hZ
    (fun U₁ U₂ hle => AlgebraicGeometry.OModulePresheaf.exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
      fX fY p₁ p₂ hP 𝒲 (𝒲.comap iY) c U₁.1 U₁.2 (γ U₁) (e U₁) (hV U₁) (hH U₁)
      U₂.1 U₂.2 hle (γ U₂) (e U₂) (hV U₂) (hH U₂))
    (fun U₁ hU₁ => AlgebraicGeometry.OModulePresheaf.exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq
      fX fY x₀ p₁ p₂ iY hiY₁ hiY₂ 𝒲 c hcY U₁.1 hU₁ (γ U₁) (e U₁) (hV U₁) (hH U₁))
  have hg := h5 ⟨U, hU⟩
  exact AlgebraicGeometry.OModulePresheaf.exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum
    fX fY p₁ p₂ hP 𝒲 (𝒲.comap iY) c U hU (γ ⟨U, hU⟩) (e ⟨U, hU⟩) (hV ⟨U, hU⟩) (hH ⟨U, hU⟩) hg
end S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_d_comap_slice_eq_of_isAffineOpen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_res_eq_sum_of_d_comap_slice_eq_of_isAffineOpen
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.comap iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.comap iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE (𝒲.comap_inter_le iY s)).op).hom ((iY.app (𝒲.inter s)).hom (c s)))
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (𝒲.inter_le_inter_face t j))).op).hom (β (𝒲.face t j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_res_eq_sum_of_d_comap_slice_eq_of_isAffineOpen.solution
end
