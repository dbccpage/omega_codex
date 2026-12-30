import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentIdealSheaf
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

variable {A B C : Scheme.{u}}

def patchImage (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem mem_patchImage_iff (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ patchImage γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem range_ι_patchImage (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(patchImage γ W h).ι.base :=
  (Scheme.Opens.range_ι (patchImage γ W h)).symm

noncomputable def patchIso (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (patchImage γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (patchImage γ W h).ι (range_ι_patchImage γ W h)

theorem patchIso_hom_ι (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (patchIso γ W h).hom ≫ (patchImage γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(patchImage γ W h).ι.base := by
    intro x hx
    rw [← range_ι_patchImage γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (patchImage γ W h).ι (W.ι ≫ γ) hsub

theorem patchIso_inv_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (patchIso γ W h).inv ≫ W.ι ≫ γ = (patchImage γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (patchImage γ W h).ι
      (range_ι_patchImage γ W h)).inv ≫ W.ι ≫ γ = (patchImage γ W h).ι
  simp

theorem patchIso_hom_ι_assoc (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (patchIso γ W h).hom ≫ (patchImage γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, patchIso_hom_ι, Category.assoc]

theorem patchIso_inv_comp_assoc (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (patchIso γ W h).inv ≫ W.ι ≫ γ ≫ f = (patchImage γ W h).ι ≫ f := by
  have key : (patchIso γ W h).inv ≫ W.ι ≫ γ = (patchImage γ W h).ι := by
    rw [← patchIso_hom_ι γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hassoc : (patchIso γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((patchIso γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [hassoc, key]

theorem isOpenImmersionAtSource_of_isOpenImmersion (γ : A ⟶ B) [IsOpenImmersion γ] :
    MaxContactFunctor.IsOpenImmersionAtSource γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem isOpenImmersionAtSource_iso_comp {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : MaxContactFunctor.IsOpenImmersionAtSource γ) :
    MaxContactFunctor.IsOpenImmersionAtSource (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have hUγ : IsOpenImmersion (U.ι ≫ γ) := hU
  have hoi : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨patchImage e.inv U hoi, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (mem_patchImage_iff e.inv U hoi x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have hkey : (patchImage e.inv U hoi).ι ≫ e.hom ≫ γ
        = (patchIso e.inv U hoi).inv ≫ U.ι ≫ γ := by
      rw [← patchIso_inv_comp e.inv U hoi]
      simp
    rw [hkey]
    have : IsOpenImmersion (patchIso e.inv U hoi).inv := inferInstance
    infer_instance

theorem exists_patchImage_mem (γ : A ⟶ B)
    (hγ : MaxContactFunctor.IsOpenImmersionAtSource γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ patchImage γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (mem_patchImage_iff γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem le_of_map_le_of_leftInverse {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem span_eq_top_of_forall_mem_basicOpen {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, hfS, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hfS⟩, hxf⟩

private theorem comap_ι_le_comap_ι_of_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem ideal_le_ideal_of_comap_ι_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have hAff : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hAff⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hAff⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hJ := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hAff⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, hJ] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine le_of_map_le_of_leftInverse _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem exists_pow_smul_mem_of_map_mem {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem le_of_forall_comap_ι_le {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have hVaff : IsAffineOpen (V : B.Opens) := V.2
  have hspan : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine span_eq_top_of_forall_mem_basicOpen hVaff _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, hfle, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le hVaff (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, hfle⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ hspan a ?_
  rintro ⟨f, i, hfle⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    comap_ι_le_comap_ι_of_le hfle (h i)
  have hideal : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    ideal_le_ideal_of_comap_ι_le (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := hideal ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact exists_pow_smul_mem_of_map_mem V (K.ideal V) f a ha''

private theorem comap_inv_comap_hom {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem le_of_comap_le (γ : A ⟶ B)
    (hγ : MaxContactFunctor.IsOpenImmersionAtSource γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine le_of_forall_comap_ι_le
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => patchImage γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := exists_patchImage_mem γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (patchImage γ W hW).ι ≤ K.comap (patchImage γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (patchImage γ W hW).ι).comap (patchIso γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, patchIso_hom_ι,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (patchImage γ W hW).ι).comap (patchIso γ W hW).hom
        ≤ (K.comap (patchImage γ W hW).ι).comap (patchIso γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (patchImage γ W hW).ι).comap (patchIso γ W hW).hom).comap
          (patchIso γ W hW).inv
        ≤ ((K.comap (patchImage γ W hW).ι).comap (patchIso γ W hW).hom).comap
          (patchIso γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (patchIso γ W hW).inv h1
    rwa [comap_inv_comap_hom, comap_inv_comap_hom] at h2

private theorem smooth_ι_comp {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem smooth_of_smooth_iso_hom_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem smooth_of_smooth_comp {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : MaxContactFunctor.IsOpenImmersionAtSource γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => exists_patchImage_mem γ hγ b
  have htop : (⨆ b : ↥B, patchImage γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have hsm : ∀ b : ↥B, AlgebraicGeometry.Smooth ((patchImage γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine smooth_of_smooth_iso_hom_comp (patchIso γ (U b) (hU b))
      ((patchImage γ (U b) (hU b)).ι ≫ f) ?_
    rw [patchIso_hom_ι_assoc γ (U b) (hU b) f]
    exact smooth_ι_comp (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop hsm

private theorem isOpenImmersionAtSource_pullback_snd {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : MaxContactFunctor.IsOpenImmersionAtSource g) (t : W ⟶ Y) :
    MaxContactFunctor.IsOpenImmersionAtSource (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem smooth_subschemeι_of_comap {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : MaxContactFunctor.IsOpenImmersionAtSource γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine smooth_of_smooth_iso_hom_comp (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact smooth_of_smooth_comp (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (isOpenImmersionAtSource_pullback_snd γ hγ Z.subschemeι) h2

private theorem descendChart_comp_struct {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleChart (γ ≫ q) V m) :
    ((patchIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affineSpaceStruct k m
      = (patchImage γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ affineSpaceStruct k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ affineSpaceStruct k m
        = X.homOfLE hWV ≫ c.map ≫ affineSpaceStruct k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.comp_struct]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((patchIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affineSpaceStruct k m
      = (patchIso γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ affineSpaceStruct k m := by
        simp only [Category.assoc]
    _ = (patchIso γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (patchImage γ W hW).ι ≫ q := patchIso_inv_comp_assoc γ W hW q

private theorem etale_descendChart_map {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleChart (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((patchIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.isEtale
  have : IsOpenImmersion (patchIso γ W hW).inv := inferInstance
  infer_instance

private noncomputable def descendChart {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleChart (γ ≫ q) V m) :
    EtaleChart q (patchImage γ W hW) m where
  map := (patchIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  comp_struct := descendChart_comp_struct q γ hWV hW c
  isEtale := etale_descendChart_map q γ hWV hW c

private theorem descendChart_coordIdeal {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleChart (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (descendChart q γ hWV hW c).coordIdeal T
      = ((c.coordIdeal T).comap (X.homOfLE hWV)).comap (patchIso γ W hW).inv := by
  have e1 : ((c.coordIdeal T).comap (X.homOfLE hWV)).comap (patchIso γ W hW).inv
      = (c.coordIdeal T).comap ((patchIso γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.coordIdeal T).comap ((patchIso γ W hW).inv ≫ X.homOfLE hWV)
      = (coordSubspaceIdeal k m T).comap
          (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [EtaleChart.coordIdeal_eq, ← Scheme.IdealSheafData.comap_comp]
  have e3 : (coordSubspaceIdeal k m T).comap
        (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (descendChart q γ hWV hW c).coordIdeal T :=
    congrArg (fun g => (coordSubspaceIdeal k m T).comap g)
      (Category.assoc (patchIso γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans e3).symm

private theorem restrictIdeal_patchImage {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    restrictIdeal J (patchImage γ W hW)
      = ((restrictIdeal (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (patchIso γ W hW).inv := by
  have hcomp : (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (patchImage γ W hW).ι := by
    calc (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (patchIso γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (patchIso γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (patchImage γ W hW).ι := patchIso_inv_comp γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (patchIso γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((patchIso γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((patchIso γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e3 : (J.comap γ).comap (((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e4 : J.comap ((((patchIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (patchImage γ W hW).ι := by rw [hcomp]
  show J.comap (patchImage γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (patchIso γ W hW).inv
  exact ((e1.trans e2).trans (e3.trans e4)).symm

theorem orderReduction_lemma6 {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : MaxContactFunctor.IsOpenImmersionAtSource γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : CoordinatesDef1 (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    CoordinatesDef1 p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have haZ : a ∈ (Z.comap γ).support := by
    rw [← one_le_orderAt_iff_mem_support]
    refine le_trans ?_ (orderAt_le_orderAt_comap γ Z a)
    rw [ha]
    exact (one_le_orderAt_iff_mem_support Z x).mpr hx
  obtain ⟨V, haV, m, c, af, S, hinj, hnone, hsome, hZV⟩ := h a haZ
  obtain ⟨U0, haU0, hU0⟩ := hγ a
  have hU0γ : IsOpenImmersion (U0.ι ≫ γ) := hU0
  have hWV : V ⊓ U0 ≤ V := inf_le_left
  have hWU : V ⊓ U0 ≤ U0 := inf_le_right
  have haW : a ∈ V ⊓ U0 := ⟨haV, haU0⟩
  have hWι : (V ⊓ U0).ι ≫ γ = A.homOfLE hWU ≫ U0.ι ≫ γ := by
    calc (V ⊓ U0).ι ≫ γ = (A.homOfLE hWU ≫ U0.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ U0.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ U0).ι ≫ γ) := by
    rw [hWι]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ U0).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haW
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ patchImage γ (V ⊓ U0) hW := by
    refine (mem_patchImage_iff γ (V ⊓ U0) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ U0).ι ≫ γ).base w = γ.base ((V ⊓ U0).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨patchImage γ (V ⊓ U0) hW, hxP, m, descendChart p γ hWV hW c, af, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htj
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti htj
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [restrictIdeal_patchImage γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [restrictIdeal_patchImage γ hWV hW (L[i]'hi), h1, descendChart_coordIdeal]
  · rw [restrictIdeal_patchImage γ hWV hW Z, hZV, descendChart_coordIdeal]

private theorem smooth_proj_comp {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : MarkedBlowupData p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.proj_succ j, Category.assoc]
      rw [he]
      exact smooth_comp_of_isBlowup (t.markedOrderReductionField1 j hj) (t.isBlowup j hj)

private theorem pbMap_comp_proj {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupData X}
    (t : MarkedBlowupData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.pbMap D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [BlowupData.proj_zero, t.proj_zero]
      exact t.pbMap_zero D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.pbMap D (j + 1) hi ≫ d.map j = t.map j ≫ t.pbMap D j (le_of_lt hj) :=
        t.pbMap_comp_map D j hj
      have h2 : t.pbMap D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.pbMap D (j + 1) hi ≫ d.proj (j + 1)
          = t.pbMap D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [BlowupData.proj_succ]
        _ = (t.pbMap D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.pbMap D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.pbMap D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.proj_succ j]

private theorem ctrlIdeal_le_center_pow {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupData X}
    (t : MarkedBlowupData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctor.IsOpenImmersionAtSource (D.comp i (t.le_toBlowupSeq_length hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.ctrlIdeal I m i).comap (t.pbMap D i (le_of_lt hi))) :
    d.ctrlIdeal I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := smooth_proj_comp t i (le_of_lt hi)
  have hup : t.ideal i ≤ t.center i ^ m :=
    derivations_lemma2 (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.markedOrderReductionField1 i hi) m (t.center_order i hi)
  have : AlgebraicGeometry.Surjective (t.pbMap D i (le_of_lt hi)) :=
    t.surjective_pbMap D i (le_of_lt hi)
  have hc : (d.center i).comap (t.pbMap D i (le_of_lt hi)) = t.center i :=
    (t.pbMap_center D i hi).symm
  refine le_of_comap_le (t.pbMap D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.ctrlIdeal I m i).comap (t.pbMap D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := hup
    _ = ((d.center i).comap (t.pbMap D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.pbMap D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_pow (d.center i) (t.pbMap D i (le_of_lt hi)) m).symm

private theorem ideal_eq_comap_ctrlIdeal {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupData X}
    (t : MarkedBlowupData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctor.IsOpenImmersionAtSource (D.comp i (t.le_toBlowupSeq_length hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ctrlIdeal I m i).comap (t.pbMap D i hi) := by
  have hlen : t.length = d.length := t.length_eq_of_pbData D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.pbMap D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pbMap_zero D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.ideal_zero
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.pbMap D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.pbMap D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.ctrlIdeal I m 0).comap (t.pbMap D 0 hi) := by rw [BlowupData.ctrlIdeal_zero]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hmj : t.ideal j = (d.ctrlIdeal I m j).comap (t.pbMap D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.ctrlIdeal I m j ≤ d.center j ^ m :=
        ctrlIdeal_le_center_pow t D hcomp j hj hmj
      have hjd : j < d.length := by rw [← hlen]; exact hj
      have hjd1 : j + 1 ≤ d.length := hjd
      have : IsLocallyNoetherian (d.obj (j + 1)) := hNd (j + 1) hjd1
      obtain ⟨B, hB, -⟩ := existsUnique_mul_pow_eq_comap_of_isBlowup (d.map j) (d.center j)
        (d.ctrlIdeal I m j) m (d.isBlowup j hjd) hle
      have hdivj : exceptionalIdeal (d.map j) (d.center j) ^ m * d.ctrlIdeal I m (j + 1)
          = (d.ctrlIdeal I m j).comap (d.map j) := d.pow_mul_ctrlIdeal_succ I m j ⟨B, hB⟩
      have hcm : t.pbMap D (j + 1) hi ≫ d.map j = t.map j ≫ t.pbMap D j (le_of_lt hj) :=
        t.pbMap_comp_map D j hj
      have hexc : exceptionalIdeal (t.map j) (t.center j)
          = (exceptionalIdeal (d.map j) (d.center j)).comap (t.pbMap D (j + 1) hi) :=
        t.pbMap_exceptionalIdeal D j hj
      have key : exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = exceptionalIdeal (t.map j) (t.center j) ^ m *
              (d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) := by
        calc exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.ideal_succ j hj
          _ = ((d.ctrlIdeal I m j).comap (t.pbMap D j (le_of_lt hj))).comap (t.map j) := by
              rw [hmj]
          _ = (d.ctrlIdeal I m j).comap (t.map j ≫ t.pbMap D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.ctrlIdeal I m j).comap (t.pbMap D (j + 1) hi ≫ d.map j) := by rw [hcm]
          _ = ((d.ctrlIdeal I m j).comap (d.map j)).comap (t.pbMap D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (exceptionalIdeal (d.map j) (d.center j) ^ m *
                d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) := by rw [hdivj]
          _ = (exceptionalIdeal (d.map j) (d.center j) ^ m).comap (t.pbMap D (j + 1) hi) *
                (d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) :=
              Scheme.IdealSheafData.comap_mul_res _ _ _
          _ = ((exceptionalIdeal (d.map j) (d.center j)).comap (t.pbMap D (j + 1) hi)) ^ m *
                (d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_pow]
          _ = exceptionalIdeal (t.map j) (t.center j) ^ m *
                (d.ctrlIdeal I m (j + 1)).comap (t.pbMap D (j + 1) hi) := by rw [hexc]
      exact eq_of_isEffectiveCartier_pow_mul_eq_mul
        (isEffectiveCartier_exceptionalIdeal (t.isBlowup j hj)) m key

private theorem isMarked_of_strictPullbackSeq {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupData X)
    (t : MarkedBlowupData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq d.toSeq)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctor.IsOpenImmersionAtSource (D.comp i (t.le_toBlowupSeq_length hi))) :
    d.IsMarked p I m E := by
  have hlen : t.length = d.length := t.length_eq_of_pbData D
  have hmatch : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ctrlIdeal I m i).comap (t.pbMap D i hi) :=
    ideal_eq_comap_ctrlIdeal t D hNd hcomp
  have hle : ∀ i : ℕ, i < t.length → d.ctrlIdeal I m i ≤ d.center i ^ m := by
    intro i hi
    exact ctrlIdeal_le_center_pow t D hcomp i hi (hmatch i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have hid1 : i + 1 ≤ d.length := hid
    have : IsLocallyNoetherian (d.obj (i + 1)) := hNd (i + 1) hid1
    obtain ⟨B, hB, -⟩ := existsUnique_mul_pow_eq_comap_of_isBlowup (d.map i) (d.center i)
      (d.ctrlIdeal I m i) m (d.isBlowup i hid) (hle i hi)
    exact ⟨B, hB⟩
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    exact support_subset_coSupport_of_le_pow (d.center i) (d.ctrlIdeal I m i) m (hle i hi)
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have : AlgebraicGeometry.Surjective (t.pbMap D i (le_of_lt hi)) :=
      t.surjective_pbMap D i (le_of_lt hi)
    refine smooth_subschemeι_of_comap (t.pbMap D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.pbMap D i (le_of_lt hi)) = t.center i :=
      (t.pbMap_center D i hi).symm
    have hpr : t.pbMap D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, pbMap_comp_proj t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.center_smooth i hi
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have : AlgebraicGeometry.Surjective (t.pbMap D i (le_of_lt hi)) :=
      t.surjective_pbMap D i (le_of_lt hi)
    refine orderReduction_lemma6 (d.proj i ≫ p) (t.pbMap D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.bdry E i) ?_
    have hc : (d.center i).comap (t.pbMap D i (le_of_lt hi)) = t.center i :=
      (t.pbMap_center D i hi).symm
    have hb : (d.bdry E i).map (fun A => A.comap (t.pbMap D i (le_of_lt hi))) = t.boundary i :=
      (t.pbMap_boundary D hNd hNt i (le_of_lt hi)).symm
    have hpr : t.pbMap D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, pbMap_comp_proj t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.markedOrderReductionField1 i hi

theorem isMarked_of_coverSeq (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (Afam : ℕ → Principalization.{u}) (T : MarkedTriple.{u})
    (h : MaxContactFunctor.Hyp P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    [AlgebraicGeometry.Smooth (MaxContactStep.coverMap T h.valid)]
    [AlgebraicGeometry.Surjective (MaxContactStep.coverMap T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (_hoi : MaxContactFunctor.IsOpenImmersionAtSource (MaxContactStep.coverMap T h.valid))
    (_hmult : 1 ≤ MaxContactStep.tuneMult T)
    (d : BlowupData T.scheme)
    (hpb : IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (MaxContactFunctor.starSeq hinv Afam T h.valid).toBlowupData.toSeq d.toSeq)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ (MaxContactFunctor.starSeq hinv Afam T h.valid).length,
      IsLocallyNoetherian ((MaxContactFunctor.starSeq hinv Afam T h.valid).obj i))
    (hcomp : ∀ D : StrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (MaxContactFunctor.starSeq hinv Afam T h.valid).toMarkedSeq.toBlowupSeq d.toSeq,
      ∀ (i : ℕ) (hi : i ≤ (MaxContactFunctor.starSeq hinv Afam T h.valid).length),
        MaxContactFunctor.IsOpenImmersionAtSource
          (D.comp i ((MaxContactFunctor.starSeq hinv Afam T h.valid).le_toBlowupSeq_length hi))) :
    d.IsMarked T.structMap (MaxContactStep.tunedIdeal T h.valid)
      (MaxContactStep.tuneMult T) T.boundary := by
  have : AlgebraicGeometry.Flat (MaxContactStep.coverMap T h.valid) := inferInstance
  have D : StrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (MaxContactFunctor.starSeq hinv Afam T h.valid).toMarkedSeq.toBlowupSeq d.toSeq :=
    hpb.toStrictPullbackSeq
  exact isMarked_of_strictPullbackSeq T.structMap (MaxContactStep.coverMap T h.valid)
    (MaxContactStep.tunedIdeal T h.valid) (MaxContactStep.tuneMult T) T.boundary d
    (MaxContactFunctor.starSeq hinv Afam T h.valid) D hNd hNt (hcomp D)

end Hironaka
