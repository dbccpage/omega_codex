import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupAffineUniversal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCartier
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupLocal
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace Hironaka

private theorem map_inv_map_hom {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem IsBlowup.exists_lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def IsBlowup.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) : W ⟶ X' :=
  (h.exists_lift g hg).choose

theorem IsBlowup.lift_comp {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.exists_lift g hg).choose_spec

end

theorem IsBlowup.lift_ext {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : IsEffectiveCartier (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.hom_ext hg ha hb

theorem IsBlowup.of_isoBase {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) (e : X ≅ Y) :
    IsBlowup (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem IsBlowup.pullback_snd {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup π I) (f : U ⟶ X) [IsOpenImmersion f] :
    IsBlowup (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.comap_of_isOpenImmersion (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem exists_isBlowup_spec_aux (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), IsBlowup π I := by
  obtain ⟨J, hJ⟩ : ∃ J : Ideal R, specIdealSheaf J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [specIdealSheaf_ideal_top, map_inv_map_hom]
  refine ⟨affineBlowup J, AffineBlowup.toSpec J, ?_⟩
  rw [← hJ]
  exact isBlowup_affineBlowup_toSpec J

theorem exists_isBlowup_spec (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), IsBlowup π I :=
  exists_isBlowup_spec_aux (R : Type u) I

theorem exists_isBlowup_of_isAffine (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsBlowup π I := by
  obtain ⟨Y, π, hπ⟩ := exists_isBlowup_spec Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.of_isoBase X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem comp_base_apply {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem opens_ι_mem {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem cartier_comp_openImmersion {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : IsEffectiveCartier (I.comap z)) :
    IsEffectiveCartier (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.comap_of_isOpenImmersion u

private theorem range_id_base (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem pullback_open_hom_ext {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def BlowOver {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ IsEffectiveCartier (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), IsEffectiveCartier (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem blowOver_hom_unique {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : BlowOver I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : IsEffectiveCartier (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def blowOverLift {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : BlowOver I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : IsEffectiveCartier (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem blowOverLift_spec {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : BlowOver I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : IsEffectiveCartier (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    blowOverLift hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem blowOver_of_isBlowup {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : IsBlowup p (I.comap W.ι)) : BlowOver I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy hry
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact hry
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : IsEffectiveCartier ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have hbb : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have hbb2 : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, hbb, hfac]
      exact (cancel_mono W.ι).mp hbb2

private theorem blowOver_preimage {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : BlowOver I S z) (T : X.Opens) :
    BlowOver I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact opens_ι_mem (z ⁻¹ᵁ T) p
  · exact cartier_comp_openImmersion I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← comp_base_apply, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have hbb : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact hbb
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem exists_locBlow {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      IsBlowup p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact exists_isBlowup_of_isAffine _ _

private noncomputable def locBlow {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (exists_locBlow I U).choose

private noncomputable def locProj {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    locBlow I U ⟶ (U : X.Opens).toScheme :=
  (exists_locBlow I U).choose_spec.choose

private theorem isBlowup_locProj {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    IsBlowup (locProj I U) (I.comap (U : X.Opens).ι) :=
  (exists_locBlow I U).choose_spec.choose_spec

private noncomputable def locMap {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    locBlow I U ⟶ X :=
  locProj I U ≫ (U : X.Opens).ι

private theorem blowOver_locMap {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    BlowOver I (U : X.Opens) (locMap I U) :=
  blowOver_of_isBlowup (isBlowup_locProj I U)

private noncomputable def overlapOpens {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (locBlow I i).Opens :=
  (locMap I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def overlapIncl {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpens I i j).toScheme ⟶ locBlow I i :=
  (overlapOpens I i j).ι

private theorem overlapIncl_def {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapIncl I i j = (overlapOpens I i j).ι := rfl

private theorem isOpenImmersion_overlapIncl {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (overlapIncl I i j) := by
  rw [overlapIncl_def]
  infer_instance

private noncomputable def overlapMap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpens I i j).toScheme ⟶ X :=
  overlapIncl I i j ≫ locMap I i

private theorem overlapMap_def {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapMap I i j = overlapIncl I i j ≫ locMap I i := rfl

private theorem blowOver_overlapMap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    BlowOver I ((i : X.Opens) ⊓ (j : X.Opens)) (overlapMap I i j) :=
  blowOver_preimage (blowOver_locMap I i) (j : X.Opens)

private theorem overlapMap_base_mem {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (overlapOpens I i j).toScheme) :
    (overlapMap I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (blowOver_overlapMap I i j).1 (Set.mem_range_self p)

private theorem overlapMap_range_subset_swap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(overlapMap I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (overlapMap_base_mem I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (overlapMap_base_mem I i j p)).1⟩

private noncomputable def overlapTrans {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpens I i j).toScheme ⟶ (overlapOpens I j i).toScheme :=
  blowOverLift (blowOver_overlapMap I j i) (overlapMap I i j)
    (blowOver_overlapMap I i j).2.1 (overlapMap_range_subset_swap I i j)

private theorem overlapTrans_comp {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapTrans I i j ≫ overlapMap I j i = overlapMap I i j :=
  blowOverLift_spec _ _ _ _

private theorem isIso_overlapIncl_self {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (overlapIncl I i i) := by
  have := isOpenImmersion_overlapIncl I i i
  have e2 : ((overlapOpens I i i : (locBlow I i).Opens) : Set (locBlow I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (locMap I i).base v ∈ (i : X.Opens)
    exact (blowOver_locMap I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(overlapIncl I i i).base
      = Set.range ⇑(𝟙 (locBlow I i) : locBlow I i ⟶ locBlow I i).base := by
    rw [overlapIncl_def, Scheme.Opens.range_ι, e2, range_id_base]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (overlapIncl I i i) (𝟙 (locBlow I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem overlapTrans_self {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    overlapTrans I i i = 𝟙 ((overlapOpens I i i).toScheme) := by
  have := isOpenImmersion_overlapIncl I i i
  rw [← cancel_mono (overlapIncl I i i)]
  refine blowOver_hom_unique (blowOver_locMap I i) (overlapMap I i i)
    (blowOver_overlapMap I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (overlapMap_base_mem I i i p)).1
  · rw [Category.assoc, ← overlapMap_def, overlapTrans_comp]
  · rw [Category.id_comp, ← overlapMap_def]

private noncomputable def overlapPullbackMap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (overlapIncl I i j) (overlapIncl I i k) ⟶ X :=
  pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapMap I i j

private theorem overlapPullbackMap_def {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapPullbackMap I i j k
      = pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapMap I i j := rfl

private theorem overlapPullbackMap_cartier {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    IsEffectiveCartier (I.comap (overlapPullbackMap I i j k)) := by
  have := isOpenImmersion_overlapIncl I i j
  have := isOpenImmersion_overlapIncl I i k
  have h : overlapPullbackMap I i j k
      = (pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapIncl I i j)
        ≫ locMap I i := by
    rw [overlapPullbackMap_def, overlapMap_def, Category.assoc]
  rw [h]
  exact cartier_comp_openImmersion I _ (locMap I i) (blowOver_locMap I i).2.1

private theorem overlapPullbackMap_mem_inf_left {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlapIncl I i j) (overlapIncl I i k))) :
    (overlapPullbackMap I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [overlapPullbackMap_def, comp_base_apply]
  exact (blowOver_overlapMap I i j).1 (Set.mem_range_self _)

private theorem overlapPullbackMap_mem_inf_right {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlapIncl I i j) (overlapIncl I i k))) :
    (overlapPullbackMap I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : overlapPullbackMap I i j k
      = pullback.snd (overlapIncl I i j) (overlapIncl I i k) ≫ overlapMap I i k := by
    rw [overlapPullbackMap_def, overlapMap_def, overlapMap_def, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, comp_base_apply]
  exact (blowOver_overlapMap I i k).1 (Set.mem_range_self _)

private theorem overlapPullbackMap_range_subset_source {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(overlapPullbackMap I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (overlapPullbackMap_mem_inf_left I i j k p)).1

private theorem overlapPullbackMap_range_subset_target {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(overlapPullbackMap I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (overlapPullbackMap_mem_inf_left I i j k p)).2

private theorem overlapPullbackMap_range_subset_inf {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(overlapPullbackMap I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (overlapPullbackMap_mem_inf_left I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (overlapPullbackMap_mem_inf_right I i j k p)).2⟩

private noncomputable def overlapPullbackLift {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlapIncl I i j) (overlapIncl I i k) ⟶ (overlapOpens I j k).toScheme :=
  blowOverLift (blowOver_overlapMap I j k) (overlapPullbackMap I i j k)
    (overlapPullbackMap_cartier I i j k) (overlapPullbackMap_range_subset_inf I i j k)

private theorem overlapPullbackLift_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapPullbackLift I i j k ≫ overlapMap I j k = overlapPullbackMap I i j k :=
  blowOverLift_spec _ _ _ _

private theorem overlapTransPullback_comm {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapPullbackLift I i j k ≫ overlapIncl I j k
      = (pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapTrans I i j)
        ≫ overlapIncl I j i := by
  refine blowOver_hom_unique (blowOver_locMap I j) (overlapPullbackMap I i j k)
    (overlapPullbackMap_cartier I i j k) (overlapPullbackMap_range_subset_target I i j k) ?_ ?_
  · rw [Category.assoc, ← overlapMap_def, overlapPullbackLift_comp]
  · rw [Category.assoc, ← overlapMap_def, Category.assoc, overlapTrans_comp,
      overlapPullbackMap_def]

private noncomputable def overlapTransPullback {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlapIncl I i j) (overlapIncl I i k)
      ⟶ pullback (overlapIncl I j k) (overlapIncl I j i) :=
  pullback.lift (overlapPullbackLift I i j k)
    (pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapTrans I i j)
    (overlapTransPullback_comm I i j k)

private theorem overlapTransPullback_def {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapTransPullback I i j k
      = pullback.lift (overlapPullbackLift I i j k)
          (pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapTrans I i j)
          (overlapTransPullback_comm I i j k) := rfl

private theorem overlapTransPullback_snd {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapTransPullback I i j k ≫ pullback.snd (overlapIncl I j k) (overlapIncl I j i)
      = pullback.fst (overlapIncl I i j) (overlapIncl I i k) ≫ overlapTrans I i j := by
  rw [overlapTransPullback_def]
  exact pullback.lift_snd _ _ _

private theorem overlapTransPullback_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    overlapTransPullback I i j k ≫ overlapPullbackMap I j k i
      = overlapPullbackMap I i j k := by
  rw [overlapPullbackMap_def, overlapTransPullback_def, ← Category.assoc, pullback.lift_fst,
    overlapPullbackLift_comp]

private theorem glueCocycle {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    overlapTransPullback I i j k ≫ overlapTransPullback I j k i ≫ overlapTransPullback I k i j
      = 𝟙 (pullback (overlapIncl I i j) (overlapIncl I i k)) := by
  have := isOpenImmersion_overlapIncl I i j
  have := isOpenImmersion_overlapIncl I i k
  refine pullback_open_hom_ext (overlapIncl I i j) (overlapIncl I i k) ?_
  refine blowOver_hom_unique (blowOver_locMap I i) (overlapPullbackMap I i j k)
    (overlapPullbackMap_cartier I i j k) (overlapPullbackMap_range_subset_source I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← overlapMap_def, ← overlapPullbackMap_def, overlapTransPullback_comp,
      overlapTransPullback_comp, overlapTransPullback_comp]
  · simp only [Category.id_comp, Category.assoc]
    rw [← overlapMap_def, ← overlapPullbackMap_def]

private noncomputable def glueData {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => locBlow I i
      V := fun p => (overlapOpens I p.1 p.2).toScheme
      f := fun i j => overlapIncl I i j
      f_mono := fun i j => by
        have := isOpenImmersion_overlapIncl I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := isOpenImmersion_overlapIncl I i j
        have := isOpenImmersion_overlapIncl I i k
        infer_instance
      f_id := fun i => isIso_overlapIncl_self I i
      t := fun i j => overlapTrans I i j
      t_id := fun i => overlapTrans_self I i
      t' := fun i j k => overlapTransPullback I i j k
      t_fac := fun i j k => overlapTransPullback_snd I i j k
      cocycle := fun i j k => glueCocycle I i j k }
  f_open := fun i j => isOpenImmersion_overlapIncl I i j

private noncomputable def gluedScheme {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (glueData I).glued

private noncomputable def gluedIncl {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : locBlow I i ⟶ gluedScheme I :=
  (glueData I).ι i

private theorem isOpenImmersion_gluedIncl {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (gluedIncl I i) :=
  (glueData I).ι_isOpenImmersion i

private theorem glueCondition {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapTrans I i j ≫ overlapIncl I j i ≫ gluedIncl I j
      = overlapIncl I i j ≫ gluedIncl I i :=
  (glueData I).glue_condition i j

private theorem gluedIncl_jointly_surjective {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : gluedScheme I) :
    ∃ (j : X.affineOpens) (y : locBlow I j), (gluedIncl I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (glueData I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem gluedIncl_pullback_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (gluedIncl I x) (gluedIncl I y) ≫ locMap I x
      = pullback.snd (gluedIncl I x) (gluedIncl I y) ≫ locMap I y := by
  obtain ⟨m, hm1, hm2⟩ := PullbackCone.IsLimit.lift' ((glueData I).vPullbackConeIsLimit x y)
    (pullback.fst (gluedIncl I x) (gluedIncl I y))
    (pullback.snd (gluedIncl I x) (gluedIncl I y)) pullback.condition
  have e1 : m ≫ overlapIncl I x y = pullback.fst (gluedIncl I x) (gluedIncl I y) := hm1
  have e2 : m ≫ (overlapTrans I x y ≫ overlapIncl I y x)
      = pullback.snd (gluedIncl I x) (gluedIncl I y) := hm2
  have key : overlapIncl I x y ≫ locMap I x
      = (overlapTrans I x y ≫ overlapIncl I y x) ≫ locMap I y := by
    rw [Category.assoc]
    exact (overlapTrans_comp I x y).symm
  have A : pullback.fst (gluedIncl I x) (gluedIncl I y) ≫ locMap I x
      = m ≫ (overlapIncl I x y ≫ locMap I x) :=
    (congrArg (fun t => t ≫ locMap I x) e1).symm.trans
      (Category.assoc m (overlapIncl I x y) (locMap I x))
  have B : pullback.snd (gluedIncl I x) (gluedIncl I y) ≫ locMap I y
      = m ≫ ((overlapTrans I x y ≫ overlapIncl I y x) ≫ locMap I y) :=
    (congrArg (fun t => t ≫ locMap I y) e2).symm.trans
      (Category.assoc m (overlapTrans I x y ≫ overlapIncl I y x) (locMap I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def gluedProj {X : Scheme.{u}} (I : X.IdealSheafData) :
    gluedScheme I ⟶ X :=
  (glueData I).openCover.glueMorphisms (fun i => locMap I i)
    (fun x y => gluedIncl_pullback_comp I x y)

private theorem gluedIncl_comp_gluedProj {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : gluedIncl I i ≫ gluedProj I = locMap I i :=
  (glueData I).openCover.ι_glueMorphisms _ _ i

private theorem gluedProj_base_gluedIncl {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : locBlow I i) :
    (gluedProj I).base ((gluedIncl I i).base v) = (locMap I i).base v := by
  rw [← comp_base_apply, gluedIncl_comp_gluedProj]

private theorem mem_range_gluedIncl {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : gluedScheme I) (hp : (gluedProj I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(gluedIncl I i).base := by
  obtain ⟨j, y, hy⟩ := gluedIncl_jointly_surjective I p
  have h1 : (locMap I j).base y ∈ (i : X.Opens) := by
    rw [← gluedProj_base_gluedIncl I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(overlapIncl I j i).base := by
    rw [overlapIncl_def, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, hv⟩ := h2
  have hcb : (overlapTrans I j i ≫ overlapIncl I i j ≫ gluedIncl I i).base v
      = (overlapIncl I j i ≫ gluedIncl I j).base v := by
    rw [glueCondition I j i]
  rw [comp_base_apply, comp_base_apply, comp_base_apply] at hcb
  refine ⟨(overlapIncl I i j).base ((overlapTrans I j i).base v), ?_⟩
  rw [hcb, hv]
  exact hy

private theorem comp_gluedIncl_eq {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : IsEffectiveCartier (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {ax : P ⟶ locBlow I x} {ay : P ⟶ locBlow I y}
    (hax : ax ≫ locMap I x = q) (hay : ay ≫ locMap I y = q) :
    ax ≫ gluedIncl I x = ay ≫ gluedIncl I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : blowOverLift (blowOver_overlapMap I x y) q hq hxy ≫ overlapMap I x y = q :=
    blowOverLift_spec _ _ _ _
  have e1 : ax = blowOverLift (blowOver_overlapMap I x y) q hq hxy ≫ overlapIncl I x y := by
    refine blowOver_hom_unique (blowOver_locMap I x) q hq hx hax ?_
    rw [Category.assoc, ← overlapMap_def, hb1]
  have e2 : ay = (blowOverLift (blowOver_overlapMap I x y) q hq hxy ≫ overlapTrans I x y)
      ≫ overlapIncl I y x := by
    refine blowOver_hom_unique (blowOver_locMap I y) q hq hy hay ?_
    rw [Category.assoc, ← overlapMap_def, Category.assoc, overlapTrans_comp, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← glueCondition I x y]

private noncomputable def liftOpen {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def liftMap {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (liftOpen g i).toScheme ⟶ X :=
  (liftOpen g i).ι ≫ g

private theorem liftMap_def {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    liftMap g i = (liftOpen g i).ι ≫ g := rfl

private theorem liftMap_cartier {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (i : X.affineOpens) :
    IsEffectiveCartier (I.comap (liftMap g i)) :=
  cartier_comp_openImmersion I _ g hg

private theorem liftMap_range {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(liftMap g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [liftMap_def, comp_base_apply]
  exact opens_ι_mem (liftOpen g i) p

private noncomputable def liftChart {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (i : X.affineOpens) :
    (liftOpen g i).toScheme ⟶ locBlow I i :=
  blowOverLift (blowOver_locMap I i) (liftMap g i) (liftMap_cartier I g hg i)
    (liftMap_range g i)

private theorem liftChart_comp {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (i : X.affineOpens) :
    liftChart I g hg i ≫ locMap I i = liftMap g i :=
  blowOverLift_spec _ _ _ _

private noncomputable def liftCover {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (liftOpen g i).toScheme)
    (fun i => (liftOpen g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.exists_affineOpens_mem (g.base w)
      have hw : w ∈ Set.range ⇑(liftOpen g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, hv⟩ := hw
      exact ⟨i, v, hv⟩)

private theorem liftCover_hom_ext {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (liftOpen g i).ι ≫ a = (liftOpen g i).ι ≫ b) : a = b := by
  refine (liftCover g).hom_ext a b (fun i => ?_)
  exact h i

private theorem liftGlueCondition {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ (liftChart I g hg x ≫ gluedIncl I x)
      = pullback.snd (liftOpen g x).ι (liftOpen g y).ι
        ≫ (liftChart I g hg y ≫ gluedIncl I y) := by
  have hxy : pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x
      = pullback.snd (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g y := by
    rw [liftMap_def, liftMap_def, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hcart : IsEffectiveCartier (I.comap
      (pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x)) := by
    have h : pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x
        = (pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ (liftOpen g x).ι) ≫ g := by
      rw [liftMap_def, Category.assoc]
    rw [h]
    exact cartier_comp_openImmersion I _ g hg
  have hrx : Set.range ⇑(pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    exact liftMap_range g x (Set.mem_range_self _)
  have hry : Set.range ⇑(pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    exact liftMap_range g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine comp_gluedIncl_eq I x y
    (pullback.fst (liftOpen g x).ι (liftOpen g y).ι ≫ liftMap g x) hcart hrx hry ?_ ?_
  · rw [Category.assoc, liftChart_comp]
  · rw [Category.assoc, liftChart_comp, hxy]

private noncomputable def liftGlued {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) : W ⟶ gluedScheme I :=
  (liftCover g).glueMorphisms (fun i => liftChart I g hg i ≫ gluedIncl I i)
    (fun x y => liftGlueCondition I g hg x y)

private theorem liftGlued_ι {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (i : X.affineOpens) :
    (liftOpen g i).ι ≫ liftGlued I g hg = liftChart I g hg i ≫ gluedIncl I i :=
  (liftCover g).ι_glueMorphisms _ _ i

private theorem liftGlued_comp_gluedProj {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) : liftGlued I g hg ≫ gluedProj I = g := by
  refine liftCover_hom_ext g (liftGlued I g hg ≫ gluedProj I) g (fun i => ?_)
  rw [← Category.assoc, liftGlued_ι, Category.assoc, gluedIncl_comp_gluedProj, liftChart_comp,
    liftMap_def]

private theorem liftGlued_unique {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : IsEffectiveCartier (I.comap g)) (b : W ⟶ gluedScheme I)
    (hb : b ≫ gluedProj I = g) : b = liftGlued I g hg := by
  refine liftCover_hom_ext g b (liftGlued I g hg) (fun i => ?_)
  rw [liftGlued_ι]
  have hr : Set.range ⇑((liftOpen g i).ι ≫ b).base ⊆ Set.range ⇑(gluedIncl I i).base := by
    rintro _ ⟨p, rfl⟩
    refine mem_range_gluedIncl I i _ ?_
    rw [← comp_base_apply, Category.assoc, hb]
    exact liftMap_range g i (Set.mem_range_self p)
  have := isOpenImmersion_gluedIncl I i
  have hc : IsOpenImmersion.lift (gluedIncl I i) ((liftOpen g i).ι ≫ b) hr ≫ gluedIncl I i
      = (liftOpen g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have hc2 : IsOpenImmersion.lift (gluedIncl I i) ((liftOpen g i).ι ≫ b) hr ≫ locMap I i
      = liftMap g i := by
    rw [← gluedIncl_comp_gluedProj I i, ← Category.assoc, hc, Category.assoc, hb, liftMap_def]
  have hc3 : IsOpenImmersion.lift (gluedIncl I i) ((liftOpen g i).ι ≫ b) hr
      = liftChart I g hg i :=
    blowOver_hom_unique (blowOver_locMap I i) (liftMap g i) (liftMap_cartier I g hg i)
      (liftMap_range g i) hc2 (liftChart_comp I g hg i)
  rw [← hc, hc3]

private theorem isBlowup_gluedProj {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsBlowup (gluedProj I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (gluedIncl I i) := fun i =>
      isOpenImmersion_gluedIncl I i
    refine IsEffectiveCartier.of_isOpenImmersion_family (I.comap (gluedProj I))
      (fun i => locBlow I i) (fun i => gluedIncl I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := gluedIncl_jointly_surjective I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, gluedIncl_comp_gluedProj]
      exact (blowOver_locMap I i).2.1
  · intro W g hg
    exact ⟨liftGlued I g hg, liftGlued_comp_gluedProj I g hg,
      fun b hb => liftGlued_unique I g hg b hb⟩

theorem exists_isBlowup (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsBlowup π I :=
  ⟨gluedScheme I, gluedProj I, isBlowup_gluedProj I⟩

noncomputable section

noncomputable def blowup {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (exists_isBlowup X I).choose

noncomputable def blowup.proj {X : Scheme.{u}} (I : X.IdealSheafData) : blowup I ⟶ X :=
  (exists_isBlowup X I).choose_spec.choose

end

theorem blowup.isBlowup_proj {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsBlowup (blowup.proj I) I :=
  (exists_isBlowup X I).choose_spec.choose_spec

end Hironaka
