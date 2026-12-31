import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace StalkMapsSpecialization

theorem closed_of_stable {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y] (G : Set Y)
    (h : ∀ a b : Y, a ⤳ b → (a ∈ G ↔ b ∈ G)) : IsClosed G := by
  have fin := NoetherianSpace.finite_irreducibleComponents (α := Y)
  have e : G = ⋃ Z ∈ {Z ∈ irreducibleComponents Y | (Z ∩ G).Nonempty}, Z := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      exact ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
        x, mem_irreducibleComponent, hx⟩, mem_irreducibleComponent⟩
    · rintro ⟨Z, ⟨hZ, z, hzZ, hzG⟩, hx⟩
      have hc := isClosed_of_mem_irreducibleComponents Z hZ
      have hg := hZ.1.isGenericPoint_genericPoint_closure
      rw [hc.closure_eq] at hg
      exact (h _ _ (hg.specializes hx)).1 ((h _ _ (hg.specializes hzZ)).2 hzG)
  rw [e]
  exact (fin.subset (Set.sep_subset _ _)).isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

theorem clopen_of_stable {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y] (G : Set Y)
    (h : ∀ a b : Y, a ⤳ b → (a ∈ G ↔ b ∈ G)) : IsClopen G :=
  ⟨closed_of_stable G h, by simpa using (closed_of_stable Gᶜ fun a b hab => not_congr (h a b hab)).isOpen_compl⟩

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem closure_ex {H : SmallScheme₄} (f : H ⟶ Sp R) [QuasiCompact f] [LocallyOfFiniteType f] (G : Set H)
    (hG : ∀ a b : H, a ⤳ b → (a ∈ G ↔ b ∈ G)) :
    ∃ (C : SmallScheme₄) (c : C ⟶ H), IsClosedImmersion c ∧ Flat (c ≫ f) ∧ IsReduced C ∧ (∀ x : C, c.base x ∈ G) ∧
      (∀ (Ω : Type) [Field Ω] (p : Sp Ω ⟶ H) (s : R →+* Ω), Function.Injective s → p ≫ f = spm s →
        p.base (closedPoint Ω) ∈ G → ∃ z : Sp Ω ⟶ C, z ≫ c = p) ∧
      (∀ x : C, ∃ y : C, y ⤳ x ∧ ((c ≫ f).base y).asIdeal = ⊥) ∧
      ∀ U : C.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(C, U)
        (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ (c ≫ f).appLE ⊤ U le_top).hom)
          (nonZeroDivisors R)))) := by
  let K := FractionRing R
  let a := spm (algebraMap R K)
  have hC : IsClopen ((pullback.fst f a).base ⁻¹' G) := by
    haveI : LocallyOfFiniteType (pullback.snd f a) := inferInstance
    haveI : QuasiCompact (pullback.snd f a) := inferInstance
    haveI : IsLocallyNoetherian (pullback f a) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f a)
    haveI : CompactSpace ↥(pullback f a) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f a)
    haveI : IsNoetherian (pullback f a) := {}
    exact clopen_of_stable _ fun x y h => hG _ _ (h.map (pullback.fst f a).continuous)
  obtain ⟨Z, ι, hι, hZ, hιC, hlift⟩ := _root_.UnitaryShimuraModels.ShimuraModelExistence.redSub _ _ hC
  have hcond : (ι ≫ pullback.fst f a) ≫ f = (ι ≫ pullback.snd f a) ≫ a := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hlift_eq : pullback.lift _ _ hcond = ι := pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨C, c, j, hc, hjc, hpb, hflat⟩ := (_root_.UnitaryShimuraModels.clos_holds R K).1 H Z f (ι ≫ pullback.snd f a) (ι ≫ pullback.fst f a)
    hcond (by rw [hlift_eq]; exact hι)
  haveI : Flat (c ≫ f) := hflat
  obtain ⟨-, hgen, hred, hinj⟩ := (_root_.UnitaryShimuraModels.clos_holds R K).2 C Z (c ≫ f) _ j hpb
  have hgood : ∀ x : C, c.base x ∈ G := by
    intro x
    obtain ⟨y, hyx, hy⟩ := hgen x
    obtain ⟨z, rfl⟩ := _root_.UnitaryShimuraModels.ShimuraModelExistence.exists_preimage_of_genericFibre hpb y hy
    refine (hG _ _ (hyx.map c.continuous)).1 ?_
    have h1 : ι.base z ∈ (pullback.fst f a).base ⁻¹' G := by rw [← hιC]; exact ⟨z, rfl⟩
    have h2 : c.base (j.base z) = (pullback.fst f a).base (ι.base z) :=
      congrArg (fun h : Z ⟶ H => h.base z) hjc
    rw [h2]; exact h1
  refine ⟨C, c, hc, hflat, hred hZ, hgood, ?_, hgen, hinj⟩
  intro Ω _ p s hs hp hpG
  let σ : K →+* Ω := IsFractionRing.lift hs
  have hσ : σ.comp (algebraMap R K) = s := RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r
  have hsA : spm s = spm σ ≫ a := by rw [← hσ]; simp [spm, a]
  let q := pullback.lift (f := f) (g := a) p (spm σ) (by rw [hp, hsA])
  have hq : q ≫ pullback.fst f a = p := pullback.lift_fst _ _ _
  obtain ⟨z, hz⟩ := hlift Ω q (by
    change (pullback.fst f a).base (q.base _) ∈ G
    have : (pullback.fst f a).base (q.base (closedPoint Ω)) = p.base (closedPoint Ω) :=
      congrArg (fun h : Sp Ω ⟶ H => h.base (closedPoint Ω)) hq
    rw [this]; exact hpG)
  exact ⟨z ≫ j, by rw [Category.assoc, hjc, ← Category.assoc, hz, hq]⟩

def stk (X : SmallScheme₄) (q : X) : Type := ↑(X.presheaf.stalk q)
instance (X : SmallScheme₄) (q : X) : CommRing (stk X q) := inferInstanceAs (CommRing ↑(X.presheaf.stalk q))
instance (X : SmallScheme₄) (q : X) : IsLocalRing (stk X q) := inferInstanceAs (IsLocalRing ↑(X.presheaf.stalk q))
instance (X : SmallScheme₄) [IsLocallyNoetherian X] (q : X) : IsNoetherianRing (stk X q) :=
  inferInstanceAs (IsNoetherianRing ↑(X.presheaf.stalk q))
def toX (X : SmallScheme₄) (q : X) : Sp (stk X q) ⟶ X := X.fromSpecStalk q

theorem exists_stalk_hom_of_specializes {X : SmallScheme₄} {a b : X} (h : a ⤳ b) : ∃ σ : stk X b →+* stk X a, spm σ ≫ toX X b = toX X a :=
  ⟨(X.presheaf.stalkSpecializes h).hom, Scheme.SpecMap_stalkSpecializes_fromSpecStalk h⟩

theorem exists_stalk_hom_of_isLocalRing {X : SmallScheme₄} {T : Type} [CommRing T] [IsLocalRing T] (y : Sp T ⟶ X) :
    ∃ σ : stk X (y.base (closedPoint T)) →+* T, spm σ ≫ toX X _ = y :=
  ⟨(Scheme.stalkClosedPointTo y).hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk y⟩

end StalkMapsSpecialization
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace FlatClosureLegs
variable {R : Type} [CommRing R] {M X H : SmallScheme₄} (a₂ a₁ : H ⟶ M) (cc : X ⟶ M)

abbrev Q : SmallScheme₄ := pullback (pullback.fst a₂ cc ≫ a₁) cc
def mapH : Q a₂ a₁ cc ⟶ H := pullback.fst (pullback.fst a₂ cc ≫ a₁) cc ≫ pullback.fst a₂ cc
def leg₂ : Q a₂ a₁ cc ⟶ X := pullback.fst (pullback.fst a₂ cc ≫ a₁) cc ≫ pullback.snd a₂ cc
def leg₁ : Q a₂ a₁ cc ⟶ X := pullback.snd (pullback.fst a₂ cc ≫ a₁) cc

theorem w₂ : mapH a₂ a₁ cc ≫ a₂ = leg₂ a₂ a₁ cc ≫ cc := by
  simp only [mapH, leg₂, Category.assoc, pullback.condition]
theorem w₁ : mapH a₂ a₁ cc ≫ a₁ = leg₁ a₂ a₁ cc ≫ cc := by
  simp only [mapH, leg₁, Category.assoc]; exact pullback.condition

variable {a₂ a₁ cc} in
def lift {T : SmallScheme₄} (y : T ⟶ H) (x₂ x₁ : T ⟶ X) (h₂ : y ≫ a₂ = x₂ ≫ cc) (h₁ : y ≫ a₁ = x₁ ≫ cc) : T ⟶ Q a₂ a₁ cc :=
  pullback.lift (pullback.lift y x₂ h₂) x₁ (by rw [pullback.lift_fst_assoc, h₁])

section
variable {a₂ a₁ cc} {T : SmallScheme₄} (y : T ⟶ H) (x₂ x₁ : T ⟶ X) (h₂ : y ≫ a₂ = x₂ ≫ cc) (h₁ : y ≫ a₁ = x₁ ≫ cc)
theorem lift_comp_iteratedPullbackProjection : lift y x₂ x₁ h₂ h₁ ≫ mapH a₂ a₁ cc = y := by
  simp only [lift, mapH, pullback.lift_fst_assoc, pullback.lift_fst]
theorem lift_leg₂ : lift y x₂ x₁ h₂ h₁ ≫ leg₂ a₂ a₁ cc = x₂ := by
  simp only [lift, leg₂, pullback.lift_fst_assoc, pullback.lift_snd]
theorem lift_leg₁ : lift y x₂ x₁ h₂ h₁ ≫ leg₁ a₂ a₁ cc = x₁ := by
  simp only [lift, leg₁, pullback.lift_snd]
end

variable [IsClosedImmersion cc]

instance : IsClosedImmersion (mapH a₂ a₁ cc) := by unfold mapH; infer_instance

theorem fin_lift (π : M ⟶ Sp R) (ov : a₁ ≫ π = a₂ ≫ π) [IsFinite (pullback.lift a₁ a₂ ov)]
    (ov' : leg₁ a₂ a₁ cc ≫ cc ≫ π = leg₂ a₂ a₁ cc ≫ cc ≫ π) : IsFinite (pullback.lift _ _ ov') := by
  let m : pullback (cc ≫ π) (cc ≫ π) ⟶ pullback π π := pullback.lift (pullback.fst _ _ ≫ cc) (pullback.snd _ _ ≫ cc)
    (by simpa only [Category.assoc] using pullback.condition)
  haveI : Mono m := ⟨fun u v e => pullback.hom_ext
    ((cancel_mono cc).1 (by simpa only [Category.assoc, m, pullback.lift_fst] using congrArg (· ≫ pullback.fst π π) e))
    ((cancel_mono cc).1 (by simpa only [Category.assoc, m, pullback.lift_snd] using congrArg (· ≫ pullback.snd π π) e))⟩
  have e : pullback.lift _ _ ov' ≫ m = mapH a₂ a₁ cc ≫ pullback.lift a₁ a₂ ov := pullback.hom_ext
    (by simp only [Category.assoc, m, pullback.lift_fst, pullback.lift_fst_assoc, w₁])
    (by simp only [Category.assoc, m, pullback.lift_snd, pullback.lift_snd_assoc, w₂])
  haveI : IsFinite (pullback.lift _ _ ov' ≫ m) := by rw [e]; infer_instance
  exact IsFinite.of_comp _ m

theorem leg_qc (π : M ⟶ Sp R) [QuasiCompact π] [LocallyOfFiniteType π] (ov : a₁ ≫ π = a₂ ≫ π)
    [IsFinite (pullback.lift a₁ a₂ ov)] :
    QuasiCompact (leg₂ a₂ a₁ cc ≫ cc ≫ π) ∧ LocallyOfFiniteType (leg₂ a₂ a₁ cc ≫ cc ≫ π) := by
  have e : leg₂ a₂ a₁ cc ≫ cc ≫ π = mapH a₂ a₁ cc ≫ pullback.lift a₁ a₂ ov ≫ pullback.snd π π ≫ π := by
    rw [pullback.lift_snd_assoc, ← Category.assoc, ← Category.assoc, w₂]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

end FlatClosureLegs
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq IsIsog isogOf_holds)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.SpecialisationMapLemmas
namespace ClosedIsogenyConditions
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]

theorem closed_and {P Q : ModuliHomProperty i i' R} (hP : P.Closed) (hQ : Q.Closed) :
    ModuliHomProperty.Closed (i := i) (i' := i') (R := R) fun T _ s u u' φ => P T s u u' φ ∧ Q T s u u' φ := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  obtain ⟨J', hJ'⟩ := hQ T s u u' φ
  refine ⟨J ⊔ J', fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  rw [sup_le_iff]
  exact and_congr (hJ A σ v v' g g' φ' h1 h2 h3) (hJ' A σ v v' g g' φ' h1 h2 h3)

theorem closed_forall {ι : Type} (P : ι → ModuliHomProperty i i' R) (hP : ∀ a, (P a).Closed) :
    ModuliHomProperty.Closed (i := i) (i' := i') (R := R) fun T _ s u u' φ => ∀ a, P a T s u u' φ := by
  intro T _ _ s u u' φ
  choose J hJ using fun a => hP a T s u u' φ
  refine ⟨⨆ a, J a, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  simp only [iSup_le_iff]
  exact forall_congr' fun a => hJ a A σ v v' g g' φ' h1 h2 h3

section
variable {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} {g₁ : ℕ} {X : AbS A g₁} {X' : AbS B g₁}
  {gX : X'.A ⟶ X.A} {T T' : SmallScheme₄} {t : T ⟶ Sp A} {t' : T' ⟶ Sp B}

theorem baseChangeRelation_neg (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a : X.Pt t} {x : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) : IsRestrictionOfPoint gX q (-a) (-x) := by
  obtain ⟨y, hy⟩ := IsRestrictionOfPoint.ex h hq (-a)
  have h2 := IsRestrictionOfPoint.add h hq h1 hy
  rw [add_neg_cancel] at h2
  have h3 := IsRestrictionOfPoint.uniq h h2 (IsRestrictionOfPoint.zero h hq)
  rwa [show y = -x from (eq_neg_of_add_eq_zero_right h3)] at hy

theorem baseChangeRelation_sub (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a b : X.Pt t} {x y : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) (h2 : IsRestrictionOfPoint gX q b y) : IsRestrictionOfPoint gX q (a - b) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact IsRestrictionOfPoint.add h hq h1 (baseChangeRelation_neg h hq h2)
end

section
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B} {g₁ : ℕ} {X Y : AbS A g₁} {X' Y' : AbS B g₁}
  {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}

theorem baseChange_compat_sub (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {f f₂ : Hom X Y} {f' f₂' : Hom X' Y'}
    (e : Hom.m f' ≫ gY = gX ≫ Hom.m f) (e₂ : Hom.m f₂' ≫ gY = gX ≫ Hom.m f₂) :
    Hom.m (f' - f₂') ≫ gY = gX ≫ Hom.m (f - f₂) :=
  (baseChangeRelation_sub (q := gX) (a := f.1) (b := f₂.1) (x := f'.1) (y := f₂'.1) hY hX.pb.w e.symm e₂.symm).symm

theorem baseChange_compat_nsmul_id (hX : IsBC σ X X' gX) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ gX = gX ≫ Hom.m (n • Hom.id X) :=
  (IsRestrictionOfPoint.nsmul (q := gX) (a := (Hom.id X).1) (x := (Hom.id X').1) hX hX.pb.w
    (by simp [IsRestrictionOfPoint, Hom.id]) n).symm
end

theorem closed_lin (kc : KillsKernelIsClosed) (b : D.O) : ModuliHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Hom.comp φ (End.h (u.ι b)) = Hom.comp (End.h (u'.ι b)) φ := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u.X u.X u'.X 0 (Hom.comp φ (End.h (u.ι b)) - Hom.comp (End.h (u'.ι b)) φ)).2.1
    u.u.pol u'.u.pol u.u.pol_isInvertible u'.u.pol_isInvertible u.u.pol_veryAmple u'.u.pol_veryAmple
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  beta_reduce
  rw [← sub_eq_zero]
  refine hJ A σ v.X v'.X g g' _ h1.1 h2.1 (baseChange_compat_sub h1.1 h2.1 ?_ ?_)
  · change (Hom.m (End.h (v.ι b)) ≫ Hom.m φ') ≫ g' = g ≫ Hom.m (End.h (u.ι b)) ≫ Hom.m φ
    rw [Category.assoc, h3, ← Category.assoc, h1.2.1 b, Category.assoc]
  · change (Hom.m φ' ≫ Hom.m (End.h (v'.ι b))) ≫ g' = g ≫ Hom.m φ ≫ Hom.m (End.h (u'.ι b))
    rw [Category.assoc, h2.2.1 b, ← Category.assoc, h3, Category.assoc]

theorem closed_pt (kc : KillsKernelIsClosed) (p : ∀ {T : Type} [CommRing T] (u : NaiveModuliObject₃ i T), u.X.Pt (𝟙 _))
    (p' : ∀ {T : Type} [CommRing T] (u : NaiveModuliObject₃ i' T), u.X.Pt (𝟙 _))
    (hp : ∀ {T A : Type} [CommRing T] [CommRing A] (σ : T →+* A) (u : NaiveModuliObject₃ i T) (v : NaiveModuliObject₃ i A) g, IsBaseChangeUpToBundles σ u v g →
      (p v).1 ≫ g = spm σ ≫ (p u).1)
    (hp' : ∀ {T A : Type} [CommRing T] [CommRing A] (σ : T →+* A) (u : NaiveModuliObject₃ i' T) (v : NaiveModuliObject₃ i' A) g, IsBaseChangeUpToBundles σ u v g →
      (p' v).1 ≫ g = spm σ ≫ (p' u).1) (m : ℕ) : ModuliHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Hom.app φ _ (p u) = m • p' u' := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u'.X u'.X u'.X 0 0).2.2 (Hom.app φ _ (p u) - m • p' u')
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  beta_reduce
  rw [← sub_eq_zero]
  have hq : spm σ ≫ 𝟙 (Sp T) = 𝟙 (Sp A) ≫ spm σ := by simp
  refine hJ A σ v'.X g' _ h2.1 (Eq.symm ?_)
  exact baseChangeRelation_sub h2.1 hq (IsRestrictionOfPoint.hom h3 (hp σ u v g h1).symm) (IsRestrictionOfPoint.nsmul h2.1 hq (hp' σ u' v' g' h2).symm m)

theorem closed_kills (kc : KillsKernelIsClosed) {n : ℕ} (hn : 0 < n) (b : D.O) : ModuliHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Kills (n • Hom.id u.X) (Hom.comp φ (End.h (u.ι b))) := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u.X u.X u'.X (n • Hom.id u.X) (Hom.comp φ (End.h (u.ι b)))).1
    (isogOf_holds T D.g u.X u.X (n • Hom.id u.X) (Hom.id u.X) n hn (Hom.ext' (Category.comp_id _))).1
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  refine hJ A σ v.X v.X v'.X g g g' _ _ h1.1 h1.1 h2.1 (baseChange_compat_nsmul_id h1.1 n) ?_
  change (Hom.m (End.h (v.ι b)) ≫ Hom.m φ') ≫ g' = g ≫ Hom.m (End.h (u.ι b)) ≫ Hom.m φ
  rw [Category.assoc, h3, ← Category.assoc, h1.2.1 b, Category.assoc]

def P0 (L : SplitPlaceIdempotents₂ D.O D.I) (w : D.I) : ModuliHomProperty i i R := fun T _ _ u u' φ =>
  IsOrderLinearHom u.ι u'.ι φ ∧ Mult (pcl u) (pcl u') φ (L.l ^ 2) ∧ Lvl L.l u u' φ ∧
    Kills (L.l • Hom.id u.X) (Hom.comp φ (End.h (u.ι (1 - L.e w))))

theorem p0_closed (mc : MultiplierConditionClosed₃) (kc : KillsKernelIsClosed) (L : SplitPlaceIdempotents₂ D.O D.I) (w : D.I) :
    (P0 (i := i) (R := R) L w).Closed :=
  closed_and (closed_forall _ fun b => closed_lin kc b) <|
    closed_and (mc k D i i R (L.l ^ 2)) <|
    closed_and (closed_and
      (closed_forall _ fun j => closed_pt kc (fun u => u.u.P j) (fun u => u.u.P j)
        (fun _ _ _ _ h => h.2.2.2.1 j) (fun _ _ _ _ h => h.2.2.2.1 j) L.l)
      (closed_forall _ fun s => closed_pt kc (fun u => u.Q s) (fun u => u.Q s)
        (fun _ _ _ _ h => h.2.2.2.2 s) (fun _ _ _ _ h => h.2.2.2.2 s) L.l))
      (closed_kills kc L.prime.pos _)

end ClosedIsogenyConditions
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl FlatClosureLegs
namespace IsogenyDataBaseChange
section
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]

theorem naiveBaseChange_refl {T : Type} [CommRing T] (u : NaiveModuliObject₃ i T) : IsBaseChangeUpToBundles (RingHom.id T) u u (𝟙 _) := by
  have h := _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl u.u
  exact ⟨h.bc, fun _ => by simp, (locIso_iff u.u.f (invertible_pullback _ u.u.pol_isInvertible) u.u.pol_isInvertible).2 h.li, h.P,
    fun _ => by rw [AbS.specMap_id₁₀]; simp⟩

theorem homProperty_baseChange {P : ModuliHomProperty i i' R} (hP : P.Closed) {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A]
    (s : R →+* T) {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i' T} {φ : Hom u.X u'.X} (h : P T s u u' φ) (σ : T →+* A)
    {v : NaiveModuliObject₃ i A} {v' : NaiveModuliObject₃ i' A} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} {φ' : Hom v.X v'.X}
    (h1 : IsBaseChangeUpToBundles σ u v g) (h2 : IsBaseChangeUpToBundles σ u' v' g') (h3 : Hom.m φ' ≫ g' = g ≫ Hom.m φ) : P A (σ.comp s) v v' φ' := by
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  have h0 := (hJ T (RingHom.id T) u u' (𝟙 _) (𝟙 _) φ (naiveBaseChange_refl u) (naiveBaseChange_refl u') (by simp)).1
    (by rwa [RingHom.id_comp])
  refine (hJ A σ v v' g g' φ' h1 h2 h3).2 (h0.trans fun x hx => ?_)
  have : x = 0 := hx
  rw [this]; exact map_zero σ
end

theorem spec_map_injective {A B : Type} [CommRing A] [CommRing B] {s s' : A →+* B} (e : spm s = spm s') : s = s' := by
  have := Spec.map_injective e
  exact congrArg CommRingCat.Hom.hom this

variable (c : Cx) {w : c.D.I} (H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w))

abbrev IsogenySchemePullback : SmallScheme₄ := Q H0.a₂ H0.a₁ c.S.c
abbrev qH : IsogenySchemePullback c H0 ⟶ H0.H := mapH H0.a₂ H0.a₁ c.S.c
abbrev qS : IsogenySchemePullback c H0 ⟶ c.S.X := leg₂ H0.a₂ H0.a₁ c.S.c
abbrev qT : IsogenySchemePullback c H0 ⟶ c.S.X := leg₁ H0.a₂ H0.a₁ c.S.c

theorem target_comp_structure_eq_source : qT c H0 ≫ c.S.f = qS c H0 ≫ c.S.f := by
  change qT c H0 ≫ c.S.c ≫ c.S.π = qS c H0 ≫ c.S.c ≫ c.S.π
  rw [← Category.assoc, ← Category.assoc, ← w₁, ← w₂, Category.assoc, Category.assoc, H0.ov]

def Dta {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ IsogenySchemePullback c H0) (s : c.O₀ →+* T) (u u' : NaiveModuliObject₃ c.i T)
    (φ : Hom u.X u'.X) : Prop :=
  c.At s (y ≫ qS c H0) u ∧ c.At s (y ≫ qT c H0) u' ∧ ∃ h, y ≫ qH c H0 = H0.pt s φ h

variable {c H0}

theorem data_ex (ob : ObjAt) {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ IsogenySchemePullback c H0) :
    ∃ s u u' φ, Dta c H0 y s u u' φ := by
  let s : c.O₀ →+* T := (Spec.preimage ((y ≫ qS c H0) ≫ c.S.f)).hom
  have hs : (y ≫ qS c H0) ≫ c.S.f = spm s := (Spec.map_preimage _).symm
  obtain ⟨u, hu⟩ := (ob c).1 T s (y ≫ qS c H0) hs
  obtain ⟨u', hu'⟩ := (ob c).1 T s (y ≫ qT c H0) (by rw [Category.assoc, target_comp_structure_eq_source, ← Category.assoc, hs])
  obtain ⟨φ, h, e⟩ := H0.surj s u u' (y ≫ qH c H0) (by rw [Category.assoc, w₂, ← Category.assoc]; exact hu)
    (by rw [Category.assoc, w₁, ← Category.assoc]; exact hu')
  exact ⟨s, u, u', φ, hu, hu', h, e.symm⟩

variable {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A] [IsNoetherianRing A]
  {y : Sp T ⟶ IsogenySchemePullback c H0} {s : c.O₀ →+* T} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X}

theorem isogenyData_baseChange₂ (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {v v' : NaiveModuliObject₃ c.i A} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} {φ' : Hom v.X v'.X}
    (h1 : IsBaseChangeUpToBundles σ u v g) (h2 : IsBaseChangeUpToBundles σ u' v' g') (h3 : Hom.m φ' ≫ g' = g ≫ Hom.m φ) :
    Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ' := by
  obtain ⟨a₂, a₁, h, e⟩ := hd
  have hp := homProperty_baseChange hP s h σ h1 h2 h3
  refine ⟨?_, ?_, hp, ?_⟩
  · rw [Category.assoc]; exact ((ob c).2.2.1 T A s σ _ u v a₂).2 ⟨g, h1⟩
  · rw [Category.assoc]; exact ((ob c).2.2.1 T A s σ _ u' v' a₁).2 ⟨g', h2⟩
  · rw [Category.assoc, e]; exact (H0.bc s σ φ φ' h hp g g' h1 h2 h3).symm

theorem isogenyData_compatible₂ (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {v v' : NaiveModuliObject₃ c.i A} {φ' : Hom v.X v'.X} (hd' : Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ') :
    ∃ g g', IsBaseChangeUpToBundles σ u v g ∧ IsBaseChangeUpToBundles σ u' v' g' ∧ Hom.m φ' ≫ g' = g ≫ Hom.m φ := by
  obtain ⟨g, h1⟩ := ((ob c).2.2.1 T A s σ _ u v hd.1).1 (by rw [← Category.assoc]; exact hd'.1)
  obtain ⟨g', h2⟩ := ((ob c).2.2.1 T A s σ _ u' v' hd.2.1).1 (by rw [← Category.assoc]; exact hd'.2.1)
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T A σ c.D.g c.D.g u.X v.X g u'.X v'.X g' h1.1 h2.1
  obtain ⟨-, -, p₂, e₂⟩ := isogenyData_baseChange₂ ob hP hd σ h1 h2 (hb φ).1
  obtain ⟨-, -, p₁, e₁⟩ := hd'
  have := H0.inj (σ.comp s) _ _ p₂ p₁ (e₂.symm.trans e₁)
  exact ⟨g, g', h1, h2, by rw [← this]; exact (hb φ).1⟩

theorem data_s (ob : ObjAt) {s' : c.O₀ →+* T} {v v' : NaiveModuliObject₃ c.i T} {φ' : Hom v.X v'.X} (hd : Dta c H0 y s u u' φ)
    (hd' : Dta c H0 y s' v v' φ') : s = s' :=
  spec_map_injective (((ob c).2.1 T s _ u hd.1).symm.trans ((ob c).2.1 T s' _ v hd'.1))

theorem data_pol (ob : ObjAt) (hd : Dta c H0 y s u u' φ) :
    IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t ∧ IsPol (underlyingSchemeWithAction u') (pcl u') c.i.t :=
  ⟨((ob c).2.2.2.1 T s _ u hd.1).2.2, ((ob c).2.2.2.1 T s _ u' hd.2.1).2.2⟩

theorem isLinearWithQuasiInverse_of_isogenyData (ob : ObjAt) (im : IsogMult) (hd : Dta c H0 y s u u' φ) : IsLinearWithQuasiInverse (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') φ := by
  obtain ⟨-, -, h, -⟩ := id hd
  obtain ⟨ψ, e⟩ := im c.D.O T c.D.g (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (pcl u) (pcl u') c.i.t (c.L.l ^ 2) φ
    (by have := c.i.ht; omega) (pow_pos c.L.prime.pos 2) (data_pol ob hd).1 h.2.1
  exact ⟨h.1, ψ, _, Nat.mul_pos (by have := c.i.ht; omega) (pow_pos c.L.prime.pos 2), e⟩

theorem isogenyDegree_baseChange (K : LocalIsogenyCalculus₂) (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    (hd : Dta c H0 y s u u' φ) (σ : T →+* A) [Nontrivial A] {v v' : NaiveModuliObject₃ c.i A} {φ' : Hom v.X v'.X}
    (hd' : Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ') (x : c.D.I) (d : ℕ)
    (h : c.L.HasDegreeAtPlace x (X := underlyingSchemeWithAction u) (Y := u'.X) φ d) : c.L.HasDegreeAtPlace x (X := underlyingSchemeWithAction v) (Y := v'.X) φ' d := by
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible₂ ob hP hd σ hd'
  have o₁ : IsActionBaseChange₂ σ (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) g := ⟨h1.1, h1.2.1⟩
  have o₂ : IsActionBaseChange₂ σ (underlyingSchemeWithAction u') (underlyingSchemeWithAction v') g' := ⟨h2.1, h2.2.1⟩
  exact (((K.bc c.D.O c.D.I c.L c.D.g T A σ).2 _ _ _ _ _ _ _ _ _ o₁ o₂ o₁).2.2 φ φ' h3).2.2.2.1 x d inferInstance h

end IsogenyDataBaseChange
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl FlatClosureLegs IsogenyDataBaseChange
namespace TypeLocusSpecializationStable
variable (c : Cx) {w : c.D.I} (H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)) (j : ℕ)

def Good {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ IsogenySchemePullback c H0) : Prop :=
  ∀ s u u' φ, Dta c H0 y s u u' φ →
    c.L.HasDegreeAtPlace w (X := underlyingSchemeWithAction u) (Y := u'.X) φ (4 - j) ∧ c.L.HasDegreeAtPlace (c.L.c w) (X := underlyingSchemeWithAction u) (Y := u'.X) φ (4 + j)

variable {c H0 j}

theorem structureMap_eq_comp_of_isogenyData {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A] [IsNoetherianRing A] (ob : ObjAt)
    {y : Sp T ⟶ IsogenySchemePullback c H0} {s : c.O₀ →+* T} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {s' : c.O₀ →+* A} {v v' : NaiveModuliObject₃ c.i A} {φ' : Hom v.X v'.X}
    (hd' : Dta c H0 (spm σ ≫ y) s' v v' φ') : s' = σ.comp s := by
  refine spec_map_injective ?_
  rw [← (ob c).2.1 A s' _ v hd'.1, AbS.specMap_comp₂₈, ← (ob c).2.1 T s _ u hd.1]
  simp only [Category.assoc]

theorem good_iff (K : LocalIsogenyCalculus₂) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    {T A : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (y : Sp T ⟶ IsogenySchemePullback c H0) (σ : T →+* A) : Good c H0 j (spm σ ≫ y) ↔ Good c H0 j y := by
  constructor
  · intro hg s u u' φ hd
    obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ y)
    obtain rfl := structureMap_eq_comp_of_isogenyData ob hd σ hd'
    have q := isLinearWithQuasiInverse_of_isogenyData ob im hd
    have q' := isLinearWithQuasiInverse_of_isogenyData ob im hd'
    obtain ⟨a₁, a₂⟩ := hg _ _ _ _ hd'
    have key : ∀ (x : c.D.I) (d : ℕ), c.L.HasDegreeAtPlace x (X := underlyingSchemeWithAction v) (Y := v'.X) φ' d →
        c.L.HasDegreeAtPlace x (X := underlyingSchemeWithAction u) (Y := u'.X) φ d := fun x d h => by
      obtain ⟨e, he⟩ := (K.dg c.D.O c.D.I c.L c.D.g T x (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (underlyingSchemeWithAction u') φ q).1
      have := isogenyDegree_baseChange K ob hP hd σ hd' x e he
      obtain rfl := (K.dg c.D.O c.D.I c.L c.D.g A x (underlyingSchemeWithAction v) (underlyingSchemeWithAction v') (underlyingSchemeWithAction v') φ' q').2.1 _ _ this h
      exact he
    exact ⟨key _ _ a₁, key _ _ a₂⟩
  · intro hg s' v v' φ' hd'
    obtain ⟨s, u, u', φ, hd⟩ := data_ex ob y
    obtain rfl := structureMap_eq_comp_of_isogenyData ob hd σ hd'
    obtain ⟨a₁, a₂⟩ := hg _ _ _ _ hd
    exact ⟨isogenyDegree_baseChange K ob hP hd σ hd' _ _ a₁, isogenyDegree_baseChange K ob hP hd σ hd' _ _ a₂⟩

variable (c H0 j) in
def typeLocus [IsLocallyNoetherian (IsogenySchemePullback c H0)] : Set (IsogenySchemePullback c H0) :=
  {q | Good c H0 j (StalkMapsSpecialization.toX (IsogenySchemePullback c H0) q)}

variable [IsLocallyNoetherian (IsogenySchemePullback c H0)]

theorem isogenyConditionSet_stable (K : LocalIsogenyCalculus₂) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    (a b : IsogenySchemePullback c H0) (h : a ⤳ b) : a ∈ typeLocus c H0 j ↔ b ∈ typeLocus c H0 j := by
  obtain ⟨σ, e⟩ := StalkMapsSpecialization.exists_stalk_hom_of_specializes h
  change Good c H0 j _ ↔ Good c H0 j _
  rw [← e]
  exact good_iff K ob im hP _ σ

theorem good_pt (K : LocalIsogenyCalculus₂) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (y : Sp T ⟶ IsogenySchemePullback c H0) :
    Good c H0 j y ↔ y.base (closedPoint T) ∈ typeLocus c H0 j := by
  obtain ⟨σ, e⟩ := StalkMapsSpecialization.exists_stalk_hom_of_isLocalRing y
  change _ ↔ Good c H0 j _
  rw [← good_iff K ob im hP _ σ, e]

end TypeLocusSpecializationStable
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
namespace CorrespondenceLocalIsogeny
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ}

theorem pt_mul {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  simp only [orderActionOnPoints]
  rw [show End.h (i (a * b)) = Hom.comp (End.h (i a)) (End.h (i b)) by rw [map_mul]; rfl, Hom.comp_app]
theorem pt_add {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  simp only [orderActionOnPoints]
  rw [show End.h (i (a + b)) = End.h (i a) + End.h (i b) by rw [map_add]; rfl, Hom.add_app]
theorem pt_one {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : orderActionOnPoints i 1 x = x := by
  simp only [orderActionOnPoints]
  rw [show End.h (i 1) = Hom.id X by rw [map_one]; rfl]
  exact Subtype.ext (Category.comp_id _)
theorem pt_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (n : O) x = n • x := by
  induction n with
  | zero =>
    have : (((0 : ℕ) : O)) = 0 := Nat.cast_zero
    rw [this, zero_nsmul]; simp only [orderActionOnPoints]
    rw [show End.h (i 0) = 0 by rw [map_zero]; rfl]
    exact Hom.app_zero _ _
  | succ n ih => rw [Nat.cast_succ, pt_add, pt_one, ih, succ_nsmul]

theorem exists_pow (a : O) (n : ℕ) : ∃ q, (1 - a) ^ n = 1 - a * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q + 1 - a * q, by rw [pow_succ, hq]; ring⟩

variable [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)

theorem act_e_zero {X : AbelianSchemeWithAction₂ O R g} {u w : W} (h : u ≠ w) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.X.Pt t)
    (hl : L.l • x = 0) {n : ℕ} (hn : orderActionOnPoints X.i ((1 - L.e u) ^ n) x = 0) : orderActionOnPoints X.i (L.e w) x = 0 := by
  obtain ⟨q, hq⟩ := exists_pow (L.e u) n
  obtain ⟨b, hb⟩ := L.e_orth u w h
  have h1 : x = orderActionOnPoints X.i (L.e u * q) x := by
    have := pt_add X.i (1 - L.e u * q) (L.e u * q) x
    rw [sub_add_cancel, pt_one, ← hq, hn, zero_add] at this
    exact this
  rw [h1, ← pt_mul, show L.e w * (L.e u * q) = (b * q) * (L.l : O) by
    linear_combination q * (mul_comm (L.e w) (L.e u)).trans hb, pt_mul, pt_nat, hl]
  exact map_zero _

variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsNoetherianRing R]

theorem dividesAt_mul_of_ne_place (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A)
    (lin : IsOrderLinearHom X.i Y.i f) {w u : W} (h : u ≠ w)
    (k : Kills (L.l • Hom.id X.X) (Hom.comp f (End.h (X.i (1 - L.e w))))) : L.DividesAtPlace₂ u (L.mul X 1) f := by
  have at1 := (K.atPlace₃ O W L g R u X X X c c c).1 1
  have q := ((K.atPlace₃ O W L g R u X X X c c c).2 1 _ at1).1
  refine (((K.dv O W L g R).2.2.2.2.2 u X X Y (L.mul X 1) f q lin).1).2 ?_
  rintro T _ _ x ⟨hx, hp⟩
  refine ⟨?_, hp⟩
  obtain ⟨n, -, hn⟩ := hp
  have hl : L.l • x = 0 := by simpa using hx
  have hz := act_e_zero L h x hl hn
  have h2 := pt_add X.i (1 - L.e w) (L.e w) x
  rw [sub_add_cancel, pt_one, hz, add_zero] at h2
  have h3 := k T x (by simpa using hl)
  rw [Hom.comp_app] at h3
  rw [h2]; exact h3

theorem atPlace_and_divides_of_kills (K : LocalIsogenyCalculus₂) {X Y : AbelianSchemeWithAction₂ O R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {t : ℕ}
    (ht : ¬ L.l ∣ t) (pX : IsPol X c t) (pY : IsPol Y c' t) {f : Hom X.X Y.X} (lin : IsOrderLinearHom X.i Y.i f)
    (mult : Mult c c' f (L.l ^ 2)) {ψ : Hom Y.X X.X} (hψ : Hom.comp ψ f = L.mul X 2) (w : W)
    (k : Kills (L.l • Hom.id X.X) (Hom.comp f (End.h (X.i (1 - L.e w))))) :
    L.AtW w 1 c c' f ∧ L.DividesAtPlace₂ (L.c w) (L.mul X 1) f ∧ L.DividesAtPlace₂ w f (L.mul X 1) := by
  have at1 := fun u => (K.atPlace₃ O W L g R u X X X c c c).1 1
  have hm : Hom.comp (L.mul X 1) (L.mul X 1) = L.mul X 2 := by
    simp only [SplitPlaceIdempotents₂.mul, Hom.comp_nsmul_id, smul_smul, ← pow_add]
  have fw : ∀ u, L.DividesAtPlace₂ u (L.mul X 1) f ↔ L.DividesAtPlace₂ (L.c u) f (L.mul X 1) := fun u =>
    ((K.fw O W L g R u 2 t X X Y c c c' (L.mul X 1) f ht pX pY).1 (L.mul X 1) ψ (at1 u).lin lin hm hψ
      (at1 u).mult mult).1
  have d1 : ∀ u, u ≠ w → L.DividesAtPlace₂ u (L.mul X 1) f := fun u h => dividesAt_mul_of_ne_place L K c lin h k
  have d2 : ∀ u, u ≠ L.c w → L.DividesAtPlace₂ u f (L.mul X 1) := fun u h => by
    have := (fw (L.c u)).1 (d1 _ fun e => h (by rw [← e, L.cc]))
    rwa [L.cc] at this
  exact ⟨⟨lin, ⟨ψ, hψ⟩, mult, fun u h h' => ⟨d2 u h', d1 u h⟩⟩, d1 _ (L.c_ne w), d2 _ (L.c_ne w).symm⟩

end CorrespondenceLocalIsogeny
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl
namespace AdmissibleIsogenyQuasiInverse
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k}

theorem isPol_polarisedObject₂ {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : IsPol x.ob x.cl t where
  ros b S s p q := by
    have h := (_root_.UnitaryShimuraModels.Md.rosati_iff_isRosatiFamily x.i x.inv).1 x.ros (star b) S s p q
    rw [star_star] at h
    exact h.symm
  ker T' _ _ p h := (x.ker T' p).1 ((inK_iff_pairing_eq_zero x.inv p).2 fun T'' ψ y => by
    rw [bil_comm]; exact h T'' ψ y)

theorem mult_of_same {t : ℕ} {T : Type} [CommRing T] (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ)
    (h : SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m)) : Mult x.cl y.cl φ m := by
  intro S s p q
  have := (sameCl_iff (invertible_pullback _ y.inv) (invertible_tensorPower x.inv m)).1 h S s p q
  rwa [cl_pullback₂ _ y.inv, bil_picPullback_eq_bil_app, cl_tensorPower x.inv, bil_nsmul] at this

variable {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : MiddleDegreeVanishing.SG.Lev D}

theorem bil_app_eq_smul_of_level {p : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X}
    (h : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t)) {S : SmallScheme₄} {t : S ⟶ Sp Ω} (x y : p.X.Pt t) :
    bil (pcl u) (Hom.app θ t x) (Hom.app θ t y) = i.t • bil p.cl x y := by
  have sc := (_root_.UnitaryShimuraModels.Done.clCalc Ω D.g D.g p.X p.X).2.1 _ _ (invertible_pullback _ u.u.pol_isInvertible) (invertible_tensorPower p.inv _) h
  have := (sameCl_iff (invertible_pullback _ u.u.pol_isInvertible) (invertible_tensorPower p.inv _)).1 sc S t x y
  have h3 : bil (pbc (Hom.m θ) (pcl u)) x y = bil (cl (tp p.L i.t) (invertible_tensorPower p.inv _)) x y := this
  rw [bil_picPullback_eq_bil_app, cl_tensorPower p.inv, bil_nsmul] at h3
  exact h3

theorem exists_quasiInverse_of_level (hI : IsogMult) {p p' : InfiniteLevelPoint₃ D s} {u u' : NaiveModuliObject₃ i Ω} (hu : IsImageAtLevel₃ i p u) (hu' : IsImageAtLevel₃ i p' u')
    {φ : Hom u.X u'.X} {m : ℕ} (hm : 0 < m) (hM : Mult (pcl u) (pcl u') φ m) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = m • Hom.id u.X := by
  obtain ⟨θ, iθ, -, lθ, -⟩ := hu
  obtain ⟨θ', iθ', -, lθ', -⟩ := hu'
  haveI := iθ; haveI := iθ'
  obtain ⟨χ, hχ⟩ := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.ex_inv θ'
  have h1 : Hom.comp θ' χ = Hom.id u'.X := Hom.ext' (by change Hom.m χ ≫ Hom.m θ' = 𝟙 _; rw [hχ]; simp)
  let φ₀ : Hom p.X p'.X := Hom.comp χ (Hom.comp φ θ)
  have h2 : ∀ {S : SmallScheme₄} {t : S ⟶ Sp Ω} (x : p.X.Pt t), Hom.app θ' t (Hom.app φ₀ t x) = Hom.app φ t (Hom.app θ t x) := by
    intro S t x
    rw [← Hom.comp_app]
    change Hom.app (Hom.comp θ' (Hom.comp χ (Hom.comp φ θ))) t x = _
    rw [← Hom.comp_assoc, h1, Hom.id_comp, Hom.comp_app]
  have hs : SameCl p.X (pb (Hom.m φ₀) p'.L) (tp p.L m) := by
    refine ((_root_.UnitaryShimuraModels.Done.clCalc Ω D.g D.g p.X p.X).2.2.2.1 _ _ i.t (invertible_pullback _ p'.inv) (invertible_tensorPower p.inv _)
      (by have := i.ht; omega)).1 ?_
    rw [sameCl_iff (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower (invertible_tensorPower p.inv _) _)]
    intro S t x y
    rw [cl_tensorPower (invertible_pullback _ p'.inv), cl_tensorPower (invertible_tensorPower p.inv _), cl_tensorPower p.inv, cl_pullback₂ _ p'.inv, bil_nsmul, bil_nsmul, bil_nsmul,
      bil_picPullback_eq_bil_app]
    have e1 := bil_app_eq_smul_of_level lθ' (Hom.app φ₀ t x) (Hom.app φ₀ t y)
    rw [h2, h2, hM, bil_app_eq_smul_of_level lθ] at e1
    rw [← e1, smul_comm]
  obtain ⟨ψ₀, h3⟩ := hI D.O Ω D.g p.ob p'.ob p.cl p'.cl 1 m φ₀ one_pos hm (isPol_polarisedObject₂ p.toPObj)
    (mult_of_same p.toPObj p'.toPObj φ₀ m hs)
  refine ⟨Hom.comp θ (Hom.comp ψ₀ χ), Hom.ext' ?_⟩
  rw [← cancel_epi (Hom.m θ)]
  have h4 : Hom.comp (Hom.comp (Hom.comp θ (Hom.comp ψ₀ χ)) φ) θ = Hom.comp (m • Hom.id u.X) θ := by
    rw [Hom.nsmul_id_comp, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc]
    change Hom.comp θ (Hom.comp ψ₀ φ₀) = _
    rw [h3, one_mul, Hom.comp_nsmul_id]
  exact congrArg Hom.m h4

end AdmissibleIsogenyQuasiInverse
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl FlatClosureLegs IsogenyDataBaseChange TypeLocusSpecializationStable
namespace QuasiInverseOnCharts

def Charts {R : Type} [CommRing R] {C : SmallScheme₄} (f : C ⟶ Sp R) : Prop :=
  ∀ U : C.Opens, IsAffineOpen U → ∃ (T₀ : Type) (_ : CommRing T₀) (_ : IsNoetherianRing T₀) (sU : R →+* T₀)
    (e : Sp T₀ ⟶ C), e ≫ f = spm sU ∧ (∀ (T : Type) [CommRing T] (x : Sp T ⟶ C), ⊤ ≤ x ⁻¹ᵁ U →
      ∃ ψ : T₀ →+* T, x = spm ψ ≫ e) ∧
    ∀ b : T₀, b ≠ 0 → ∃ (κ : Type) (_ : Field κ) (φ : T₀ →+* κ), φ b ≠ 0 ∧ Function.Injective (φ.comp sU)

theorem charts_of {R : Type} [CommRing R] [IsDomain R] {C : SmallScheme₄} [IsReduced C] [IsLocallyNoetherian C] (f : C ⟶ Sp R)
    (hinj : ∀ U : C.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(C, U)
      (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
        (nonZeroDivisors R))))) : Charts f := by
  intro U hU
  have : IsNoetherianRing Γ(C, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set ρ := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom
  refine ⟨Γ(C, U), inferInstance, inferInstance, ρ, hU.fromSpec, _root_.UnitaryShimuraModels.ShimuraModelExistence.fromSpec_f f hU, fun T _ x hx => ?_,
    fun b hb => ?_⟩
  · have H : Set.range x ⊆ Set.range hU.fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hx (show p ∈ (⊤ : (Sp T).Opens) from trivial)
    refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec x H)).hom,
      (IsOpenImmersion.lift_fac hU.fromSpec x H).symm.trans ?_⟩
    congr 1
    exact (Spec.map_preimage _).symm
  · set M := Submonoid.map ρ (nonZeroDivisors R)
    set L := Localization M
    have hf' : algebraMap Γ(C, U) L b ≠ 0 := fun h => hb (hinj U hU (by rw [h, map_zero]))
    have hred : _root_.IsReduced L := isReduced_localizationPreserves M L inferInstance
    obtain ⟨J, hJ, hfJ⟩ : ∃ J : Ideal L, J.IsPrime ∧ algebraMap Γ(C, U) L b ∉ J := by
      by_contra hne
      push Not at hne
      exact hf' (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 hne))
    refine ⟨FractionRing (L ⧸ J), inferInstance,
      (algebraMap (L ⧸ J) _).comp ((Ideal.Quotient.mk J).comp (algebraMap Γ(C, U) L)), ?_, ?_⟩
    · intro h
      apply hfJ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact IsFractionRing.injective (L ⧸ J) (FractionRing (L ⧸ J)) (by rw [map_zero]; exact h)
    · rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      have hu : IsUnit (algebraMap Γ(C, U) L (ρ r)) :=
        IsLocalization.map_units L ⟨ρ r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr0)⟩
      exact ((hu.map (Ideal.Quotient.mk J)).map (algebraMap (L ⧸ J) (FractionRing (L ⧸ J)))).ne_zero hr

variable {c : Cx} {w : c.D.I} {H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)}

theorem exists_quasiInverse_over_field (lv : LevelStructureCalculus) (im : IsogMult) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {y : Sp Ω ⟶ IsogenySchemePullback c H0} {s : c.O₀ →+* Ω} {u u' : NaiveModuliObject₃ c.i Ω} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (hs : Function.Injective s) : ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  obtain ⟨p, hp⟩ := ((lv c.k c.D Ω (s.comp c.s₀) c.i hdis).1 u).1 ((c.S.adm s u hs).1 ⟨_, hd.1⟩)
  obtain ⟨p', hp'⟩ := ((lv c.k c.D Ω (s.comp c.s₀) c.i hdis).1 u').1 ((c.S.adm s u' hs).1 ⟨_, hd.2.1⟩)
  obtain ⟨-, -, h, -⟩ := hd
  exact AdmissibleIsogenyQuasiInverse.exists_quasiInverse_of_level im hp hp' (pow_pos c.L.prime.pos 2) h.2.1

theorem quasiInverse_on_chart₂ (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) {B : Type} [CommRing B] [IsNoetherianRing B]
    {y : Sp B ⟶ IsogenySchemePullback c H0} {s : c.O₀ →+* B} {u u' : NaiveModuliObject₃ c.i B} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (hf : ∀ b : B, b ≠ 0 → ∃ (κ : Type) (_ : Field κ) (ρ : B →+* κ), ρ b ≠ 0 ∧ Function.Injective (ρ.comp s)) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  obtain ⟨ψ₀, n, hn, hψ⟩ := (isLinearWithQuasiInverse_of_isogenyData ob im hd).2
  refine ql B c.D.g u.X u'.X φ ψ₀ n (c.L.l ^ 2) hn hψ fun b hb => ?_
  obtain ⟨κ, _, ρ, hρ, hinj⟩ := hf b hb
  have : CharZero κ := _root_.UnitaryShimuraModels.ShimuraModelExistence.charZero_of_inj _ hinj
  let σ : B →+* AlgebraicClosure κ := (algebraMap κ (AlgebraicClosure κ)).comp ρ
  obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ y)
  obtain rfl := TypeLocusSpecializationStable.structureMap_eq_comp_of_isogenyData ob hd σ hd'
  obtain ⟨ψ', e⟩ := exists_quasiInverse_over_field lv im hd' ((algebraMap κ (AlgebraicClosure κ)).injective.comp hinj)
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible₂ ob hP hd σ hd'
  exact ⟨AlgebraicClosure κ, inferInstance, σ, v.X, v'.X, g, g', φ', ψ',
    fun h => hρ ((algebraMap κ (AlgebraicClosure κ)).injective (by rw [map_zero]; exact h)), h1.1, h2.1, h3, e⟩

theorem quasiInverse_global (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) {C : SmallScheme₄} (cC : C ⟶ IsogenySchemePullback c H0)
    (hA : Charts (cC ≫ qS c H0 ≫ c.S.f)) {T : Type} [CommRing T] [IsNoetherianRing T] {z : Sp T ⟶ C}
    {s : c.O₀ →+* T} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X} (hd : Dta c H0 (z ≫ cC) s u u' φ) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  obtain ⟨ψ₀, n, hn, hψ⟩ := (isLinearWithQuasiInverse_of_isogenyData ob im hd).2
  refine ql T c.D.g u.X u'.X φ ψ₀ n (c.L.l ^ 2) hn hψ fun x hx => ?_
  obtain ⟨m, hm, hxm⟩ : ∃ (m : Ideal T) (_ : m.IsMaximal), algebraMap T (Localization.AtPrime m) x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hx (eq_zero_of_localization x fun J hJ => hne J hJ)
  let A := Localization.AtPrime m
  let σ : T →+* A := algebraMap T A
  let q : C := (spm σ ≫ z).base (closedPoint A)
  obtain ⟨U, hU, hq, -⟩ := exists_isAffineOpen_mem_and_subset (x := q) (U := ⊤) trivial
  obtain ⟨T₀, _, _, sU, e, he, hfac, hpts⟩ := hA U hU
  obtain ⟨ρ, hρ⟩ := hfac A (spm σ ≫ z) fun p _ =>
    ((specializes_closedPoint (R := A) p).map (spm σ ≫ z).continuous).mem_open U.isOpen hq
  obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ z ≫ cC)
  obtain rfl := TypeLocusSpecializationStable.structureMap_eq_comp_of_isogenyData ob hd σ hd'
  obtain ⟨s₀, e₀, e₀', φ₀, hd₀⟩ := data_ex ob (e ≫ cC)
  obtain rfl : s₀ = sU := spec_map_injective (((ob c).2.1 T₀ s₀ _ e₀ hd₀.1).symm.trans (by simpa only [Category.assoc] using he))
  obtain ⟨ψ_B, hψB⟩ := quasiInverse_on_chart₂ ob lv im ql hP hd₀ hpts
  have eq1 : spm σ ≫ z ≫ cC = spm ρ ≫ e ≫ cC := by rw [← Category.assoc, hρ, Category.assoc]
  rw [eq1] at hd'
  have es := TypeLocusSpecializationStable.structureMap_eq_comp_of_isogenyData ob hd₀ ρ hd'
  rw [es] at hd'
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible₂ ob hP hd₀ ρ hd'
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T₀ A ρ c.D.g c.D.g e₀'.X v'.X g' e₀.X v.X g h2.1 h1.1
  obtain ⟨b₂, hb₂⟩ := _root_.UnitaryShimuraModels.bcHom_holds T₀ A ρ c.D.g c.D.g e₀.X v.X g e₀.X v.X g h1.1 h1.1
  have hψ' : Hom.comp (b ψ_B) φ' = c.L.l ^ 2 • Hom.id v.X := by
    rw [(hb₂ (c.L.l ^ 2 • Hom.id e₀.X)).2 (Hom.comp (b ψ_B) φ') ?_,
      (hb₂ (c.L.l ^ 2 • Hom.id e₀.X)).2 _ (ClosedIsogenyConditions.baseChange_compat_nsmul_id h1.1 _)]
    change (Hom.m φ' ≫ Hom.m (b ψ_B)) ≫ g = g ≫ Hom.m (c.L.l ^ 2 • Hom.id e₀.X)
    rw [Category.assoc, (hb ψ_B).1, ← Category.assoc, h3, Category.assoc, ← hψB]
    rfl
  rw [← eq1, ← es] at hd'
  obtain ⟨a₁, a₂, k1, k2, k3⟩ := isogenyData_compatible₂ ob hP hd σ hd'
  exact ⟨A, inferInstance, σ, v.X, v'.X, a₁, a₂, φ', b ψ_B, hxm, k1.1, k2.1, k3, hψ'⟩

end QuasiInverseOnCharts
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG _root_.UnitaryShimuraModels.Cl FlatClosureLegs IsogenyDataBaseChange TypeLocusSpecializationStable QuasiInverseOnCharts
namespace PointIsogenyRepresentation
variable {c : Cx} {w : c.D.I} {H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)} {C : SmallScheme₄}

variable (c H0) in
def IsCorrespondencePointData (cC : C ⟶ IsogenySchemePullback c H0) {T : Type} [CommRing T] (s : c.O₀ →+* T) (z : Sp T ⟶ C) (u u' : NaiveModuliObject₃ c.i T)
    (φ : Hom u.X u'.X) : Prop :=
  c.At s (z ≫ cC ≫ qS c H0) u ∧ c.At s (z ≫ cC ≫ qT c H0) u' ∧
    ∀ [IsNoetherianRing T], ∃ h, (z ≫ cC) ≫ qH c H0 = H0.pt s φ h

variable {cC : C ⟶ IsogenySchemePullback c H0} {T : Type} [CommRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ C} {u u' : NaiveModuliObject₃ c.i T}
  {φ : Hom u.X u'.X}

theorem isogenyData_of_isCorrespondencePointData [IsNoetherianRing T] (h : IsCorrespondencePointData c H0 cC s z u u' φ) : Dta c H0 (z ≫ cC) s u u' φ := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [Category.assoc]; exact h.1
  · rw [Category.assoc]; exact h.2.1

theorem isCorrespondencePointData_of_isogenyData [IsNoetherianRing T] (h : Dta c H0 (z ≫ cC) s u u' φ) : IsCorrespondencePointData c H0 cC s z u u' φ := by
  refine ⟨?_, ?_, fun {_} => ?_⟩
  · rw [← Category.assoc]; exact h.1
  · rw [← Category.assoc]; exact h.2.1
  · obtain ⟨p, e⟩ := h.2.2
    exact ⟨p, e⟩

theorem atPlace_of_isCorrespondencePointData (K : LocalIsogenyCalculus₂) (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hA : Charts (cC ≫ qS c H0 ≫ c.S.f))
    [IsNoetherianRing T] (h : Dta c H0 (z ≫ cC) s u u' φ) :
    c.L.AtW w 1 (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl c.L.l u u' φ ∧
      c.L.DividesAtPlace₂ (c.L.c w) (X := underlyingSchemeWithAction u) (Y₁ := underlyingSchemeWithAction u) (Y₂ := underlyingSchemeWithAction u') (c.L.mul (underlyingSchemeWithAction u) 1) φ ∧
      c.L.DividesAtPlace₂ w (X := underlyingSchemeWithAction u) (Y₁ := underlyingSchemeWithAction u') (Y₂ := underlyingSchemeWithAction u) φ (c.L.mul (underlyingSchemeWithAction u) 1) := by
  obtain ⟨ψ, e⟩ := quasiInverse_global ob lv im ql hP cC hA h
  obtain ⟨p₁, p₂⟩ := data_pol ob h
  obtain ⟨-, -, ⟨lin, mult, lvl, kl⟩, -⟩ := h
  obtain ⟨a, d₁, d₂⟩ := CorrespondenceLocalIsogeny.atPlace_and_divides_of_kills c.L K c.ht p₁ p₂ lin mult e w kl
  exact ⟨a, lvl, d₁, d₂⟩

end PointIsogenyRepresentation

open PointIsogenyRepresentation in
theorem heckeCorrespondence_exists_of_closure (K : LocalIsogenyCalculus₂) (hr : HomRep) (mc : MultiplierConditionClosed₃) (kc : KillsKernelIsClosed) (ob : ObjAt) (im : IsogMult) (lv : LevelStructureCalculus)
    (ao : IsogenyAtPlaceIffClosedConditions) (ql : QuasiInverseIsLocal) : HeckeCorrespondenceExists₃ := by
  intro c w j _
  have hP := ClosedIsogenyConditions.p0_closed (i := c.i) (R := c.O₀) mc kc c.L w
  obtain ⟨H0⟩ := hr c.k c.D c.i c.i c.O₀ c.S.toMod c.S.toMod (c.L.l ^ 2) (ClosedIsogenyConditions.P0 c.L w)
    (pow_pos c.L.prime.pos 2) rfl c.ok.1 c.ok.1 c.ok.2.1 hP fun _ _ _ _ _ _ h => h.2.1
  haveI := H0.fin
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj c.S.π c.S.qp
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  haveI : IsClosedImmersion c.S.c := c.S.cl
  obtain ⟨qc, lt⟩ := leg_qc H0.a₂ H0.a₁ c.S.c c.S.π H0.ov
  haveI : QuasiCompact (qS c H0 ≫ c.S.f) := qc
  haveI : LocallyOfFiniteType (qS c H0 ≫ c.S.f) := lt
  haveI : IsLocallyNoetherian (IsogenySchemePullback c H0) := LocallyOfFiniteType.isLocallyNoetherian (qS c H0 ≫ c.S.f)
  obtain ⟨C, cC, hcl, hfl, hred, hG, hlift, -, hinj⟩ := StalkMapsSpecialization.closure_ex (qS c H0 ≫ c.S.f) (typeLocus c H0 j)
    (isogenyConditionSet_stable K ob im hP)
  haveI := hcl
  haveI := hred
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (cC ≫ qS c H0 ≫ c.S.f)
  have hA : Charts (cC ≫ qS c H0 ≫ c.S.f) := charts_of _ hinj
  have hov : (cC ≫ qT c H0) ≫ c.S.f = (cC ≫ qS c H0) ≫ c.S.f := by
    rw [Category.assoc, Category.assoc, target_comp_structure_eq_source]
  refine ⟨⟨C, cC ≫ qT c H0, cC ≫ qS c H0, hov, ?_, ?_, hred,
    fun {T} _ s z u u' φ => IsCorrespondencePointData c H0 cC s z u u' φ, fun h => h.1, fun h => h.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · haveI := fin_lift H0.a₂ H0.a₁ c.S.c c.S.π H0.ov (target_comp_structure_eq_source c H0)
    have e : pullback.lift _ _ hov = cC ≫ pullback.lift _ _ (target_comp_structure_eq_source c H0) := pullback.hom_ext
      (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd])
    rw [e]; infer_instance
  · rw [Category.assoc]; exact hfl
  · intro T _ _ s z u u' a₂ a₁
    obtain ⟨φ, h, e⟩ := H0.surj s u u' ((z ≫ cC) ≫ qH c H0)
      (by rw [Category.assoc, w₂]; simpa only [Category.assoc] using (show (z ≫ cC ≫ qS c H0) ≫ c.S.c = c.S.pt s u from a₂))
      (by rw [Category.assoc, w₁]; simpa only [Category.assoc] using (show (z ≫ cC ≫ qT c H0) ≫ c.S.c = c.S.pt s u' from a₁))
    exact ⟨φ, a₂, a₁, fun {_} => ⟨h, e.symm⟩⟩
  · intro T _ _ s z z' u u' φ φ' h h'
    obtain ⟨p, e⟩ := isogenyData_of_isCorrespondencePointData h |>.2.2
    obtain ⟨p', e'⟩ := isogenyData_of_isCorrespondencePointData h' |>.2.2
    constructor
    · rintro rfl
      exact H0.inj s φ φ' p p' (e.symm.trans e')
    · rintro rfl
      refine (cancel_mono (cC ≫ qH c H0)).1 ?_
      rw [← Category.assoc, ← Category.assoc, e, e']
  · intro T T' _ _ _ _ s σ z u u' φ v v' φ' g g' h n n' e
    refine isCorrespondencePointData_of_isogenyData ?_
    rw [Category.assoc]
    exact isogenyData_baseChange₂ ob hP (isogenyData_of_isCorrespondencePointData h) σ n n' e
  · intro T _ _ s z u u' φ h
    obtain ⟨a, l, d, -⟩ := atPlace_of_isCorrespondencePointData K ob lv im ql hP hA (isogenyData_of_isCorrespondencePointData h)
    exact ⟨a, l, d⟩
  · intro T _ _ _ s z u u' φ h
    have hd := isogenyData_of_isCorrespondencePointData h
    obtain ⟨a, l, -, d⟩ := atPlace_of_isCorrespondencePointData K ob lv im ql hP hA hd
    obtain ⟨g₁, g₂⟩ := (good_pt K ob im hP (z ≫ cC)).2 (hG _) s u u' φ hd
    exact ⟨⟨a, d, g₁, g₂⟩, l⟩
  · intro Ω _ _ _ s x x' u u' φ hs a₂ a₁ ⟨hT, hl⟩
    have pp₁ := ((ob c).2.2.2.1 Ω s x u a₂).2.2
    have pp₂ := ((ob c).2.2.2.1 Ω s x' u' a₁).2.2
    have hp : ClosedIsogenyConditions.P0 c.L w Ω s u u' φ := ⟨hT.lin, hT.mult, hl,
      (ao c.D.O c.D.I c.L c.D.g Ω w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (pcl u) (pcl u') φ c.ht pp₁ pp₂).2 j hT⟩
    let yQ : Sp Ω ⟶ IsogenySchemePullback c H0 := lift (H0.pt s φ hp) x x' ((H0.pt₂ s φ hp).trans a₂.symm)
      ((H0.pt₁ s φ hp).trans a₁.symm)
    have hd : Dta c H0 yQ s u u' φ := by
      refine ⟨?_, ?_, hp, lift_comp_iteratedPullbackProjection _ _ _ _ _⟩
      · rw [show yQ ≫ qS c H0 = x from lift_leg₂ _ _ _ _ _]; exact a₂
      · rw [show yQ ≫ qT c H0 = x' from lift_leg₁ _ _ _ _ _]; exact a₁
    have hg : Good c H0 j yQ := fun s₁ v v' φ₁ hd' => by
      obtain rfl := data_s ob hd hd'
      have hd'' : Dta c H0 (spm (RingHom.id Ω) ≫ yQ) ((RingHom.id Ω).comp s) v v' φ₁ := by
        rw [AbS.specMap_id₁₀, Category.id_comp, RingHom.id_comp]; exact hd'
      exact ⟨isogenyDegree_baseChange K ob hP hd _ hd'' _ _ hT.dg, isogenyDegree_baseChange K ob hP hd _ hd'' _ _ hT.dgc⟩
    obtain ⟨z, hz⟩ := hlift Ω yQ s hs (by
      rw [← Category.assoc, show yQ ≫ qS c H0 = x from lift_leg₂ _ _ _ _ _]; exact (ob c).2.1 Ω s x u a₂)
      ((good_pt K ob im hP yQ).1 hg)
    exact ⟨z, isCorrespondencePointData_of_isogenyData (by rw [hz]; exact hd)⟩

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
