import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS KEq ShProj Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem level_ok_comp₂ {i : Lev D} {R R' : Type} [CommRing R] [CommRing R'] {s : 𝓞 k →+* R} (φ : R →+* R')
    (h : i.Ok s) : i.Ok (φ.comp s) :=
  ⟨by simpa using h.1.map φ, by simpa using h.2.1.map φ, by simpa using h.2.2.map φ⟩

theorem adm_of_pt {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀)
    {F : Type} [CommRing F] (sF : R →+* F) (u : NaiveModuliObject₃ i F) (xF : Sp F ⟶ S.X) (hx : xF ≫ S.c = S.pt sF u)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : F →+* Ω) (u' : NaiveModuliObject₃ i Ω) (gA : u'.X.A ⟶ u.X.A)
    (hbc : u.IsNaiveObjectBaseChange₃ σ u' gA) (hinj : Function.Injective (σ.comp sF)) : u'.Adm ((σ.comp sF).comp s₀) :=
  (S.adm (σ.comp sF) u' hinj).1 ⟨spm σ ≫ xF, by rw [Category.assoc, hx, S.pt_bc sF σ u u' gA hbc]⟩



end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS KEq Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (charZero_of_inj isBaseChange_id_of_isIso specMap_comp₁₃)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}




theorem kottwitzCondition_and_kernel_eq_of_iso (hOB : ObjectBaseChangeCompatibility) {i : Lev D} {T : Type} [CommRing T] (s : 𝓞 k →+* T)
    (hs : IsUnit (s D.dis)) (u u' : NaiveModuliObject₃ i T) (h : u.Iso u')
    (hK : KottwitzCondition₃ D s u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) : KottwitzCondition₃ D s u.X u.ι ∧ KEq u.X u.u.pol i.t := by
  obtain ⟨θ, hθ, hlin, hL, -, -⟩ := h
  have hc := (hOB k D T T (RingHom.id T)).2.2 u'.X u.X (Hom.m θ) u'.ι u.ι (isBaseChange_id_of_isIso θ hθ)
    (fun b => congrArg Hom.m (hlin b))
  exact ⟨by simpa using hc.1 s hs hK.1, hc.2 _ _ i.t u'.u.pol_isInvertible u.u.pol_isInvertible hL hK.2⟩

def AffPts {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : Prop :=
  ∀ U : S.X.Opens, IsAffineOpen U → ∃ (T₀ : Type) (_ : CommRing T₀) (_ : IsNoetherianRing T₀)
    (sU : R →+* T₀) (e : Sp T₀ ⟶ S.X), e ≫ S.f = spm sU ∧
    (∀ (T : Type) [CommRing T] (x : Sp T ⟶ S.X), ⊤ ≤ x ⁻¹ᵁ U → ∃ ψ : T₀ →+* T, x = spm ψ ≫ e) ∧
    ∀ f : T₀, f ≠ 0 → ∃ (κ : Type) (_ : Field κ) (φ : T₀ →+* κ), φ f ≠ 0 ∧ Function.Injective (φ.comp sU)

set_option maxHeartbeats 800000 in
theorem lastClause (hDI : DescInj) (hOB : ObjectBaseChangeCompatibility) (hLv : LevelStructureCalculus) {i : Lev D} {R : Type} [CommRing R]
    [CharZero R] {s₀ : 𝓞 k →+* R} (hok : i.Ok s₀) (S : Sh i s₀) (hA : AffPts S) :
    ∀ (T : Type) [CommRing T] (s : R →+* T) (u : NaiveModuliObject₃ i T) (x : Sp T ⟶ S.X) (U : S.X.Opens),
      IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S.c = S.pt s u →
      KottwitzCondition₃ D (s.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t := by
  intro T _ s u x U hU hxU hx
  obtain ⟨T₀, _, _, sU, e, he, hfac, hpts⟩ := hA U hU
  obtain ⟨ψ, hψ⟩ := hfac T x hxU
  obtain ⟨uU, huU⟩ := S.pt_surj sU (e ≫ S.c) (by rw [Category.assoc]; exact he)
  have KU : KottwitzCondition₃ D (sU.comp s₀) uU.X uU.ι ∧ KEq uU.X uU.u.pol i.t := by
    refine hDI k D i T₀ (sU.comp s₀) uU (level_ok_comp₂ sU hok) fun f hf => ?_
    obtain ⟨κ, _, φ, hφf, hinj⟩ := hpts f hf
    have : CharZero κ := charZero_of_inj _ hinj
    let σ := (algebraMap κ (AlgebraicClosure κ)).comp φ
    obtain ⟨u', gA, hbc⟩ := (hOB k D T₀ (AlgebraicClosure κ) σ).1 i uU
    have hadm := adm_of_pt S sU uU e huU.symm σ u' gA hbc ((algebraMap κ _).injective.comp hinj)
    have hunit : IsUnit (((σ.comp sU).comp s₀) D.dis) := (level_ok_comp₂ (σ.comp sU) hok).2.2
    exact ⟨AlgebraicClosure κ, inferInstance, inferInstance, σ, u', gA,
      fun h => hφf ((algebraMap κ (AlgebraicClosure κ)).injective (by rw [map_zero]; exact h)), hbc, by rw [← RingHom.comp_assoc]; exact hadm.1,
      (hLv k D _ _ i hunit).2.1 u' hadm⟩
  obtain ⟨u'', g'', hbc''⟩ := (hOB k D T₀ T ψ).1 i uU
  have hs : ψ.comp sU = s := by
    have h1 : spm (ψ.comp sU) = spm s := by
      rw [specMap_comp₁₃, ← he, ← S.pt_over s u, ← hx, hψ]; simp only [Sh.f, Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  subst hs
  have hc := (hOB k D T₀ T ψ).2.2 uU.X u''.X g'' uU.ι u''.ι hbc''.1 hbc''.2.1
  have hiso : u.Iso u'' := (S.pt_iff _ u u'').1 (by
    rw [S.pt_bc sU ψ uU u'' g'' hbc'', huU, ← Category.assoc, ← hψ, hx])
  have K1 : KottwitzCondition₃ D ((ψ.comp sU).comp s₀) u''.X u''.ι := by
    rw [RingHom.comp_assoc]; exact hc.1 _ (level_ok_comp₂ sU hok).2.2 KU.1
  exact kottwitzCondition_and_kernel_eq_of_iso hOB _ (level_ok_comp₂ _ hok).2.2 u u'' hiso ⟨K1,
    hc.2 _ _ i.t uU.u.pol_isInvertible u''.u.pol_isInvertible (Cl.locIso_of_iso _ hbc''.2.2.1) KU.2⟩

end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS FlatClosureGenericFibre Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (fromSpec_f locallyOfFiniteType_of_qProj)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}



theorem affPts (hCl : FlatClosureGenericFibre) {i : Lev D} {R : Type} [CommRing R] [IsDedekindDomain R] {s₀ : 𝓞 k →+* R}
    (S : Sh i s₀) : AffPts S := by
  intro U hU
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have := S.cl
  have := S.red
  have : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  have : Flat S.f := S.flat
  have : IsNoetherianRing Γ(S.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set ρ := ((Scheme.ΓSpecIso (.of R)).inv ≫ S.f.appLE ⊤ U le_top).hom
  refine ⟨Γ(S.X, U), inferInstance, inferInstance, ρ, hU.fromSpec, fromSpec_f S.f hU, fun T _ x hx => ?_,
    fun f hf => ?_⟩
  · have H : Set.range x ⊆ Set.range hU.fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hx (show p ∈ (⊤ : (Sp T).Opens) from trivial)
    refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec x H)).hom,
      (IsOpenImmersion.lift_fac hU.fromSpec x H).symm.trans ?_⟩
    congr 1
    exact (Spec.map_preimage _).symm
  · have hinj := ((hCl R (FractionRing R)).2 S.X _ S.f (pullback.snd S.f (spm (algebraMap R (FractionRing R))))
      (pullback.fst S.f (spm (algebraMap R (FractionRing R))))
      (IsPullback.of_hasPullback S.f (spm (algebraMap R (FractionRing R))))).2.2.2 U hU
    set M := Submonoid.map ρ (nonZeroDivisors R)
    set L := Localization M
    have hf' : algebraMap Γ(S.X, U) L f ≠ 0 := fun h => hf (hinj (by rw [h, map_zero]))
    have hred : _root_.IsReduced L := isReduced_localizationPreserves M L inferInstance
    obtain ⟨J, hJ, hfJ⟩ : ∃ J : Ideal L, J.IsPrime ∧ algebraMap Γ(S.X, U) L f ∉ J := by
      by_contra hne
      push Not at hne
      exact hf' (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 hne))
    refine ⟨FractionRing (L ⧸ J), inferInstance,
      (algebraMap (L ⧸ J) _).comp ((Ideal.Quotient.mk J).comp (algebraMap Γ(S.X, U) L)), ?_, ?_⟩
    · intro h
      apply hfJ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact IsFractionRing.injective (L ⧸ J) (FractionRing (L ⧸ J)) (by rw [map_zero]; exact h)
    · rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      have hu : IsUnit (algebraMap Γ(S.X, U) L (ρ r)) :=
        IsLocalization.map_units L ⟨ρ r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr0)⟩
      exact ((hu.map (Ideal.Quotient.mk J)).map (algebraMap (L ⧸ J) (FractionRing (L ⧸ J)))).ne_zero hr

end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (QProjBC specMap_comp₁₃)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}


section
variable {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (R' : Type) [CommRing R']
  [Algebra R R']

def locMod (hQ : QProjBC) : Mod i R' where
  M := pullback S.π (spm (algebraMap R R'))
  π := pullback.snd _ _
  qp := hQ R R' S.M S.π S.qp
  pt s u := pullback.lift (S.pt (s.comp (algebraMap R R')) u) (spm s) (by rw [S.pt_over, specMap_comp₁₃])
  pt_over s u := pullback.lift_snd _ _ _
  pt_surj s x hx := by
    obtain ⟨u, hu⟩ := S.pt_surj (s.comp (algebraMap R R')) (x ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hx, specMap_comp₁₃])
    exact ⟨u, pullback.hom_ext (by rw [pullback.lift_fst, hu]) (by rw [pullback.lift_snd, hx])⟩
  pt_iff s u u' := by
    rw [← S.pt_iff (s.comp (algebraMap R R'))]
    constructor
    · intro h
      have := congrArg (· ≫ pullback.fst S.π (spm (algebraMap R R'))) h
      rwa [pullback.lift_fst, pullback.lift_fst] at this
    · intro h
      exact pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, h])
        (by rw [pullback.lift_snd, pullback.lift_snd])
  pt_bc s φ u u' gA h := pullback.hom_ext
    (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← S.pt_bc (s.comp (algebraMap R R')) φ u u' gA h]; rfl)
    (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, specMap_comp₁₃])

theorem locMod_pt_fst (hQ : QProjBC) {T : Type} [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₃ i T) :
    (locMod S R' hQ).pt s u ≫ pullback.fst _ _ = S.pt (s.comp (algebraMap R R')) u := pullback.lift_fst _ _ _

theorem isPullback_model_localization :
    IsPullback (pullback.fst S.c (pullback.fst S.π (spm (algebraMap R R'))))
      (pullback.snd S.c (pullback.fst S.π (spm (algebraMap R R'))) ≫ pullback.snd S.π (spm (algebraMap R R')))
      S.f (spm (algebraMap R R')) :=
  (IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback _ _)
end

end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (QProjBC RedLoc loc_inj pt_cond)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {i : Lev D} {R : Type} [CommRing R] [IsDomain R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (R' : Type)
  [CommRing R'] [IsDomain R'] [Algebra R R']



def locSh (M₀ : Submonoid R) [IsLocalization M₀ R'] (hQ : QProjBC) (hR : RedLoc) : Sh i ((algebraMap R R').comp s₀) where
  toMod := locMod S R' hQ
  X := pullback S.c (pullback.fst S.π (spm (algebraMap R R')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_model_localization S R') S.flat
  red := hR R R' M₀ S.X _ S.f _ _ (isPullback_model_localization S R') S.red
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap R R')) u (hs.comp (loc_inj R' M₀)))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap R R'))) hx).trans (locMod_pt_fst S R' hQ s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S R' hQ).pt s u) (by rw [hx]; exact (locMod_pt_fst S R' hQ s u).symm), pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap R R'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap R R'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap R R'))).base x) =
          (spm (algebraMap R R')).base ((pullback.snd S.π (spm (algebraMap R R'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap R R') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap R R'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (loc_inj R' M₀)
    change (pullback.fst S.π (spm (algebraMap R R'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap R R')))).base z, pt_cond _ _ z⟩

end ShimuraModelExistence
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (FlatClosureGenericFibre)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
def ShNonempty : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R), Function.Injective s₀ → i.Ok s₀ → Nonempty (Sh i s₀)
end ShimuraModelExistence

theorem shimura_exists_of_quasiProjective_baseChange (hOB : ObjectBaseChangeCompatibility) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre) (hQ : ShimuraModelExistence.QProjBC)
    (hR : ShimuraModelExistence.RedLoc) (hE : ShimuraModelExistence.ShNonempty) : ShEx := by
  intro k _ _ D i R _ _ s₀ hs₀ hok
  have : CharZero R := ShimuraModelExistence.charZero_of_inj s₀ hs₀
  refine ⟨hE k D i R s₀ hs₀ hok, fun S => ⟨fun R' _ _ _ M₀ _ => ⟨ShimuraModelExistence.locSh S R' M₀ hQ hR, _, _,
    ShimuraModelExistence.isPullback_model_localization S R', pullback.condition, fun T _ s u => ShimuraModelExistence.locMod_pt_fst S R' hQ s u⟩,
    ShimuraModelExistence.lastClause hDI hOB hLv hok S (ShimuraModelExistence.affPts hCl S)⟩⟩

end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence

def AdmLocus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (M : Mod i R), Function.Injective s₀ → i.Ok s₀ →
  ∃ C : Set ↥(pullback M.π (spm (algebraMap R (FractionRing R)))), IsClopen C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : FractionRing R →+* Ω)
      (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R)))) (u : NaiveModuliObject₃ i Ω),
      p ≫ pullback.snd _ _ = spm σ → p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u →
      (p.base (IsLocalRing.closedPoint Ω) ∈ C ↔ u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀))



end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (FlatClosureGenericFibre spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (GenOpen RedSub locallyOfFiniteType_of_qProj exists_preimage_of_genericFibre of_qproj specMap_comp₁₃)

theorem shNonempty (hME : ModEx) (hCl : FlatClosureGenericFibre) (hN1 : RedSub) (hN2 : AdmLocus) (hN3 : GenOpen) :
    ShNonempty := by
  intro k _ _ D i R _ _ s₀ hs₀ hok
  obtain ⟨M⟩ := hME k D i R hok.1 hok.2.1
  obtain ⟨C, hC, hCadm⟩ := hN2 k D i R s₀ M hs₀ hok
  obtain ⟨Z, ι, hι, hZ, hιC, hlift⟩ := hN1 _ C hC
  have := of_qproj M.π M.qp
  have := locallyOfFiniteType_of_qProj M.π M.qp
  have hcond : (ι ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π =
      (ι ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R)))) ≫ spm (algebraMap R (FractionRing R)) := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hlift_eq : pullback.lift _ _ hcond = ι := pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨X, c, j, hc, hjc, hpb, hflat⟩ := (hCl R (FractionRing R)).1 M.M Z M.π
    (ι ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))))
    (ι ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R)))) hcond (by rw [hlift_eq]; exact hι)
  have : Flat (c ≫ M.π) := hflat
  have hred := ((hCl R (FractionRing R)).2 X Z (c ≫ M.π) _ j hpb).2.2.1 hZ
  obtain ⟨U, hU⟩ := hN3 R M.M M.π C hC.isOpen
  refine ⟨{ toMod := M, X := X, c := c, cl := hc, flat := hflat, red := hred, adm := ?_, opn := ?_ }⟩
  · intro Ω _ _ _ s u hs
    let σ : FractionRing R →+* Ω := IsFractionRing.lift hs
    have hσ : σ.comp (algebraMap R (FractionRing R)) = s := RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r
    have hsA : spm s = spm σ ≫ spm (algebraMap R (FractionRing R)) := by rw [← hσ, specMap_comp₁₃]
    constructor
    · rintro ⟨x, hx⟩
      have hw : x ≫ c ≫ M.π = spm σ ≫ spm (algebraMap R (FractionRing R)) := by
        rw [← Category.assoc, hx, M.pt_over, hsA]
      let z := hpb.lift x (spm σ) hw
      have hz1 : z ≫ j = x := hpb.lift_fst _ _ _
      have hp1 : (z ≫ ι) ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) = spm σ := by
        rw [Category.assoc]; exact hpb.lift_snd _ _ _
      have hp2 : (z ≫ ι) ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) =
          M.pt (σ.comp (algebraMap R (FractionRing R))) u := by
        rw [Category.assoc, ← hjc, ← Category.assoc, hz1, hx, hσ]
      have := (hCadm Ω σ (z ≫ ι) u hp1 hp2).1 (by rw [← hιC]; exact ⟨z.base _, rfl⟩)
      rwa [hσ] at this
    · intro hadm
      let p := pullback.lift (f := M.π) (g := spm (algebraMap R (FractionRing R))) (M.pt s u) (spm σ)
        (by rw [M.pt_over, hsA])
      have hp1 : p ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) = spm σ := pullback.lift_snd _ _ _
      have hp2 : p ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) =
          M.pt (σ.comp (algebraMap R (FractionRing R))) u := by rw [pullback.lift_fst, hσ]
      have hin := (hCadm Ω σ p u hp1 hp2).2 (by rw [hσ]; exact hadm)
      obtain ⟨z, hz⟩ := hlift Ω p hin
      exact ⟨z ≫ j, by rw [Category.assoc, hjc, ← Category.assoc, hz, pullback.lift_fst]⟩
  · refine ⟨U, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := exists_preimage_of_genericFibre (IsPullback.of_hasPullback M.π (spm (algebraMap R (FractionRing R)))) x hx
    rw [hU]
    constructor
    · intro hy
      rw [← hιC] at hy
      obtain ⟨z, rfl⟩ := hy
      exact ⟨j.base z, congrArg (fun h : Z ⟶ M.M => h.base z) hjc⟩
    · rintro ⟨w, hw⟩
      have hgen : ((c ≫ M.π).base w).asIdeal = ⊥ := by
        change (M.π.base (c.base w)).asIdeal = ⊥
        rw [hw]; exact hx
      obtain ⟨z, hz⟩ := exists_preimage_of_genericFibre hpb w hgen
      have h1 : (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base (ι.base z) ∈ U :=
        (hU _).2 (by rw [← hιC]; exact ⟨z, rfl⟩)
      have h2 : (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base (ι.base z) =
          (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base y := by
        rw [← hw, ← hz]
        exact (congrArg (fun h : Z ⟶ M.M => h.base z) hjc).symm
      rw [h2] at h1
      exact (hU y).1 h1

end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (FlatClosureGenericFibre)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence


end ShimuraModelExistence

theorem ShEx_pf2 (hME : ModEx) (hOB : ObjectBaseChangeCompatibility) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre)
    (hN1 : ShimuraModelExistence.RedSub) (hN2 : ShimuraModelExistence.AdmLocus) : ShEx :=
  shimura_exists_of_quasiProjective_baseChange hOB hDI hLv hCl ShimuraModelExistence.qProjBC ShimuraModelExistence.redLoc
    (ShimuraModelExistence.shNonempty hME hCl hN1 hN2 ShimuraModelExistence.genOpen)

end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Polarisation
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem adm_iso (hLv : LevelStructureCalculus) {i : Lev D} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : 𝓞 k →+* Ω) (hs : IsUnit (s D.dis)) (u u' : NaiveModuliObject₃ i Ω) (h : u.Iso u') (ha : u.Adm s) : u'.Adm s := by
  obtain ⟨p, θ₁, hi₁, hl₁, hL₁, hP₁, hQ₁⟩ := ((hLv k D Ω s i hs).1 u).1 ha
  obtain ⟨θ, hi, hl, hL, hP, hQ⟩ := h
  refine ((hLv k D Ω s i hs).1 u').2 ⟨p, Hom.comp θ θ₁, ?_, fun b => ?_, ?_, fun j => ?_, fun r => ?_⟩
  · show IsIso (Hom.m θ₁ ≫ Hom.m θ); infer_instance
  · apply Hom.ext'
    have e1 := congrArg Hom.m (hl₁ b)
    have e2 := congrArg Hom.m (hl b)
    simp only [Hom.comp_m] at e1 e2 ⊢
    rw [← Category.assoc, e1, Category.assoc, e2, Category.assoc]
  · have E := LocIsoOnBase.equivalence p.X.f
    have h1 : LocIsoOnBase p.X.f (pb (Hom.m θ₁) (pb (Hom.m θ) u'.u.pol)) (pb (Hom.m θ₁) u.u.pol) :=
      LocIsoOnBase.pullback_of_comp_eq p.X.f (Hom.m θ₁) (𝟙 _) (by rw [Hom.over, Category.comp_id]) hL
    exact E.trans (Cl.locIso_of_iso _ ⟨((Scheme.Modules.pullbackComp (Hom.m θ₁) (Hom.m θ)).app _).symm⟩)
      (E.trans h1 hL₁)
  · show _ ≫ Hom.m θ₁ ≫ Hom.m θ = _
    rw [← Category.assoc, hP₁ j]
    exact (Category.assoc _ _ _).trans (congrArg _ (hP j))
  · show _ ≫ Hom.m θ₁ ≫ Hom.m θ = _
    rw [← Category.assoc, hQ₁ r]
    exact (Category.assoc _ _ _).trans (congrArg _ (hQ r))

end ShimuraModelExistence
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (FlatClosureGenericFibre)

theorem ShEx_pf3 (hME : ModEx) (hOB : ObjectBaseChangeCompatibility) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre)
    (hN2 : ShimuraModelExistence.AdmLocus) : ShEx :=
  ShEx_pf2 hME hOB hDI hLv hCl ShimuraModelExistence.redSub hN2

end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (charZero_of_inj fromSpec_f geomPt ptFactor specMap_comp₁₃)
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

set_option maxHeartbeats 1000000 in
theorem exists_point_closedPoint_eq (hOB : ObjectBaseChangeCompatibility) (hAC : AdmClopen) (hLv : LevelStructureCalculus) {i : Lev D} {R : Type} [CommRing R]
    [IsDomain R] [CharZero R] {s₀ : 𝓞 k →+* R} (hok : i.Ok s₀) (M : Mod i R)
    {V : (pullback M.π (spm (algebraMap R (FractionRing R)))).Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V)] :
    ∃ CV : Set (PrimeSpectrum Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V)), IsClopen CV ∧
      (∀ q ∈ CV, ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
        (σ : FractionRing R →+* Ω) (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R))))
        (u : NaiveModuliObject₃ i Ω), p ≫ pullback.snd _ _ = spm σ ∧
        p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u ∧
        p.base (IsLocalRing.closedPoint Ω) = hV.fromSpec.base q ∧
        u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀)) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : FractionRing R →+* Ω)
        (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R)))) (u : NaiveModuliObject₃ i Ω),
        p ≫ pullback.snd _ _ = spm σ → p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u →
        p.base (IsLocalRing.closedPoint Ω) ∈ V →
        (u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀) ↔
          ∃ q ∈ CV, hV.fromSpec.base q = p.base (IsLocalRing.closedPoint Ω)) := by
  have hK : CharZero (FractionRing R) := charZero_of_inj _ (IsFractionRing.injective R (FractionRing R))
  set sV := ((Scheme.ΓSpecIso (.of R)).inv ≫ ((pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π).appLE ⊤ V le_top).hom
  set κ := ((Scheme.ΓSpecIso (.of (FractionRing R))).inv ≫ (pullback.snd M.π (spm (algebraMap R (FractionRing R)))).appLE ⊤ V le_top).hom
  have heV : hV.fromSpec ≫ (pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π = spm sV := fromSpec_f ((pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π) hV
  have heK : hV.fromSpec ≫ (pullback.snd M.π (spm (algebraMap R (FractionRing R)))) = spm κ := fromSpec_f (pullback.snd M.π (spm (algebraMap R (FractionRing R)))) hV
  have hsκ : κ.comp (algebraMap R (FractionRing R)) = sV := by
    have h1 : spm (κ.comp (algebraMap R (FractionRing R))) = spm sV := by
      refine (specMap_comp₁₃ _ _).trans ?_
      rw [← heV, ← heK]
      exact (Category.assoc _ _ _).trans (congrArg _ pullback.condition.symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  obtain ⟨uV, huV⟩ := M.pt_surj sV (hV.fromSpec ≫ (pullback.fst M.π (spm (algebraMap R (FractionRing R))))) (by rw [Category.assoc]; exact heV)
  let _ : Algebra ℚ Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) := (κ.comp (algebraMap ℚ (FractionRing R))).toAlgebra
  obtain ⟨CV, hCV, hchar⟩ := hAC k D i Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) (sV.comp s₀) uV (level_ok_comp₂ sV hok).2.2
  refine ⟨CV, hCV, fun q hq => ?_, fun Ω _ _ _ σ p u h1 h2 hp => ?_⟩
  · obtain ⟨φ, hφ⟩ := geomPt q
    have : CharZero (AlgebraicClosure (FractionRing (Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) ⧸ q.asIdeal))) :=
      charZero_of_inj (φ.comp κ) (RingHom.injective _)
    obtain ⟨u', gA, hbc⟩ := (hOB k D Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) (AlgebraicClosure (FractionRing (Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) ⧸ q.asIdeal))) φ).1 i uV
    have hring : (φ.comp κ).comp (algebraMap R (FractionRing R)) = φ.comp sV := by rw [RingHom.comp_assoc, hsκ]
    refine ⟨_, inferInstance, inferInstance, this, φ.comp κ, spm φ ≫ hV.fromSpec, u', ?_, ?_, ?_, ?_⟩
    · rw [specMap_comp₁₃ κ φ, Category.assoc, heK]
    · rw [hring, M.pt_bc sV φ uV u' gA hbc, huV, Category.assoc]
    · show hV.fromSpec.base ((spm φ).base _) = _
      exact congrArg _ hφ
    · have := (hchar _ φ u' gA hbc).2 (by rw [hφ]; exact hq)
      rw [hring]; exact this
  · obtain ⟨ψ, hψ⟩ := ptFactor hV p hp
    obtain ⟨u'', g'', hbc''⟩ := (hOB k D Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) Ω ψ).1 i uV
    have hring : ψ.comp sV = σ.comp (algebraMap R (FractionRing R)) := by
      have e1 : spm (ψ.comp sV) = spm (σ.comp (algebraMap R (FractionRing R))) := by
        calc spm (ψ.comp sV) = spm ψ ≫ spm sV := specMap_comp₁₃ _ _
          _ = spm ψ ≫ hV.fromSpec ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) ≫ M.π := by rw [heV]
          _ = p ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) ≫ M.π := by rw [hψ, Category.assoc]
          _ = p ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) ≫ spm (algebraMap R (FractionRing R)) := congrArg _ pullback.condition
          _ = spm σ ≫ spm (algebraMap R (FractionRing R)) := by rw [← Category.assoc, h1]
          _ = spm (σ.comp (algebraMap R (FractionRing R))) := (specMap_comp₁₃ _ _).symm
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    have hpt : M.pt (σ.comp (algebraMap R (FractionRing R))) u'' = M.pt (σ.comp (algebraMap R (FractionRing R))) u := by
      rw [← hring, M.pt_bc sV ψ uV u'' g'' hbc'', huV, ← Category.assoc, ← hψ, h2, hring]
    have hunit := (level_ok_comp₂ (σ.comp (algebraMap R (FractionRing R))) hok).2.2
    have hiso1 : u.Iso u'' := (M.pt_iff _ u u'').1 hpt.symm
    have hiso2 : u''.Iso u := (M.pt_iff _ u'' u).1 hpt
    have hc := hchar Ω ψ u'' g'' hbc''
    have hq : hV.fromSpec.base (PrimeSpectrum.comap ψ (IsLocalRing.closedPoint Ω)) =
        p.base (IsLocalRing.closedPoint Ω) := by rw [hψ]; rfl
    constructor
    · intro ha
      have ha'' := adm_iso hLv _ hunit u u'' hiso1 ha
      rw [← hring] at ha''
      exact ⟨_, hc.1 ha'', hq⟩
    · rintro ⟨q, hqC, hqe⟩
      have hqq : q = PrimeSpectrum.comap ψ (IsLocalRing.closedPoint Ω) :=
        hV.fromSpec.isOpenEmbedding.injective (hqe.trans hq.symm)
      have ha'' := hc.2 (hqq ▸ hqC)
      have : u''.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀) := by rw [← hring]; exact ha''
      exact adm_iso hLv _ hunit u'' u hiso2 this

end ShimuraModelExistence
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Sp spm)
namespace ShimuraModelExistence
open _root_.UnitaryShimuraModels.ShimuraModelExistence
export _root_.UnitaryShimuraModels.ShimuraModelExistence (aff charZero_of_inj locallyOfFiniteType_of_qProj)


theorem admLocus (hOB : ObjectBaseChangeCompatibility) (hAC : AdmClopen) (hLv : LevelStructureCalculus) : AdmLocus := by
  intro k _ _ D i R _ _ s₀ M hs₀ hok
  have : CharZero R := charZero_of_inj s₀ hs₀
  have := locallyOfFiniteType_of_qProj M.π M.qp
  have : IsLocallyNoetherian (pullback M.π (spm (algebraMap R (FractionRing R)))) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd M.π (spm (algebraMap R (FractionRing R))))
  let C : Set ↥(pullback M.π (spm (algebraMap R (FractionRing R)))) := {y | ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
    (σ : FractionRing R →+* Ω) (p : Sp Ω ⟶ (pullback M.π (spm (algebraMap R (FractionRing R))))) (u : NaiveModuliObject₃ i Ω),
    p ≫ pullback.snd _ _ = spm σ ∧ p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u ∧
    p.base (IsLocalRing.closedPoint Ω) = y ∧ u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀)}
  have hcov : ∀ y : ↥(pullback M.π (spm (algebraMap R (FractionRing R)))), ∃ V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).affineOpens, y ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := fun y => by
    have : y ∈ (⊤ : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := trivial
    rw [← iSup_affineOpens_eq_top, TopologicalSpace.Opens.mem_iSup] at this
    exact this
  have K1 : ∀ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).affineOpens), ∃ CV : Set (PrimeSpectrum Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V)), IsClopen CV ∧
      ∀ y ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens), (y ∈ C ↔ ∃ q ∈ CV, (aff V).fromSpec.base q = y) := fun V => by
    have : IsNoetherianRing Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V) := IsLocallyNoetherian.component_noetherian V
    obtain ⟨CV, hCV, h1, h2⟩ := exists_point_closedPoint_eq hOB hAC hLv hok M (aff V)
    refine ⟨CV, hCV, fun y hy => ⟨?_, ?_⟩⟩
    · rintro ⟨Ω, _, _, _, σ, p, u, hp1, hp2, hp3, hadm⟩
      obtain ⟨q, hq, hqe⟩ := (h2 Ω σ p u hp1 hp2 (hp3 ▸ hy)).1 hadm
      exact ⟨q, hq, hqe.trans hp3⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨Ω, i1, i2, i3, σ, p, u, hp1, hp2, hp3, hadm⟩ := h1 q hq
      exact ⟨Ω, i1, i2, i3, σ, p, u, hp1, hp2, hp3, hadm⟩
  refine ⟨C, ⟨?_, ?_⟩, fun Ω _ _ _ σ p u h1 h2 => ⟨fun hC => ?_, fun hadm => ⟨Ω, inferInstance,
    inferInstance, inferInstance, σ, p, u, h1, h2, rfl, hadm⟩⟩⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV⟩ := hcov y
    obtain ⟨CV, hCV, hK⟩ := K1 V
    have hr := (aff V).range_fromSpec
    obtain ⟨q, rfl⟩ : y ∈ Set.range (aff V).fromSpec.base := by rw [hr]; exact hyV
    refine ⟨(aff V).fromSpec.base '' CVᶜ, ?_, (aff V).fromSpec.isOpenEmbedding.isOpenMap _ hCV.isClosed.isOpen_compl,
      ⟨q, fun hq => hy ((hK _ hyV).2 ⟨q, hq, rfl⟩), rfl⟩⟩
    rintro _ ⟨q', hq', rfl⟩ hC'
    have hmem : (aff V).fromSpec.base q' ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := by
      rw [← SetLike.mem_coe, ← hr]; exact ⟨q', rfl⟩
    obtain ⟨q'', hq'', he⟩ := (hK _ hmem).1 hC'
    exact hq' ((aff V).fromSpec.isOpenEmbedding.injective he ▸ hq'')
  · rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV⟩ := hcov y
    obtain ⟨CV, hCV, hK⟩ := K1 V
    have hr := (aff V).range_fromSpec
    obtain ⟨q, hq, hqe⟩ := (hK _ hyV).1 hy
    refine ⟨(aff V).fromSpec.base '' CV, ?_, (aff V).fromSpec.isOpenEmbedding.isOpenMap _ hCV.isOpen, ⟨q, hq, hqe⟩⟩
    rintro _ ⟨q', hq', rfl⟩
    have hmem : (aff V).fromSpec.base q' ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := by
      rw [← SetLike.mem_coe, ← hr]; exact ⟨q', rfl⟩
    exact (hK _ hmem).2 ⟨q', hq', rfl⟩
  · obtain ⟨V, hyV⟩ := hcov (p.base (IsLocalRing.closedPoint Ω))
    have : IsNoetherianRing Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V) := IsLocallyNoetherian.component_noetherian V
    obtain ⟨CV, hCV, -, h2'⟩ := exists_point_closedPoint_eq hOB hAC hLv hok M (aff V)
    obtain ⟨Ω', _, _, _, σ', p', u', hp1, hp2, hp3, hadm⟩ := hC
    obtain ⟨q, hq, hqe⟩ := (h2' Ω' σ' p' u' hp1 hp2 (hp3 ▸ hyV)).1 hadm
    exact (h2' Ω σ p u h1 h2 hyV).2 ⟨q, hq, hqe.trans hp3⟩

end ShimuraModelExistence
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (FlatClosureGenericFibre)

theorem shimura_exists_of_moduli_exists (hME : ModEx) (hOB : ObjectBaseChangeCompatibility) (hDI : DescInj) (hAC : AdmClopen) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre) :
    ShEx :=
  ShEx_pf3 hME hOB hDI hLv hCl (ShimuraModelExistence.admLocus hOB hAC hLv)

end SG

end
end
end MiddleDegreeVanishing
end
end
