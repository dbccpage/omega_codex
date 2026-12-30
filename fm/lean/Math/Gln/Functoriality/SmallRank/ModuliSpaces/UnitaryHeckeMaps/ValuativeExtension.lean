import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.RegularStalks
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DerivedPatching.ClosureProperBaseChange
open _root_.UnitaryShimuraModels
def Ext {R : Type} [CommRing R] {X X' C : SmallScheme₄} (f : X ⟶ Sp R) (c : C ⟶ X) (c' : C ⟶ X') : Prop :=
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ X) (z : Sp L ⟶ C) (s : R →+* T), x ≫ f = spm s → Function.Injective s →
    z ≫ c = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ X'),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c'

theorem specMap_comp_ringHom {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (a : A →+* B) (b : B →+* E) :
    spm b ≫ spm a = spm (b.comp a) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem hom_ext_of_fractionField {T L A : Type} [CommRing T] [IsDomain T] [Field L] [Algebra T L] [IsFractionRing T L] [CommRing A]
    {u v : Sp T ⟶ Sp A} (e : spm (algebraMap T L) ≫ u = spm (algebraMap T L) ≫ v) : u = v := by
  rw [← Spec.map_preimage u, ← Spec.map_preimage v] at e ⊢
  rw [← Spec.map_comp, ← Spec.map_comp] at e
  have e' := Spec.map_injective e
  congr 1
  ext t
  exact IsFractionRing.injective T L (congrArg (fun g => g.hom t) e')

theorem fin_base {A B X X' C XO XO' CO : SmallScheme₄} {b : B ⟶ A} {f : X ⟶ A} {f' : X' ⟶ A} {fO : XO ⟶ B} {fO' : XO' ⟶ B}
    {pX : XO ⟶ X} {pX' : XO' ⟶ X'} {c : C ⟶ X} {c' : C ⟶ X'} {pC : CO ⟶ C} {cO : CO ⟶ XO} {cO' : CO ⟶ XO'}
    (hX : IsPullback pX fO f b) (hX' : IsPullback pX' fO' f' b) (hC : IsPullback pC cO c pX)
    (h : c' ≫ f' = c ≫ f) (hO : cO' ≫ fO' = cO ≫ fO) (e : cO' ≫ pX' = pC ≫ c')
    (hfin : IsFinite (pullback.lift c' c h)) : IsFinite (pullback.lift cO' cO hO) := by
  have hw : (pullback.fst fO' fO ≫ pX') ≫ f' = (pullback.snd fO' fO ≫ pX) ≫ f := by
    rw [Category.assoc, Category.assoc, hX'.w, hX.w, pullback.condition_assoc]
  let w := pullback.lift _ _ hw
  have wf : w ≫ pullback.fst f' f = pullback.fst fO' fO ≫ pX' := pullback.lift_fst _ _ hw
  have ws : w ≫ pullback.snd f' f = pullback.snd fO' fO ≫ pX := pullback.lift_snd _ _ hw
  have lf := pullback.lift_fst c' c h
  have ls := pullback.lift_snd c' c h
  have mf := pullback.lift_fst cO' cO hO
  have ms := pullback.lift_snd cO' cO hO
  have s1 : IsPullback w (pullback.snd fO' fO) (pullback.snd f' f) pX := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f' f) (v₁₃ := f') (h₂₂ := f) ?_ ws
      (IsPullback.of_hasPullback f' f)
    rw [wf, hX.w]
    exact (IsPullback.of_hasPullback fO' fO).paste_horiz hX'
  have s2 : IsPullback pC (pullback.lift cO' cO hO) (pullback.lift c' c h) w := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd fO' fO) (v₂₂ := pullback.snd f' f) (h₃₁ := pX) ?_ ?_ s1
    · rw [ms, ls]
      exact hC
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, lf, wf, reassoc_of% mf, e]
      · rw [Category.assoc, Category.assoc, ls, ws, reassoc_of% ms, hC.w]
  exact MorphismProperty.of_isPullback (P := @IsFinite) s2 hfin

theorem ext_base {R O : Type} [CommRing R] [CommRing O] (ι : R →+* O) (hι : Function.Injective ι)
    {X X' C XO XO' CO : SmallScheme₄} {f : X ⟶ Sp R} {f' : X' ⟶ Sp R} {fO : XO ⟶ Sp O} {fO' : XO' ⟶ Sp O}
    {pX : XO ⟶ X} {pX' : XO' ⟶ X'} {c : C ⟶ X} {c' : C ⟶ X'} {pC : CO ⟶ C} {cO : CO ⟶ XO} {cO' : CO ⟶ XO'}
    (hX : IsPullback pX fO f (spm ι)) (hX' : IsPullback pX' fO' f' (spm ι)) (hC : IsPullback pC cO c pX)
    (h : c' ≫ f' = c ≫ f) (hO : cO' ≫ fO' = cO ≫ fO) (e : cO' ≫ pX' = pC ≫ c')
    (H : Ext f c c') : Ext fO cO cO' := by
  intro T L _ _ _ _ _ _ _ x z s hx hs hz
  have hxf : (x ≫ pX) ≫ f = spm (s.comp ι) := by
    rw [Category.assoc, hX.w, reassoc_of% hx, specMap_comp_ringHom]
  obtain ⟨T', L', i1, i2, i3, i4, i5, i6, φ, hφ, χ, x₀, e1, e2⟩ := H T L (x ≫ pX) (z ≫ pC) (s.comp ι) hxf
    (hs.comp hι) (by rw [Category.assoc, hC.w, reassoc_of% hz])
  have G : z ≫ cO ≫ fO = spm (algebraMap T L) ≫ spm s := by rw [reassoc_of% hz, hx]
  have hbase : spm (algebraMap T' L') ≫ spm φ = spm χ ≫ spm (algebraMap T L) := by
    rw [specMap_comp_ringHom, specMap_comp_ringHom, e1]
  have eq : x₀ ≫ f' = spm (φ.comp s) ≫ spm ι := by
    apply hom_ext_of_fractionField (L := L')
    rw [reassoc_of% e2, ← specMap_comp_ringHom]
    simp only [Category.assoc]
    rw [h, reassoc_of% hbase, hC.w_assoc, hX.w, reassoc_of% G]
  refine ⟨T', L', i1, i2, i3, i4, i5, i6, φ, hφ, χ, hX'.lift x₀ (spm (φ.comp s)) eq, e1, ?_⟩
  apply hX'.hom_ext
  · simp [e, e2]
  · simp only [Category.assoc, IsPullback.lift_snd, hO]
    rw [G, ← specMap_comp_ringHom, reassoc_of% hbase]

theorem exists_dvr_charZero_factorization {K V : Type} [Field K] [CharZero K] [CommRing V] (ρ : K →+* V) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : CharZero O) (ι : K →+* O)
      (ψ : O →+* V), Function.Injective ι ∧ ψ.comp ι = ρ := by
  have hι : Function.Injective (PowerSeries.C (R := K)) := (PowerSeries.C (R := K)).injective
  have := charZero_of_injective_ringHom hι
  exact ⟨PowerSeries K, inferInstance, inferInstance, inferInstance, inferInstance, PowerSeries.C,
    ρ.comp PowerSeries.constantCoeff, hι, by ext; simp⟩

theorem exists_factor_discreteValuationRing {R V : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [CommRing V] [IsLocalRing V]
    (ρ : R →+* V) : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : CharZero O)
      (ι : R →+* O) (ψ : O →+* V), Function.Injective ι ∧ ψ.comp ι = ρ := by
  by_cases hf : IsField R
  · exact @exists_dvr_charZero_factorization R V hf.toField ‹_› _ ρ
  have hp : ((IsLocalRing.maximalIdeal V).comap ρ).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hp.ne_top
  have hm0 : m ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm hf
  have := hm.isPrime
  let O := Localization.AtPrime m
  have hι : Function.Injective (algebraMap R O) :=
    IsLocalization.injective O m.primeCompl_le_nonZeroDivisors
  have hd : IsDomain O := IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have hu : ∀ y : m.primeCompl, IsUnit (ρ y) := fun y => by
    by_contra hy
    exact y.2 (hle ((IsLocalRing.mem_maximalIdeal _).2 hy))
  exact ⟨O, inferInstance, hd, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hm0 O,
    charZero_of_injective_ringHom hι, algebraMap R O, IsLocalization.lift hu, hι, IsLocalization.lift_comp hu⟩
end DerivedPatching.ClosureProperBaseChange
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DerivedPatching.ClosureProperBaseChange
open _root_.UnitaryShimuraModels
theorem proj_proper2 {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : EtaleCohomologyTheory.IsProj f) : IsProper f := by
  obtain ⟨m, i, hi, rfl⟩ := h
  infer_instance

theorem base_proper (hP : MiddleDegreeVanishing.HeckeCorrespondence.PropCrit) (hC : UniformisedCompactification.Cmp) {R O : Type} [CommRing R] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (ι : R →+* O) (hι : Function.Injective ι) {X X' C : SmallScheme₄} (f : X ⟶ Sp R)
    (f' : X' ⟶ Sp R) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (c : C ⟶ X) (c' : C ⟶ X')
    (h : c' ≫ f' = c ≫ f) (hq : IsFiniteOverQuasiProjective f') (hfin : IsFinite (pullback.lift c' c h)) (hfl : Flat (c ≫ f))
    (H : Ext f c c') : IsProper (pullback.snd c (pullback.fst f (spm ι))) := by
  let _ := ι.toAlgebra
  have hqO : IsFiniteOverQuasiProjective (pullback.snd f' (spm ι)) := ShimuraModelExistence.qProjBC R O X' f' hq
  obtain ⟨Xb, fb, j, hj, hp, e⟩ := hC O _ _ hqO (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj hqO).1
  have : IsProper fb := proj_proper2 hp
  have hX := IsPullback.of_hasPullback f (spm ι)
  have hX' := IsPullback.of_hasPullback f' (spm ι)
  have hCp := IsPullback.of_hasPullback c (pullback.fst f (spm ι))
  have hw : (pullback.fst c (pullback.fst f (spm ι)) ≫ c') ≫ f' =
      (pullback.snd c (pullback.fst f (spm ι)) ≫ pullback.snd f (spm ι)) ≫ spm ι := by
    rw [Category.assoc, h, Category.assoc, ← hX.w, pullback.condition_assoc]
  have hO := pullback.lift_snd _ _ hw
  have e' := pullback.lift_fst _ _ hw
  exact hP O _ _ Xb _ (pullback.snd f (spm ι)) (pullback.snd f' (spm ι)) fb j _ (pullback.lift _ _ hw) hO e
    (fin_base hX hX' hCp h hO e' hfin)
    (MorphismProperty.of_isPullback (P := @Flat) (hCp.paste_vert hX) hfl) (ext_base ι hι hX hX' hCp h hO e' H)

theorem exist_of_proper {A B : SmallScheme₄} (g : A ⟶ B) [IsProper g] : ValuativeCriterion.Existence g := by
  have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) g := by
    rw [← UniversallyClosed.eq_valuativeCriterion]
    infer_instance
  exact this.1

theorem fin_type_of_comp {A B E : SmallScheme₄} (l : A ⟶ B) (g : B ⟶ E) (c : A ⟶ E) [IsFinite l] [LocallyOfFiniteType g]
    [QuasiCompact g] [IsSeparated g] (e : l ≫ g = c) : LocallyOfFiniteType c ∧ QuasiCompact c ∧ IsSeparated c := by
  subst e
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem isProper_of_finite_lift_of_flat_of_ext (hP : MiddleDegreeVanishing.HeckeCorrespondence.PropCrit) (hC : UniformisedCompactification.Cmp) (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R]
    (X X' C : SmallScheme₄) (f : X ⟶ Sp R) (f' : X' ⟶ Sp R) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (c : C ⟶ X) (c' : C ⟶ X') (h : c' ≫ f' = c ≫ f) (hq : IsFiniteOverQuasiProjective f') (hl : LocallyOfFiniteType f')
    (hfin : IsFinite (pullback.lift c' c h)) (hfl : Flat (c ≫ f)) (H : Ext f c c') : IsProper c := by
  have := (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj hq).2
  have := ShimuraModelExistence.of_qproj f' hq
  obtain ⟨_, _, _⟩ := fin_type_of_comp (pullback.lift c' c h) (pullback.snd f' f) c (pullback.lift_snd _ _ h)
  have : UniversallyClosed c := UniversallyClosed.of_valuativeCriterion c (fun S => by
    have := S.valuationRing
    obtain ⟨O, _, _, _, _, ι, ψ, hι, hψ⟩ := exists_factor_discreteValuationRing (Spec.preimage (S.i₂ ≫ f)).hom
    have hρ : S.i₂ ≫ f = spm ψ ≫ spm ι := by
      rw [specMap_comp_ringHom, hψ]
      exact (Spec.map_preimage _).symm
    have := base_proper hP hC ι hι f f' c c' h hq hfin hfl H
    let a := pullback.lift S.i₂ (spm ψ) hρ
    have af : a ≫ pullback.fst f (spm ι) = S.i₂ := pullback.lift_fst _ _ hρ
    have hb : S.i₁ ≫ c = (spm (algebraMap S.R S.K) ≫ a) ≫ pullback.fst f (spm ι) := by
      rw [Category.assoc, af]
      exact S.commSq.w
    let S' : ValuativeCommSq (pullback.snd c (pullback.fst f (spm ι))) :=
      ⟨S.R, S.K, pullback.lift S.i₁ _ hb, a, ⟨pullback.lift_snd _ _ hb⟩⟩
    obtain ⟨⟨l⟩⟩ := exist_of_proper _ S'
    have e1 : spm (algebraMap S.R S.K) ≫ l.l = pullback.lift S.i₁ _ hb := l.fac_left
    have e2 : l.l ≫ pullback.snd c (pullback.fst f (spm ι)) = a := l.fac_right
    refine ⟨⟨⟨l.l ≫ pullback.fst _ _, ?_, ?_⟩⟩⟩
    · exact ((reassoc_of% e1) _).trans (pullback.lift_fst _ _ hb)
    · rw [Category.assoc, pullback.condition]
      exact ((reassoc_of% e2) _).trans af)
  exact {}
end DerivedPatching.ClosureProperBaseChange
end
end
section
noncomputable section
namespace MiddleDegreeVanishing.SG
theorem flatCorrValuativeProper_of_criterion (hP : MiddleDegreeVanishing.HeckeCorrespondence.PropCrit) (hC : UniformisedCompactification.Cmp) : FlatCorrValuativeProper :=
  fun R _ _ _ X X' C f f' _ _ _ c c' h hq hl hfin hfl H => DerivedPatching.ClosureProperBaseChange.isProper_of_finite_lift_of_flat_of_ext hP hC R X X' C f f' c c' h hq hl hfin hfl H
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

namespace ModelQuasiProjectiveFiniteType
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem quasiProjective_structureMap {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem fin_f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f :=
  ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).1, ShimuraModelExistence.of_qproj _ (quasiProjective_structureMap S), (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).2⟩
end ModelQuasiProjectiveFiniteType

theorem heckeMapExtends_of (cp : FlatCorrValuativeProper) (hc : HeckeGraphClosureMono) : HeckeMapExtends := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK hd _ _ _
  obtain ⟨-, -, -, -, -, -, ⟨hpb, -, -⟩, ⟨hpb', -, -⟩, ⟨ha1, -⟩, -⟩ := id hd
  obtain ⟨hl, hq, hs⟩ := ModelQuasiProjectiveFiniteType.fin_f S
  obtain ⟨hl', hq', hs'⟩ := ModelQuasiProjectiveFiniteType.fin_f S'
  obtain ⟨-, -, hsK'⟩ := ModelQuasiProjectiveFiniteType.fin_f SK
  have h₁ : j' ≫ S'.f = (aK ≫ j) ≫ S.f := by
    rw [hpb'.w, Category.assoc aK j S.f, hpb.w, ← Category.assoc aK, ha1]
  have h₂ : pullback.lift j' (aK ≫ j) h₁ ≫ pullback.fst S'.f S.f ≫ S'.f = S'K.f ≫ spm (algebraMap R K) := by
    rw [pullback.lift_fst_assoc, hpb'.w]
  have hg := graphClosed_holds₂ R K S'.X S.X S'K.X SK.X S'.f S.f S'K.f SK.f j' j aK hpb' hpb hsK' ha1 h₁ h₂
  obtain ⟨Z, c, jZ, hcl, hjc, hZpb, hfl⟩ := (clos_holds R K).1 (pullback S'.f S.f) S'K.X
    (pullback.fst S'.f S.f ≫ S'.f) S'K.f (pullback.lift j' (aK ≫ j) h₁) h₂ hg
  have e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j' := by rw [← Category.assoc, hjc, pullback.lift_fst]
  have e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j := by rw [← Category.assoc, hjc, pullback.lift_snd]
  obtain ⟨hmo, hdvr⟩ := hc k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hcl e1 e2 hZpb hfl
  have hw : (c ≫ pullback.snd S'.f S.f) ≫ S.f = (c ≫ pullback.fst S'.f S.f) ≫ S'.f := by
    simp only [Category.assoc, pullback.condition]
  have hsym : pullback.lift _ _ hw = c ≫ (pullbackSymmetry S'.f S.f).hom := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  have hpr : IsProper (c ≫ pullback.fst S'.f S.f) := cp R S'.X S.X Z S'.f S.f _ _ hw (ModelQuasiProjectiveFiniteType.quasiProjective_structureMap S) hl
    (by rw [hsym]; infer_instance) (by simpa only [Category.assoc] using hfl)
    (fun T L _ _ _ _ _ _ _ x z s hx hs hz => by
      simpa only [Category.assoc] using hdvr T L x z s hx hs (by simpa only [Category.assoc] using hz))
  have hI : IsIso (c ≫ pullback.fst S'.f S.f) :=
    properMonoIso_holds₂ R K S'.X S'K.X Z S'.f S'K.f j' _ jZ hpb' S'.flat hpr hmo e1
  have e3 : j' ≫ inv (c ≫ pullback.fst S'.f S.f) = jZ := by
    rw [← e1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨inv (c ≫ pullback.fst S'.f S.f) ≫ c ≫ pullback.snd S'.f S.f, ?_, ?_⟩
  · simp only [Category.assoc, ← pullback.condition]
    rw [← Category.assoc c, IsIso.inv_hom_id_assoc]
  · rw [← Category.assoc, e3, e2]

theorem heckeMapExtends_of_graphClosureMono (hc : HeckeGraphClosureMono) (hC : UniformisedCompactification.Cmp) : HeckeMapExtends :=
  heckeMapExtends_of (flatCorrValuativeProper_of_criterion MiddleDegreeVanishing.HeckeCorrespondence.propCrit hC) hc

end MiddleDegreeVanishing.SG
end
end
