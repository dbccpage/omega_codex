import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.AdicCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.RegularStalks
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FiniteOfTorsionKernel
theorem finite_of_ker {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y : AbS R g} (φ : Hom X Y) (n : ℕ) (hn : 0 < n)
    (hk : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t), Hom.app φ t x = 0 → n • x = 0) : IsFinite (Hom.m φ) := by
  have := X.bundle.proper
  have := Y.bundle.proper
  have hp : IsProper (Hom.m φ) := by
    have : IsProper (Hom.m φ ≫ Y.f) := by rw [Hom.over]; infer_instance
    exact IsProper.of_comp (Hom.m φ) Y.f
  let p1 := pullback.fst (Hom.m φ) (Hom.m φ)
  let p2 := pullback.snd (Hom.m φ) (Hom.m φ)
  have hc : p1 ≫ Hom.m φ = p2 ≫ Hom.m φ := pullback.condition
  let tW := p1 ≫ X.f
  let a : X.Pt tW := ⟨p1, rfl⟩
  let b : X.Pt tW := ⟨p2, by
    show p2 ≫ X.f = p1 ≫ X.f
    rw [← Hom.over φ, ← Category.assoc, ← Category.assoc, hc]⟩
  let d : X.Pt tW := b - a
  have hd : Hom.app φ tW d = 0 := by
    rw [map_sub, sub_eq_zero]; exact Subtype.ext hc.symm
  have hnd : n • d = 0 := hk _ _ hd
  let N := Hom.m (n • Hom.id X)
  have hN : IsFinite N := by
    rw [show N = X.L.schemeNsmul n from Hom.m_nsmul_id n]
    exact (RelativeGroupLaw.isFinite_and_flat_schemeNsmul X.L X.bundle X.comm n hn).1
  let pP := pullback.snd N (Cl.e0 X)
  have : IsFinite pP := inferInstance
  let q := pullback.fst X.f pP
  have : IsFinite q := inferInstance
  have e1 : d.1 ≫ N = tW ≫ Cl.e0 X := by
    have h : (Hom.app (n • Hom.id X) tW d).1 = (0 : X.Pt tW).1 := by rw [Hom.app_nsmul_id, hnd]
    rwa [Hom.app_val, Cl.zero_val] at h
  let l : pullback (Hom.m φ) (Hom.m φ) ⟶ pullback X.f pP :=
    pullback.lift p1 (pullback.lift d.1 tW e1) (by rw [pullback.lift_snd])
  have hl : l ≫ q = p1 := pullback.lift_fst _ _ _
  have hm : Mono l := ⟨fun {Z} u v h => by
    have h1 : u ≫ p1 = v ≫ p1 := by
      have := congrArg (· ≫ q) h
      simpa only [Category.assoc, hl] using this
    have h2 : u ≫ d.1 = v ≫ d.1 := by
      have := congrArg (· ≫ pullback.snd X.f pP ≫ pullback.fst N (Cl.e0 X)) h
      simpa only [Category.assoc, l, pullback.lift_snd_assoc, pullback.lift_fst] using this
    have hv : v ≫ tW = u ≫ tW := by simp only [tW, ← Category.assoc, h1]
    have hb : b = d + a := by simp [d]
    have h3 : Pt.res X u rfl b = Pt.res X v hv b := by
      rw [hb, map_add, map_add]
      congr 1
      · exact Subtype.ext h2
      · exact Subtype.ext h1
    exact pullback.hom_ext h1 (congrArg Subtype.val h3)⟩
  have : LocallyOfFiniteType (l ≫ q) := by rw [hl]; infer_instance
  have : LocallyOfFiniteType l := locallyOfFiniteType_of_comp l q
  have : LocallyQuasiFinite l := inferInstance
  have hq : LocallyQuasiFinite p1 := by rw [← hl]; infer_instance
  have exists_place_above₆ : ∀ y, ((Hom.m φ) ⁻¹' {y}).Finite := fun y => by
    by_cases h : ∃ x, Hom.m φ x = y
    · obtain ⟨x, rfl⟩ := h
      refine ((p1.finite_preimage_singleton x).image p2).subset fun x' hx' => ?_
      obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := Hom.m φ) (g := Hom.m φ) x x' hx'.symm
      exact ⟨z, h1, h2⟩
    · convert Set.finite_empty
      exact Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
  have : LocallyQuasiFinite (Hom.m φ) := .of_finite_preimage_singleton _ exists_place_above₆
  exact .of_isProper_of_locallyQuasiFinite _
end FiniteOfTorsionKernel
theorem isogMult : IsogMult := by
  intro O _ _ T _ _ g X Y c c' t m φ ht hm hP hM
  have hk : ∀ {S : SmallScheme₄} (s : S ⟶ Sp T) (x : X.X.Pt s), Hom.app φ s x = 0 → (t * m) • x = 0 := by
    intro S s x hx
    refine UnitaryAlgebraSetting.pt_eq_of_affine X.X _ _ fun A _ _ u hu => ?_
    rw [map_nsmul, map_zero, mul_smul]
    have hx' : Hom.app φ _ (Pt.res X.X u hu x) = 0 := by rw [Hom.app_res, hx, map_zero]
    refine hP.ker A (m • Pt.res X.X u hu x) fun T' ψ y => ?_
    rw [map_nsmul, Cl.bil_nsmul_left, ← hM T' _ (Pt.res X.X ψ rfl (Pt.res X.X u hu x)) y, Hom.app_res, hx', map_zero,
      Cl.bil_zero_left]
  have hfin := FiniteOfTorsionKernel.finite_of_ker φ (t * m) (Nat.mul_pos ht hm) hk
  obtain ⟨hs, hf⟩ := UnitaryAlgebraSetting.isogenyFiniteHomSurjectiveFlat_holds T g X.X Y.X φ hfin
  obtain ⟨χ, h, -⟩ := factor_holds T g g g X.X Y.X X.X φ ((t * m) • Hom.id X.X) ⟨hfin, hf, hs⟩
    (fun A _ _ x hx => by rw [Hom.app_nsmul_id]; exact hk _ x hx)
  exact ⟨χ, h⟩
theorem hensExt : HensExt := by
  intro R _ _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hdom, hdvr, hcpl, hirr, -, -⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete R ϖ hϖ
  let Rh := AdicCompletion (maximalIdeal R) R
  let _ : IsDomain Rh := hdom
  let _ : IsDiscreteValuationRing Rh := hdvr
  let ι : R →+* Rh := algebraMap R Rh
  have hι : Function.Injective ι := fun a b h => AdicCompletion.of_injective (maximalIdeal R) R h
  have hmax : maximalIdeal Rh = Ideal.span {ι ϖ} := hirr.maximalIdeal_eq
  have hmaxR : maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hloc : IsLocalHom ι := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have ha' : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    rw [hmaxR] at ha'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha'
    have : ι (b * ϖ) ∈ maximalIdeal Rh := by
      rw [hmax, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact (IsLocalRing.mem_maximalIdeal _).mp this ha
  have hh : HenselianLocalRing Rh :=
    { (inferInstance : IsLocalRing Rh) with
      is_henselian := fun f hf a h1 h2 => (IsAdicComplete.henselianRing Rh (maximalIdeal Rh)).is_henselian f hf a h1
        (h2.map _) }
  exact ⟨Rh, inferInstance, hdom, hdvr, hh, ι, hloc, hι⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.DvrValuativeLifting
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Hf _root_.UnitaryShimuraModels.Cl

theorem spec_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp only [spm, ← Spec.map_comp]; rfl

theorem lift_closed {O L : Type} [CommRing O] [IsDomain O] [Field L] [Algebra O L] [IsFractionRing O L] {Z M : SmallScheme₄}
    (c : Z ⟶ M) [IsClosedImmersion c] (y : Sp O ⟶ M) (z : Sp L ⟶ Z) (h : z ≫ c = spm (algebraMap O L) ≫ y) :
    ∃ y' : Sp O ⟶ Z, y' ≫ c = y := by
  let pr := pullback.snd c y
  have hη : ∀ p : Sp O, (spm (algebraMap O L)) (closedPoint L) ⤳ p := fun p => by
    refine (PrimeSpectrum.le_iff_specializes (R := O) _ _).1 fun a ha => ?_
    have h1 := ha
    simp only [Spec.map_apply] at h1
    have h0 : a = 0 := by simpa using (show algebraMap O L a ∈ maximalIdeal L from h1)
    rw [h0]
    exact p.asIdeal.zero_mem
  have hr : (spm (algebraMap O L)) (closedPoint L) ∈ Set.range pr := ⟨pullback.lift z _ h (closedPoint L), by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]⟩
  haveI : Surjective pr := ⟨fun p => (hη p).mem_closed (Scheme.Hom.isClosedEmbedding pr).isClosed_range hr⟩
  haveI : IsIso pr := isIso_of_isClosedImmersion_of_surjective pr
  exact ⟨inv pr ≫ pullback.fst c y, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem hom_inv {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g} (θ : Hom X Y) [IsIso (Hom.m θ)] :
    ∃ θ' : Hom Y X, Hom.comp θ' θ = Hom.id X := by
  let q : X.Pt Y.f := ⟨inv (Hom.m θ), by rw [IsIso.inv_comp_eq, Hom.over]⟩
  have key : ∀ {Z : SmallScheme₄} {t : Z ⟶ Sp T} (z : Y.Pt t), Hom.app θ t (Pt.res X z.1 z.2 q) = z := fun z =>
    Subtype.ext (by simp [q])
  have inj : ∀ {Z : SmallScheme₄} {t : Z ⟶ Sp T} (a b : X.Pt t), Hom.app θ t a = Hom.app θ t b → a = b := fun a b e =>
    Subtype.ext ((cancel_mono (Hom.m θ)).1 (by simpa using congrArg Subtype.val e))
  refine ⟨⟨q, fun t x y => inj _ _ (by rw [map_add, key, key, key])⟩, Hom.ext' (by rw [Hom.comp_m]; exact IsIso.hom_inv_id (Hom.m θ))⟩

def HenselianDvrLifting {X Y : SmallScheme₄} (f : X ⟶ Y) : Prop :=
  ∀ (S : ValuativeCommSq f), IsDiscreteValuationRing S.R → HenselianLocalRing S.R →
    ∃ (R' L' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Field L') (φ : S.R →+* R') (_ : IsLocalHom φ)
      (χ : S.K →+* L') (j : R' →+* L') (l : Sp R' ⟶ X),
      j.comp φ = χ.comp (algebraMap S.R S.K) ∧ spm j ≫ l = spm χ ≫ S.i₁ ∧ l ≫ f = spm φ ≫ S.i₂

theorem liftE_of_H {X Y : SmallScheme₄} {f : X ⟶ Y} (H : HenselianDvrLifting f) : DvrLiftAfterLocalExtension f := by
  intro S hS
  obtain ⟨T', _, _, _, _, ι, hl, hi⟩ := MiddleDegreeVanishing.HeckeCorrespondence.hensExt S.R
  let K₂ := FractionRing T'
  have inj₂ : Function.Injective ((algebraMap T' K₂).comp ι) := (IsFractionRing.injective T' K₂).comp hi
  let χ₀ : S.K →+* K₂ := IsFractionRing.lift inj₂
  have hχ₀ : χ₀.comp (algebraMap S.R S.K) = (algebraMap T' K₂).comp ι := IsLocalization.lift_comp _
  let S' : ValuativeCommSq f :=
    { R := T'
      K := K₂
      i₁ := spm χ₀ ≫ S.i₁
      i₂ := spm ι ≫ S.i₂
      commSq := ⟨by
        have e : spm χ₀ ≫ spm (algebraMap S.R S.K) = spm (algebraMap T' K₂) ≫ spm ι := by
          rw [← spec_map_comp, ← spec_map_comp, hχ₀]
        rw [Category.assoc, S.commSq.w, ← Category.assoc]; exact congrArg (· ≫ S.i₂) e⟩ }
  obtain ⟨R', L', _, _, _, φ, _, χ, j, l, hc, h1, h2⟩ := H S' inferInstance inferInstance
  refine ⟨R', L', inferInstance, inferInstance, inferInstance, φ.comp ι, inferInstance, χ.comp χ₀, j, l, ?_, ?_, ?_⟩
  · ext x
    have e1 : j (φ (ι x)) = χ (algebraMap T' K₂ (ι x)) := congrArg (· (ι x)) hc
    have e2 : χ₀ (algebraMap S.R S.K x) = algebraMap T' K₂ (ι x) := congrArg (· x) hχ₀
    simp only [RingHom.comp_apply]; rw [e1, e2]
  · rw [h1, spec_map_comp, Category.assoc]
  · rw [h2, spec_map_comp, Category.assoc]

theorem app_one {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x : X.Pt t) :
    Hom.app (Hom.id X) t x = x := Subtype.ext (Category.comp_id _)

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K}

theorem ext_lift (se : ShEx) (ob : ObjectBaseChangeCompatibility) (gi : GoodIso) (hs₀ : Function.Injective s₀) {i j : Lev D}
    (S : Sh i s₀) (S' : Sh j s₀) {Q : SmallScheme₄} (ι : Q ⟶ pullback S.f S'.f) [IsClosedImmersion ι]
    (hQ : ∀ (L : Type) [Field L] (w : Sp L ⟶ Q), ∃ (s : K →+* L) (u : NaiveModuliObject₃ i L) (v : NaiveModuliObject₃ j L) (Φ : Hom u.X v.X)
      (Ψ : Hom v.X u.X) (m : ℕ), ((w ≫ ι) ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧
      ((w ≫ ι) ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ 0 < m ∧ Hom.comp Ψ Φ = m • Hom.id _) :
    DvrLiftAfterLocalExtension (ι ≫ pullback.fst S.f S'.f) := by
  refine liftE_of_H fun Sq hS hH => ?_
  obtain ⟨s, u, v, Φ, Ψ, m, e1, e2, hm, hΨ⟩ := hQ Sq.K Sq.i₁
  have w0 : Sq.i₁ ≫ ι ≫ pullback.fst S.f S'.f = spm (algebraMap Sq.R Sq.K) ≫ Sq.i₂ := Sq.commSq.w
  obtain ⟨sO, hsO⟩ := exists_ringHom_spm_eq (Sq.i₂ ≫ S.f)
  haveI : CharZero Sq.R := ⟨fun a b h => Nat.cast_injective (R := K) (sO.injective (by simpa using h))⟩
  obtain ⟨uO, huO⟩ := S.pt_surj sO (Sq.i₂ ≫ S.c) (by rw [Category.assoc]; exact hsO.symm)
  obtain ⟨uK, gu, hgu⟩ := (ob k D Sq.R Sq.K (algebraMap Sq.R Sq.K)).1 i uO
  have o1 : (((Sq.i₁ ≫ ι) ≫ pullback.fst S.f S'.f) ≫ S.c) ≫ S.π = spm s := by rw [e1, S.pt_over]
  have hs : s = (algebraMap Sq.R Sq.K).comp sO := specMap_injective₇ (by
    rw [spec_map_comp, ← o1, hsO]; simpa using congrArg (· ≫ S.c ≫ S.π) w0)
  subst hs
  have hpt : S.pt ((algebraMap Sq.R Sq.K).comp sO) uK = S.pt ((algebraMap Sq.R Sq.K).comp sO) u := by
    rw [S.pt_bc sO _ uO uK gu hgu, huO, ← e1]; simpa using (congrArg (· ≫ S.c) w0).symm
  obtain ⟨θ, hθi, -⟩ := (S.pt_iff _ uK u).1 hpt
  obtain ⟨θ', hθ'⟩ := hom_inv θ
  have hq : Hom.comp (Hom.comp θ' Ψ) (Hom.comp Φ θ) = m • Hom.id _ := by
    refine isQuasiInverse_iff.1 fun Z t x => ?_
    simp only [Hom.comp_app]
    rw [← Hom.comp_app Ψ Φ, hΨ, app_nsmul_id, map_nsmul, ← Hom.comp_app, hθ', app_one]
  obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff (((Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f) (closedPoint Sq.K)) ⊤ trivial
  have hk := ((se k D j K s₀ hs₀ (MiddleDegreeVanishing.SG.Hk.ok hs₀ j)).2 S').2 Sq.K _ v _ w₁.opensRange
    (isAffineOpen_opensRange w₁) (fun p _ => by rw [Subsingleton.elim p (closedPoint Sq.K)]; exact h₁) e2
  have un : ∀ n : ℕ, 0 < n → IsUnit (n : Sq.R) := fun n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map sO
  obtain ⟨O', K', _, _, _, _, _, _, φO, _, χ, v', vK, g₁, g₂, hc, hv1, hv2⟩ :=
    gi k D i j Sq.R Sq.K uO uK gu v (Hom.comp Φ θ) (Hom.comp θ' Ψ) m hgu hm hq (un _ (by have := j.hn; omega))
      (un _ (by have := j.ht; omega)) hk.2
  have gen : spm (algebraMap O' K') ≫ S'.pt (φO.comp sO) v' =
      spm χ ≫ (((Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f) ≫ S'.c) := by
    rw [e2, ← S'.pt_bc _ χ v vK g₁ hv1, ← S'.pt_bc _ _ v' vK g₂ hv2, ← RingHom.comp_assoc, ← hc,
      RingHom.comp_assoc]
  have := S'.cl
  obtain ⟨y, hy⟩ := lift_closed S'.c (S'.pt (φO.comp sO) v') (spm χ ≫ (Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f)
    (by rw [Category.assoc, gen])
  have eq1 : (spm φO ≫ Sq.i₂) ≫ S.f = y ≫ S'.f := by
    have : y ≫ S'.c ≫ S'.π = spm (φO.comp sO) := by rw [← Category.assoc, hy, S'.pt_over]
    rw [Category.assoc, ← hsO, ← spec_map_comp]; exact this.symm
  have gx : spm (algebraMap O' K') ≫ pullback.lift _ _ eq1 = spm χ ≫ Sq.i₁ ≫ ι := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc (spm _) (spm φO), ← spec_map_comp, ← hc, spec_map_comp, Category.assoc, ← w0]
    · rw [← cancel_mono S'.c]; simp only [Category.assoc, pullback.lift_snd]; rw [hy, gen]
      simp only [Category.assoc]
  obtain ⟨l, hl⟩ := lift_closed ι (pullback.lift _ _ eq1) (spm χ ≫ Sq.i₁) (by rw [Category.assoc, gx])
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, φO, inferInstance, χ, algebraMap O' K', l, hc.symm,
    ?_, ?_⟩
  · rw [← cancel_mono ι, Category.assoc, hl, gx, Category.assoc]
  · rw [← Category.assoc, hl, pullback.lift_fst]

end MiddleDegreeVanishing.SG.DvrValuativeLifting
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Factor IsogOf Sp spm)
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
theorem heckeFullLevelNonProper_holds₂ (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc)
    (act : Act) (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (gi : GoodIso) : HeckeFullWithoutProperTarget := by
  intro k _ _ D i j δ
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hjn : 0 < j.n := by have := j.hn; omega
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; positivity, ?_⟩
  intro M hM hd K _ _ s₀ S S' hs₀
  have hd' : n₀ * (j.n * j.m * m) ∣ M := (Dvd.intro_left _ rfl).trans hd
  let P : Par (i.full M hM) j :=
    { q := Fin.natAdd i.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c.den * j.t
      n₂ := c.num.natAbs * i.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i.ht; omega)
      hP := fun l => ex_c hm hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, nsmul_inv _ hjn]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (j.hx s) _) }
  haveI := S.cl
  haveI := S'.cl
  haveI := S.red
  obtain ⟨mm, N, h, jj, hf, hj, hq, e⟩ := S.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : QuasiCompact S.π := by rw [← e]; infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI : IsNoetherian S.X := {}
  have un : ∀ {T : Type} [CommRing T] (s : K →+* T) (n : ℕ), 0 < n → IsUnit (n : T) := fun s n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s
  have hdis : D.dis ≠ 0 := by
    rw [Dat.dis]
    exact mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun l _ =>
      Finset.prod_ne_zero_iff.mpr fun l' hl' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hl') (D.sep h).symm)
  have dis : ∀ {Ω : Type} [Field Ω] (s : K →+* Ω), IsUnit ((s.comp s₀) D.dis) := fun s =>
    ((map_ne_zero_iff (s.comp s₀) (s.injective.comp hs₀)).2 hdis).isUnit
  let R : ∀ (T : Type) [CommRing T], (Sp T ⟶ pullback S.f S'.f) → Prop := fun T _ z =>
    ∃ (s : K →+* T) (u : NaiveModuliObject₃ (i.full M hM) T) (v : NaiveModuliObject₃ j T) (Φ : Hom u.X v.X),
      (z ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧ (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ Cond P u v Φ
  have ov : ∀ {T : Type} [CommRing T] {s : K →+* T} {u} {x : Sp T ⟶ S.X}, x ≫ S.c = S.pt s u → x ≫ S.f = spm s :=
    fun h => by rw [← Category.assoc, h, S.pt_over]
  have bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z) := by
    rintro T T' _ _ _ _ φ z ⟨s, u, v, Φ, e1, e2, C⟩
    obtain ⟨u', a, ha⟩ := (ob k D T T' φ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T T' φ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨φ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.isLevelBaseChange_of_baseChange ha) (.isLevelBaseChange_of_baseChange hb) (hβ Φ).1⟩
    · rw [S.pt_bc s φ u u' a ha, ← e1]; simp only [Category.assoc]
    · rw [S'.pt_bc s φ v v' b hb, ← e2]; simp only [Category.assoc]
  have fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' →
      z ≫ pullback.fst S.f S'.f = z' ≫ pullback.fst S.f S'.f → z = z' := by
    rintro T _ _ z z' ⟨s, u, v, Φ, e1, e2, C⟩ ⟨s', u', v', Φ', e1', e2', C'⟩ e
    obtain rfl : s = s' := specMap_injective₇ (by rw [← ov e1, ← ov e1', e])
    obtain ⟨a, ha⟩ := IsLevelBaseChange.of_iso ((S.pt_iff s u u').1 (by rw [← e1, ← e1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (IsLevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (un s _ hM) (full_of_sh ob S s u _ e1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    refine pullback.hom_ext e ?_
    rw [← cancel_mono S'.c, e2, e2']
    exact (S'.pt_iff s v v').2 ⟨θ, hθ⟩
  have rel : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
      (u : NaiveModuliObject₃ (i.full M hM) Ω) (v : NaiveModuliObject₃ j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel₃ _ p u → IsImageAtLevel₃ j p' v →
      x ≫ S.c = S.pt s u → ∃ z, z ≫ pullback.fst S.f S'.f = x ∧
        (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ R Ω z := by
    intro Ω _ _ _ s p p' u v x hr hu hv hx
    obtain ⟨y, hy⟩ := (S'.adm s v s.injective).2 (((lv k D Ω _ j (dis s)).1 v).2 ⟨p', hv⟩)
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl).trans hd) P rfl
      (fun _ => rfl) rfl rfl rfl hr hu hv
    have w : x ≫ S.f = y ≫ S'.f := by rw [ov hx, ← Category.assoc, hy, S'.pt_over]
    have hy' : (pullback.lift x y w ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v := by rw [pullback.lift_snd, hy]
    exact ⟨pullback.lift x y w, pullback.lift_fst _ _ _, hy', s, u, v, Φ, by rw [pullback.lift_fst, hx], hy', C⟩
  have tot : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ S.X),
      ∃ z, z ≫ pullback.fst S.f S'.f = x ∧ R Ω z := by
    intro Ω _ _ x
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (x ≫ S.f)
    haveI := cz s
    obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [hs, Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ _ (dis s)).1 u).1 ((S.adm s u s.injective).1 ⟨x, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ (dis s)
    obtain ⟨v, hv⟩ := ent k D Ω _ j p'
    obtain ⟨z, z1, -, z2⟩ := rel Ω s p p' u v x hr hp hv hu.symm
    exact ⟨z, z1, z2⟩
  haveI : Finite (genericPoints S.X) :=
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  choose x hx using fun a : genericPoints S.X => ex_geom a.1
  choose z hz hz' using fun a : genericPoints S.X => tot _ (x a)
  have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').2; have := S'.cl
  obtain ⟨mm', N', h', jj', hf', hj', hq', e'⟩ := S'.qp
  haveI : QuasiCompact S'.π := by rw [← e']; infer_instance
  obtain ⟨σ, hσ, -, hR⟩ := ValuativeSection.sect (pullback.fst S.f S'.f) R bc fn
    (fun a : genericPoints S.X => AlgebraicClosure (S.X.residueField a.1)) z
    ((dense_iff_closure_eq.2 genericPoints.closure).mono fun a ha =>
      Set.mem_iUnion.2 ⟨⟨a, ha⟩, IsLocalRing.closedPoint _, by rw [hz, hx]⟩)
    (by
      intro T _ _ w J φ e1 e2
      obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst S.f S'.f ≫ S.f)
      obtain ⟨u, hu⟩ := S.pt_surj s ((w ≫ pullback.fst S.f S'.f) ≫ S.c) (by rw [hs]; simp only [Category.assoc])
      obtain ⟨v, hv⟩ := S'.pt_surj s ((w ≫ pullback.snd S.f S'.f) ≫ S'.c)
        (by rw [hs, pullback.condition]; simp only [Category.assoc])
      obtain ⟨Φ, C⟩ := cond_desc bcE bcH isog fac ob P (un s) u v (full_of_sh ob S s u _ hu.symm) J _ φ e2
        fun b => by
          obtain ⟨s', u', v', Φ', f1, f2, C⟩ := hz' b
          obtain rfl : s' = (φ b).comp s := specMap_injective₇ (by
            rw [← ov f1, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hs, ← e1]; simp only [Category.assoc])
          obtain ⟨a, ha⟩ := IsLevelBaseChange.of_pt ob S.toMod s u u' (by rw [← f1, hu, ← e1]; simp only [Category.assoc])
          obtain ⟨a', ha'⟩ := IsLevelBaseChange.of_pt ob S'.toMod s v v' (by rw [← f2, hv, ← e1]; simp only [Category.assoc])
          exact ⟨u', v', a, a', Φ', ha, ha', C⟩
      exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩)
    (fun Q ι _ hQ => DvrValuativeLifting.ext_lift se ob gi hs₀ S S' ι fun L _ w => by
      obtain ⟨s, u, v, Φ, f1, f2, C⟩ := hQ L w
      obtain ⟨Ψ, hΨ⟩ := C.qi
      exact ⟨s, u, v, Φ, Ψ, P.M, f1, f2, P.hM, _root_.UnitaryShimuraModels.Hf.isQuasiInverse_iff.1 hΨ⟩)
  refine ⟨σ ≫ pullback.snd S.f S'.f, by rw [Category.assoc, ← pullback.condition, reassoc_of% hσ], ?_⟩
  intro Ω _ _ _ s p p' u v x hr hu hv hx
  obtain ⟨z, z1, z2, z3⟩ := rel Ω s p p' u v x hr hu hv hx
  rw [← z2, fn Ω z (x ≫ σ) z3 (hR Ω x) (by rw [z1, Category.assoc, hσ, Category.comp_id])]
  simp only [Category.assoc]
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.QuasiInversePairBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {T T' : Type} [CommRing T] [CommRing T']
  {σ : T →+* T'}

def Pair (n : ℕ) (u : NaiveModuliObject₃ i T) (v : NaiveModuliObject₃ j T) (φ : Hom u.X v.X) (ψ : Hom v.X u.X) : Prop :=
  IsOrderLinearHom u.ι v.ι φ ∧ IsOrderLinearHom v.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧ Hom.comp φ ψ = n • Hom.id _

theorem hom_ext_of_baseChange₃ (bcH : HomBaseChange) {g g' : ℕ} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {a b}
    (hX : IsBC σ X X' a) (hY : IsBC σ Y Y' b) {Φ₁ Φ₂ : Hom X' Y'} (Φ : Hom X Y) (h₁ : Hom.m Φ₁ ≫ b = a ≫ Hom.m Φ)
    (h₂ : Hom.m Φ₂ ≫ b = a ≫ Hom.m Φ) : Φ₁ = Φ₂ := by
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ X X' a Y Y' b hX hY
  rw [(hβ Φ).2 _ h₁, (hβ Φ).2 _ h₂]

theorem nsmul_id_baseChange_comm (bcH : HomBaseChange) {g : ℕ} {X : AbS T g} {X' : AbS T' g} {a} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ X X' a X X' a hX hX
  have h1 : β (Hom.id X) = Hom.id X' := ((hβ _).2 (Hom.id X') (by
    show 𝟙 _ ≫ a = a ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])).symm
  rw [← h1, ← map_nsmul]
  exact (hβ _).1

theorem comp_baseChange_comm {g g' g'' : ℕ} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {Z : AbS T g''}
    {Z' : AbS T' g''} {a b c} {φ : Hom X Y} {φ' : Hom X' Y'} {ψ : Hom Y Z} {ψ' : Hom Y' Z'}
    (h₁ : Hom.m φ' ≫ b = a ≫ Hom.m φ) (h₂ : Hom.m ψ' ≫ c = b ≫ Hom.m ψ) :
    Hom.m (Hom.comp ψ' φ') ≫ c = a ≫ Hom.m (Hom.comp ψ φ) := by
  simp only [Hom.comp_m, Category.assoc]
  rw [h₂, reassoc_of% h₁]

theorem pair_down (bcH : HomBaseChange) {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {v : NaiveModuliObject₃ j T} {v' : NaiveModuliObject₃ j T'} {a b n φ ψ}
    (hu : IsLevelBaseChange σ u u' a) (hv : IsLevelBaseChange σ v v' b) (h : Pair n u v φ ψ) :
    ∃ φ' ψ', Pair n u' v' φ' ψ' ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧ Hom.m ψ' ≫ a = b ≫ Hom.m ψ := by
  obtain ⟨l₁, l₂, e₁, e₂⟩ := h
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ u.X u'.X a v.X v'.X b hu.bc hv.bc
  obtain ⟨γ, hγ⟩ := bcH _ _ σ _ _ v.X v'.X b u.X u'.X a hv.bc hu.bc
  have c₁ := (hβ φ).1
  have c₂ := (hγ ψ).1
  refine ⟨β φ, γ ψ, ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩, c₁, c₂⟩
  · refine hom_ext_of_baseChange₃ bcH hu.bc hv.bc (Hom.comp φ (End.h (u.ι c))) (comp_baseChange_comm (hu.lin c) c₁) ?_
    rw [l₁ c]; exact comp_baseChange_comm c₁ (hv.lin c)
  · refine hom_ext_of_baseChange₃ bcH hv.bc hu.bc (Hom.comp ψ (End.h (v.ι c))) (comp_baseChange_comm (hv.lin c) c₂) ?_
    rw [l₂ c]; exact comp_baseChange_comm c₂ (hu.lin c)
  · refine hom_ext_of_baseChange₃ bcH hu.bc hu.bc (n • Hom.id u.X) ?_ (nsmul_id_baseChange_comm bcH hu.bc n)
    rw [← e₁]; exact comp_baseChange_comm c₁ c₂
  · refine hom_ext_of_baseChange₃ bcH hv.bc hv.bc (n • Hom.id v.X) ?_ (nsmul_id_baseChange_comm bcH hv.bc n)
    rw [← e₂]; exact comp_baseChange_comm c₂ c₁

theorem pair_up (bcH : HomBaseChange) {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {v : NaiveModuliObject₃ j T} {v' : NaiveModuliObject₃ j T'} {a b n φ' ψ'}
    (hu : IsLevelBaseChange σ u u' a) (hv : IsLevelBaseChange σ v v' b)
    (h₁ : ∀ Φ' : Hom u'.X v'.X, ∃ Φ : Hom u.X v.X, Hom.m Φ' ≫ b = a ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom u.X v.X, Hom.m Φ' ≫ b = a ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₂ : ∀ Φ' : Hom v'.X u'.X, ∃ Φ : Hom v.X u.X, Hom.m Φ' ≫ a = b ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom v.X u.X, Hom.m Φ' ≫ a = b ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₃ : ∀ Φ' : Hom u'.X u'.X, ∃ Φ : Hom u.X u.X, Hom.m Φ' ≫ a = a ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom u.X u.X, Hom.m Φ' ≫ a = a ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₄ : ∀ Φ' : Hom v'.X v'.X, ∃ Φ : Hom v.X v.X, Hom.m Φ' ≫ b = b ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom v.X v.X, Hom.m Φ' ≫ b = b ≫ Hom.m Φ₂ → Φ₂ = Φ) (h : Pair n u' v' φ' ψ') :
    ∃ φ ψ, Pair n u v φ ψ ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧ Hom.m ψ' ≫ a = b ≫ Hom.m ψ := by
  obtain ⟨l₁, l₂, e₁, e₂⟩ := h
  obtain ⟨φ, c₁, -⟩ := h₁ φ'
  obtain ⟨ψ, c₂, -⟩ := h₂ ψ'
  have uq₁ : ∀ (Φ' : Hom u'.X v'.X) (A B : Hom u.X v.X), Hom.m Φ' ≫ b = a ≫ Hom.m A →
      Hom.m Φ' ≫ b = a ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₁ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₂ : ∀ (Φ' : Hom v'.X u'.X) (A B : Hom v.X u.X), Hom.m Φ' ≫ a = b ≫ Hom.m A →
      Hom.m Φ' ≫ a = b ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₂ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₃ : ∀ (Φ' : Hom u'.X u'.X) (A B : Hom u.X u.X), Hom.m Φ' ≫ a = a ≫ Hom.m A →
      Hom.m Φ' ≫ a = a ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₃ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₄ : ∀ (Φ' : Hom v'.X v'.X) (A B : Hom v.X v.X), Hom.m Φ' ≫ b = b ≫ Hom.m A →
      Hom.m Φ' ≫ b = b ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₄ Φ'
    rw [hΦ A hA, hΦ B hB]
  refine ⟨φ, ψ, ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩, c₁, c₂⟩
  · refine uq₁ (Hom.comp φ' (End.h (u'.ι c))) _ _ (comp_baseChange_comm (hu.lin c) c₁) ?_
    rw [l₁ c]; exact comp_baseChange_comm c₁ (hv.lin c)
  · refine uq₂ (Hom.comp ψ' (End.h (v'.ι c))) _ _ (comp_baseChange_comm (hv.lin c) c₂) ?_
    rw [l₂ c]; exact comp_baseChange_comm c₂ (hu.lin c)
  · refine uq₃ (n • Hom.id u'.X) _ _ ?_ (nsmul_id_baseChange_comm bcH hu.bc n)
    rw [← e₁]; exact comp_baseChange_comm c₁ c₂
  · refine uq₄ (n • Hom.id v'.X) _ _ ?_ (nsmul_id_baseChange_comm bcH hv.bc n)
    rw [← e₂]; exact comp_baseChange_comm c₂ c₁
end MiddleDegreeVanishing.SG.QuasiInversePairBaseChange
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.LevelIsoBaseChangeTransport
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition MiddleDegreeVanishing.HeckeCorrespondence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {T T' T'' : Type} [CommRing T] [CommRing T']
  [CommRing T''] {σ : T →+* T'} {τ : T' →+* T''}

theorem lbc_of_nbc {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {a} (h : IsBaseChangeUpToBundles σ u u' a) : IsLevelBaseChange σ u u' a :=
  ⟨h.1, h.2.1, fun _ _ _ e y z => Obj.pairing_baseChange h.1 _ _ h.2.2.1 e y z, h.2.2.2.1, h.2.2.2.2⟩

theorem naiveBaseChange_of_baseChange {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {a} (h : u.IsNaiveObjectBaseChange₃ σ u' a) : IsBaseChangeUpToBundles σ u u' a :=
  ⟨h.1, h.2.1, Cl.locIso_of_iso _ h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem exists_naiveBaseChange_of_iso {u u' : NaiveModuliObject₃ i T} (h : u.Iso u') : ∃ a, IsBaseChangeUpToBundles (RingHom.id T) u' u a := by
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Hom.m θ, isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h2 b), h3, fun l => ?_, fun s => ?_⟩
  · rw [specMap_ringHom_id₅, Category.id_comp]; exact h4 l
  · rw [specMap_ringHom_id₅, Category.id_comp]; exact h5 s

theorem naiveBaseChange_comp {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {u'' : NaiveModuliObject₃ i T''} {a a'} (h : IsBaseChangeUpToBundles σ u u' a) (h' : IsBaseChangeUpToBundles τ u' u'' a') :
    IsBaseChangeUpToBundles (τ.comp σ) u u'' (a' ≫ a) := by
  obtain ⟨b₁, l₁, p₁, P₁, Q₁⟩ := h
  obtain ⟨b₂, l₂, p₂, P₂, Q₂⟩ := h'
  refine ⟨AbelianSchemeRigidity.IsBC.comp' b₁ b₂, fun b => ?_, ?_, fun l => ?_, fun s => ?_⟩
  · rw [reassoc_of% (l₂ b), l₁, Category.assoc]
  · exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ((ReductionValuativeLifting.pullback_pullback_iso a' a _ rfl u.u.pol_isInvertible).map Iso.symm))
      (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_pb_of_lIso a' (spm τ) b₂.pb.w p₁) p₂)
  · exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ a) (P₂ l)).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (spm τ ≫ ·) (P₁ l)).trans (by rw [DvrValuativeLifting.spec_map_comp, Category.assoc]; rfl)
  · rw [← Category.assoc, Q₂ s, Category.assoc, Q₁ s, ← Category.assoc, ← DvrValuativeLifting.spec_map_comp]

theorem naiveBaseChange_cancel {u : NaiveModuliObject₃ i T} {u₁ u₂ : NaiveModuliObject₃ i T'} {a₁ a₂} (h₁ : IsBaseChangeUpToBundles σ u u₁ a₁) (h₂ : IsBaseChangeUpToBundles σ u u₂ a₂) :
    ∃ a, IsBaseChangeUpToBundles (RingHom.id T') u₂ u₁ a ∧ a ≫ a₂ = a₁ := by
  obtain ⟨a, ha, e⟩ := IsLevelBaseChange.exists_levelBaseChange_comp_eq (lbc_of_nbc h₁) (lbc_of_nbc h₂)
  refine ⟨a, ⟨ha.bc, ha.lin, ?_, ha.P, ha.Q⟩, e⟩
  exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_symmetric (ReductionValuativeLifting.lIso_pb_of_lIso a (spm (RingHom.id T')) ha.bc.pb.w h₂.2.2.1))
    (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso (ReductionValuativeLifting.pullback_pullback_iso a a₂ a₁ e u.u.pol_isInvertible)) h₁.2.2.1)

theorem isIso_of_naiveBaseChange_id {u u' : NaiveModuliObject₃ i T} {a} (h : IsBaseChangeUpToBundles (RingHom.id T) u u' a) : IsIso a := by
  have : IsIso (spm (RingHom.id T)) := by rw [specMap_ringHom_id₅]; infer_instance
  exact h.1.pb.isIso_fst_of_isIso

theorem exists_naiveBaseChange_of_pt_eq (ob : ObjectBaseChangeCompatibility) {R : Type} [CommRing R] (S : Mod i R) (s : R →+* T) (u : NaiveModuliObject₃ i T) (u' : NaiveModuliObject₃ i T')
    (h : S.pt (σ.comp s) u' = spm σ ≫ S.pt s u) : ∃ a, IsBaseChangeUpToBundles σ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' σ).1 i u
  obtain ⟨b, hb⟩ := exists_naiveBaseChange_of_iso ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s σ u v a ha).symm))
  have := naiveBaseChange_comp (naiveBaseChange_of_baseChange ha) hb
  rw [RingHom.id_comp] at this
  exact ⟨_, this⟩

theorem isLevelImageBy_transport₂ (bcH : HomBaseChange) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s} {v v₂ : NaiveModuliObject₃ i Ω}
    {c : v₂.X.A ⟶ v.X.A} (hc : IsBaseChangeUpToBundles (RingHom.id Ω) v v₂ c) {θ : Hom p.X v.X} (hθ : IsLevelImageBy i p v θ) :
    ∃ θ₂ : Hom p.X v₂.X, IsLevelImageBy i p v₂ θ₂ ∧ Hom.m θ₂ ≫ c = Hom.m θ := by
  have := isIso_of_naiveBaseChange_id hc
  obtain ⟨β, hβ⟩ := bcH _ _ (RingHom.id Ω) _ _ v.X v₂.X c v.X v.X (𝟙 _) hc.1 (isBaseChange_refl v.X)
  have hC : Hom.m (β (Hom.id v.X)) = c := by
    have := (hβ (Hom.id v.X)).1
    rwa [Category.comp_id] at this
  have : IsIso (Hom.m (β (Hom.id v.X))) := by rw [hC]; infer_instance
  obtain ⟨C', hC'⟩ := DvrValuativeLifting.hom_inv (β (Hom.id v.X))
  have eC : Hom.m C' = inv c := by
    apply IsIso.eq_inv_of_hom_inv_id
    have := congrArg Hom.m hC'
    rw [Hom.comp_m, hC] at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5⟩ := hθ
  have := h1
  have ec : Hom.m C' ≫ c = 𝟙 _ := by rw [eC, IsIso.inv_hom_id]
  have ec2 : c ≫ Hom.m C' = 𝟙 _ := by rw [eC, IsIso.hom_inv_id]
  refine ⟨Hom.comp C' θ, ⟨?_, fun b => ?_, ?_, fun l => ?_, fun r => ?_⟩, ?_⟩
  · rw [Hom.comp_m, eC]; infer_instance
  · apply Hom.ext'
    simp only [Hom.comp_m]
    have A := congrArg Hom.m (h2 b)
    simp only [Hom.comp_m] at A
    have B := hc.2.1 b
    have B' : Hom.m (End.h (v.ι b)) ≫ Hom.m C' = Hom.m C' ≫ Hom.m (End.h (v₂.ι b)) := by
      rw [← cancel_mono c, Category.assoc, ec, Category.comp_id, Category.assoc, B, reassoc_of% ec]
    rw [← Category.assoc, A, Category.assoc, B', Category.assoc]
  · rw [Hom.comp_m]
    have w₁ : Hom.m C' ≫ v₂.X.f = v.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have w₂ : Hom.m θ ≫ v.X.f = p.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have hM := v.u.pol_isInvertible
    have hM₂ := v₂.u.pol_isInvertible
    obtain ⟨e₁⟩ := ReductionValuativeLifting.pullback_pullback_iso (Hom.m C') c (𝟙 _) ec hM
    have B : LocallyIsomorphicOnBase v.X v.u.pol (pb (Hom.m C') v₂.u.pol) :=
      ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ⟨((Scheme.Modules.pullbackId _).app _).symm ≪≫ e₁.symm⟩)
        (ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m C') (𝟙 _) w₁ hc.2.2.1)
    exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ((ReductionValuativeLifting.pullback_pullback_iso (Hom.m θ) (Hom.m C') _ rfl hM₂).map Iso.symm))
      (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_symmetric (ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m θ) (𝟙 _) w₂ B)) h3)
  · have h := hc.2.2.2.1 l
    rw [specMap_ringHom_id₅, Category.id_comp] at h
    have X := (congrArg (· ≫ Hom.m C') h).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ec2).trans (Category.comp_id _)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m C') (h4 l)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) X)))
  · have h := hc.2.2.2.2 r
    rw [specMap_ringHom_id₅, Category.id_comp] at h
    have X := (congrArg (· ≫ Hom.m C') h).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ec2).trans (Category.comp_id _)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m C') (h5 r)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) X)))
  · rw [Hom.comp_m, Category.assoc, ec, Category.comp_id]

theorem omega_tr (bcH : HomBaseChange) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint₃ D s} {v v₂ : NaiveModuliObject₃ i Ω}
    {v' v₂' : NaiveModuliObject₃ j Ω} {c : v₂.X.A ⟶ v.X.A} {c' : v₂'.X.A ⟶ v'.X.A} (hc : IsBaseChangeUpToBundles (RingHom.id Ω) v v₂ c)
    (hc' : IsBaseChangeUpToBundles (RingHom.id Ω) v' v₂' c') {φΩ : Hom v.X v'.X} {φ₂ : Hom v₂.X v₂'.X}
    (e : Hom.m φ₂ ≫ c' = c ≫ Hom.m φΩ) {θ : Hom p.X v.X} {θ' : Hom p'.X v'.X} (hθ : IsLevelImageBy i p v θ)
    (hθ' : IsLevelImageBy j p' v' θ') (δ : D.G) (m : ℕ)
    (hid : ∀ (θ₂ : Hom p.X v₂.X) (θ₂' : Hom p'.X v₂'.X), IsLevelImageBy i p v₂ θ₂ → IsLevelImageBy j p' v₂' θ₂' →
      ∀ y, Hom.app φ₂ _ (Hom.app θ₂ _ (p.μ.η (δ • y))) = Hom.app θ₂' _ (p'.μ.η (m • y))) (y : D.V) :
    Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y)) := by
  obtain ⟨θ₂, h₂, e₂⟩ := isLevelImageBy_transport₂ bcH hc hθ
  obtain ⟨θ₂', h₂', e₂'⟩ := isLevelImageBy_transport₂ bcH hc' hθ'
  have h := congrArg (fun z => z.1 ≫ c') (hid θ₂ θ₂' h₂ h₂' y)
  simp only [Hom.app_val, Category.assoc] at h
  rw [e, e₂', reassoc_of% e₂] at h
  exact Subtype.ext (by simpa only [Hom.app_val, Category.assoc] using h)
end MiddleDegreeVanishing.SG.LevelIsoBaseChangeTransport
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition MiddleDegreeVanishing.HeckeCorrespondence QuasiInversePairBaseChange LevelIsoBaseChangeTransport DvrValuativeLifting
theorem isogenyExtension_of_homSpread (ob : ObjectBaseChangeCompatibility) (bcH : HomBaseChange) (hs : HomSpread) : IsogExtU := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hN hM sm sm' h₁ h₂
  obtain ⟨m, n, hm, hn, hmn, hun, HN⟩ := hN
  refine ⟨m, n, hm, hn, hmn, hun, ?_⟩
  intro T _ x s u u' U hU htop hx hx'
  obtain ⟨hs₀, o, o', hcK, mu, mu', g, g', hp, -⟩ := hd
  have := S'.cl
  have := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj S'.qp).1
  have : LocallyOfFiniteType S'.f := inferInstance
  have : IsLocallyNoetherian S'.X := LocallyOfFiniteType.isLocallyNoetherian S'.f
  have : IsNoetherianRing Γ(S'.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨sC, hsC⟩ := _root_.UnitaryShimuraModels.Hf.exists_ringHom_spm_eq (hU.fromSpec ≫ S'.f)
  have smC : Smooth (spm sC) := by rw [hsC]; infer_instance
  obtain ⟨uC, huC⟩ := S'.pt_surj sC (hU.fromSpec ≫ S'.c) (by rw [Category.assoc]; exact hsC.symm)
  obtain ⟨vC, hvC⟩ := S.pt_surj sC (hU.fromSpec ≫ a ≫ S.c) (by
    rw [hsC, ← h₁]; simp only [Sh.f, Category.assoc])
  have hr : Set.range x ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact htop (show p ∈ (⊤ : (Sp T).Opens) from trivial)
  obtain ⟨ρ, hρ⟩ := _root_.UnitaryShimuraModels.Hf.exists_ringHom_spm_eq (IsOpenImmersion.lift hU.fromSpec x hr)
  have ex : spm ρ ≫ hU.fromSpec = x := by rw [hρ, IsOpenImmersion.lift_fac]
  have hsr : s = ρ.comp sC := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by
    rw [DvrValuativeLifting.spec_map_comp, hsC, ← Category.assoc, ex, Sh.f, ← Category.assoc, hx, S'.pt_over])
  subst hsr
  have p1 : S'.pt (ρ.comp sC) u = spm ρ ≫ S'.pt sC uC := by rw [huC, ← hx, ← ex, Category.assoc]
  have p2 : S.pt (ρ.comp sC) u' = spm ρ ≫ S.pt sC vC := by rw [hvC, ← hx', ← ex, Category.assoc]
  obtain ⟨a₁, ha₁⟩ := exists_naiveBaseChange_of_pt_eq ob S'.toMod sC uC u p1
  obtain ⟨b₁, hb₁⟩ := exists_naiveBaseChange_of_pt_eq ob S.toMod sC vC u' p2
  let CK := Localization ((nonZeroDivisors R).map sC)
  let lam : Γ(S'.X, U) →+* CK := algebraMap _ CK
  have hunit : ∀ y : nonZeroDivisors R, IsUnit ((lam.comp sC) y) := fun y =>
    IsLocalization.map_units CK (⟨sC y, Submonoid.mem_map_of_mem sC y.2⟩ : (nonZeroDivisors R).map sC)
  let sK : K →+* CK := IsLocalization.lift (M := nonZeroDivisors R) hunit
  have hsK : sK.comp (algebraMap R K) = lam.comp sC := IsLocalization.lift_comp hunit
  have hw : (spm lam ≫ hU.fromSpec) ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
    rw [Category.assoc, ← hsC, ← DvrValuativeLifting.spec_map_comp, ← DvrValuativeLifting.spec_map_comp, hsK]
  let xK : Sp CK ⟶ S'K.X := g'.1.lift (spm lam ≫ hU.fromSpec) (spm sK) hw
  have hxK1 : xK ≫ j' = spm lam ≫ hU.fromSpec := g'.1.lift_fst _ _ _
  have hxK2 : xK ≫ S'K.f = spm sK := g'.1.lift_snd _ _ _
  have : IsAffineHom j' := MorphismProperty.of_isPullback g'.1.flip inferInstance
  have hUK : IsAffineOpen (j' ⁻¹ᵁ U) := hU.preimage j'
  have htopK : ⊤ ≤ xK ⁻¹ᵁ (j' ⁻¹ᵁ U) := fun p _ => by
    show j' (xK p) ∈ U
    rw [← Scheme.Hom.comp_apply, hxK1, Scheme.Hom.comp_apply]
    exact hU.range_fromSpec.subset ⟨_, rfl⟩
  obtain ⟨uK, gK, hgK⟩ := (ob k D Γ(S'.X, U) CK lam).1 i' uC
  obtain ⟨vK, gK', hgK'⟩ := (ob k D Γ(S'.X, U) CK lam).1 i vC
  have q1 : xK ≫ S'K.c = S'K.pt sK uK := by
    obtain ⟨w, hw'⟩ := S'K.pt_surj sK (xK ≫ S'K.c) (by rw [Category.assoc]; exact hxK2)
    have e1 : S'.pt (sK.comp (algebraMap R K)) w = S'.pt (sK.comp (algebraMap R K)) uK := by
      rw [← g'.2.2, hw', Category.assoc, ← g'.2.1, ← Category.assoc, hxK1, hsK, S'.pt_bc sC lam uC uK gK hgK, huC,
        Category.assoc]
    rw [← hw']
    exact (S'K.pt_iff sK w uK).2 ((S'.pt_iff _ w uK).1 e1)
  have q2 : xK ≫ aK ≫ SK.c = SK.pt sK vK := by
    obtain ⟨w, hw'⟩ := SK.pt_surj sK (xK ≫ aK ≫ SK.c) (by
      have := hp.1
      rw [Category.assoc, Category.assoc]
      show xK ≫ aK ≫ SK.f = _
      rw [this]; exact hxK2)
    have e1 : S.pt (sK.comp (algebraMap R K)) w = S.pt (sK.comp (algebraMap R K)) vK := by
      have a1 : S.pt (sK.comp (algebraMap R K)) w = (xK ≫ aK ≫ SK.c) ≫ jM := by rw [← g.2.2, hw']
      have a2 : (xK ≫ aK ≫ SK.c) ≫ jM = spm lam ≫ hU.fromSpec ≫ a ≫ S.c := by
        simp only [Category.assoc]; rw [← g.2.1, ← reassoc_of% h₂, reassoc_of% hxK1]
      have a3 : S.pt (sK.comp (algebraMap R K)) vK = spm lam ≫ hU.fromSpec ≫ a ≫ S.c := by
        rw [hsK, S.pt_bc sC lam vC vK gK' hgK', hvC]
      exact a1.trans (a2.trans a3.symm)
    rw [← hw']
    exact (SK.pt_iff sK w vK).2 ((S.pt_iff _ w vK).1 e1)
  obtain ⟨φK, ψK, l1, l2, c1, c2, Hω⟩ := HN CK xK sK uK vK (j' ⁻¹ᵁ U) hUK htopK q1 q2
  have pK : Pair n uK vK φK ψK := ⟨l1, l2, c1, c2⟩
  have HS := hs R Γ(S'.X, U) sC smC
  obtain ⟨φC, ψC, pC, cφ, cψ⟩ := pair_up bcH (IsLevelBaseChange.isLevelBaseChange_of_baseChange hgK) (IsLevelBaseChange.isLevelBaseChange_of_baseChange hgK')
    (HS _ _ _ _ _ _ _ _ hgK.1 hgK'.1) (HS _ _ _ _ _ _ _ _ hgK'.1 hgK.1) (HS _ _ _ _ _ _ _ _ hgK.1 hgK.1)
    (HS _ _ _ _ _ _ _ _ hgK'.1 hgK'.1) pK
  obtain ⟨φ, ψ, pT, dφ, dψ⟩ := pair_down bcH (lbc_of_nbc ha₁) (lbc_of_nbc hb₁) pC
  refine ⟨φ, ψ, pT.1, pT.2.1, pT.2.2.1, pT.2.2.2, ?_⟩
  intro Ω _ _ _ σ v v' gg gg' φΩ p p' θ θ' hinj hb hb' hc hr' hL hL' y
  have hu2 : ∀ y : (nonZeroDivisors R).map sC, IsUnit ((σ.comp ρ) y) := by
    rintro ⟨_, r, hmem, rfl⟩
    have : (σ.comp (ρ.comp sC)) r ≠ 0 := fun h => nonZeroDivisors.ne_zero hmem (hinj (h.trans (map_zero _).symm))
    exact isUnit_iff_ne_zero.2 this
  let σ' : CK →+* Ω := IsLocalization.lift (M := (nonZeroDivisors R).map sC) hu2
  have hσ' : σ'.comp lam = σ.comp ρ := IsLocalization.lift_comp hu2
  obtain ⟨v₂, g₂, hg₂⟩ := (ob k D CK Ω σ').1 i' uK
  obtain ⟨v₂', g₂', hg₂'⟩ := (ob k D CK Ω σ').1 i vK
  have L1 : IsBaseChangeUpToBundles (σ.comp ρ) uC v (gg ≫ a₁) := naiveBaseChange_comp ha₁ (naiveBaseChange_of_baseChange hb)
  have L2 : IsBaseChangeUpToBundles (σ.comp ρ) uC v₂ (g₂ ≫ gK) := hσ' ▸ naiveBaseChange_comp (naiveBaseChange_of_baseChange hgK) (naiveBaseChange_of_baseChange hg₂)
  have L1' : IsBaseChangeUpToBundles (σ.comp ρ) vC v' (gg' ≫ b₁) := naiveBaseChange_comp hb₁ (naiveBaseChange_of_baseChange hb')
  have L2' : IsBaseChangeUpToBundles (σ.comp ρ) vC v₂' (g₂' ≫ gK') := hσ' ▸ naiveBaseChange_comp (naiveBaseChange_of_baseChange hgK') (naiveBaseChange_of_baseChange hg₂')
  obtain ⟨c₁, hc₁, ec₁⟩ := naiveBaseChange_cancel L2 L1
  obtain ⟨c₂, hc₂, ec₂⟩ := naiveBaseChange_cancel L2' L1'
  obtain ⟨β, hβ⟩ := bcH _ _ σ' _ _ uK.X v₂.X g₂ vK.X v₂'.X g₂' hg₂.1 hg₂'.1
  have hφ₂ := (hβ φK).1
  have w₁ : c₁ ≫ v.X.f = v₂.X.f := by
    have := hc₁.1.pb.w
    rwa [specMap_ringHom_id₅, Category.comp_id] at this
  have w₂ : c₂ ≫ v'.X.f = v₂'.X.f := by
    have := hc₂.1.pb.w
    rwa [specMap_ringHom_id₅, Category.comp_id] at this
  have e : Hom.m (β φK) ≫ c₂ = c₁ ≫ Hom.m φΩ := by
    refine L1'.1.pb.hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [ec₂, reassoc_of% hφ₂, cφ, reassoc_of% hc, dφ, reassoc_of% ec₁]
    · rw [Category.assoc, Category.assoc, w₂, Hom.over, Hom.over, w₁]
  have key : ∀ (f : 𝓞 k →+* Ω) (_ : f = (σ'.comp sK).comp ((algebraMap R K).comp s₀)) (q q' : InfiniteLevelPoint₃ D f)
      (t : Hom q.X v₂.X) (t' : Hom q'.X v₂'.X), Rel δ q q' → IsLevelImageBy i' q v₂ t → IsLevelImageBy i q' v₂' t' →
      ∀ y, Hom.app (β φK) _ (Hom.app t _ (q.μ.η (δ • y))) = Hom.app t' _ (q'.μ.η (m • y)) := by
    intro f hf
    subst hf
    intro q q' t t' h1 h2 h3 y
    exact Hω Ω σ' v₂ v₂' g₂ g₂' (β φK) q q' t t' (σ'.comp sK).injective hg₂ hg₂' hφ₂ h1 h2 h3 y
  have hf : (σ.comp (ρ.comp sC)).comp s₀ = (σ'.comp sK).comp ((algebraMap R K).comp s₀) := by
    have : (σ'.comp sK).comp (algebraMap R K) = σ.comp (ρ.comp sC) := by
      rw [RingHom.comp_assoc, hsK, ← RingHom.comp_assoc, hσ', RingHom.comp_assoc]
    rw [← this, RingHom.comp_assoc]
  exact omega_tr bcH hc₁ hc₂ e hL hL' δ m (fun t t' h2 h3 y => key _ hf p p' t t' hr' h2 h3 y) y
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace UnitOfPrimes
theorem unit_of_primes (R : Type) [CommRing R] {B N : ℕ} (hB : IsUnit (B : R)) (hN : 0 < N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ B) : IsUnit (N : R) := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime p hp => exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (h p hp dvd_rfl)) hB
  | mul a b ha hb =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_right hN
    have hb0 : 0 < b := Nat.pos_of_mul_pos_left hN
    rw [Nat.cast_mul]
    exact (ha ha0 fun p hp hd => h p hp (hd.mul_right b)).mul (hb hb0 fun p hp hd => h p hp (hd.mul_left a))
end UnitOfPrimes
theorem isogenyExtension_over_ring_of_homSpread (ip : IsogPtsN) (ob : ObjectBaseChangeCompatibility) (bcH : HomBaseChange) (hs : HomSpread) : IsogExtR := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂
  obtain ⟨M, hM0, hMu, hMδ⟩ := id hM
  obtain ⟨hs₀, o, o', hcK, mu, mu', g, g', hp, -⟩ := id hd
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap inj
  have hK : Function.Injective ((algebraMap R K).comp s₀) := inj.comp hs₀
  have hk : IsHeckeMap₃ S'K SK δ aK :=
    ⟨hp.1, fun Ω _ _ _ s p p' u u' x h1 h2 h3 h4 => hp.2 Ω s p p' u u' x s.injective h1 h2 h3 h4⟩
  obtain ⟨N, m, hN, hm, hpr, hmN, HN⟩ := ip k D i i' δ K _ SK S'K aK hK hcK hk M hM0 hMδ
  have hB : IsUnit ((M * (i.n * i.m) * (i'.n * i'.m) : ℕ) : R) := by
    push_cast
    exact (hMu.mul (o.1.mul mu)).mul (o'.1.mul mu')
  have hNu := UnitOfPrimes.unit_of_primes R hB hN hpr
  exact isogenyExtension_of_homSpread ob bcH hs k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd
    ⟨m, N ^ 2, hm, pow_pos hN 2, hmN, by push_cast; exact hNu.pow 2, HN⟩ hM sm sm' h₁ h₂
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Hf _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.SG.DvrValuativeLifting
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem heckeClosure_valuative_of_henselian (se : ShEx) (ob : ObjectBaseChangeCompatibility) (gi : GoodIso) {i i' : Lev D} {δ : D.G} {R : Type} [CommRing R]
    [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {s₀ : 𝓞 k →+* R}
    {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)}
    {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄}
    {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z} (hd : HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK)
    (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j') (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [HenselianLocalRing T] [Field L] [CharZero L]
    [Algebra T L] [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T) (hx : x ≫ S'.f = spm s)
    (hs : Function.Injective s) (hz : z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f := by
  obtain ⟨hs₀, hi, hi', -, -, -, ⟨-, hc, hp⟩, ⟨-, hc', hp'⟩, ⟨ha, -⟩, ⟨m, n, -, hn, -, -, H⟩⟩ := hd
  have hinj : Function.Injective ((algebraMap T L).comp s) := (IsFractionRing.injective T L).comp hs
  let sL : K →+* L := IsFractionRing.lift hinj
  have hsL : sL.comp (algebraMap R K) = (algebraMap T L).comp s :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  haveI : CharZero T := ⟨fun a b h => Nat.cast_injective (R := L) (by simpa using congrArg (algebraMap T L) h)⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hw : z ≫ c ≫ pullback.fst S'.f S.f ≫ S'.f = spm sL ≫ spm (algebraMap R K) := by
    rw [← spec_map_comp, hsL, spec_map_comp, ← hx, ← Category.assoc (spm _), ← hz]; simp only [Category.assoc]
  let zK : Sp L ⟶ S'K.X := hZ.lift z (spm sL) hw
  have z1 : zK ≫ jZ = z := hZ.lift_fst _ _ _
  have z2 : zK ≫ S'K.f = spm sL := hZ.lift_snd _ _ _
  obtain ⟨u, hu⟩ := S'K.pt_surj sL (zK ≫ S'K.c) (by rw [Category.assoc]; exact z2)
  obtain ⟨v, hv⟩ := SK.pt_surj sL (zK ≫ aK ≫ SK.c) (by
    have : aK ≫ SK.c ≫ SK.π = S'K.f := ha
    simp only [Category.assoc]; rw [this]; exact z2)
  obtain ⟨T₀, _, w₀, _, h₀, -⟩ := ex_aff (zK (closedPoint L)) ⊤ trivial
  obtain ⟨Φ, Ψ, -, -, hΨ, -, -⟩ := H L zK sL u v w₀.opensRange (isAffineOpen_opensRange w₀)
    (fun p _ => by rw [Subsingleton.elim p (closedPoint L)]; exact h₀) hu.symm hv.symm
  obtain ⟨uO, huO⟩ := S'.pt_surj s (x ≫ S'.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨uL, gu, hgu⟩ := (ob k D T L (algebraMap T L)).1 i' uO
  have hpt : S'.pt ((algebraMap T L).comp s) uL = S'.pt ((algebraMap T L).comp s) u := by
    rw [S'.pt_bc s _ uO uL gu hgu, huO, ← hsL, ← hp' L sL u, hu, Category.assoc, ← hc', ← Category.assoc zK, ← e1,
      ← Category.assoc zK, z1, hz, Category.assoc]
  obtain ⟨θ, hθi, -⟩ := (S'.pt_iff _ uL u).1 hpt
  obtain ⟨θ', hθ'⟩ := hom_inv θ
  have hq : Hom.comp (Hom.comp θ' Ψ) (Hom.comp Φ θ) = n • Hom.id _ := by
    refine isQuasiInverse_iff.1 fun Z t x => ?_
    simp only [Hom.comp_app]
    rw [← Hom.comp_app Ψ Φ, hΨ, app_nsmul_id, map_nsmul, ← Hom.comp_app, hθ', app_one]
  obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff ((zK ≫ aK) (closedPoint L)) ⊤ trivial
  have hsK : Function.Injective ((algebraMap R K).comp s₀) := (IsFractionRing.injective R K).comp hs₀
  have hk := ((se k D i K _ hsK (MiddleDegreeVanishing.SG.Hk.ok hsK i)).2 SK).2 L sL v (zK ≫ aK) w₁.opensRange
    (isAffineOpen_opensRange w₁) (fun p _ => by rw [Subsingleton.elim p (closedPoint L)]; exact h₁)
    (by rw [Category.assoc]; exact hv.symm)
  have un : ∀ n : ℕ, IsUnit (n : R) → IsUnit (n : T) := fun n h => by simpa using h.map s
  obtain ⟨O', K', _, _, _, _, _, _, φO, _, χ, v', vK, g₁, g₂, hcm, hv1, hv2⟩ :=
    gi k D i' i T L uO uL gu v (Hom.comp Φ θ) (Hom.comp θ' Ψ) n hgu hn hq (un _ hi.1) (un _ hi.2.1) hk.2
  have e3 : (z ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt (sL.comp (algebraMap R K)) v := by
    rw [← hp L sL v, hv, ← z1]
    simp only [Category.assoc]
    rw [reassoc_of% e2, hc]
  have gen : spm (algebraMap O' K') ≫ S.pt (φO.comp s) v' = (spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c := by
    have hring : (algebraMap O' K').comp (φO.comp s) = χ.comp ((algebraMap T L).comp s) := by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hcm]
    rw [Category.assoc, e3, ← S.pt_bc _ χ v vK g₁ hv1, ← S.pt_bc _ _ v' vK g₂ hv2, hsL, hring]
  have := S.cl
  obtain ⟨y, hy⟩ := lift_closed S.c (S.pt (φO.comp s) v') (spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f) gen.symm
  exact ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO,
    inferInstance, χ, y, hcm, by rw [← cancel_mono S.c, Category.assoc, hy, gen]⟩

theorem frac_ext (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] :
    ∃ (T₂ K₂ : Type) (_ : CommRing T₂) (_ : IsDomain T₂) (_ : IsDiscreteValuationRing T₂) (_ : HenselianLocalRing T₂)
      (_ : Field K₂) (_ : Algebra T₂ K₂) (_ : IsFractionRing T₂ K₂) (_ : CharZero K₂) (ι : T →+* T₂) (_ : IsLocalHom ι)
      (χ₀ : L →+* K₂), Function.Injective ι ∧ χ₀.comp (algebraMap T L) = (algebraMap T₂ K₂).comp ι := by
  obtain ⟨T₂, _, _, _, _, ι, hl, hi⟩ := MiddleDegreeVanishing.HeckeCorrespondence.hensExt T
  have inj₂ : Function.Injective ((algebraMap T₂ (FractionRing T₂)).comp ι) :=
    (IsFractionRing.injective T₂ (FractionRing T₂)).comp hi
  have hχ₀ : (IsFractionRing.lift inj₂ : L →+* FractionRing T₂).comp (algebraMap T L) =
      (algebraMap T₂ (FractionRing T₂)).comp ι := IsLocalization.lift_comp _
  exact ⟨T₂, FractionRing T₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, charZero_of_injective_ringHom (IsFractionRing.lift inj₂ : L →+* FractionRing T₂).injective, ι, hl,
    IsFractionRing.lift inj₂, hi, hχ₀⟩

theorem valuative_criterion_hecke_closure (se : ShEx) (ob : ObjectBaseChangeCompatibility) (gi : GoodIso) {i i' : Lev D} {δ : D.G} {R : Type} [CommRing R]
    [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {s₀ : 𝓞 k →+* R}
    {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)}
    {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄}
    {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z} (hd : HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK)
    (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j') (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T) (hx : x ≫ S'.f = spm s)
    (hs : Function.Injective s) (hz : z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f := by
  obtain ⟨T₂, K₂, _, _, _, _, _, _, _, _, ι, hl, χ₀, hi, hχ₀⟩ := frac_ext T L
  obtain ⟨O', K', _, _, _, _, _, _, φ, _, χ, y, h1, h2⟩ := heckeClosure_valuative_of_henselian se ob gi hd e1 e2 hZ T₂ K₂ (spm ι ≫ x) (spm χ₀ ≫ z)
    (ι.comp s) (by rw [Category.assoc, hx, spec_map_comp]) (hi.comp hs) (by
      rw [Category.assoc, hz, ← Category.assoc, ← spec_map_comp, hχ₀, spec_map_comp, Category.assoc])
  haveI : IsLocalHom (φ.comp ι) := RingHom.isLocalHom_comp φ ι
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ.comp ι,
    inferInstance, χ.comp χ₀, y, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hχ₀, ← RingHom.comp_assoc, h1, RingHom.comp_assoc]
  · rw [h2, spec_map_comp]; simp only [Category.assoc]

end MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem chart {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R) [IsReduced X]
    (hg : ∀ x : X, ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥) {T : Type} [CommRing T] [IsNoetherianRing T]
    (w : Sp T ⟶ X) [IsOpenImmersion w] :
    ∃ (ι : Type) (_ : Finite ι) (Ω : ι → Type) (_ : ∀ c, Field (Ω c)) (_ : ∀ c, IsAlgClosed (Ω c))
      (φ : ∀ c, T →+* Ω c) (s : ∀ c, R →+* Ω c), (∀ t, (∀ c, φ c t = 0) → t = 0) ∧
      (∀ c, spm (φ c) ≫ w ≫ f = spm (s c) ∧ Function.Injective (s c)) ∧
      ∀ p : Sp T, ∃ c, (spm (φ c)) (closedPoint (Ω c)) ⤳ p := by
  have hred : _root_.IsReduced T := by
    haveI := isReduced_of_isOpenImmersion w
    exact (affine_isReduced_iff (.of T)).1 ‹_›
  let ι := {p : PrimeSpectrum T // p.asIdeal ∈ minimalPrimes T}
  haveI : Finite ι := by
    haveI := (minimalPrimes.finite_of_isNoetherianRing T).to_subtype
    exact Finite.of_injective (β := minimalPrimes T) (fun p => ⟨p.1.asIdeal, p.2⟩) fun a b e =>
      Subtype.ext (PrimeSpectrum.ext (congrArg (fun q : minimalPrimes T => q.1) e))
  let pt : ι → Sp T := fun c => c.1
  let Ω : ι → Type := fun c => AlgebraicClosure ((Sp T).residueField (pt c))
  choose v hv using fun c : ι => ex_geom (pt c)
  choose φ hφ using fun c : ι => exists_ringHom_spm_eq (v c)
  choose s hs using fun c : ι => exists_ringHom_spm_eq (spm (φ c) ≫ w ≫ f)
  have hp : ∀ c : ι, (spm (φ c)) (closedPoint (Ω c)) = pt c := fun c => by rw [hφ]; exact hv c _
  have hker : ∀ (c : ι) (t : T), φ c t = 0 → t ∈ c.1.asIdeal := fun c t ht => by
    have h := hp c
    have : t ∈ ((spm (φ c)) (closedPoint (Ω c))).asIdeal := by
      simp only [Spec.map_apply]
      show φ c t ∈ maximalIdeal (Ω c)
      rw [ht]; exact Ideal.zero_mem _
    rwa [h] at this
  refine ⟨ι, inferInstance, Ω, inferInstance, inferInstance, φ, s, fun t ht => ?_, fun c => ⟨(hs c).symm, ?_⟩, fun p => ?_⟩
  · have : t ∈ nilradical T := by
      show t ∈ (⊥ : Ideal T).radical
      rw [← Ideal.sInf_minimalPrimes]
      exact Ideal.mem_sInf.2 fun {I} hI => hker ⟨⟨I, hI.1.1⟩, hI⟩ t (ht _)
    exact hred.eq_zero _ this
  · obtain ⟨y, hy, hb⟩ := hg (w (pt c))
    obtain ⟨p', rfl⟩ : y ∈ Set.range w :=
      hy.mem_open w.isOpenEmbedding.isOpen_range ⟨pt c, rfl⟩
    have h1 : p' ⤳ pt c := (w.isOpenEmbedding.isInducing.specializes_iff).1 hy
    have h2 : (show PrimeSpectrum T from p').asIdeal ≤ c.1.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).2 h1
    have h3 : p' = pt c := PrimeSpectrum.ext (le_antisymm h2 (c.2.2 ⟨(show PrimeSpectrum T from p').2, bot_le⟩ h2))
    subst h3
    have h4 : (spm (s c)) (closedPoint (Ω c)) = f.base (w (pt c)) := by
      rw [hs c, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp c]
    have h5 : (show PrimeSpectrum R from (spm (s c)) (closedPoint (Ω c))).asIdeal = ⊥ := by rw [h4]; exact hb
    refine (injective_iff_map_eq_zero (s c)).2 fun a ha => ?_
    have : a ∈ ((spm (s c)) (closedPoint (Ω c))).asIdeal := by
      simp only [Spec.map_apply]
      show s c a ∈ maximalIdeal (Ω c)
      rw [ha]; exact Ideal.zero_mem _
    rw [h5] at this
    exact this
  · obtain ⟨I, hI, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := p.asIdeal) bot_le
    refine ⟨⟨⟨I, hI.1.1⟩, hI⟩, ?_⟩
    rw [hp]
    exact (PrimeSpectrum.le_iff_specializes _ _).1 hle

end MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf (ex_aff noeth_of)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem adm_q {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {u : NaiveModuliObject₃ (i.full M hM) Ω} (h : u.Adm s) (c : Fin (2 * D.g) → ℤ) :
    M • ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c = 0 ∧
      (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c = 0 → ∀ l, (M : ℤ) ∣ c l) := by
  obtain ⟨-, μ, -, h2⟩ := h
  have e := eta_Qc u μ.η h2 c
  have hy : M • yv D M c = ∑ l, c l • D.e l := by
    simp only [yv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm, nsmul_inv M hM]
  let g := Pt.res u.X (spm (algebraMap Ω Ω)) (Category.comp_id _)
  have e0 : ∀ z : u.X.Pt (𝟙 _), (g z).1 = z.1 := fun z => by
    show spm _ ≫ z.1 = z.1
    rw [specMap_algebraMap_eq_id, Category.id_comp]
  have hres : g (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c) = μ.η (yv D M c) :=
    Subtype.ext ((e0 _).trans e.symm)
  have gi : ∀ a b : u.X.Pt (𝟙 _), g a = g b → a = b := fun a b h =>
    Subtype.ext ((e0 a).symm.trans ((congrArg Subtype.val h).trans (e0 b)))
  refine ⟨gi _ _ ?_, fun hq => ?_⟩
  · rw [map_nsmul, hres, ← map_nsmul, map_zero, hy]
    exact (μ.ker _).2 (sum_mem fun l _ => zsmul_mem (D.e_mem l) _)
  · have : yv D M c ∈ D.Λ := (μ.ker _).1 (by rw [← hres, hq, map_zero])
    exact D.e_ind M c _ this hy.symm

variable {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'}

theorem push_levelPoint_eq_res {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {a} (h : IsLevelBaseChange σ u u' a) (q c) :
    Obj.pu h.bc (𝟙 _) (spm σ) (Category.id_comp _) (ExtraTorsionCombination₂ q u' c) = Pt.res u.X (spm σ) (Category.comp_id _) (ExtraTorsionCombination₂ q u c) :=
  Subtype.ext (h.extraTorsionCombination_comp₂ q c)

theorem nsmul_up {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {a} (h : IsLevelBaseChange σ u u' a) (q c) (n : ℕ)
    (hz : n • ExtraTorsionCombination₂ q u' c = 0) : spm σ ≫ (n • ExtraTorsionCombination₂ q u c).1 = spm σ ≫ (0 : u.X.Pt (𝟙 _)).1 :=
  congrArg Subtype.val (show Pt.res u.X (spm σ) (Category.comp_id _) (n • ExtraTorsionCombination₂ q u c) =
    Pt.res u.X (spm σ) (Category.comp_id _) 0 by
      rw [map_nsmul, ← push_levelPoint_eq_res h, ← map_nsmul, hz, map_zero, map_zero])

theorem nsmul_down {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {a} (h : IsLevelBaseChange σ u u' a) (q c) (n : ℕ)
    (hz : n • ExtraTorsionCombination₂ q u c = 0) : n • ExtraTorsionCombination₂ q u' c = 0 :=
  Obj.pushforwardPoint_injective h.bc (𝟙 _) (spm σ) (Category.id_comp _) (by
    rw [map_nsmul, push_levelPoint_eq_res h, ← map_nsmul, hz, map_zero, map_zero])

theorem zero_down {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {a} (h : IsLevelBaseChange σ u u' a) (q c)
    (hz : spm σ ≫ (ExtraTorsionCombination₂ q u c).1 = spm σ ≫ (0 : u.X.Pt (𝟙 _)).1) : ExtraTorsionCombination₂ q u' c = 0 :=
  sec_uniq h.bc ((h.extraTorsionCombination_comp₂ q c).trans hz) (sec_zero h.bc)

theorem tors_span (ob : ObjectBaseChangeCompatibility) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (S : Sh (i.full M hM) s₀) (hMu : IsUnit (M : R)) {F : Type} [Field F] [IsAlgClosed F]
    (s : R →+* F) (u : NaiveModuliObject₃ (i.full M hM) F) (x : Sp F ⟶ S.X) (h : x ≫ S.c = S.pt s u) (y : u.X.P F)
    (hy : M • y = 0) : ∃ c, y.1 = (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  have := S.red
  have : Flat S.f := S.flat
  have dn := ((cl R (FractionRing R)).2 S.X _ S.f _ _
    (IsPullback.of_hasPullback S.f (spm (algebraMap R (FractionRing R))))).2.1
  have : LocallyOfFiniteType S.f := by
    obtain ⟨h1, -⟩ := MiddleDegreeVanishing.SG.Hk.locallyOfFiniteType_and_isSeparated_of_qProj S.qp
    have := S.cl
    infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  obtain ⟨T, _, w, _, hw, -⟩ := ex_aff (x (closedPoint F)) ⊤ trivial
  haveI := noeth_of w
  have hr : Set.range x ⊆ Set.range w := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (closedPoint F)]; exact hw
  obtain ⟨τ, hτ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w x hr)
  have hx : spm τ ≫ w = x := by rw [hτ]; exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨s₁, hs₁⟩ := exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨u₀, hu₀⟩ := S.pt_surj s₁ (w ≫ S.c) (by rw [Category.assoc]; exact hs₁.symm)
  have hτs : τ.comp s₁ = s := specMap_injective₇ (by
    rw [DvrValuativeLifting.spec_map_comp, hs₁, ← S.pt_over s u, ← h, ← hx]; simp only [Category.assoc])
  subst hτs
  obtain ⟨a, ha⟩ := IsLevelBaseChange.of_pt ob S.toMod s₁ u₀ u (by rw [hu₀, ← h, ← hx, Category.assoc])
  obtain ⟨ι, _, Ω, _, _, φ, sc, hφ, hsc, hgen⟩ := chart S.f dn w
  have hcomp : ∀ c, sc c = (φ c).comp s₁ := fun c => specMap_injective₇ (by
    rw [DvrValuativeLifting.spec_map_comp, hs₁]; exact (hsc c).1.symm)
  have hz0 : ∀ c, CharZero (Ω c) := fun c => charZero_of_injective_ringHom (hsc c).2
  choose uc ac hbc using fun c => (ob k D T (Ω c) (φ c)).1 _ u₀
  have hA : ∀ c, (uc c).Adm ((sc c).comp s₀) := fun c => (S.adm (sc c) (uc c) (hsc c).2).1
    ⟨spm (φ c) ≫ w, by
      rw [Category.assoc, ← hu₀, hcomp c, S.pt_bc s₁ (φ c) u₀ (uc c) (ac c) (hbc c)]⟩
  have hMT : IsUnit (M : T) := by simpa using hMu.map s₁
  have hT : ∀ c₀, M • ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀ = 0 := fun c₀ =>
    sec_up Ω φ hφ fun d => nsmul_up (.isLevelBaseChange_of_baseChange (hbc d)) _ c₀ M (adm_q (hA d) c₀).1
  have hdown : ∀ c₀, M • ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c₀ = 0 := fun c₀ =>
    nsmul_down ha _ c₀ M (hT c₀)
  have hzero : ∀ c₀, ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c₀ = 0 → ∀ l, (M : ℤ) ∣ c₀ l := fun c₀ hz => by
    obtain ⟨O, hO⟩ := tors_open u₀.X M hM hMT (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀) (hT c₀)
    have h1 : spm τ ≫ (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀).1 = spm τ ≫ (0 : u₀.X.Pt (𝟙 _)).1 := by
      rw [← ha.extraTorsionCombination_comp₂, hz]; exact sec_zero ha.bc
    have h2 := (hO _ (spm τ)).1 h1
    obtain ⟨c, hc⟩ := hgen ((spm τ) (closedPoint F))
    have h3 : (spm (φ c)) (closedPoint (Ω c)) ∈ O := hc.mem_open O.2 (h2 ⟨_, rfl⟩)
    have h4 := (hO _ (spm (φ c))).2 (by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (closedPoint (Ω c))]; exact h3)
    exact (adm_q (hA c) c₀).2 (zero_down (.isLevelBaseChange_of_baseChange (hbc c)) _ c₀ h4)
  haveI : NeZero M := ⟨hM.ne'⟩
  let g := Pt.res u.X (spm (algebraMap F F)) (Category.comp_id _)
  have e0 : ∀ z : u.X.Pt (𝟙 _), (g z).1 = z.1 := fun z => by
    show spm _ ≫ z.1 = z.1
    rw [specMap_algebraMap_eq_id, Category.id_comp]
  have gi : ∀ a b : u.X.Pt (𝟙 _), g a = g b → a = b := fun a b h =>
    Subtype.ext ((e0 a).symm.trans ((congrArg Subtype.val h).trans (e0 b)))
  let rep : (Fin (2 * D.g) → ZMod M) → (Fin (2 * D.g) → ℤ) := fun c l => ((c l).val : ℤ)
  let f : (Fin (2 * D.g) → ZMod M) → {x : u.X.P F // M • x = 0} := fun c =>
    ⟨g (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u (rep c)), by rw [← map_nsmul, hdown, map_zero]⟩
  have finj : Function.Injective f := fun c c' e => by
    have e2 := gi _ _ (congrArg Subtype.val e)
    have e3 : ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u (rep c - rep c') = 0 := by
      have : ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u (rep c - rep c') =
          ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u (rep c) - ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u (rep c') := by
        simp only [ExtraTorsionCombination₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [this, e2, sub_self]
    funext l
    have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (hzero _ e3 l)
    simpa [rep, sub_eq_zero] using h6
  have hcard : Nat.card {x : u.X.P F // M • x = 0} = M ^ (2 * D.g) :=
    Obj.card_tors u.X M (by simpa using (hMu.map (τ.comp s₁)).ne_zero)
  haveI : Finite {x : u.X.P F // M • x = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hM.ne')
  have fb := finj.bijective_of_nat_card_le (by simp [hcard, Nat.card_eq_fintype_card, ZMod.card])
  obtain ⟨c, hc⟩ := fb.2 ⟨y, hy⟩
  refine ⟨rep c, ?_⟩
  exact (congrArg (fun z : {x : u.X.P F // M • x = 0} => z.1.1) hc).symm.trans (e0 _)

theorem full_of_isUnit_level (ob : ObjectBaseChangeCompatibility) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (S : Sh (i.full M hM) s₀) (hMu : IsUnit (M : R)) (s : R →+* T) (u : NaiveModuliObject₃ (i.full M hM) T)
    (x : Sp T ⟶ S.X) (h : x ≫ S.c = S.pt s u) : Full (i := i.full M hM) (Fin.natAdd i.r) M u := by
  intro F _ _ w y hy
  obtain ⟨φ, rfl⟩ := exists_ringHom_spm_eq w
  obtain ⟨u', a, ha⟩ := (ob k D T F φ).1 _ u
  have e : spm (algebraMap F F) ≫ spm φ = spm φ := by rw [specMap_algebraMap_eq_id, Category.id_comp]
  obtain ⟨y', rfl⟩ := Obj.exists_pu_eq ha.1 _ _ e y
  obtain ⟨c, hc⟩ := tors_span ob cl S hMu (φ.comp s) u' (spm φ ≫ x)
    (by rw [Category.assoc, h, S.pt_bc s φ u u' a ha]) y'
    (Obj.pushforwardPoint_injective ha.1 _ _ e (by rw [map_nsmul, hy, map_zero]))
  exact ⟨c, by rw [Obj.pushforwardPoint_val, hc, (IsLevelBaseChange.isLevelBaseChange_of_baseChange ha).extraTorsionCombination_comp₂]⟩

end MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf (ex_aff noeth_of)
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem exists_isPullback_genericFibre_pullback {R K : Type} [CommRing R] [Field K] [Algebra R K] {X' X'' XK' XK'' Z : SmallScheme₄} (f' : X' ⟶ Sp R)
    (f'' : X'' ⟶ Sp R) (fK' : XK' ⟶ Sp K) (fK'' : XK'' ⟶ Sp K) (j' : XK' ⟶ X') (j'' : XK'' ⟶ X'') (q : X'' ⟶ X')
    (g : Z ⟶ X') (jZ : XK' ⟶ Z) (hq : q ≫ f' = f'') (h' : IsPullback j' fK' f' (spm (algebraMap R K)))
    (h'' : IsPullback j'' fK'' f'' (spm (algebraMap R K))) (hZ : IsPullback jZ fK' (g ≫ f') (spm (algebraMap R K)))
    (e : jZ ≫ g = j') :
    ∃ jP : XK'' ⟶ pullback g q, IsPullback jP fK'' (pullback.fst g q ≫ g ≫ f') (spm (algebraMap R K)) := by
  subst hq
  have hw : (j'' ≫ q) ≫ f' = fK'' ≫ spm (algebraMap R K) := by rw [Category.assoc, h''.w]
  let qK := h'.lift (j'' ≫ q) fK'' hw
  have q1 : qK ≫ j' = j'' ≫ q := h'.lift_fst _ _ _
  have q2 : qK ≫ fK' = fK'' := h'.lift_snd _ _ _
  have t : IsPullback j'' qK q j' := IsPullback.of_bot (by rw [q2]; exact h'') q1.symm h'
  have w2 : (qK ≫ jZ) ≫ g = j'' ≫ q := by rw [Category.assoc, e, q1]
  let jP := pullback.lift (qK ≫ jZ) j'' w2
  have p1 : jP ≫ pullback.fst g q = qK ≫ jZ := pullback.lift_fst _ _ _
  have p2 : jP ≫ pullback.snd g q = j'' := pullback.lift_snd _ _ _
  have u : IsPullback jP qK (pullback.fst g q) jZ :=
    IsPullback.of_right (by rw [p2, e]; exact t) p1 (IsPullback.of_hasPullback g q).flip
  have := u.paste_vert hZ
  rw [q2] at this
  exact ⟨jP, this⟩

theorem fib (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc) (act : Act)
    (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (et : EtForR) {i i' : Lev D} {δ : D.G} {R : Type}
    [CommRing R] [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)}
    {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M}
    {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄} {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z}
    (hs₀ : Function.Injective s₀) (hi : i.Ok s₀) (hi' : i'.Ok s₀) (hm : IsUnit (i.m : R)) (hm' : IsUnit (i'.m : R))
    (hsm : Smooth S'.f) (hG : IsGenericFibreModel S SK jM j) (hG' : IsGenericFibreModel S' S'K jM' j') (hk : HeckePointDescription SK S'K δ aK)
    (ha : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ)
    (hcl : IsClosedImmersion c) (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j')
    (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (hfl : Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f)) (x : S'.X) :
    ((c ≫ pullback.fst S'.f S.f) ⁻¹' {x}).Finite := by
  obtain ⟨m, hm0, hmu, hmδ⟩ := ha
  have h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ := fun y hy => (hmδ y hy).2
  have h2 : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ := fun y hy => (hmδ y hy).1
  obtain ⟨c₀, uc, hc0, hc⟩ := D.G_sim δ
  have hden := den_dvd h2 uc hc0 hc
  have hin : 0 < i.n := by have := i.hn; omega
  have hc₂ : 0 < c₀.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c₀.den : ℕ) : ℚ) * c₀ = m ^ 2 * (c₀.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  let M := m ^ 2 * c₀.den * (m * (i.n * i.m * m))
  have hM : 0 < M := by have := c₀.den_pos; have := i.hm; positivity
  have hdu : IsUnit (c₀.den : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hden) (by
    rw [Nat.cast_pow]; exact hmu.pow 2)
  have hMu : IsUnit (M : R) := by
    simp only [M, Nat.cast_mul, Nat.cast_pow]
    exact ((hmu.pow 2).mul hdu).mul (hmu.mul ((hi.1.mul hm).mul hmu))
  have hd' : m * (i.n * i.m * m) ∣ M := Dvd.intro_left _ rfl
  let P : Par (i'.full M hM) i :=
    { q := Fin.natAdd i'.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c₀.den * i.t
      n₂ := c₀.num.natAbs * i'.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i'.ht; omega)
      hP := fun l => ex_c hm0 hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, nsmul_inv _ hin]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm0 hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (i.hx s) _) }
  obtain ⟨⟨S''⟩, hS⟩ := se k D (i'.full M hM) R s₀ hs₀ ⟨hi'.1, hi'.2.1, hi'.2.2⟩
  obtain ⟨S''K, -, j'', hp'', -, -⟩ := (hS S'').1 K (nonZeroDivisors R)
  obtain ⟨q, hqf, hqe, hqs, hqp⟩ := et k D i' M hM R s₀ S' S'' hs₀ hi' hm' hMu hsm
  have lf : ∀ {i₀ : Lev D} (S₀ : Sh i₀ s₀), LocallyOfFiniteType S₀.f := fun S₀ => by
    obtain ⟨h1, -⟩ := MiddleDegreeVanishing.SG.Hk.locallyOfFiniteType_and_isSeparated_of_qProj S₀.qp
    have := S₀.cl
    infer_instance
  have := lf S
  have := lf S'
  obtain ⟨g, hg⟩ : ∃ g, g = c ≫ pullback.fst S'.f S.f := ⟨_, rfl⟩
  rw [← hg]
  have hgf : g ≫ S'.f = c ≫ pullback.fst S'.f S.f ≫ S'.f := by rw [hg, Category.assoc]
  obtain ⟨jP, hP⟩ := exists_isPullback_genericFibre_pullback S'.f S''.f S'K.f S''K.f j' j'' q g jZ hqp.1 hG'.1 hp'' (by rw [hgf]; exact hZ)
    (by rw [hg]; exact e1)
  have hpr : pullback.fst g q ≫ g ≫ S'.f = pullback.snd g q ≫ S''.f := by
    rw [pullback.condition_assoc, hqp.1]
  haveI : Flat q := inferInstance
  haveI : Flat (pullback.fst g q) := MorphismProperty.pullback_fst (P := @Flat) _ _ ‹_›
  haveI : Flat (g ≫ S'.f) := by rw [hgf]; exact hfl
  have cc := (cl R K).2 _ S''K.X (pullback.fst g q ≫ g ≫ S'.f) S''K.f jP hP
  have dn := cc.2.1
  haveI : IsReduced (pullback g q) := cc.2.2.1 S''K.red
  haveI := lf S''
  haveI : LocallyOfFiniteType g := by rw [hg]; infer_instance
  haveI : LocallyOfFiniteType (pullback.fst g q) := by infer_instance
  haveI : IsLocallyNoetherian (pullback g q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g q ≫ g ≫ S'.f)
  have gen : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ pullback g q) (s : R →+* Ω),
      y ≫ pullback.fst g q ≫ g ≫ S'.f = spm s → Function.Injective s →
      ∃ (u : NaiveModuliObject₃ (i'.full M hM) Ω) (v : NaiveModuliObject₃ i Ω) (Φ : Hom u.X v.X),
        (y ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro Ω _ _ y s hy hs
    haveI : CharZero Ω := charZero_of_injective_ringHom hs
    obtain ⟨sK, rfl⟩ : ∃ sK : K →+* Ω, sK.comp (algebraMap R K) = s :=
      ⟨IsFractionRing.lift hs, RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r⟩
    have dis : IsUnit (((sK.comp (algebraMap R K)).comp s₀) D.dis) := hi'.2.2.map (sK.comp (algebraMap R K))
    obtain ⟨u, hu⟩ := S''.pt_surj (sK.comp (algebraMap R K)) ((y ≫ pullback.snd g q) ≫ S''.c) (by
      rw [← hy, hpr]; simp only [Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ (i'.full M hM) dis).1 u).1
      ((S''.adm _ u hs).1 ⟨y ≫ pullback.snd g q, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ dis
    obtain ⟨v, hv⟩ := ent k D Ω _ i p'
    obtain ⟨u₀, hu₀⟩ := ent k D Ω _ i' p
    have hq1 := hqp.2 Ω _ p p u u₀ (y ≫ pullback.snd g q) hs ((rc k D Ω _).1 p) hp hu₀ hu.symm
    have hw : (y ≫ pullback.fst g q) ≫ c ≫ pullback.fst S'.f S.f ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
      rw [← MiddleDegreeVanishing.SG.DvrValuativeLifting.spec_map_comp, ← hy, ← hgf]; simp only [Category.assoc]
    let zK : Sp Ω ⟶ S'K.X := hZ.lift _ (spm sK) hw
    have z1 : zK ≫ jZ = y ≫ pullback.fst g q := hZ.lift_fst _ _ _
    have z2 : zK ≫ S'K.f = spm sK := hZ.lift_snd _ _ _
    have z3 : zK ≫ j' = (y ≫ pullback.snd g q) ≫ q := by
      rw [← e1, ← hg, ← Category.assoc, z1, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨w, hw'⟩ := S'K.pt_surj sK (zK ≫ S'K.c) (by rw [Category.assoc]; exact z2)
    have hK : zK ≫ S'K.c = S'K.pt sK u₀ := by
      have e' : S'.pt (sK.comp (algebraMap R K)) w = S'.pt (sK.comp (algebraMap R K)) u₀ := by
        rw [← hG'.2.2 Ω sK w, hw', ← hq1, Category.assoc, ← hG'.2.1, ← Category.assoc, z3, Category.assoc]
      rw [← hw']
      exact (S'K.pt_iff sK w u₀).2 ((S'.pt_iff _ w u₀).1 e')
    have hvK := hk.2 Ω sK p p' u₀ v zK sK.injective hr hu₀ hv hK
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm0 h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl : m ^ 2 * c₀.den ∣ M))
      P rfl (fun _ => rfl) rfl rfl rfl hr hp hv
    refine ⟨u, v, Φ, hu.symm, ?_, C⟩
    have z4 : y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f = zK ≫ aK ≫ j := by
      rw [← Category.assoc y, ← z1, Category.assoc, e2]
    rw [← hG.2.2 Ω sK v, ← hvK, z4]
    simp only [Category.assoc]
    rw [hG.2.1]
  have chartC : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (w : Sp T ⟶ pullback g q) [IsOpenImmersion w],
      ∃ (s : R →+* T) (u : NaiveModuliObject₃ (i'.full M hM) T) (v : NaiveModuliObject₃ i T) (Φ : Hom u.X v.X),
        (w ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (w ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro T _ _ w _
    obtain ⟨ι, _, Ω, _, _, φ, sc, hφ, hsc, -⟩ := chart _ dn w
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst g q ≫ g ≫ S'.f)
    obtain ⟨u, hu⟩ := S''.pt_surj s ((w ≫ pullback.snd g q) ≫ S''.c) (by
      rw [hs, hpr]; simp only [Category.assoc])
    obtain ⟨v, hv⟩ := S.pt_surj s ((w ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c) (by
      rw [hs, hgf]
      simp only [Category.assoc]
      rw [pullback.condition])
    have hF := full_of_isUnit_level ob cl S'' hMu s u _ hu.symm
    have un : ∀ n : ℕ, IsUnit (n : R) → IsUnit (n : T) := fun n h => by simpa using h.map s
    obtain ⟨Φ, C⟩ := level_condition_descends_of_isUnit bcE bcH isog fac ob P (un _ hMu)
      (un _ (show IsUnit ((i'.m * M : ℕ) : R) by rw [Nat.cast_mul]; exact hm'.mul hMu)) (un _ hi.1) u v hF ι Ω φ hφ
      fun d => by
        obtain ⟨u', v', Φ', f1, f2, C⟩ := gen (Ω d) (spm (φ d) ≫ w) (sc d)
          (by simpa only [Category.assoc] using (hsc d).1) (hsc d).2
        have hsd : sc d = (φ d).comp s := specMap_injective₇ (by
          rw [MiddleDegreeVanishing.SG.DvrValuativeLifting.spec_map_comp, hs]; exact (hsc d).1.symm)
        obtain ⟨a, ha⟩ := IsLevelBaseChange.of_pt ob S''.toMod s u u' (by
          rw [← hsd, ← f1, hu]; simp only [Category.assoc])
        obtain ⟨b, hb⟩ := IsLevelBaseChange.of_pt ob S.toMod s v v' (by
          rw [← hsd, ← f2, hv]; simp only [Category.assoc])
        exact ⟨u', v', a, b, Φ', ha, hb, C⟩
    exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩
  have ptC : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Sp F ⟶ pullback g q),
      ∃ (s : R →+* F) (u : NaiveModuliObject₃ (i'.full M hM) F) (v : NaiveModuliObject₃ i F) (Φ : Hom u.X v.X),
        (y ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro F _ _ y
    obtain ⟨T, _, w, _, hw, -⟩ := ex_aff (y (closedPoint F)) ⊤ trivial
    haveI := noeth_of w
    have hr : Set.range y ⊆ Set.range w := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (closedPoint F)]; exact hw
    obtain ⟨τ, hτ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w y hr)
    have hy : spm τ ≫ w = y := by rw [hτ]; exact IsOpenImmersion.lift_fac _ _ _
    obtain ⟨s, u, v, Φ, f1, f2, C⟩ := chartC T w
    obtain ⟨u', a, ha⟩ := (ob k D T F τ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T F τ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨τ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.isLevelBaseChange_of_baseChange ha) (.isLevelBaseChange_of_baseChange hb) (hβ Φ).1⟩
    · rw [S''.pt_bc s τ u u' a ha, ← f1, ← hy]; simp only [Category.assoc]
    · rw [S.pt_bc s τ v v' b hb, ← f2, ← hy]; simp only [Category.assoc]
  have inj : ∀ z₁ z₂ : ↥(pullback g q), pullback.snd g q z₁ = pullback.snd g q z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    obtain ⟨t, t1, t2⟩ := Scheme.Pullback.exists_preimage_pullback z₁ z₂ h
    obtain ⟨w, hw⟩ := ex_geom t
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = w ≫ pullback.fst (pullback.snd g q) (pullback.snd g q) := ⟨_, rfl⟩
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = w ≫ pullback.snd (pullback.snd g q) (pullback.snd g q) := ⟨_, rfl⟩
    have e : w₁ ≫ pullback.snd g q = w₂ ≫ pullback.snd g q := by
      rw [hw₁, hw₂, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨s, u, v, Φ, f1, f2, C⟩ := ptC _ w₁
    obtain ⟨s', u', v', Φ', f1', f2', C'⟩ := ptC _ w₂
    have o1 : ((w₁ ≫ pullback.snd g q) ≫ S''.c) ≫ S''.π = spm s := by rw [f1, S''.pt_over]
    have o2 : ((w₂ ≫ pullback.snd g q) ≫ S''.c) ≫ S''.π = spm s' := by rw [f1', S''.pt_over]
    obtain rfl : s = s' := specMap_injective₇ (by rw [← o1, ← o2, e])
    obtain ⟨a, ha⟩ := IsLevelBaseChange.of_iso ((S''.pt_iff s u u').1 (by rw [← f1, ← f1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (IsLevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (by simpa using hMu.map s) (full_of_isUnit_level ob cl S'' hMu s u _ f1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    have := S.cl
    have hsn : w₁ ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f = w₂ ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f := by
      rw [← cancel_mono S.c, f2, f2']
      exact (S.pt_iff s v v').2 ⟨θ, hθ⟩
    have hfs : w₁ ≫ pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f = w₂ ≫ pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f := by
      have e3 : pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f = pullback.snd g q ≫ q := by
        rw [← hg]; exact pullback.condition
      rw [e3, ← Category.assoc, ← Category.assoc, e]
    have hcc : (w₁ ≫ pullback.fst g q) ≫ c = (w₂ ≫ pullback.fst g q) ≫ c := by
      apply pullback.hom_ext <;> simp only [Category.assoc] <;> assumption
    have hww : w₁ = w₂ := pullback.hom_ext ((cancel_mono c).1 hcc) e
    have p1 : z₁ = w₁ (closedPoint _) := by
      rw [hw₁, Scheme.Hom.comp_apply, hw, t1]
    have p2 : z₂ = w₂ (closedPoint _) := by
      rw [hw₂, Scheme.Hom.comp_apply, hw, t2]
    rw [p1, p2, hww]
  have hB : (q ⁻¹' {x}).Finite := q.finite_preimage_singleton x
  have hsur : Surjective (pullback.fst g q) := MorphismProperty.pullback_fst (P := @Surjective) _ _ hqs
  have hch : ∀ z, pullback.fst g q (Classical.choose (hsur.surj z)) = z := fun z => Classical.choose_spec (hsur.surj z)
  refine Set.Finite.of_injOn (f := fun z => pullback.snd g q (Classical.choose (hsur.surj z))) ?_ ?_ hB
  · intro z hz
    have : (pullback.snd g q ≫ q) (Classical.choose (hsur.surj z)) = x := by
      rw [← pullback.condition, Scheme.Hom.comp_apply, hch]; exact hz
    rwa [Scheme.Hom.comp_apply] at this
  · intro z₁ _ z₂ _ h
    rw [← hch z₁, ← hch z₂, inj _ _ h]

end MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeClosureQuasiFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (Z : SmallScheme₄) (c : Z ⟶ pullback S'.f S.f) (jZ : S'K.X ⟶ Z),
  HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK → Smooth S'.f →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  IsClosedImmersion c → jZ ≫ c ≫ pullback.fst S'.f S.f = j' →
  jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j →
  IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)) →
  Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f) →
  (∀ x : S'.X, ((c ≫ pullback.fst S'.f S.f) ⁻¹' {x}).Finite) ∧
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T), x ≫ S'.f = spm s →
    Function.Injective s → z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f

theorem heckeClosureQuasiFinite_holds₂ (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc) (act : Act)
    (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (et : EtForR) (gi : GoodIso) : HeckeClosureQuasiFinite := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hsm ha hcl e1 e2 hZ hfl
  obtain ⟨hs₀, hi, hi', -, hm, hm', hG, hG', hk, -⟩ := id hd
  exact ⟨fun x => HeckeGraphConditionDescent.fib bcE bcH isog fac ob rc act ent lv se cl et hs₀ hi hi' hm hm' hsm hG hG' hk ha hcl e1 e2 hZ
    hfl x, fun T L _ _ _ _ _ _ _ x z s hx hs hz => HeckeGraphConditionDescent.valuative_criterion_hecke_closure se ob gi hd e1 e2 hZ T L x z s hx hs hz⟩
end MiddleDegreeVanishing.SG
end
end
