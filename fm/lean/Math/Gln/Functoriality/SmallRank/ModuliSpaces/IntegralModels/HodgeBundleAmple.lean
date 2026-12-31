import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.TorsionPointCount
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbS

theorem spm_comp_spm₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm b ≫ spm a = spm (b.comp a) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem proj_proper {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsProj f) : IsProper f := by
  obtain ⟨m, i, hi, e⟩ := h
  rw [← e]
  infer_instance

theorem quasiCompact_of_qProj {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsFiniteOverQuasiProjective f) : QuasiCompact f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := h
  rw [← e]
  infer_instance

theorem sh_qc {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {i : Lev D}
    (S : Sh i s₀) : QuasiCompact S.f := by
  have := quasiCompact_of_qProj S.qp
  have := S.cl
  infer_instance

theorem shimuraModel_locallyOfFiniteType_isSeparated {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {i : Lev D}
    (S : Sh i s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩

theorem gen_spread (hSh : ShEx) (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic)
    (hSp : AmpleSpread) (c : UnitaryAlgebraSetting) (i : Lev c.D) (R₁ : Type) [CommRing R₁] [IsDedekindDomain R₁] [Algebra R₁ c.k]
    [IsFractionRing R₁ c.k] (s₀ : 𝓞 c.k →+* R₁) (hs : Function.Injective s₀) (ok : i.Ok s₀)
    (hcomp : (algebraMap R₁ c.k).comp s₀ = algebraMap (𝓞 c.k) c.k) (S₀ : Sh i s₀) (ω : Coc S₀.X)
    (hω : Nonempty (HodgeBundleData S₀ ω)) :
    ∃ r : R₁, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] (ρ : R₁ →+* κ), ρ r ≠ 0 → ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S₀.X),
      IsPullback b h S₀.f (spm ρ) → ω.Ample b := by
  obtain ⟨S', jM, j, hpb₁, -, -⟩ := ((hSh c.k c.D i R₁ s₀ hs ok).2 S₀).1 c.k (nonZeroDivisors R₁)
  have hinj : Function.Injective ((algebraMap R₁ c.k).comp s₀) := by
    rw [hcomp]; exact FaithfulSMul.algebraMap_injective _ _
  have sm : ∀ (s : 𝓞 c.k →+* c.k) (_ : s = algebraMap _ _) (S : Sh i s),
      SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    intro s h S; subst h; exact hSm c i S
  have sm' := sm _ hcomp S'
  let σ : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb)
  obtain ⟨S'', jM₂, j₂, hpb₂, -, -, -⟩ := hFld c.k c.D i c.k ℂ σ _ S' hinj
  have hinj₂ : Function.Injective (σ.comp ((algebraMap R₁ c.k).comp s₀)) := σ.injective.comp hinj
  have hproj' := hFib c c.k _ hinj i S'
  have hproj'' := hFib c ℂ _ hinj₂ i S''
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.N - 1)
  have hsm'' : SmoothOfRelativeDimension (c.D.N - 1) S''.f := MorphismProperty.of_isPullback hpb₂ sm'
  have hpb := hpb₂.paste_horiz hpb₁
  rw [spm_comp_spm₅] at hpb
  let ρ : R₁ →+* ℂ := σ.comp (algebraMap R₁ c.k)
  have hρ : Function.Injective ρ := σ.injective.comp (IsFractionRing.injective R₁ c.k)
  have hρs : ρ.comp s₀ = sC c.k c.I.φ := by
    change σ.comp ((algebraMap R₁ c.k).comp s₀) = _
    rw [hcomp]; rfl
  obtain ⟨P, β, x, -, -, hT⟩ := hPer c i R₁ s₀ S₀ ρ S''.X S''.f (j₂ ≫ j) hρ hρs ok hpb
  have isAffineOpen_coverInter : IsAffineHom (j₂ ≫ j) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have amp := hAmp S₀.X S''.X S''.f c.D.N P ω (j₂ ≫ j) isAffineOpen_coverInter hsm'' hproj'' (hT ω hω.some)
  have := S₀.flat
  have := sh_qc S₀
  have := (shimuraModel_locallyOfFiniteType_isSeparated S₀).1
  have := (shimuraModel_locallyOfFiniteType_isSeparated S₀).2
  have := proj_proper hproj'
  exact hSp.1 R₁ c.k ℂ σ S₀.X S'.X S''.X S₀.f S'.f j S''.f (j₂ ≫ j) ω hpb₁ hpb amp
end UnitaryShimuraModels.AffineOrdinaryLocusAux
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup IsLocalRing Polynomial
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbS

def piP (P : Ideal Zb) [P.IsPrime] : Zb →+* UnitarySimilitudeShimura.primeResidueField P := (residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P))

theorem piP_surjective (P : Ideal Zb) [P.IsMaximal] : Function.Surjective (piP P) := by
  intro x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((IsLocalization.AtPrime.equivQuotMaximalIdeal P (UnitarySimilitudeShimura.ClosureValuationRing P)).symm x)
  refine ⟨y, ?_⟩
  have := IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk P (UnitarySimilitudeShimura.ClosureValuationRing P) y
  rw [hy, RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem piP_eq_zero_of_mem (P : Ideal Zb) [P.IsPrime] {z : Zb} (hz : z ∈ P) : piP P z = 0 := by
  rw [piP, RingHom.comp_apply, residue_eq_zero_iff]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing P) P z).2 hz

instance isAlgClosed_primeResidueField (P : Ideal Zb) [P.IsMaximal] : IsAlgClosed (UnitarySimilitudeShimura.primeResidueField P) := by
  refine IsAlgClosed.of_exists_root _ fun p hm hi => ?_
  obtain ⟨q₀, hq₀⟩ := Polynomial.map_surjective _ (piP_surjective P) p
  obtain ⟨q, hq, hd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 ⟨q₀, hq₀⟩) hm
  have hdeg : (q.map (algebraMap Zb Qb)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (RingOfIntegers.coe_injective), Polynomial.degree_eq_natDegree hqm.ne_zero, hd]
    have := hi.natDegree_pos
    exact_mod_cast this.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral Zb r := ⟨q, hqm, by simpa [Polynomial.IsRoot, Polynomial.eval_map] using hr⟩
  have hint' : IsIntegral ℤ r := isIntegral_trans r hint
  let z : Zb := (⟨r, hint'⟩ : integralClosure ℤ Qb)
  have hz : algebraMap Zb Qb z = r := rfl
  refine ⟨piP P z, ?_⟩
  have h0 : q.eval z = 0 := by
    apply RingOfIntegers.coe_injective
    have := hr
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, Polynomial.eval₂_hom] at this
    simpa using this
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem toRes_comp {k : Fld} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) :
    v.toRes.comp (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w)) = (piP v.P).comp (algebraMap (𝓞 k) Zb) := by
  ext x
  simp only [UnitarySimilitudeShimura.Over.toRes, UnitarySimilitudeShimura.Over.toO, RingHom.comp_apply, piP]
  congr 1
  exact Localization.localRingHom_to_map _ _ _ _ _

theorem toRes_int {k : Fld} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) : v.toRes.IsIntegral := by
  refine RingHom.IsIntegral.tower_top (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w)) v.toRes ?_
  rw [toRes_comp]
  intro x
  obtain ⟨z, rfl⟩ := piP_surjective v.P x
  have h1 : IsIntegral ℤ (z : Qb) := z.2
  have h2 : IsIntegral ℤ z := (CompatibilityTheory.isIntegral_algebraMap_iff (B := Qb) RingOfIntegers.coe_injective).1 h1
  have h3 : IsIntegral (𝓞 k) z := h2.tower_top
  obtain ⟨p, hp, he⟩ := h3
  refine ⟨p, hp, ?_⟩
  rw [← Polynomial.hom_eval₂, he, map_zero]

theorem toRes_mem {k : Fld} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {x : 𝓞 k}
    (hx : x ∈ w.asIdeal) : v.toRes (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) x) = 0 := by
  have := RingHom.congr_fun (toRes_comp v) x
  rw [RingHom.comp_apply, RingHom.comp_apply] at this
  rw [this]
  apply piP_eq_zero_of_mem
  have := v.ov ▸ hx
  exact this
end UnitaryShimuraModels.AffineOrdinaryLocusAux
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbS

theorem place_core (hH : Hasse) (hAS : AmpleSpread) (hO : ModuliObjectBaseChange) {k : Fld} [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
    (l : Loc D w) (i : Lev D) (hq : qw w = l.p) (hv : Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ))
    (R₁ : Type) [CommRing R₁] [IsDedekindDomain R₁] (s₀ : 𝓞 k →+* R₁) (hs : Function.Injective s₀) (ok : i.Ok s₀)
    (S₀ : Sh i s₀) (ω : Coc S₀.X) (hω : HodgeBundleData S₀ ω) (S : Sh i (sW w)) (α : R₁ →+* UnitarySimilitudeShimura.LocalizedIntegers w)
    (hα : α.comp s₀ = sW w) (j : S.X ⟶ S₀.X) (jM : S.M ⟶ S₀.M) (hpb : IsPullback j S.f S₀.f (spm α))
    (hc : j ≫ S₀.c = S.c ≫ jM)
    (hpt : ∀ (T : Type) [CommRing T] (s : UnitarySimilitudeShimura.LocalizedIntegers w →+* T) (u : NaiveModuliObject₂ i T), S.pt s u ≫ jM = S₀.pt (s.comp α) u)
    (hprop : IsProper S.f)
    (hamp : ∀ (v : UnitarySimilitudeShimura.Over k w) (Z : SmallScheme₄) (h : Z ⟶ Sp (UnitarySimilitudeShimura.primeResidueField v.P)) (b : Z ⟶ S₀.X),
      IsPullback b h S₀.f (spm (v.toRes.comp α)) → ω.Ample b) : OrdAff l S := by
  intro v
  let t := v.toRes
  let h := pullback.snd S.f (spm t)
  let q := pullback.fst S.f (spm t)
  have hZ : IsPullback q h S.f (spm t) := IsPullback.of_hasPullback _ _
  have hZb : IsPullback (q ≫ j) h S₀.f (spm (t.comp α)) := by
    have := hZ.paste_horiz hpb
    rwa [spm_comp_spm₅] at this
  have ampb := hamp v _ h (q ≫ j) hZb
  have hOv : l.LiesOverPlace₃ ((t.comp α).comp s₀) := by
    intro x hx
    rw [RingHom.comp_assoc, hα, RingHom.comp_apply]
    change t (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) x) ∈ _
    rw [toRes_mem v hx]
    exact zero_mem _
  obtain ⟨s, hsec, hs'⟩ := hH k D w l i R₁ s₀ S₀ ω hω (UnitarySimilitudeShimura.primeResidueField v.P) (t.comp α) _ h (q ≫ j) hs ok hOv hq hv hZb
  have hp2 : 0 < l.p - 1 := by have := l.prime.two_le; omega
  have hproper : IsProper h := MorphismProperty.of_isPullback hZ hprop
  have haffb : IsAffineHom (q ≫ j) := MorphismProperty.of_isPullback hZb.flip inferInstance
  have aff := hAS.2 (UnitarySimilitudeShimura.primeResidueField v.P) S₀.X _ h (q ≫ j) ω (l.p - 1) s haffb ampb hp2 hsec
  have hobj : ∀ z : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ pullback S.f (spm t), z ≫ h = 𝟙 _ →
      ∃ o : NaiveModuliObject₂ i (UnitarySimilitudeShimura.primeResidueField v.P), S.pt t o = z ≫ q ≫ S.c ∧ z ≫ (q ≫ j) ≫ S₀.c = S₀.pt (t.comp α) o := by
    intro z hz
    obtain ⟨o, ho⟩ := S.pt_surj t (z ≫ q ≫ S.c) (by
      have : q ≫ S.f = h ≫ spm t := hZ.w
      simp only [Sh.f] at this
      simp only [Category.assoc, this]
      rw [← Category.assoc, hz, Category.id_comp])
    refine ⟨o, ho, ?_⟩
    rw [← hpt, ho]
    simp only [Category.assoc, hc]
  have hcnt : ∀ (o₁ o₂ : NaiveModuliObject₂ i (UnitarySimilitudeShimura.primeResidueField v.P)) (σ : UnitarySimilitudeShimura.primeResidueField v.P ≃+* UnitarySimilitudeShimura.primeResidueField v.P), σ.toRingHom.comp t = t →
      S.pt t o₂ = spm σ.toRingHom ≫ S.pt t o₁ →
      Nat.card {x : o₁.X.P (UnitarySimilitudeShimura.primeResidueField v.P) // Loc.Tor l o₁.ι 1 x} = Nat.card {x : o₂.X.P (UnitarySimilitudeShimura.primeResidueField v.P) // Loc.Tor l o₂.ι 1 x} := by
    intro o₁ o₂ σ hσ h2
    obtain ⟨u', g, hbc⟩ := (hO k D _ _ σ.toRingHom).1 i o₁
    have e1 := S.pt_bc t σ.toRingHom o₁ u' g hbc
    rw [hσ, ← h2] at e1
    have e2 := (S.pt_iff t u' o₂).1 e1
    rw [← card_torsion_baseChange l σ o₁ u' g hbc, card_tor_iso l u' o₂ e2]
  have := (shimuraModel_locallyOfFiniteType_isSeparated S).1
  obtain ⟨U, hU⟩ := sat t (toRes_int v) S.f q h hZ (ω.nz (q ≫ j) s) (fun z₁ z₂ σ e₁ e₂ hσ hz => by
    obtain ⟨o₁, a₁, b₁⟩ := hobj z₁ e₁
    obtain ⟨o₂, a₂, b₂⟩ := hobj z₂ e₂
    rw [hs' z₁ o₁ e₁ b₁, hs' z₂ o₂ e₂ b₂, hcnt o₁ o₂ σ hσ (by
      rw [a₁, a₂, ← Category.assoc z₂, hz]; simp only [Category.assoc])])
  refine ⟨U, ?_, ?_⟩
  · have h1 := (isPullback_morphismRestrict q U).paste_vert hZ
    have : IsAffine (q ⁻¹ᵁ U) := by rw [hU]; exact aff
    exact IsAffine.of_isIso h1.isoPullback.inv
  · intro z o hz hnot hcard
    have hzf : z ≫ S.f = spm t := by
      simp only [Sh.f]
      rw [← Category.assoc, hz, S.pt_over]
    let z' := hZ.lift z (𝟙 _) (by rw [hzf, Category.id_comp])
    have e₁ : z' ≫ q = z := hZ.lift_fst _ _ _
    have e₂ : z' ≫ h = 𝟙 _ := hZ.lift_snd _ _ _
    have hb : z' ≫ (q ≫ j) ≫ S₀.c = S₀.pt (t.comp α) o := by
      rw [← hpt, ← hz, Category.assoc, ← Category.assoc z', ← Category.assoc (z' ≫ q), e₁]
      simp only [Category.assoc, hc]
    have key := (hs' z' o e₂ hb).2 hcard
    apply hnot
    rw [← hU] at key
    intro p hp
    have := key hp
    rw [← e₁]
    simpa using this
end UnitaryShimuraModels.AffineOrdinaryLocusAux
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup IsLocalRing IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbS

theorem finite_places {k : Type} [Field k] [NumberField k] {Y : 𝓞 k} (hY : Y ≠ 0) :
    {v : FinitePlace₂ k | Y ∈ v.asIdeal}.Finite := by
  have h := Ideal.finite_factors (R := 𝓞 k) (I := Ideal.span {Y}) (by simpa using hY)
  refine h.subset fun v hv => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem aff_aux (hSh : ShEx) (hPj : ShProj) (hOm : HodgeBundleExists₂) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic) (hAS : AmpleSpread) (hH : Hasse)
    (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hO : ModuliObjectBaseChange) (c : UnitaryAlgebraSetting) (i : Lev c.D) (dv : Div c.D)
    (R₁ : Type) [CommRing R₁] [IsDomain R₁] [Algebra (𝓞 c.k) R₁] (x : 𝓞 c.k)  (hx0 : x ≠ 0)
    (hx : x = (i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis) [IsLocalization.Away x R₁] :
    ∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ l : Loc c.D w, qw w = l.p →
      Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ) → ∃ S : Sh i (sW w), OrdAff l S := by
  have hM : Submonoid.powers x ≤ nonZeroDivisors (𝓞 c.k) := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  have : IsDedekindDomain R₁ := IsLocalization.isDedekindDomain (𝓞 c.k) hM R₁
  let s₀ : 𝓞 c.k →+* R₁ := algebraMap _ _
  have hs : Function.Injective s₀ := IsLocalization.injective R₁ hM
  have hu : IsUnit (s₀ x) := IsLocalization.Away.algebraMap_isUnit x
  have ok : i.Ok s₀ := by
    rw [hx, map_mul, map_mul] at hu
    have h1 := isUnit_of_mul_isUnit_left hu
    refine ⟨?_, ?_, isUnit_of_mul_isUnit_right hu⟩
    · simpa using isUnit_of_mul_isUnit_left h1
    · simpa using isUnit_of_mul_isUnit_right h1
  letI : Algebra R₁ c.k := IsLocalization.localizationAlgebraOfSubmonoidLe R₁ c.k (Submonoid.powers x) (nonZeroDivisors (𝓞 c.k)) hM
  have tow : IsScalarTower (𝓞 c.k) R₁ c.k :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R₁ c.k (Submonoid.powers x) (nonZeroDivisors (𝓞 c.k)) hM
  have : IsFractionRing R₁ c.k :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers x) R₁ c.k
  have hcomp : (algebraMap R₁ c.k).comp s₀ = algebraMap (𝓞 c.k) c.k := (IsScalarTower.algebraMap_eq _ _ _).symm
  obtain ⟨S₀⟩ := (hSh c.k c.D i R₁ s₀ hs ok).1
  obtain ⟨ω, ⟨hω⟩⟩ := hOm c.k c.D i R₁ s₀ S₀ hs ok
  obtain ⟨r, hr0, hr⟩ := gen_spread hSh hFib hSm hFld hPer hAmp hAS c i R₁ s₀ hs ok hcomp S₀ ω ⟨hω⟩
  obtain ⟨⟨a, y⟩, hay⟩ := IsLocalization.surj (Submonoid.powers x) r
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hay
    exact (mul_eq_zero.1 hay).elim hr0 (fun h => nonZeroDivisors.ne_zero (hM y.2) (hs (by simpa using h)))
  have hl0 : ((dv.l : ℕ) : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 dv.prime.ne_zero
  have hY : a * x * (dv.l : 𝓞 c.k) ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hx0) hl0
  refine ⟨(finite_places hY).toFinset, fun w hw l hq hv => ?_⟩
  have hw' : a * x * (dv.l : 𝓞 c.k) ∉ w.asIdeal := by simpa using hw
  have ha : a ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hxw : x ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hlw : (dv.l : 𝓞 c.k) ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_left _ _ h)
  have hle : Submonoid.powers x ≤ w.asIdeal.primeCompl := (Submonoid.powers_le).2 hxw
  letI : Algebra R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) := IsLocalization.localizationAlgebraOfSubmonoidLe R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  have tow' : IsScalarTower (𝓞 c.k) R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  have : IsLocalization (w.asIdeal.primeCompl.map (algebraMap (𝓞 c.k) R₁)) (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.isLocalization_of_submonoid_le R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  let α : R₁ →+* UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap _ _
  have hα : α.comp s₀ = sW w := (IsScalarTower.algebraMap_eq _ _ _).symm
  obtain ⟨S₁, jM, j, hpb, hc, hpt⟩ := ((hSh c.k c.D i R₁ s₀ hs ok).2 S₀).1 (UnitarySimilitudeShimura.LocalizedIntegers w) (w.asIdeal.primeCompl.map (algebraMap (𝓞 c.k) R₁))
  have ok' : i.Ok (sW w) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using ok.1.map α
    · simpa using ok.2.1.map α
    · rw [← hα]; exact ok.2.2.map α
  have hamp : ∀ (v : UnitarySimilitudeShimura.Over c.k w) (Z : SmallScheme₄) (h : Z ⟶ Sp (UnitarySimilitudeShimura.primeResidueField v.P)) (b : Z ⟶ S₀.X),
      IsPullback b h S₀.f (spm (v.toRes.comp α)) → ω.Ample b := by
    intro v Z h b hb
    refine hr _ _ ?_ Z h b hb
    intro h0
    have h1 : (v.toRes.comp α) (r * algebraMap _ _ y.1) = (v.toRes.comp α) (algebraMap _ _ a) := congrArg _ hay
    rw [map_mul, h0, zero_mul] at h1
    have h2 : IsUnit (v.toRes (α (s₀ a))) := by
      have := GenericFibreUniqueness.localRing_unit w ha
      rw [← hα] at this
      exact this.map v.toRes
    exact h2.ne_zero h1.symm
  suffices key : ∀ (s : 𝓞 c.k →+* UnitarySimilitudeShimura.LocalizedIntegers w) (_ : s = sW w) (S₁ : Sh i s) (j : S₁.X ⟶ S₀.X) (jM : S₁.M ⟶ S₀.M)
      (_ : IsPullback j S₁.f S₀.f (spm α)) (_ : j ≫ S₀.c = S₁.c ≫ jM)
      (_ : ∀ (T : Type) [CommRing T] (s : UnitarySimilitudeShimura.LocalizedIntegers w →+* T) (u : NaiveModuliObject₂ i T), S₁.pt s u ≫ jM = S₀.pt (s.comp α) u),
      ∃ S : Sh i (sW w), OrdAff l S from key _ hα S₁ j jM hpb hc hpt
  intro s hs' S₂ j₂ jM₂ hpb₂ hc₂ hpt₂
  subst hs'
  have hdvr : IsDiscreteValuationRing (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 c.k) w.ne_bot (UnitarySimilitudeShimura.LocalizedIntegers w)
  have hprop := proj_proper (hPj c.k c.D dv i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) S₂ (GenericFibreUniqueness.injective_toLocalRing w) ok' (by
    simpa using GenericFibreUniqueness.localRing_unit w hlw))
  exact ⟨S₂, place_core hH hAS hO l i hq hv R₁ s₀ hs ok S₀ ω hω S₂ α hα j₂ jM₂ hpb₂ hc₂ hpt₂ hprop hamp⟩

end UnitaryShimuraModels.AffineOrdinaryLocusAux
namespace UnitaryShimuraModels
open AffineOrdinaryLocusAux in
theorem affEx_of_hodgeBundleAmple (hSh : ShEx) (hPj : ShProj) (hOm : HodgeBundleExists₂) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic) (hAS : AmpleSpread) (hH : Hasse)
    (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hO : ModuliObjectBaseChange) : AffEx := by
  intro c i
  obtain ⟨s, hs⟩ := c.dat.ne
  obtain ⟨dv, -⟩ := c.div s hs
  have hn : (i.n : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.hn; omega)
  have ht : (i.t : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.ht; omega)
  have hd : c.D.dis ≠ 0 := sub_ne_zero.2 c.D.a_ne
  have hd0 := mul_ne_zero (mul_ne_zero hn ht) hd
  have : IsDomain (Localization.Away ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
  exact aff_aux hSh hPj hOm hPer hAmp hAS hH hFib hSm hFld hO c i dv
    (Localization.Away ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis)) _ hd0 rfl
end UnitaryShimuraModels
end
end
