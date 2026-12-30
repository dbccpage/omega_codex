import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.CMPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelConditionDescent
section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace DerivedPatching.EndomorphismCMEquation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ}
def HasQuadraticEndScalarDifferential (A B : ℤ) (c : R) (X : AbS R g) : Prop :=
  ∃ (β : End X) (d : X.Lie), β * β - A • β + B • (1 : End X) = 0 ∧ Lie.IsDifferentialOf d d (End.h β) (c • LinearMap.id)
theorem differential_eq_smul_id {X : AbS R g} (d : X.Lie) (β : End X) (c : R) (h : Lie.IsDifferentialOf d d (End.h β) (c • LinearMap.id)) :
    Adm.LieDifferentialRingHom d lieD_holds β = c • LinearMap.id := (Adm.eq_Dv_of_isD d lieD_holds β _ h).symm
theorem ce_baseChange {σ : R →+* S} {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A} (hX : IsBC σ X X' a) {A B : ℤ} {c : R}
    (h : HasQuadraticEndScalarDifferential A B c X) : HasQuadraticEndScalarDifferential A B (σ c) X' := by
  obtain ⟨β, d, he, hd⟩ := h
  letI := σ.toAlgebra
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds S g X'
  obtain ⟨e, he'⟩ := lieBC_holds R S g X X' a hX d d'
  refine ⟨Md.bcE bcHom_holds hX β, d', ?_, ?_⟩
  · have := congrArg (Md.bcE bcHom_holds hX) he
    simpa only [map_add, map_sub, map_mul, map_zsmul, map_one, map_zero] using this
  · have H := Adm.Dv_eq_conj_baseChange lieD_holds X X' a hX d d' e he' β (Md.bcE bcHom_holds hX β) (Md.endBaseChange_comp _ _ _)
    have H2 : Adm.LieDifferentialRingHom d' lieD_holds (Md.bcE bcHom_holds hX β) = σ c • LinearMap.id := by
      rw [H, differential_eq_smul_id d β c hd]
      ext v
      obtain ⟨w, rfl⟩ := e.surjective v
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_smul,
        LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← map_smul]
      exact congrArg e (algebraMap_smul S c w).symm
    rw [← H2]; exact Adm.isD_Dv d' lieD_holds _
theorem tmul_inj {B K : Type} [CommRing B] [CommRing K] [Algebra B K] (hι : Function.Injective (algebraMap B K))
    [IsDomain B] (V : Type) [AddCommGroup V] [Module B V] [Module.Projective B V] :
    Function.Injective (fun v : V => (1 : K) ⊗ₜ[B] v) := by
  intro v w h
  apply (TensorProduct.lid B V).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := V) (Algebra.linearMap B K) hι
  simpa using h
theorem lie_down {ι : R →+* S} [IsDomain R] (hι : Function.Injective ι) {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A}
    (hX : IsBC ι X X' a) (Φ : End X) (Φ' : End X') (hΦ : Hom.m (End.h Φ') ≫ a = a ≫ Hom.m (End.h Φ)) (c : R)
    (d' : X'.Lie) (h : Lie.IsDifferentialOf d' d' (End.h Φ') (ι c • LinearMap.id)) :
    ∃ d : X.Lie, Lie.IsDifferentialOf d d (End.h Φ) (c • LinearMap.id) := by
  letI := ι.toAlgebra
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds R g X
  obtain ⟨e, he'⟩ := lieBC_holds R S g X X' a hX d d'
  have H := Adm.Dv_eq_conj_baseChange lieD_holds X X' a hX d d' e he' Φ Φ' hΦ
  rw [differential_eq_smul_id d' Φ' _ h] at H
  refine ⟨d, ?_⟩
  have key : Adm.LieDifferentialRingHom d lieD_holds Φ = c • LinearMap.id := by
    ext v
    apply tmul_inj (K := S) hι
    apply e.injective
    have := LinearMap.congr_fun H (e (1 ⊗ₜ v))
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
      LinearMap.smul_apply, LinearMap.id_apply] at this
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    show e (1 ⊗ₜ _) = e (1 ⊗ₜ (c • v))
    rw [TensorProduct.tmul_smul, ← algebraMap_smul S c ((1 : S) ⊗ₜ[R] v), map_smul]
    exact this.symm
  rw [← key]; exact Adm.isD_Dv d lieD_holds _
theorem exists_section {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Nontrivial B] (φ : K →+* B)
    (h : φ.FiniteType) : ∃ ρ : B →+* K, ρ.comp φ = RingHom.id K := by
  letI := φ.toAlgebra
  haveI : Algebra.FiniteType K B := h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  letI := Ideal.Quotient.field M
  haveI : Module.Finite K (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ M)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ M)
  refine ⟨(RingEquiv.ofBijective _ hb).symm.toRingHom.comp (Ideal.Quotient.mk M), ?_⟩
  ext x
  exact (RingEquiv.ofBijective _ hb).symm_apply_apply x
end DerivedPatching.EndomorphismCMEquation
end
end
section
open CategoryTheory Limits AlgebraicGeometry TensorProduct IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace DerivedPatching.EndomorphismCMEquation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {g : ℕ}
theorem specMap_comp₂₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (h : B →+* C) :
    spm (h.comp f) = spm h ≫ spm f := by
  simp [spm, CommRingCat.ofHom_comp, Spec.map_comp]
theorem specMap_injective₁₁ {A B : Type} [CommRing A] [CommRing B] {f h : A →+* B} (e : spm f = spm h) : f = h := by
  exact CommRingCat.hom_ext_iff.1 (Spec.map_injective e)
theorem chart {Y : SmallScheme₄} (x : Y) (U : Set Y) (hU : IsOpen U) (hx : x ∈ U) : ∃ (T : Type) (_ : CommRing T) (j : Sp T ⟶ Y),
    IsOpenImmersion j ∧ x ∈ Set.range j ∧ Set.range j ⊆ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx hU
  have hV' : IsAffineOpen V := hV
  refine ⟨Γ(Y, V), inferInstance, hV'.fromSpec, inferInstance, ?_, ?_⟩
  · rw [hV'.range_fromSpec]; exact hxV
  · rw [hV'.range_fromSpec]; exact hVU
theorem fac {K : Type} [Field K] {Y : SmallScheme₄} (j : Sp T ⟶ Y) [IsOpenImmersion j] (z : Sp K ⟶ Y)
    (h : z (closedPoint K) ∈ Set.range j) : ∃ r : T →+* K, spm r ≫ j = z := by
  have hr : Set.range z ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (closedPoint K)]
  refine ⟨(Spec.preimage (IsOpenImmersion.lift j z hr)).hom, ?_⟩
  simp [spm]
theorem base (j : Sp T ⟶ Sp R) : ∃ s : R →+* T, spm s = j := ⟨(Spec.preimage j).hom, by simp [spm]⟩
theorem ftype {Y : SmallScheme₄} (j : Sp T ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Sp R) [LocallyOfFiniteType f] (s : R →+* T)
    (h : spm s = j ≫ f) : s.FiniteType := by
  have : LocallyOfFiniteType (spm s) := h ▸ inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
theorem noeth [IsNoetherianRing R] (s : R →+* T) (h : s.FiniteType) : IsNoetherianRing T := by
  letI := s.toAlgebra
  haveI : Algebra.FiniteType R T := h
  exact Algebra.FiniteType.isNoetherianRing R T
theorem quadraticEndScalarDifferential_descends [IsNoetherianRing T] {X : AbS T g} (hs : Hf.HomScheme X X) {K : Type} [Field K] (τ : T →+* K) {XK : AbS K g}
    {gK : XK.A ⟶ X.A} (hK : IsBC τ X XK gK) {A B : ℤ} {c : T} (h : HasQuadraticEndScalarDifferential A B (τ c) XK) :
    ∃ (B₁ : Subring K) (t : T →+* B₁), t.FiniteType ∧ B₁.subtype.comp t = τ ∧
      ∀ (XB : AbS B₁ g) (gB : XB.A ⟶ X.A), IsBC t X XB gB → HasQuadraticEndScalarDifferential A B (t c) XB := by
  have := hs.lft
  obtain ⟨β, d, he, hd⟩ := h
  obtain ⟨z, hz⟩ := hs.r3 hK hK β
  have hzπ := hs.ovr hz
  obtain ⟨B₀, _, j, _, hj, -⟩ := chart (z (closedPoint K)) Set.univ isOpen_univ trivial
  obtain ⟨r, hr⟩ := fac j z hj
  obtain ⟨t₀, ht₀⟩ := base (j ≫ hs.π)
  have hrt : r.comp t₀ = τ := specMap_injective₁₁ (by rw [specMap_comp₂₅, ht₀, ← Category.assoc, hr, hzπ])
  have ft : (r.rangeRestrict.comp t₀).FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ r.rangeRestrict_surjective) (ftype j hs.π t₀ ht₀)
  have hι : r.range.subtype.comp (r.rangeRestrict.comp t₀) = τ := hrt
  refine ⟨r.range, r.rangeRestrict.comp t₀, ft, hι, fun XB gB hB => ?_⟩
  haveI := noeth _ ft
  have hinj : Function.Injective r.range.subtype := Subtype.val_injective
  obtain ⟨a, ha, hab⟩ := IntegralPointsContraction.exists_baseChange_factor hB (hι.symm ▸ hK)
  have hzB : (spm r.rangeRestrict ≫ j) ≫ hs.π = spm (r.rangeRestrict.comp t₀) := by
    rw [Category.assoc, ← ht₀, specMap_comp₂₅]
  obtain ⟨Φ, hΦ⟩ := hs.r2 hB hB _ hzB
  have hw := Md.endBaseChange_comp bcHom_holds hab Φ
  have h5 := hs.r5 hB hab hw hΦ
  have e1 : spm r.range.subtype ≫ spm r.rangeRestrict ≫ j = z := by
    rw [← Category.assoc, ← specMap_comp₂₅]; exact hr
  rw [ha, e1, hι] at h5
  have hβ : Md.bcE bcHom_holds hab Φ = β := (hs.r4 hK hK h5 hz).1 rfl
  rw [hβ] at hw
  have hdc : Lie.IsDifferentialOf d d (End.h β) (r.range.subtype (r.rangeRestrict.comp t₀ c) • LinearMap.id) := by
    rw [← RingHom.comp_apply, hι]; exact hd
  obtain ⟨dB, hdB⟩ := lie_down hinj hab Φ β hw _ d hdc
  have hEq : ∀ Ψ : End XB, Md.bcE bcHom_holds hab Ψ = β → Ψ * Ψ - A • Ψ + B • (1 : End XB) = 0 := fun Ψ hΨ => by
    have hE : Md.bcE bcHom_holds hab (Ψ * Ψ - A • Ψ + B • (1 : End XB)) = 0 := by
      simp only [map_add, map_sub, map_mul, map_zsmul, map_one, hΨ, he]
    have h0 := Md.endBaseChange_comp bcHom_holds hab (Ψ * Ψ - A • Ψ + B • (1 : End XB))
    have h1 := Md.endBaseChange_comp bcHom_holds hab (0 : End XB)
    rw [hE] at h0
    rw [map_zero] at h1
    exact IntegralPointsContraction.desc_eq hab (Or.inr hinj) (h0.symm.trans h1)
  exact ⟨Φ, dB, hEq Φ hβ, hdB⟩
end DerivedPatching.EndomorphismCMEquation
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching.EndomorphismCMEquation
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R T : Type} [CommRing R] [CommRing T]
theorem complexMultiplication_iff_hasQuadraticEnd {T' : Type} [CommRing T'] (j : D.I) (m : ℕ) (σ : T →+* T') (s : 𝓞 k →+* T) (X : AbS T' D.g) :
    CMe D j m (σ.comp s) X ↔ HasQuadraticEndScalarDifferential ((m : ℤ) * D.t₀) ((m : ℤ) ^ 2 * D.m₀) (σ ((m : T) * s (D.τ j (D.a : D.O)))) X := by
  rw [map_mul, map_natCast]; rfl
theorem step [IsNoetherianRing T] {K : Type} [Field K] (S : Mod i R) (sT : R →+* T) (τ : T →+* K) (s₀ : 𝓞 k →+* R)
    (u : NaiveModuliObject₃ i T) (o : NaiveModuliObject₃ i K) (j : D.I) (m : ℕ) (hpt : S.pt (τ.comp sT) o = spm τ ≫ S.pt sT u)
    (hc : CMe D j m ((τ.comp sT).comp s₀) o.X) :
    ∃ (B₁ : Subring K) (t : T →+* B₁) (uB : NaiveModuliObject₃ i B₁), t.FiniteType ∧ B₁.subtype.comp t = τ ∧
      S.pt (t.comp sT) uB = spm t ≫ S.pt sT u ∧ ∀ (κ : Type) [Field κ] (ρ : B₁ →+* κ) (v : NaiveModuliObject₃ i κ),
        S.pt (ρ.comp (t.comp sT)) v = spm ρ ≫ S.pt (t.comp sT) uB → CMe D j m ((ρ.comp (t.comp sT)).comp s₀) v.X := by
  obtain ⟨a, ha⟩ := PELLevelCondition.IsLevelBaseChange.of_pt Done.object_baseChange_holds₂ S sT u o hpt
  obtain ⟨hs⟩ := _root_.UnitaryShimuraModels.Hf.exists_homScheme u.X u.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ u.u.pol_isInvertible
    u.u.pol_veryAmple
  rw [RingHom.comp_assoc, complexMultiplication_iff_hasQuadraticEnd] at hc
  obtain ⟨B₁, t, ft, hι, hH⟩ := quadraticEndScalarDifferential_descends hs τ ha.bc hc
  obtain ⟨uB, gB, hB⟩ := (Done.object_baseChange_holds₂ k D T B₁ t).1 i u
  refine ⟨B₁, t, uB, ft, hι, S.pt_bc sT t u uB gB hB, fun κ _ ρ v hv => ?_⟩
  obtain ⟨b, hb⟩ := PELLevelCondition.IsLevelBaseChange.of_pt Done.object_baseChange_holds₂ S (t.comp sT) uB v hv
  have h3 := ce_baseChange hb.bc (hH uB.X gB hB.1)
  have h4 := (complexMultiplication_iff_hasQuadraticEnd j m (ρ.comp t) (sT.comp s₀) v.X).2 h3
  exact h4
end DerivedPatching.EndomorphismCMEquation
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG DerivedPatching.EndomorphismCMEquation
theorem cmSpread : CMSpread := by
  intro k _ _ D i R _ _ s₀ S K _ ψ x o j m hx hc
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  haveI : LocallyOfFiniteType S.π := (Hk.locallyOfFiniteType_and_isSeparated_of_qProj S.qp).1
  haveI := S.cl
  obtain ⟨T, _, fs, _, hr, -⟩ := chart (x (closedPoint K)) Set.univ isOpen_univ trivial
  obtain ⟨tK, htK⟩ := fac fs x hr
  obtain ⟨sT, hsT⟩ := base (fs ≫ S.f)
  have ftT := ftype fs S.f sT hsT
  haveI := noeth sT ftT
  have hxf : x ≫ S.f = spm ψ := by
    show x ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hx, S.pt_over]
  have hψ : tK.comp sT = ψ := specMap_injective₁₁ (by rw [specMap_comp₂₅, hsT, ← Category.assoc, htK, hxf])
  subst hψ
  obtain ⟨u, hu⟩ := S.pt_surj sT (fs ≫ S.c) (by rw [Category.assoc, hsT])
  have hpt : S.pt (tK.comp sT) o = spm tK ≫ S.pt sT u := by rw [hu, ← Category.assoc, htK, hx]
  obtain ⟨B₁, t, uB, ft, hι, hptB, hall⟩ := step S.toMod sT tK s₀ u o j m hpt hc
  refine ⟨B₁, inferInstance, ?_, B₁.subtype, t.comp sT, spm t ≫ fs, ?_, ?_, ?_, fun κ _ ρ v hv => ?_⟩
  · have h1 := (ft.comp ftT).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType ℤ R))
    rw [show (t.comp sT).comp (algebraMap ℤ R) = algebraMap ℤ B₁ from RingHom.ext_int _ _] at h1
    exact RingHom.finiteType_algebraMap.1 h1
  · rw [← RingHom.comp_assoc, hι]
  · rw [← Category.assoc, ← specMap_comp₂₅, hι, htK]
  · rw [Category.assoc, ← hsT, specMap_comp₂₅]
  · refine hall κ ρ v ?_
    rw [hptB, hu, ← hv]; simp only [Category.assoc]
theorem cmDown : CMDown := by
  intro k _ _ D i R _ _ s₀ S K K' _ _ _ ψ σ H Z h a hp U hU hne
  obtain ⟨x, hxU⟩ := hne
  haveI : LocallyOfFiniteType S.π := (Hk.locallyOfFiniteType_and_isSeparated_of_qProj S.qp).1
  haveI := S.cl
  haveI : LocallyOfFiniteType h := MorphismProperty.of_isPullback hp inferInstance
  have hpb : IsPullback (pullback.fst h (spm σ) ≫ a) (pullback.snd h (spm σ)) S.f (spm (σ.comp ψ)) := by
    rw [specMap_comp₂₅]; exact (IsPullback.of_hasPullback h (spm σ)).paste_horiz hp
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := spm σ) x (closedPoint K')
    (Subsingleton.elim _ _)
  obtain ⟨z', o', j, m, e1, e2, e3, e4, e5⟩ := H _ _ _ hpb (pullback.fst h (spm σ) ⁻¹' U)
    (hU.preimage (pullback.fst h (spm σ)).continuous) ⟨y, by simpa [hy] using hxU⟩
  have hwh : (z' ≫ pullback.fst h (spm σ)) ≫ h = spm σ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, e1, Category.id_comp]
  have hwU : (z' ≫ pullback.fst h (spm σ)) (closedPoint K') ∈ U := e2
  obtain ⟨T, _, fs, _, hr, hsub⟩ := chart _ U hU.isOpen hwU
  obtain ⟨τ, hτ⟩ := fac fs _ hr
  obtain ⟨sT, hsT⟩ := base (fs ≫ h)
  have ftT := ftype fs h sT hsT
  haveI := noeth sT ftT
  have hτs : τ.comp sT = σ := specMap_injective₁₁ (by rw [specMap_comp₂₅, hsT, ← Category.assoc, hτ, hwh])
  obtain ⟨u, hu⟩ := S.pt_surj (sT.comp ψ) (fs ≫ a ≫ S.c) (by
    have e : (fs ≫ a ≫ S.c) ≫ S.π = fs ≫ a ≫ S.f := by simp [Sh.f]
    rw [e, hp.w, ← Category.assoc, ← hsT, ← specMap_comp₂₅])
  have hpt : S.pt (τ.comp (sT.comp ψ)) o' = spm τ ≫ S.pt (sT.comp ψ) u := by
    rw [hu, ← RingHom.comp_assoc, hτs, ← e3, ← Category.assoc (spm τ), hτ]
    simp only [Category.assoc]
  have hc : CMe D j m ((τ.comp (sT.comp ψ)).comp s₀) o'.X := by rw [← RingHom.comp_assoc, hτs]; exact e5
  obtain ⟨B₁, t, uB, ft, hι, hptB, hall⟩ := step S.toMod (sT.comp ψ) τ s₀ u o' j m hpt hc
  obtain ⟨ρ, hρ⟩ := exists_section (t.comp sT) (ft.comp ftT)
  have hψ : ρ.comp (t.comp (sT.comp ψ)) = ψ := RingHom.ext fun x => RingHom.congr_fun hρ (ψ x)
  obtain ⟨o, g, ho⟩ := (Done.object_baseChange_holds₂ k D B₁ K ρ).1 i uB
  have hpo := S.pt_bc (t.comp (sT.comp ψ)) ρ uB o g ho
  have hcm := hall K ρ o hpo
  rw [hψ] at hcm hpo
  refine ⟨spm (ρ.comp t) ≫ fs, o, j, m, ?_, hsub ⟨spm (ρ.comp t) (closedPoint K), rfl⟩, ?_, e4, hcm⟩
  · rw [Category.assoc, ← hsT, ← specMap_comp₂₅, show (ρ.comp t).comp sT = RingHom.id K from hρ]
    simp [spm]
  · rw [hpo, hptB, hu, specMap_comp₂₅]
    simp only [Category.assoc]
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
