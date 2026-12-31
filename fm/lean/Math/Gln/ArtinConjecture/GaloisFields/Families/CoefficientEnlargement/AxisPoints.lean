import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.TotallyRealComposite
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticCharacterExt
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Basic
set_option autoImplicit false
set_option linter.style.haveILetI false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l4
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis CanP WeightGroup Oof atv Seed)
open DworkFamily.St (Ql)

def e1 {B : Base} {D : Datum B} (c : Coef B) (A : F0 D) : A.AxisIwasawaAlgebra c →+* Ql B.p :=
  (Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O A.Wax).toRingHom

theorem at0 [CanP] (hF : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) (hs : Seed A c φ) (a : Axis A 𝓕) :
    𝓕.LiesOverAnchor ((e1 c A).comp a.α) ∧ ∀ y, 𝓕.LiesOverAnchor y → y = (e1 c A).comp a.α := by
  have ho : 𝓕.χ0.IsOrigin := (((hF.familyAxis B D A c φ hs).2 𝔊 𝓕.can).2 𝓕).1
  have he : A.EvI 1 (e1 c A) := ⟨fun o => by simp [e1], fun g => by simp [e1]⟩
  obtain ⟨χ, hμ, ha, ha'⟩ := a.cl 1 (e1 c A) φ IsOfFinOrder.one he hs.2.2.2
  have hχ : χ = 𝓕.χ0 := ArtinGaloisProofs.F8R_S.arith_ext (by rw [hμ, ho.1]; rfl) (by rw [ha.2.2.2.1, ho.2])
  subst hχ
  have h := ArtinGaloisProofs.AnchorFamilyExistence.lim_unique ha'.2.1 𝓕.hx0.1.2
  have hx' : 𝓕.LiesOverAnchor ((e1 c A).comp a.α) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨b, rfl⟩ := 𝓕.surj z
    exact RingHom.congr_fun h b
  exact ⟨hx', fun y hy => (hF.familyGermAtOrigin₂ B D c 𝔊 φ 𝓕 ho).2.1.unique hy hx'⟩

section
open NumberField IsDedekindDomain ArtinGaloisProofs.F10_two ArtinGalois.Fam ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
theorem j_eq {B : Base} {D : Datum B} (A : F0 D) (hL : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) {j j' : WeightGroup D →* A.Wax}
    (hj : A.IsWeightToAxisArtinMap j) (hj' : A.IsWeightToAxisArtinMap j') : j = j' := by
  have gen : ∀ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ),
      j (QuotientGroup.mk (atv v x)) = j' (QuotientGroup.mk (atv v x)) := by
    intro v x
    have key : ∀ v0 ∈ D.P, ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v0 ∧
        (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E DworkFamily.St.Qb)) e) ∧ PlaceLiesAbove w D.vv := by
      intro v0 h
      unfold Datum.P at h
      rw [if_pos A.usesPlaceSet] at h
      exact h
    obtain ⟨w, ⟨Pa, hPa, hPa1, hPa2⟩, -, ⟨Pb, hPb, hPb1, hPb2⟩⟩ := key v.1 v.2
    have hkk : D.kk ≤ D.kF := D.hkk
    obtain ⟨P, hP, hPk, hPv, -⟩ := A.small Pb ⟨hPb, hPb2⟩
    have hPF : P.under (𝓞 D.F) = v.1.asIdeal := by
      have e : LieOverSamePlace D.kF Pa P := by
        unfold LieOverSamePlace at hPk ⊢
        rw [← hPk, hPa1, hPb1]
      exact (under_mono (le_sup_right) e).symm.trans hPa2
    have hPvv : Lies P D.vv := ⟨hP, (under_mono hkk hPk).symm.trans hPb2⟩
    have hPp := over_p_of_lies_vv hPvv
    obtain ⟨i, hi, hiP⟩ := exists_emb (v := v.1) hP hPF
    obtain ⟨σ, hσ⟩ := AutomorphyLifting.KrasnerCrystalline.exInd (l := B.p) hP hPp.2
    obtain ⟨ar, ε, r, hl⟩ := hL
    obtain ⟨u, hu, -⟩ := exists_artin_eq_unit_deg_zero hl.1 x
    obtain ⟨g, ⟨hg, -⟩, -⟩ := RegularReciprocity.WeilDeligneComparison₂.img_ex i hi u
    rw [hj.2 ar ε r hl v i σ P hi ⟨hσ, hiP⟩ hPv x u g hg hu, hj'.2 ar ε r hl v i σ P hi ⟨hσ, hiP⟩ hPv x u g hg hu]
  refine MonoidHom.ext fun w => ?_
  exact mem_of_forall_localUnit_mem A (MonoidHom.eqLocus j j') (fun v x => gen v x) w
end

theorem coefficientField_le_of_integers_le {B : Base} {c c' : Coef B} (h : Oof B c.Ep ≤ Oof B c'.Ep) : c.Ep ≤ c'.Ep := by
  have hv : ∀ (E : IntermediateField ℚ_[B.p] (Ql B.p)) (y : Ql B.p), y ∈ Oof B E ↔ y ∈ E ∧ Valued.v y ≤ 1 :=
    fun E y => Iff.rfl
  intro x hx
  have hp1 : (B.p : ℕ) ≠ 0 := (Fact.out : B.p.Prime).ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Valued.v ((B.p : Ql B.p) ^ n * x) ≤ 1 := by
    by_cases hx0 : Valued.v x = 0
    · exact ⟨0, by rw [map_mul, hx0, mul_zero]; exact zero_le_one⟩
    have hb : 1 / (B.p : NNReal) < 1 := by
      rw [div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero hp1)]
      exact_mod_cast (Fact.out : B.p.Prime).one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hx0)) hb
    refine ⟨n, ?_⟩
    rw [map_mul, map_pow, PadicAlgCl.valuation_p]
    calc (1 / (B.p : NNReal)) ^ n * Valued.v x ≤ (Valued.v x)⁻¹ * Valued.v x := by gcongr
      _ = 1 := inv_mul_cancel₀ hx0
  have hpn : ∀ (E : IntermediateField ℚ_[B.p] (Ql B.p)), (B.p : Ql B.p) ^ n ∈ E := fun E =>
    pow_mem (by simpa using E.algebraMap_mem (B.p : ℚ_[B.p])) n
  have hm : (B.p : Ql B.p) ^ n * x ∈ c'.Ep := ((hv _ _).1 (h ((hv _ _).2 ⟨mul_mem (hpn _) hx, hn⟩))).1
  have hp0 : (B.p : Ql B.p) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp1)
  have e : x = ((B.p : Ql B.p) ^ n)⁻¹ * ((B.p : Ql B.p) ^ n * x) := by field_simp
  rw [e]
  exact mul_mem (inv_mem (hpn _)) hm

theorem iwasawaAlgebraMap_congr {O : Type} [CommRing O] {G G' : Type} [CommGroup G] [TopologicalSpace G]
    [CommGroup G'] [TopologicalSpace G'] {φ φ' : G →* G'} (hφ : Continuous φ) (hφ' : Continuous φ') (e : φ = φ') :
    ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id O) φ hφ = ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id O) φ' hφ' := by
  subst e; rfl

theorem iwasawaAlgebraMap_mapCoeff {O O' : Type} [CommRing O] [CommRing O'] {G G' : Type} [CommGroup G] [TopologicalSpace G]
    [CommGroup G'] [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (x : ArtinSoluble.Iwasawa O G) :
    ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id O') φ hφ (ArtinSoluble.Iwasawa.mapCoeff G f x) =
      ArtinSoluble.Iwasawa.mapCoeff G' f (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id O) φ hφ x) := by
  simp only [ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
  exact ArtinSoluble.Iwasawa.push_mapCoeff _ f x

def padicIntPiCastEquiv (p : ℕ) [Fact p.Prime] {d d' : ℕ} (hd : d = d') :
    Multiplicative (Fin d → ℤ_[p]) ≃ₜ* Multiplicative (Fin d' → ℤ_[p]) := by
  subst hd; exact ContinuousMulEquiv.refl _

theorem padicIntPiCastEquiv_apply (p : ℕ) [Fact p.Prime] {d d' : ℕ} (hd : d = d') (y : Multiplicative (Fin d → ℤ_[p])) :
    padicIntPiCastEquiv p hd y = Multiplicative.ofAdd fun i => y.toAdd (Fin.cast hd.symm i) := by
  subst hd; rfl

end ArtinGaloisProofs.rk_l4
