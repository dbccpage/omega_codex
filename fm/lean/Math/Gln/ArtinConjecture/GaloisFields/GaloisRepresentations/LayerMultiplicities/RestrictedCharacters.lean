import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.SurjectiveWeilExtension
import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.IntermediateChains
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.Adjointness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CharacterMultiplicities.CompositeExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.InductionRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

def Good {F : Fld} [NumberField F] {u : RamanujanSelberg.Pl F} {m : ℕ} (X : LocalCorrespondence.WD (lf u) m) {E : Fld} [NumberField E]
    (ψ : Fam E) (w : RamanujanSelberg.Pl E) (e : LocalCorrespondence.Ext (lf u) (lf w)) : Prop :=
  ∃ hn : ψ.n = m, ∀ U : LocalCorrespondence.WD (lf w) m, LocalCorrespondence.WD.IsRes e X U → ∀ (μ : (lf u).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ),
    IsOpen {g | μ g = 1} → (∀ g' g, e.Im g' g → μ' g' = μ g) → mult (hn ▸ ψ.fin w : LocalCorrespondence.WD (lf w) m) μ' = mult U μ'

def Q {F : Fld} [NumberField F] {u : RamanujanSelberg.Pl F} {m : ℕ} (r : LocalCorrespondence.Rec) (A : RamanujanSelberg.RealIsobaricSum F) (X : LocalCorrespondence.WD (lf u) m)
    (i : Qb →+* (lf u).Kb) (E : Fld) [NumberField E] (hFE : F ≤ E) : Prop :=
  ∀ SE : RamanujanSelberg.RealIsobaricSum E, IsSum SE → (letI := ArtinGalois.alg hFE; EqAtAlmostAllPlaces (isobaricSumDatum SE) (res E (isobaricSumDatum A))) → ∀ ψ : Fam E, OfSum r SE ψ →
    letI := ArtinGalois.alg hFE; ∀ (w : RamanujanSelberg.Pl E) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.under (𝓞 F) = u → e.Over →
      RegularReciprocity.St.Over w (e.b.toRingHom.comp i) → Good X ψ w e

def RelativeDecompositionGroup (E : Fld) {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) (L : Fld) : Subgroup AbsGaloisRat :=
  Subgroup.closure {g | g ∈ Gal E ∧ ∃ t, RegularReciprocity.St.IsWeilGroupImage i t g} ⊔ Gal L

theorem mult_cast' {x : LocalCorrespondence.LF} {a b : ℕ} (h : a = b) (V : LocalCorrespondence.WD x a) (μ : x.W →* ℂˣ) :
    mult (h ▸ V : LocalCorrespondence.WD x b) μ = mult V μ := by
  subst h; rfl

theorem ae_symm' {K : Type} [Field K] [NumberField K] {a b : Dat K} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a :=
  h.mono fun _ hv k hk => (hv k hk).symm

theorem ae_trans' {K : Type} [Field K] [NumberField K] {a b c : Dat K} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun _ hv k hk => (hv.1 k hk).trans (hv.2 k hk)

theorem res_open (hS : LocalCorrespondence.LocalDataNonempty) (hRC : ArtinGalois.CharacterRestrictionTraces.ResChar) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (μ : x.W →* ℂˣ)
    (μ' : y.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hμμ' : ∀ g' g, e.Im g' g → μ' g' = μ g) : IsOpen {g | μ' g = 1} := by
  obtain ⟨μ₁, ho, h1⟩ := hRC x y e μ hμ
  have : μ' = μ₁ := by
    ext t
    obtain ⟨g, hg⟩ := (hS.2.1 x y e t).exists
    rw [hμμ' t g hg, h1 t g hg]
  rw [this]; exact ho

theorem im_split {x y z : LocalCorrespondence.LF} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) (e : LocalCorrespondence.Ext x z)
    (hb : ∀ a, e.b a = e1.b (e0.b a)) {g'' : z.W} {g' : y.W} {g : x.W} (h : e.Im g'' g) (h1 : e1.Im g'' g') :
    e0.Im g' g := by
  intro a
  apply e1.b.injective
  rw [h1, ← hb, h, hb]

theorem im_join {x y z : LocalCorrespondence.LF} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) (e : LocalCorrespondence.Ext x z)
    (hb : ∀ a, e.b a = e1.b (e0.b a)) {g'' : z.W} {g' : y.W} {g : x.W} (h0 : e0.Im g' g) (h1 : e1.Im g'' g') :
    e.Im g'' g := by
  intro a
  rw [hb, hb, h0, h1]

theorem res_at' {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] {φ : Fam E}
    {θ : Fam K} (hθ : Res φ θ) (w' : RamanujanSelberg.Pl K) (w : RamanujanSelberg.Pl E) (hw : w'.under (𝓞 E) = w) (es : LocalCorrespondence.Ext (lf w) (lf w'))
    (hes : es.Over) : ∃ hn : φ.n = θ.n, LocalCorrespondence.WD.IsRes es (hn ▸ φ.fin w : LocalCorrespondence.WD (lf w) θ.n) (θ.fin w') := by
  subst hw; exact ⟨hθ.1, hθ.2.1 w' es hes⟩

theorem ae_up {k K M : Fld} [NumberField k] [NumberField K] [NumberField M] (h1 : k ≤ K) (hM : K ≤ M)
    {τ : RamanujanSelberg.RealIsobaricSum k} {SK : RamanujanSelberg.RealIsobaricSum K} {SM : RamanujanSelberg.RealIsobaricSum M}
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ)))
    (hAE' : letI := ArtinGalois.alg (h1.trans hM); EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ))) :
    letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum SK)) := by
  have h3 : (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (res M (isobaricSumDatum SK)) (res M (letI := ArtinGalois.alg h1; res K (isobaricSumDatum τ)))) := by
    letI := ArtinGalois.alg hM; letI := ArtinGalois.alg h1
    exact ArtinGaloisProofs.e_s3.ae_res hAE
  rw [ArtinGaloisProofs.e_s3.res_res h1 hM] at h3
  letI := ArtinGalois.alg hM
  exact ae_trans' hAE' (ae_symm' h3)

theorem ram_mid {E E' L : Fld} [NumberField E] [NumberField E'] [NumberField L] (h1 : E ≤ E') (h2 : E' ≤ L)
    {w : RamanujanSelberg.Pl E} {w' : RamanujanSelberg.Pl E'} (hw' : letI := ArtinGalois.alg h1; w'.under (𝓞 E) = w)
    (h : ArtinGalois.BrauerParameterFamilies.UnrIn E L (h1.trans h2) w) : letI := ArtinGalois.alg h1; w'.asIdeal.ramificationIdx (𝓞 E) = 1 := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower E E' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower (𝓞 E) (𝓞 E') (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.BaseChangeFibres.exists_over (F := E') (K := L) w'
  have hPw : P.asIdeal.under (𝓞 E) = w.asIdeal := by
    rw [← hw', ← hP]
    exact (Ideal.under_under P.asIdeal).symm
  have he := h P hPw
  haveI : P.asIdeal.LiesOver w'.asIdeal := ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hP).symm⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 E) (S := 𝓞 E') (T := 𝓞 L) w'.asIdeal P.asIdeal
  rw [he] at ht
  exact (mul_eq_one.1 ht.symm).1

theorem under_two' {F K M : Type} [Field F] [Field K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] (x : RamanujanSelberg.Pl M) :
    (x.under (𝓞 K)).under (𝓞 F) = x.under (𝓞 F) := by
  have : IsScalarTower (𝓞 F) (𝓞 K) (𝓞 M) :=
    IsScalarTower.of_algebraMap_eq fun a => RingOfIntegers.ext (IsScalarTower.algebraMap_apply F K M a)
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact Ideal.under_under x.asIdeal

end ArtinGaloisProofs.layerMult
