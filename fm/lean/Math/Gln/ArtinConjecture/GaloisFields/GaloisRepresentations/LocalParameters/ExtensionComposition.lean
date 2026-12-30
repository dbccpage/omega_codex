import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.NearSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a12
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

def extComp {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e.f.comp j.f
  cont := e.cont.comp j.cont
  b := j.b.trans e.b
  comm a := by
    show e.b (j.b (algebraMap _ _ a)) = algebraMap _ _ (e.f (j.f a))
    rw [j.comm, e.comm]

theorem extComp_im {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) {g'' : z.W} {g' : y.W} {g : x.W}
    (h1 : e.Im g'' g') (h2 : j.Im g' g) : (extComp j e).Im g'' g := fun c => by
  show e.b (j.b (g.1.1 c)) = g''.1.1 (e.b (j.b c))
  rw [h2 c, h1 (j.b c)]

theorem extComp_over {k K M : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField M] (h1 : k ≤ K) (h2 : K ≤ M)
    {v : RamanujanSelberg.Pl k} {u : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl M} (j : LocalCorrespondence.Ext (lf v) (lf u)) (e : LocalCorrespondence.Ext (lf u) (lf w))
    (hj : letI := ArtinGalois.alg h1; j.Over) (he : letI := ArtinGalois.alg h2; e.Over) :
    letI := ArtinGalois.alg (h1.trans h2); (extComp j e).Over := by
  intro a
  show e.f (j.f _) = _
  rw [hj a, he]
  rfl

theorem ae_trans' {F : Type} [Field F] [NumberField F] {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h1.and h2).mono fun _ h m hm => (h.1 m hm).trans (h.2 m hm)

theorem ae_symm' {F : Type} [Field F] [NumberField F] {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a :=
  h.mono fun _ h m hm => (h m hm).symm

theorem layers_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K)
    {τ : RamanujanSelberg.RealIsobaricSum k} {SK : RamanujanSelberg.RealIsobaricSum K} (hlay : ArtinGalois.BrauerParameterFamilies.Layers k L τ)
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ))) : ArtinGalois.BrauerParameterFamilies.Layers K L SK := by
  intro M _ hM hl
  obtain ⟨SM, hSM, hae⟩ := hlay M (h1.trans hM) ⟨h1.trans hM, hl.2.1, hl.2.2⟩
  refine ⟨SM, hSM, ?_⟩
  have h3 : (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (res M (isobaricSumDatum SK)) (res M (letI := ArtinGalois.alg h1; res K (isobaricSumDatum τ)))) := by
    letI := ArtinGalois.alg hM; letI := ArtinGalois.alg h1
    exact ArtinGaloisProofs.e_s3.ae_res hAE
  rw [ArtinGaloisProofs.e_s3.res_res h1 hM] at h3
  letI := ArtinGalois.alg hM
  exact ae_trans' hae (ae_symm' h3)

theorem unrIn_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    {u : RamanujanSelberg.Pl k} {u' : RamanujanSelberg.Pl K} (hu' : letI := ArtinGalois.alg h1; u'.asIdeal.under (𝓞 k) = u.asIdeal)
    (h : ArtinGalois.BrauerParameterFamilies.UnrIn k L (h1.trans h2) u) : ArtinGalois.BrauerParameterFamilies.UnrIn K L h2 u' := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro P hP
  have hP' : P.asIdeal.under (𝓞 k) = u.asIdeal := by
    rw [← hu', ← hP]; rfl
  have he := h P hP'
  haveI : P.asIdeal.LiesOver u'.asIdeal := ⟨hP.symm⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 L) u'.asIdeal P.asIdeal
  rw [he] at ht
  exact (mul_eq_one.1 ht.symm).2

theorem galois_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    (hg : letI := ArtinGalois.alg (h1.trans h2); IsGalois k L) : letI := ArtinGalois.alg h2; IsGalois K L := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsGalois.tower_top_of_isGalois k K L

end ArtinGaloisProofs.a12
