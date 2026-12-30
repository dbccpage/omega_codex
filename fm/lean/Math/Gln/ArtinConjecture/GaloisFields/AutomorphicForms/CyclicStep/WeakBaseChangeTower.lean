import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.suppK1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open DworkFamily.St (Fld)

theorem ae_tr' {F : Type} [Field F] [NumberField F] {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h1, h2] with v e1 e2 m hm
  rw [e1 m hm, e2 m hm]

theorem ae_res' {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {a b : Dat F}
    (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h] with w hw m hm
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) hm)

theorem res_res2 {k K M : Fld} [NumberField k] [NumberField K] [NumberField M] (h : k ≤ K) (hKM : K ≤ M)
    (a : Dat k) :
    (letI := ArtinGalois.alg hKM; res M (letI := ArtinGalois.alg h; res K a)) = (letI := ArtinGalois.alg (h.trans hKM); res M a) := by
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg hKM
  let _ := ArtinGalois.alg (h.trans hKM)
  have hT : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a ((w.under (𝓞 K)).under (𝓞 k)) ((w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 k) * (w.asIdeal.inertiaDeg (𝓞 K) * m)) =
    a (w.under (𝓞 k)) (w.asIdeal.inertiaDeg (𝓞 k) * m)
  have hu : (w.under (𝓞 K)).under (𝓞 k) = w.under (𝓞 k) := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 M) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu, hf, mul_assoc]

theorem restrict_datum_self {K : Fld} [NumberField K] (a : Dat K) : (letI := ArtinGalois.alg (le_refl K); res K a) = a := by
  let _ := ArtinGalois.alg (le_refl K)
  have hT : IsScalarTower (𝓞 K) (𝓞 K) (𝓞 K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K) * m) = a w m
  have hu : w.under (𝓞 K) = w := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 K) (T := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu] at hf
  have hpos : 0 < w.asIdeal.inertiaDeg (𝓞 K) := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := K) (K := K) w
  have h1 : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    have := hf
    nlinarith
  rw [hu, h1, one_mul]

theorem ae_self' {F : Type} [Field F] [NumberField F] (a : Dat F) : EqAtAlmostAllPlaces a a :=
  Eventually.of_forall fun _ _ _ => rfl

theorem up_steps (hSE : ArtinGalois.BoundedStepLemmas.StepEx) {k : Fld} [NumberField k] (A : RamanujanSelberg.RealIsobaricSum k) (hA : IsSum A) {E : Fld}
    (hs : ArtinGalois.TopFieldSteps.StepsTC k E) :
    ∃ (hE : k ≤ E) (_ : NumberField E) (A' : RamanujanSelberg.RealIsobaricSum E), IsSum A' ∧
      (letI := ArtinGalois.alg hE; EqAtAlmostAllPlaces (isobaricSumDatum A') (res E (isobaricSumDatum A))) := by
  induction hs with
  | refl =>
    refine ⟨le_refl k, inferInstance, A, hA, ?_⟩
    rw [restrict_datum_self]
    exact ae_self' _
  | @tail b c _ hbc ih =>
    obtain ⟨hb, _, B, hB, hBae⟩ := ih
    obtain ⟨h, _, _, hTC, hG, hp⟩ := hbc
    letI := ArtinGalois.alg h
    obtain ⟨C, hC, hCae⟩ := hSE _ _ hTC hG hp B hB
    refine ⟨hb.trans h, inferInstance, C, hC, ?_⟩
    have h2 := ae_res' (K := c) hBae
    rw [res_res2 hb h] at h2
    exact ae_tr' hCae h2

end ArtinGaloisProofs.suppK1
