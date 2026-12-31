import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.UnitaryIsobaricSum
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EulerProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.datB
open DworkFamily.St ArtinGalois.Pair ArtinGalois.Aut ArtinGaloisProofs.WeakTransferDataEquality

theorem under_under' {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E'] (hE : k ≤ E) (h : E ≤ E')
    (w : RamanujanSelberg.Pl E') :
    (letI := ArtinGalois.alg h; letI := ArtinGalois.alg hE; (w.under (𝓞 E)).under (𝓞 k)) =
      (letI := ArtinGalois.alg (hE.trans h); w.under (𝓞 k)) := by
  let _ := ArtinGalois.alg hE
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg (hE.trans h)
  ext x; rfl

theorem deg_mul {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E'] (hE : k ≤ E) (h : E ≤ E')
    (w : RamanujanSelberg.Pl E') :
    (letI := ArtinGalois.alg (hE.trans h); w.asIdeal.inertiaDeg (𝓞 k)) =
      (letI := ArtinGalois.alg h; letI := ArtinGalois.alg hE; (w.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 k)) *
      (letI := ArtinGalois.alg h; w.asIdeal.inertiaDeg (𝓞 E)) := by
  let _ := ArtinGalois.alg hE
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg (hE.trans h)
  have : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : IsScalarTower (𝓞 k) (𝓞 E) (𝓞 E') :=
    IsScalarTower.of_algebraMap_eq fun a => RingOfIntegers.ext (IsScalarTower.algebraMap_apply k E E' a)
  exact Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 E) (q := w.asIdeal.under (𝓞 E)) (r := w.asIdeal)

theorem ps_map_pow (a : Multiset ℂ) (p m : ℕ) : ps (a.map (· ^ p)) m = ps a (p * m) := by
  simp [ps, Multiset.map_map, ← pow_mul]

theorem eventually_cofinite_notMem_finset {F : Type} [Field F] [NumberField F] (S : Finset (RamanujanSelberg.Pl F)) : ∀ᶠ v in cofinite, v ∉ S := by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  exact hv

theorem zero_map {a : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) (p : ℕ) : (0 : ℂ) ∉ a.map (· ^ p) := by
  intro h0
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
  have e := congrArg norm hz0
  rw [norm_pow, ha z hz, one_pow, norm_zero] at e
  exact one_ne_zero e

theorem norm_map {a : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) (p : ℕ) : ∀ z ∈ a.map (· ^ p), ‖z‖ = 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, ha y hy, one_pow]

section
variable {k E : Fld} [NumberField k] [NumberField E] {S : Finset (RamanujanSelberg.Pl k)}

theorem baseChange_tot (hE : k ≤ E) (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) {A : RamanujanSelberg.RealIsobaricSum E} (hA : A.Unitary)
    (hbc : ArtinGalois.EntirenessBoundedConductor.IsBC hE t A) :
    let _ := ArtinGalois.alg hE
    ∀ᶠ w : RamanujanSelberg.Pl E in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      (∀ i, ∃ b, RamanujanSelberg.Sat w (A.f i).φ b) ∧ tot A w = (t v).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)) := by
  let _ := ArtinGalois.alg hE
  have hb : ∀ᶠ w : RamanujanSelberg.Pl E in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      A.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k)) := hbc
  filter_upwards [hb] with w hw v hv
  obtain ⟨h1, h2⟩ := (isobaric_satake_iff hA w _).1 (hw v hv)
  exact ⟨h1, h2.symm⟩

theorem isSum_of_weakBaseChange (hE : k ≤ E) (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (ht : ∀ v, ∀ z ∈ t v, ‖z‖ = 1)
    {A : RamanujanSelberg.RealIsobaricSum E} (hbc : ArtinGalois.EntirenessBoundedConductor.IsBC hE t A) : IsSum A := by
  let _ := ArtinGalois.alg hE
  have hb : ∀ᶠ w : RamanujanSelberg.Pl E in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      A.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k)) := hbc
  have key := (under_ae (K := E) (eventually_cofinite_notMem_finset S)).and hb
  obtain ⟨w, hw1, hw2⟩ := key.exists
  refine ⟨ArtinGaloisProofs.BaseChangeExactness.unitary_of_sat A (hw2 ⟨_, hw1⟩ rfl) (norm_map (ht _) _), fun i => ?_⟩
  filter_upwards [key] with u hu
  obtain ⟨b, hb', -⟩ := hu.2 ⟨_, hu.1⟩ rfl
  exact ⟨b i, hb' i⟩
end

section
variable {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E'] {S : Finset (RamanujanSelberg.Pl k)}

theorem ae_baseChange_of_weakBaseChange_tower (hE : k ≤ E) (h : E ≤ E') (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) {A : RamanujanSelberg.RealIsobaricSum E}
    {B : RamanujanSelberg.RealIsobaricSum E'} (hA : A.Unitary) (hB : B.Unitary) (hbA : ArtinGalois.EntirenessBoundedConductor.IsBC hE t A)
    (hbB : ArtinGalois.EntirenessBoundedConductor.IsBC (hE.trans h) t B) : letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum B) (res E' (isobaricSumDatum A)) := by
  let _ := ArtinGalois.alg hE
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg (hE.trans h)
  have h1 := under_ae (K := E') (baseChange_tot hE t hA hbA)
  have h2 := baseChange_tot (hE.trans h) t hB hbB
  have h3 : ∀ᶠ w : RamanujanSelberg.Pl E' in cofinite, w.under (𝓞 k) ∉ S := under_ae (eventually_cofinite_notMem_finset S)
  show ∀ᶠ w in cofinite, ∀ m, 0 < m → isobaricSumDatum B w m = res E' (isobaricSumDatum A) w m
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3 m _
  have e1 := (hw1 ⟨_, hw3⟩ (under_under' hE h w)).2
  have e2 := (hw2 ⟨_, hw3⟩ rfl).2
  have d := deg_mul hE h w
  show isobaricSumDatum B w m = isobaricSumDatum A (w.under (𝓞 E)) (w.asIdeal.inertiaDeg (𝓞 E) * m)
  rw [sumDatum_eq_powerSum_total hB, sumDatum_eq_powerSum_total hA, e1, e2, ps_map_pow, ps_map_pow, d, mul_assoc]

theorem weakBaseChange_of_ae (hE : k ≤ E) (h : E ≤ E') (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ)
    (ht : ∀ v, ∀ z ∈ t v, ‖z‖ = 1) {A : RamanujanSelberg.RealIsobaricSum E} {B : RamanujanSelberg.RealIsobaricSum E'} (hA : A.Unitary) (hB : IsSum B)
    (hbA : ArtinGalois.EntirenessBoundedConductor.IsBC hE t A) (hae : letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum B) (res E' (isobaricSumDatum A))) :
    ArtinGalois.EntirenessBoundedConductor.IsBC (hE.trans h) t B := by
  let _ := ArtinGalois.alg hE
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg (hE.trans h)
  have h1 := under_ae (K := E') (baseChange_tot hE t hA hbA)
  have hae' : ∀ᶠ w : RamanujanSelberg.Pl E' in cofinite, ∀ m, 0 < m → isobaricSumDatum B w m = res E' (isobaricSumDatum A) w m := hae
  show ∀ᶠ w : RamanujanSelberg.Pl E' in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      B.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))
  filter_upwards [h1, sph_all hB.2, hae'] with w hw1 hs hw3 v hv
  have e1 := (hw1 v ((under_under' hE h w).trans hv)).2
  have d := deg_mul hE h w
  refine (isobaric_satake_iff hB.1 w _).2 ⟨hs, (eq_of_ps (zero_tot hs) (zero_map (ht v) _) fun m hm => ?_).symm⟩
  rw [← sumDatum_eq_powerSum_total hB.1, hw3 m hm]
  show isobaricSumDatum A (w.under (𝓞 E)) (w.asIdeal.inertiaDeg (𝓞 E) * m) = _
  rw [sumDatum_eq_powerSum_total hA, e1, ps_map_pow, ps_map_pow, d, mul_assoc]
end

end ArtinGaloisProofs.datB
