import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.UnitaryIsobaricSum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Pair

theorem nf_of_le {E L : Fld} [NumberField L] (h : E ≤ L) : NumberField E :=
  { to_charZero := inferInstance
    to_finiteDimensional := Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective }

theorem tower {A B C : Fld} (h1 : A ≤ B) (h2 : B ≤ C) :
    letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2); IsScalarTower A B C := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

section tw
variable {A B C : Fld} [NumberField A] [NumberField B] [NumberField C] (h1 : A ≤ B) (h2 : B ≤ C)

theorem under_under (w : RamanujanSelberg.Pl C) :
    letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
    (w.under (𝓞 B)).under (𝓞 A) = w.under (𝓞 A) := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI := tower h1 h2
  exact HeightOneSpectrum.ext (Ideal.under_under _)

theorem deg_mul (w : RamanujanSelberg.Pl C) :
    letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
    (w.under (𝓞 B)).asIdeal.inertiaDeg (𝓞 A) * w.asIdeal.inertiaDeg (𝓞 B) = w.asIdeal.inertiaDeg (𝓞 A) := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI := tower h1 h2
  haveI : w.asIdeal.LiesOver (w.under (𝓞 B)).asIdeal := ⟨rfl⟩
  exact (Ideal.inertiaDeg_tower (R := 𝓞 A) (w.under (𝓞 B)).asIdeal w.asIdeal).symm

end tw

section glob
variable {k : Fld} [NumberField k]

theorem isSum_of_dat {M : Fld} [NumberField M] (hM : k ≤ M) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (ht : ∀ v, ∀ z ∈ t v, ‖z‖ = 1) (B : RamanujanSelberg.RealIsobaricSum M)
    (hB : letI := ArtinGalois.alg hM; ∀ᶠ w in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      B.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))) : IsSum B := by
  letI := ArtinGalois.alg hM
  have hS : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hu := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) hS
  have hev : ∀ᶠ w : RamanujanSelberg.Pl M in cofinite, ∃ a, B.HasIsobaricSatakeParameters w a ∧ ∀ z ∈ a, ‖z‖ = 1 := by
    filter_upwards [hB, hu] with w hw hwS
    refine ⟨_, hw ⟨w.under (𝓞 k), hwS⟩ rfl, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, ht _ y hy, one_pow]
  haveI := ArtinGaloisProofs.e_e51.infinite_places₄ M
  obtain ⟨w, a, hw, ha⟩ := hev.exists
  refine ⟨unitary_of_sat B hw ha, fun i => ?_⟩
  filter_upwards [hev] with w hw
  obtain ⟨a, ⟨b, hb, -⟩, -⟩ := hw
  exact ⟨b i, hb i⟩

theorem tau_ex [IsCMField k] {k' : Fld} [NumberField k'] (h : k ≤ k')
    (hgal : letI := ArtinGalois.alg h; IsGalois k k') (hab : letI := ArtinGalois.alg h; ∀ a b : k' ≃ₐ[k] k', a * b = b * a)
    (f : RamanujanSelberg.Form k) : ∃ τ : RamanujanSelberg.RealIsobaricSum k', τ.Unitary ∧ letI := ArtinGalois.alg h;
      ∀ (u : RamanujanSelberg.Pl k') a, RamanujanSelberg.Sat (u.under (𝓞 k)) f.φ a → τ.HasIsobaricSatakeParameters u (a.map (· ^ u.asIdeal.inertiaDeg (𝓞 k))) := by
  letI := ArtinGalois.alg h
  haveI : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  haveI := hgal
  haveI : Group.IsSolvable (k' ≃ₐ[k] k') := by first | exact isSolvable_of_comm hab | exact Group.isSolvable_of_comm hab
  have ht : SolubleTowers.IsTower k k' :=
    ArtinGaloisProofs.e_towers.tower (F := k) (K := k') (L := k') (Or.inr ⟨inferInstance, fun y => ⟨y, rfl⟩⟩)
  obtain ⟨τ, -, hU, hsat, -⟩ := ((CyclicBaseChange.baseChangeC k k').1 ht).2 f
  exact ⟨τ, hU, hsat⟩

theorem ae_res {k' M : Fld} [NumberField k'] [NumberField M] (h1 : k ≤ k') (h2 : k' ≤ M)
    {S : Finset (RamanujanSelberg.Pl k)} (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (τ : RamanujanSelberg.RealIsobaricSum k') (hτU : τ.Unitary)
    (hτ : letI := ArtinGalois.alg h1; ∀ (u : RamanujanSelberg.Pl k') (v : {w : RamanujanSelberg.Pl k // w ∉ S}), u.under (𝓞 k) = v.1 →
      τ.HasIsobaricSatakeParameters u ((t v).map (· ^ u.asIdeal.inertiaDeg (𝓞 k))))
    (B : RamanujanSelberg.RealIsobaricSum M) (hBU : B.Unitary)
    (hB : letI := ArtinGalois.alg (h1.trans h2); ∀ᶠ w in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
      B.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))) :
    letI := ArtinGalois.alg h2; EqAtAlmostAllPlaces (isobaricSumDatum B) (res M (isobaricSumDatum τ)) := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  have hS : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hu := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) hS
  show ∀ᶠ w in cofinite, _
  filter_upwards [hB, hu] with w hw hwS
  intro m _
  have hBs := hw ⟨w.under (𝓞 k), hwS⟩ rfl
  have hτs := hτ (w.under (𝓞 k')) ⟨w.under (𝓞 k), hwS⟩ (under_under h1 h2 w)
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hBU]
  unfold ArtinGalois.Pair.res
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hτU, ← ((ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff hBU w _).1 hBs).2,
    ← ((ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff hτU _ _).1 hτs).2, ← deg_mul h1 h2 w]
  simp [ps, Multiset.map_map, ← pow_mul, mul_assoc]

end glob

end ArtinGaloisProofs.BaseChangeExactness
