import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Mathlib.RingTheory.IntegralClosure.GoingDown
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam ArtinGalois.Fam.F12_zero
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem containsBadPlacesAbove_of_seed {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} [CanP] (h : Seed A c φ0) (h' : Seed A' c φ0') : ContainsBadPlacesAbove D D' := by
  intro v' v hov hv
  obtain ⟨P, -, h1, h2⟩ := hov
  have hp := (h.2.1 v).1 hv
  rw [← h2, Ideal.mem_comap, map_natCast] at hp
  refine (h'.2.1 v').2 ?_
  rw [← h1, Ideal.mem_comap, map_natCast]
  exact hp

theorem comap_component_eq_diag [CanP] {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕' : FamilyThroughAnchor 𝔊' φ0'} (up : Up) (af : FamilyThroughAnchorTheorems) (Q : Ideal 𝓕'.TT)
    (hQ : Y.IsBaseChangedComponent 𝓕' Q) : Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = Y.diag c := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, -, hfin, -⟩ := (af B D' c H C 𝓕'.can h0).2 φ0' 𝓕'
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.sr_normal (D := D') c
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.sr_normal (D := D) c
  have : FaithfulSMul (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((ArtinGaloisProofs.F9o_uniq.alg_inj 𝓕').comp 𝓕'.inj)
  have : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT := Algebra.IsIntegral.of_finite _ _
  obtain ⟨⟨hQp, hle⟩, hmin⟩ := hQ
  have : (Y.diag c).IsPrime := RingHom.ker_isPrime _
  have hd : Y.diag c ≤ Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) := Ideal.map_le_iff_le_comap.1 hle
  have : Q.LiesOver (Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)) := ⟨rfl⟩
  obtain ⟨P, hPQ, hP, hPd⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hd
  have hQP : Q ≤ P := hmin ⟨hP, Ideal.map_le_iff_le_comap.2 hPd.over.le⟩ hPQ
  rw [le_antisymm hQP hPQ]
  exact hPd.over.symm

end ArtinGaloisProofs.F12_zero

open ArtinGalois.Fam ArtinGalois.Fam.F12_zero ArtinGaloisProofs.F12_zero in
theorem ArtinGalois.Fam.F12_zero.n_join_holds : ArtinGalois.Fam.F12_zero.N_join := by
  unfold ArtinGalois.Fam.F12_zero.N_join
  intro hP hC hK
  unfold ArtinGalois.Fam.N_F12_0
  intro _ up hI _ hS af hRec B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' _ hb
  obtain ⟨hbij, hW, hν⟩ := hP B D D' c A A' f Y φ0' hSd'
  obtain ⟨π, hq, hρ⟩ := perm_exists Y
  let G : Gd Y := { π := π, bij := hbij, hW := hW, hν := hν, hq := hq, hρ := hρ, hS := fun v => generatorActionOnPlaces_mem_iff Y hSd' }
  have hle := containsBadPlacesAbove_of_seed hSd hSd'
  obtain ⟨φ, hφ, hφs⟩ := G.fA hI hS up af hRec hP hC hSd' hle hb
  obtain ⟨g, hg, hπ⟩ := G.gam_mk up af φ hφ hφs
  refine ⟨⟨g, hg, fun g' hg' => gam_unique up af hg hg'⟩, fun g' hg' a => ?_, fun hspl => ⟨?_, ?_⟩⟩
  · rw [gam_unique up af hg hg']
    exact G.t0_gam hS up af hle hb hπ a
  · exact hK hS hP B D D' c A A' f Y φ0 φ0' hSd hSd' hspl
  · exact fun Q hQ => comap_component_eq_diag Y up af Q hQ
