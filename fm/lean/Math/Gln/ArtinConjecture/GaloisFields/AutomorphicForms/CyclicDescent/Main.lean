import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.BaseCharacter

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

theorem env {B : Base} {D D' : Datum B} (A : F0 D) (A' : F0 D') {k : ℕ} (Y : Cyc A A' (B.p ^ k))
    {Θ : Gal D.K →* ℂˣ} (hΘ : ∀ g : Gal D.K, Θ g = 1 ↔ g.1 ∈ Gal D'.K) :
    Env B.E D.K D'.K (Gal D'.F) B.p where
  pp := B.fp.out
  odd := ⟨B.b, B.hp⟩
  hE a b := Subgroup.mul_mem_iff_of_index_two
    ((IntermediateField.finrank_eq_fixingSubgroup_index Qb B.E).symm.trans B.dE)
  SubfieldLe := D.hEK
  ab x hx y hy := by
    have h := (hΘ ((⟨x, hx⟩ : Gal D.K) * ⟨y, hy⟩ * (⟨x, hx⟩ : Gal D.K)⁻¹ * (⟨y, hy⟩ : Gal D.K)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (Θ _) (Θ _), mul_inv_cancel_right, mul_inv_cancel])
    simpa using h
  comm g hg x hx := by
    have hgF : g ∈ Gal D.F := gal_anti Y.L.hF hg
    have h1 : g * x * g⁻¹ * x⁻¹ ∈ Gal D.K := mul_mem (conj_fix (A.gal g hgF) hx) (inv_mem hx)
    have h2 : g * x * g⁻¹ * x⁻¹ ∈ Gal D'.F := by
      have := mul_mem hg (conj_fix (Y.cF.2.2.2.1 x (gal_anti D.hFK hx)) (inv_mem hg))
      convert this using 1
      group
    have : Gal D'.K = Gal D.K ⊓ Gal D'.F := by
      rw [Y.hK]; exact IntermediateField.fixingSubgroup_sup
    rw [this]
    exact ⟨h1, h2⟩
  cop := ⟨_, A'.cop, fun h hh => pow_rel A'.gal hh⟩
  hc := by
    by_contra hcon
    push Not at hcon
    have h := B.dE
    have e : B.E = ⊥ := (inf_eq_left.2 (fld_le (fun g hg => hcon g hg))).symm.trans D'.hEF
    rw [e, IntermediateField.finrank_bot] at h
    exact absurd h (by norm_num)
  tc L _ h := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le h

theorem split {B : Base} {D D' : Datum B} (A : F0 D) (A' : F0 D') {k : ℕ} (Y : Cyc A A' (B.p ^ k)) {g : AbsGaloisRat}
    (hg : g ∈ Gal D.F) : ∃ x ∈ Gal D.K, ∃ h ∈ Gal D'.F, g = x * h := by
  have h1 := pow_rel A.gal hg
  have h2 : g ^ (B.p ^ k) ∈ Gal D'.F := by
    have := pow_rel (L := D'.F) Y.cF.2.2.2.1 hg
    rwa [relIndex_eq Y.L.hF Y.cF.2.2.1] at this
  obtain ⟨a, b, e⟩ := Int.isCoprime_iff_nat_coprime.2 (show Nat.Coprime
    ((((Gal D.K).relIndex (Gal D.F) : ℕ) : ℤ)).natAbs (((B.p ^ k : ℕ) : ℤ)).natAbs by
      simpa using Nat.Coprime.pow_right k A.cop)
  refine ⟨_, zpow_mem h1 a, _, zpow_mem h2 b, ?_⟩
  rw [← zpow_natCast g, ← zpow_natCast g, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ a, mul_comm _ b, e, zpow_one]

theorem main [CanP] (hI : AutomorphicInputs) : ArtinGalois.Fam.InvariantCyclicDescent := by
  intro B D D' A A' k Y
  obtain ⟨Θ, hker, hord, hgen⟩ := theta (pow_pos B.fp.out.pos k) Y.cK Y.hγ.1 Y.hγ.2
  have V := env A A' Y hker
  have hn : 0 < B.p := B.fp.out.pos
  have le : D.K ≤ D'.K := Y.cK.1
  obtain ⟨-, desc, uniq⟩ := tower hI V (n := B.p) hn k D.K Θ ⟨Y.γ, Y.hγ.1⟩ le_rfl le ⟨hker, hord, hgen⟩
  refine ⟨fun φ' c' hi hγ => ?_, fun φ₁ φ₂ φ' i₁ i₂ b₁ b₂ => ?_⟩
  · have hγE : Y.γ ∈ Gal B.E := gal_anti D.hEK Y.hγ.1
    obtain ⟨φ, c, b, i, -⟩ := desc φ' c' (fun g hg => ac_of_inv hI A' c' hi hg) (hasConjugateParameters_of_conjugate hγE c' c' hγ)
    refine ⟨φ, inv_of_ac hI c fun g hg => ?_, baseChange_of_bb c c' b⟩
    obtain ⟨x, hx, h, hh, rfl⟩ := split A A' Y hg.1
    exact ac_comp V.hE (V.pG le_rfl le hh) (i h hh) (ac_triv hx (gal_anti D.hEK hx) φ)
  · have c₁ : IsAlmostSphericalCuspForm φ₁ := ⟨b₁.1, b₁.2.2.1⟩
    have c₂ : IsAlmostSphericalCuspForm φ₂ := ⟨b₂.1, b₂.2.2.1⟩
    have c' : IsAlmostSphericalCuspForm φ' := ⟨b₁.2.1, b₁.2.2.2.1⟩
    exact span_eq_of_eqv c₁ c₂ (uniq φ₁ φ₂ φ' c₁ c₂ c' (fun g hg => ac_of_inv hI A c₁ i₁ (gal_anti Y.L.hF hg))
      (fun g hg => ac_of_inv hI A c₂ i₂ (gal_anti Y.L.hF hg)) (bb_of_baseChange le b₁) (bb_of_baseChange le b₂))

end ArtinGaloisProofs.InvariantCyclicDescent

theorem ArtinGalois.Fam.cyclicDescent_holds : ArtinGalois.Fam.InvariantDescentImplication := by
  unfold ArtinGalois.Fam.InvariantDescentImplication
  intro _ hI _
  exact ArtinGaloisProofs.InvariantCyclicDescent.main hI
