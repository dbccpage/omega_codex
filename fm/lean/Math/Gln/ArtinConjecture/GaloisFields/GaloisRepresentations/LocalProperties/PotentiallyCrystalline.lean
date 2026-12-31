import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.RamificationAwayFromP
set_option autoImplicit false
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}

theorem res_spec' (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

theorem res_conj {j j' : Qb →+* Ql p} {γ : Γ p} (hγ : ∀ x, j' x = γ (j x)) (g : Γ p) :
    res j' g = res j (γ⁻¹ * g * γ) := by
  ext x
  apply j.injective
  have h1 := res_spec' j (γ⁻¹ * g * γ) x
  have h2 := res_spec' j' g x
  rw [hγ, hγ] at h2
  rw [h1, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h2]
  simp

theorem isPotentiallyCrystallineAt_over_p (hAD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence) (d4 : I4 d3) (P : Ideal Zb) (hP : Over p P) :
    ArtinGalois.Loc.IsPotentiallyCrystallineAt d2.k P d4.r := by
  haveI := d4.cm
  have hl := d4.linked
  have hrep := isRep d4
  refine ⟨⟨fun a ha b hb => hrep.1 a ha.2 b hb.2, hrep.2.mono inf_le_right⟩, ?_⟩
  obtain ⟨hPm, hpP⟩ := hP
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hPm hpP
  obtain ⟨v, hv⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal d2.k hPm
  obtain ⟨i, hi, hind, -⟩ := exists_map_weilGroup_local hPm hv
  obtain ⟨a, ε, rc, hL⟩ := hAD.1.2.2.1
  obtain ⟨σ, hσ⟩ := hAD.2.1 d2.k d4.f.n d4.f.φ v d4.f.cusp hl.pol.1
  have hpv : (p : 𝓞 d2.k) ∈ v.asIdeal := by
    rw [hv, Ideal.mem_comap, map_natCast]; exact hpP
  obtain ⟨r, N, hWD, -, hfull⟩ := (hl.bel.2.2.2 a ε rc hL v σ i hσ hi).2 hpv j P ⟨hj, hind⟩
  obtain ⟨u, X, -, -, -, hNX, -⟩ := hfull trivial
  have hN0 : N = 0 := by
    rw [(hl.nomon v).2 a ε rc hL σ hσ, mul_zero] at hNX
    have h1 : N.map d3.ι = 0 := by
      have := congrArg (· * X⁻¹.val) hNX
      simpa [mul_assoc, ← Units.val_mul] using this
    ext a b
    have := congrFun (congrFun h1 a) b
    simpa using this
  obtain ⟨H', hle, hcr⟩ := ((PadicHodge.weilDeligneProperties_holds p).cris _ _ _ r N hWD).1.2 hN0
  obtain ⟨k', hk', fk', hH'⟩ := (PadicHodge.trans p).exact P j d2.k hj inferInstance H' hle hcr.1.1
  refine ⟨k', hk', fk', fun j' hj' => ?_⟩
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans p).conj P j j' hj hj'
  have hopen : IsOpen (localGaloisSubgroup j' k' P : Set (Γ p)) := ((PadicHodge.trans p).op P j' k' hj' fk').1
  refine ((PadicHodge.local_admissibility_laws p).res _ (localGaloisSubgroup j k' P) (localGaloisSubgroup j' k' P) (pullbackToLocalGalois j d4.r) (pullbackToLocalGalois j' d4.r) 1 γ hopen ?_ ?_).1 ?_
  · intro g hg
    rw [localGaloisSubgroup, Subgroup.mem_comap] at hg ⊢
    rw [← res_conj hγ]
    exact hg
  · intro g _
    simp [pullbackToLocalGalois, res_conj hγ]
  · have : localGaloisSubgroup j k' P = H' := hH'
    rw [this]
    exact hcr

end ArtinGaloisProofs.FormLocalProperties
