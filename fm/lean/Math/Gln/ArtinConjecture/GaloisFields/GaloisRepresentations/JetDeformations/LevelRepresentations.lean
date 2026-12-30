import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.UniformLimit
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLiftsAboveP
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem mf_map_dmap {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (X : Matrix (Fin n) (Fin n) (DualNumber R)) :
    mf (X.map (dmap φ)) = (mf X).map φ := by
  ext i j; simp [mf]

theorem ms_map_dmap {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (X : Matrix (Fin n) (Fin n) (DualNumber R)) :
    ms (X.map (dmap φ)) = (ms X).map φ := by
  ext i j; simp [ms]

theorem fst_of_max {x : DualNumber E} (h : x ∈ maximalIdeal (DualNumber E)) : x.fst = 0 := by
  by_contra hx
  exact (mem_maximalIdeal _).1 h (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 hx))

theorem fst_psi {x : DualNumber E} {o : OE E} (h : x - algebraMap E _ (toE E o) ∈ maximalIdeal (DualNumber E))
    {c : E} {y : DualNumber (OE E)} (hy : dmap (toE E) y = scale₃ c x) : y.fst = o := by
  have h1 := fst_of_max h
  rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, sub_eq_zero] at h1
  have h2 := congrArg TrivSqZeroExt.fst hy
  rw [dualNumberMap_fst₄, dualNumberScale_fst, h1] at h2
  exact integersToField_injective₃ h2

variable {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {A₀ : CompleteNoetherianLocalAlgebra E}

theorem jac_pow_bot {R : Type} [CommRing R] [IsLocalRing R] {J : ℕ} (hJ : 1 ≤ J) :
    Ring.jacobson (R ⧸ Ring.jacobson R ^ J) ^ J = ⊥ := by
  have hne : Ring.jacobson R ^ J ≠ ⊤ := by
    intro h
    have h1 : Ring.jacobson R ^ J ≤ Ring.jacobson R := Ideal.pow_le_self (by omega)
    rw [h, top_le_iff, IsLocalRing.ringJacobson_eq_maximalIdeal] at h1
    exact (maximalIdeal.isMaximal R).ne_top h1
  rw [← ArtinGaloisProofs.LiftingIterationStep.jac_quot _ hne, ← Ideal.map_pow, Ideal.map_quotient_self]

set_option maxHeartbeats 800000 in
theorem level (ψ : A₀.R →+* DualNumber (OE E))
    (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R) (hL : LimLift p δ s F Q ρ₀) {R : Type} [CommRing R] [Finite R] (π : OE E →+* R) :
    ∃ W : ℕ → G → GL (Fin p) (DualNumber R),
      (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), IsTwistedGroupHom (chi δ) (Gal F) (W n) ∧
        (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → W n g = 1) ∧
        ∀ P : Ideal Zb, P.IsMaximal → ¬ (Q n).S p F P → ∀ g ∈ Ine P ⊓ Gal F, W n g = 1) ∧
      ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), W n (g n) =
        Matrix.GeneralLinearGroup.map (dmap π) (Matrix.GeneralLinearGroup.map ψ (ρ₀ g)) := by
  let qm : DualNumber (OE E) →+* DualNumber R := dmap π
  let ψm := qm.comp ψ
  have hfin : Finite (A₀.R ⧸ RingHom.ker ψm) := by
    have : Finite (DualNumber R) := inferInstanceAs (Finite (R × R))
    exact Finite.of_injective _ (RingHom.kerLift_injective ψm)
  obtain ⟨J, hJ1, hJ⟩ := max_pow_le (RingHom.ker ψm) hfin
  have hjac : Ring.jacobson A₀.R = maximalIdeal A₀.R := IsLocalRing.ringJacobson_eq_maximalIdeal _
  obtain ⟨σ, hσ1, hσ2⟩ := hL.lev J
  let ψb : A₀.R ⧸ Ring.jacobson A₀.R ^ J →+* DualNumber R :=
    Ideal.Quotient.lift _ ψm (fun a ha => by rw [hjac] at ha; exact hJ ha)
  have hb : ∀ a, ψb (Ideal.Quotient.mk _ a) = qm (ψ a) := fun a => rfl
  refine ⟨fun n g => Matrix.GeneralLinearGroup.map ψb (σ n g), ?_, ?_⟩
  · refine hσ1.mono fun n ⟨hl, hu⟩ => ⟨ArtinGaloisProofs.LiftingIterationStep.ghom_map_ringHom _ _ ψb hl.hom, ?_, ?_⟩
    · obtain ⟨U, hU, hc⟩ := hl.cont J
      obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
      refine ⟨N, hN, fun g hg hgN => ?_⟩
      have h0 : σ n g = 1 := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        have := hc g (hsub hgN) hg i j
        rw [jac_pow_bot hJ1, Ideal.mem_bot] at this
        simpa [sub_eq_zero] using this
      show Matrix.GeneralLinearGroup.map ψb (σ n g) = 1
      rw [h0, map_one]
    · intro P hP hS g hg
      show Matrix.GeneralLinearGroup.map ψb (σ n g) = 1
      rw [(hu P hP hS g hg).1, map_one]
  · intro g hg
    filter_upwards [hσ2 g hg] with n hn
    show Matrix.GeneralLinearGroup.map ψb (σ n (g n)) = _
    rw [← hn]
    refine Units.ext (Matrix.ext fun i j => ?_)
    rfl

end ArtinGaloisProofs.JetCocycleConstruction
