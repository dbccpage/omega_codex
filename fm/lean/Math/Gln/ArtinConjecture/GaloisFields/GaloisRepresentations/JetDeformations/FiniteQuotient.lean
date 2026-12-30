import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.DualNumberScaling
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.SpanningValues
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LimitLift
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem psi_fst {A : Type} [CommRing A] {ψ : A →+* DualNumber (OE E)} {f : A →+* DualNumber E} {a₀ : E}
    (hψ : ∀ a, dmap (toE E) (ψ a) = scale₃ a₀ (f a)) (a : A) : toE E (ψ a).fst = (f a).fst := by
  have := congrArg TrivSqZeroExt.fst (hψ a)
  simpa using this

theorem psi_snd {A : Type} [CommRing A] {ψ : A →+* DualNumber (OE E)} {f : A →+* DualNumber E} {a₀ : E}
    (hψ : ∀ a, dmap (toE E) (ψ a) = scale₃ a₀ (f a)) (a : A) : toE E (ψ a).snd = a₀ * (f a).snd := by
  have := congrArg TrivSqZeroExt.snd (hψ a)
  simpa using this

theorem one_eps_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) (DualNumber E)) (a b : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) (DualNumber E)) + (DualNumber.eps : DualNumber E) • M) a b).fst = (1 : Matrix (Fin n) (Fin n) E) a b := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

theorem one_eps_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) (DualNumber E)) (a b : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) (DualNumber E)) + (DualNumber.eps : DualNumber E) • M) a b).snd = (M a b).fst := by
  by_cases h : a = b <;> simp [h]

theorem mf_one_add_map_inr {n : ℕ} (Z : Matrix (Fin n) (Fin n) (OE E)) :
    mf ((1 : Matrix (Fin n) (Fin n) (DualNumber E)) + Z.map fun o => TrivSqZeroExt.inr (toE E o)) = 1 := by
  ext a b; by_cases h : a = b <;> simp [mf, Matrix.one_apply, h]

theorem ms_one_add_map_inr {n : ℕ} (Z : Matrix (Fin n) (Fin n) (OE E)) :
    ms ((1 : Matrix (Fin n) (Fin n) (DualNumber E)) + Z.map fun o => TrivSqZeroExt.inr (toE E o)) = Z.map (toE E) := by
  ext a b; by_cases h : a = b <;> simp [ms, h]

theorem mf_map_algebraMap {n : ℕ} (X : Matrix (Fin n) (Fin n) (OE E)) :
    mf (X.map fun o => algebraMap E (DualNumber E) (toE E o)) = X.map (toE E) := by
  ext a b; simp [mf, TrivSqZeroExt.algebraMap_eq_inl]

theorem ms_map_algebraMap_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) (OE E)) :
    ms (X.map fun o => algebraMap E (DualNumber E) (toE E o)) = 0 := by
  ext a b; simp [ms, TrivSqZeroExt.algebraMap_eq_inl]

set_option maxHeartbeats 800000 in
theorem lev_generic (δ s : Qb) (F : Fld) (r₀ : AutomorphyLiftingStatement.Rep p (OE E)) (ι : Type) [Finite ι] (Q : ℕ → FrobeniusTameData ι) (i : ι)
    (V : Finset (Ideal Zb)) (hok : Ok δ s F) (hF : FiniteDimensional ℚ F)
    (hlift : ArtinGalois.Lift.IsLift δ s F r₀) (hunr : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) (hV : PlP p F V)
    (hVk : ∀ P ∈ V, AutomorphyLiftingStatement.loc F P ≤ Gal (kF δ F)) (hQ : ∀ n, (Q n).Ok p n F)
    (A₀ : CompleteNoetherianLocalAlgebra E) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R) (hL : LimLift p δ s F Q ρ₀) (ψ : A₀.R →+* DualNumber (OE E))
    (c : ℕ) (e₀ : Matrix (Fin p) (Fin p) A₀.R) (he₀ : IsProj (ρ₀ fun n => (Q n).φ i) e₀)
    (F0 : A₀.R →+* OE E) (hF0s : Function.Surjective F0)
    (hF0ρ : ∀ g, (ρ₀ g).val.map F0 = mf (Matrix.GeneralLinearGroup.map ψ (ρ₀ g)).val)
    (hτU : ∀ j, (fun n => (Q n).τ j) ∈ EventuallyGaloisSequences F) (hφU : ∀ j, (fun n => (Q n).φ j) ∈ EventuallyGaloisSequences F)
    (hΨτ : ∀ j, j ≠ i → Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ j) = 1)
    (hτf : mf (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val = 1)
    (hτs : ms (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val = ((p : OE E) ^ c) • e₀.map F0)
    {R : Type} [CommRing R] [Finite R] (π : OE E →+* R) (hπs : Function.Surjective π) {m : ℕ}
    (hpm : ((p ^ m : ℕ) : R) = 0)
    (hr : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (mf (Matrix.GeneralLinearGroup.map ψ (ρ₀ g)).val).map π = (r₀ (g n)).val.map π) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal F) (fun g => adM δ (push π r₀) g) z ∧
      C1S F (fun P => (p : Zb) ∈ P ∨ Same F P ((Q n).P i)) z ∧
      IsProj (push π r₀ ((Q n).φ i)) e ∧
      z ((Q n).τ i) = (p : R) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ AutomorphyLiftingStatement.loc F P,
        z g = (ms (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun _ => g)).val * (r₀ g)⁻¹.val).map π := by
  have hconst : ∀ g ∈ Gal F, (fun _ : ℕ => g) ∈ EventuallyGaloisSequences F := fun g hg => Filter.Eventually.of_forall fun _ => hg
  obtain ⟨W, hWgood, hWlim⟩ := level ψ ρ₀ hL π
  have hE1 := fst_all (F := F) π W (fun g => Matrix.GeneralLinearGroup.map ψ (ρ₀ g)) r₀ hWlim hr
  have hτlim : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j, j ≠ i → W n ((Q n).τ j) = 1 :=
    Filter.eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun n h => absurd hj h
      · exact (hWlim _ (hτU j)).mono fun n hn _ => by rw [hn, hΨτ j hj, map_one]
  obtain ⟨Nr, hNr, hr1⟩ := r0_smooth hlift π
  have hloc : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ P ∈ V, ∀ g ∈ AutomorphyLiftingStatement.loc F P,
      W n g = Matrix.GeneralLinearGroup.map (dmap π) (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun _ => g)) :=
    (Filter.eventually_all_finset V).2 fun P hP => loc_level hF (hV.1 P hP).1 (hVk P hP) hpm π r₀ hNr hr1 W
      (fun g => Matrix.GeneralLinearGroup.map (dmap π) (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun _ => g))) _
      (hWgood.and hE1) (fun n hn => hn.1.1) (fun n hn => hn.1.2.1) (fun n hn => hn.2)
      (fun g hg => hWlim _ (hconst g (Subgroup.mem_inf.1 hg).2))
  filter_upwards [hWgood, hE1, hτlim, hWlim _ (hτU i), hr _ (hφU i), hloc] with n hgood hf hτn hτin hφn hlocn
  obtain ⟨hG, hsm, hun⟩ := hgood
  have hτF : (Q n).τ i ∈ Gal F := ((hQ n).tame i).1.2
  refine ⟨fun g => ms (W n g).val * (push π r₀ g)⁻¹.val, (e₀.map F0).map π, z1_of δ (Gal F) (W n) (push π r₀) hG hf,
    cocycle_unramified_outside_level hok.im hF hunr (hQ n) i π hpm (W n) hG hsm hun hf hτn, ?_, ?_, ?_⟩
  · have h1 := ArtinGaloisProofs.LiftingIterationStep.isProj_map (π.comp F0) (hπs.comp hF0s) he₀
    have h2 : Matrix.GeneralLinearGroup.map (π.comp F0) (ρ₀ fun n => (Q n).φ i) = push π r₀ ((Q n).φ i) :=
      Units.ext (by
        show (ρ₀ fun n => (Q n).φ i).val.map (π.comp F0) = (r₀ ((Q n).φ i)).val.map π
        have e3 : (ρ₀ fun n => (Q n).φ i).val.map (π.comp F0) = ((ρ₀ fun n => (Q n).φ i).val.map F0).map π := by
          rw [Matrix.map_map]; rfl
        rw [e3, hF0ρ]
        exact hφn)
    rw [h2] at h1
    simpa [Matrix.map_map] using h1
  · have hpush : push π r₀ ((Q n).τ i) = 1 := Units.ext (by
      rw [← hf _ hτF, hτin]
      show mf ((Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val.map (dmap π)) = 1
      rw [mf_map_dmap, hτf, Matrix.map_one _ (map_zero π) (map_one π)])
    show ms (W n ((Q n).τ i)).val * (push π r₀ ((Q n).τ i))⁻¹.val = _
    rw [hpush, inv_one, Units.val_one, mul_one, hτin]
    show ms ((Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val.map (dmap π)) = _
    rw [ms_map_dmap, hτs]
    ext a b
    simp
  · intro P hP g hg
    show ms (W n g).val * (push π r₀ g)⁻¹.val = _
    rw [hlocn P hP g hg]
    show ms ((Matrix.GeneralLinearGroup.map ψ (ρ₀ fun _ => g)).val.map (dmap π)) *
      ((Matrix.GeneralLinearGroup.map π (r₀ g))⁻¹).val = _
    rw [ms_map_dmap, ArtinGaloisProofs.LiftingIterationStep.generalLinearGroup_map_inv_val, Matrix.map_mul]

end ArtinGaloisProofs.JetCocycleConstruction
