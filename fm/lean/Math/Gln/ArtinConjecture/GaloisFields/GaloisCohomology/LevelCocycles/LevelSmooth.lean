import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.DecompositionGroupLimit
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.IteratedDescent
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton Filter
noncomputable section
namespace ArtinGaloisProofs.TwistedCocycleResidueSpan

variable {n : ℕ} {R : Type} [CommRing R] {δ : Qb} {F : Fld} {r : Rep n R}

theorem twistedHom_mul_of_fixes (hG : IsTwistedGroupHom (chi δ) (Gal F) r) {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal F) (h : a δ = δ) :
    r (a * b) = r a * r b := by
  rw [hG a ha b hb, ArtinGaloisProofs.LiftingIterationStep.chi_one h, ArtinGaloisProofs.LiftingIterationStep.th_one]

def twistedHomKernel (hG : IsTwistedGroupHom (chi δ) (Gal F) r) : Subgroup G where
  carrier := {u | u ∈ Gal F ∧ u δ = δ ∧ r u = 1}
  one_mem' := ⟨one_mem _, rfl, ArtinGaloisProofs.LiftingIterationStep.twistedHom_map_one hG⟩
  mul_mem' := fun {a b} ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩ =>
    ⟨mul_mem ha hb, by rw [AlgEquiv.mul_apply, hb', ha'], by rw [twistedHom_mul_of_fixes hG ha hb ha', ha'', hb'', mul_one]⟩
  inv_mem' := fun {a} ⟨ha, ha', ha''⟩ =>
    ⟨inv_mem ha, by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha'], by
      have := twistedHom_mul_of_fixes hG ha (inv_mem ha) ha'
      rw [mul_inv_cancel, ArtinGaloisProofs.LiftingIterationStep.twistedHom_map_one hG, ha'', one_mul] at this
      exact this.symm⟩

theorem conj_mem_twistedHomKernel (hd : ∃ d : ℚ, δ ^ 2 = -(d : Qb)) (hG : IsTwistedGroupHom (chi δ) (Gal F) r) :
    ∀ g ∈ Gal F, ∀ u ∈ twistedHomKernel hG, g * u * g⁻¹ ∈ twistedHomKernel hG := fun g hg u ⟨hu, hu', hu''⟩ => by
  obtain ⟨d, hd⟩ := hd
  exact ⟨mul_mem (mul_mem hg hu) (inv_mem hg), ArtinGaloisProofs.LiftingIterationStep.conj_fix hd hu', by
    rw [ArtinGaloisProofs.LiftingIterationStep.twistedHom_conj hG hg hu hu', hu'', ArtinGaloisProofs.JetCocycleConstruction.th_one', mul_one, mul_inv_cancel]⟩

theorem apply_mul_of_mem_twistedHomKernel (hG : IsTwistedGroupHom (chi δ) (Gal F) r) {g u : G} (hg : g ∈ Gal F) (hu : u ∈ twistedHomKernel hG) :
    r (g * u) = r g ∧ chi δ (g * u) = chi δ g := by
  obtain ⟨hu, hu', hu''⟩ := hu
  refine ⟨by rw [hG g hg u hu, hu'', ArtinGaloisProofs.JetCocycleConstruction.th_one', mul_one], ?_⟩
  unfold chi
  rw [AlgEquiv.mul_apply, hu']

theorem exists_gal_le_twistedHomKernel (hF : FiniteDimensional ℚ F) (hG : IsTwistedGroupHom (chi δ) (Gal F) r)
    (hsm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → r g = 1) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ twistedHomKernel hG := by
  obtain ⟨N, hN, h⟩ := hsm
  haveI := hN
  haveI : FiniteDimensional ℚ (kF δ F) := ArtinGaloisProofs.LiftingIterationStep.finiteDimensional_adjoinField hF
  refine ⟨N ⊔ kF δ F, IntermediateField.finiteDimensional_sup N (kF δ F), fun u hu => ?_⟩
  have h1 : u ∈ Gal N := IntermediateField.fixingSubgroup_antitone le_sup_left hu
  have h2 := ArtinGaloisProofs.LiftingIterationStep.mem_gal_adjoinField_iff.1 (IntermediateField.fixingSubgroup_antitone le_sup_right hu)
  exact ⟨h2.1, h2.2, h u h2.1 h1⟩

theorem levelSmooth_of_invariant_subgroup {Y : Type} (hF : FiniteDimensional ℚ F) (S : Ideal Zb → Prop) (f : G → Y) (H : Subgroup G)
    (hHF : H ≤ Gal F) (hop : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H)
    (hcj : ∀ g ∈ Gal F, ∀ u ∈ H, g * u * g⁻¹ ∈ H)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → ¬ S P → Ine P ⊓ Gal F ≤ H)
    (hf : ∀ g ∈ Gal F, ∀ u ∈ H, f (g * u) = f g) : C1S F S f := by
  obtain ⟨N0, hN0, hle⟩ := hop
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  obtain ⟨L, hLnf, hFL, hLH⟩ := ClassFieldsTheory.G.exists_sub (k := F) hN0 H hHF hle
  refine ⟨L, ⟨by haveI := hLnf; infer_instance, ⟨hFL, fun g hg h hh => ?_⟩, fun P hP hS u hu => ?_⟩, fun g hg u hu => ?_⟩
  · rw [hLH] at hh ⊢
    exact hcj g hg h hh
  · rw [hLH]; exact hI P hP hS hu
  · exact hf g hg u (hLH ▸ hu.2)

theorem open_inf {H H' : Subgroup G} (h : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H)
    (h' : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H') : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H ⊓ H' := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  haveI := hN
  haveI := hN'
  exact ⟨N ⊔ N', IntermediateField.finiteDimensional_sup N N',
    fun u hu => ⟨h (IntermediateField.fixingSubgroup_antitone le_sup_left hu),
      h' (IntermediateField.fixingSubgroup_antitone le_sup_right hu)⟩⟩

theorem level_smooth {m l : ℕ} (hl : 1 ≤ l) {A : Type} [CommRing A] [IsLocalRing A] {s : Qb}
    {σ : Rep m (A ⧸ Ring.jacobson A ^ l)} (h : ArtinGalois.Lift.IsLift δ s F σ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → σ g = 1 := by
  obtain ⟨U, hU, hc⟩ := h.cont l
  obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  refine ⟨N, hN, fun g hg hgN => Units.ext (Matrix.ext fun i j => ?_)⟩
  have := hc g (hsub hgN) hg i j
  rw [ArtinGaloisProofs.JetCocycleConstruction.jac_pow_bot hl, Ideal.mem_bot] at this
  simpa [sub_eq_zero] using this

theorem los_theorem_two_variables {F : Fld} (Pr : ℕ → G → G → Prop)
    (h : ∀ g ∈ EventuallyGaloisSequences F, ∀ k ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Pr n (g n) (k n)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ Gal F, ∀ k ∈ Gal F, Pr n g k :=
  ArtinGaloisProofs.JetCocycleConstruction.los (F := F) (fun n g => ∀ k ∈ Gal F, Pr n g k) fun g hg =>
    ArtinGaloisProofs.JetCocycleConstruction.los (F := F) (fun n k => Pr n (g n) k) (h g hg)

end ArtinGaloisProofs.TwistedCocycleResidueSpan
