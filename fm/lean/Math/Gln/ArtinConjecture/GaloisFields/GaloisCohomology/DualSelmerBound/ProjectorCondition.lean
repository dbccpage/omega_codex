import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.CocycleDescent
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LevelField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.Projectors
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.FiniteModule
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound
open ArtinGaloisProofs.AdjointCocycleLevel (adjointAction_eq_self_of_trivial adjointAction_mul₂ ghom_mul_right_of_eq_one twistedHom_apply_one gal_mem adjoinField_le_compositumField generator_mem_adjoinField cyclotomicMod_eq_one sqrt_fix)

variable {p : ℕ} [Fact p.Prime]

theorem span_ne_top (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) {n : ℕ} (hn : 1 ≤ n) :
    Ideal.span {(p : OE E) ^ n} ≠ ⊤ := by
  intro h
  have hc := ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integers_of_finiteDimensional fd
  have := hc.loc
  rw [Ideal.span_singleton_eq_top, isUnit_pow_iff (by omega)] at h
  have hm : (p : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := by
    have hj := hc.ch
    rwa [ArtinGaloisProofs.LiftOfSeedRepresentation.jac_loc] at hj
  exact (IsLocalRing.mem_maximalIdeal _).1 hm h

theorem isComplete_integers_mod_pow (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) {n : ℕ} (hn : 1 ≤ n) : IsCompleteNoetherianLocal₅ p (IntegersModPrimePow₃ E n) :=
  ArtinGaloisProofs.LiftingIterationStep.completeLocal_quotient (ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integers_of_finiteDimensional fd) _ (span_ne_top E fd hn)

theorem map_reductionRingHom_push (E : Cf p) (r₀ : Rep p (OE E)) {k m : ℕ} (h : k ≤ m) (g : G) :
    Matrix.GeneralLinearGroup.map (rdR E h) (push (Ideal.Quotient.mk _) r₀ g) =
      push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k})) r₀ g := by
  ext i j
  simp [push, reductionRingHom_mk]

theorem existsUnique_projector_mod_pow (PF : ProjFacts) {δ s : Qb} {F : Fld} (E : Cf p) (fd : FiniteDimensional ℚ_[p] E)
    (r₀ : Rep p (OE E)) (hp7 : 7 ≤ p) (ok : Ok δ s F) (hl : IsLift δ s F r₀) {n : ℕ} (hn : 1 ≤ n) {g : G}
    (hg : g ∈ Gal (kF δ F)) (hs : g s ≠ s) :
    ∃ e, IsProj (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ n})) r₀ g) e ∧
      ∀ e', IsProj (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ n})) r₀ g) e' → e' = e := by
  obtain ⟨h1, -, -⟩ := PF p δ s F (IntegersModPrimePow₃ E n) (push (Ideal.Quotient.mk _) r₀) hp7 ok (isComplete_integers_mod_pow E fd hn)
    (ArtinGaloisProofs.LiftingIterationStep.push_isLift _ Ideal.Quotient.mk_surjective hl)
  obtain ⟨e, -, he, hu⟩ := h1 g hg hs
  exact ⟨e, he, hu⟩

theorem down_phi (PF : ProjFacts) {δ s : Qb} {F : Fld} (E : Cf p) (fd : FiniteDimensional ℚ_[p] E)
    (r₀ : Rep p (OE E)) (hp7 : 7 ≤ p) (ok : Ok δ s F) (hl : IsLift δ s F r₀) {k m : ℕ} (hk : 1 ≤ k)
    (h : k ≤ m) (z : G → TorsionMatrixDual E m) (hz : ∀ g x, p ^ k • z g x = 0) {g : G}
    (hg : g ∈ Gal (kF δ F)) (hs : g s ≠ s)
    (hzφ : ∀ e, IsProj (push (Ideal.Quotient.mk _) r₀ g) e → ∀ x : IntegersModPrimePow₃ E m, z g (x • e) = 0) :
    ∀ e, IsProj (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k})) r₀ g) e →
      ∀ x : IntegersModPrimePow₃ E k, down E h z g (x • e) = 0 := by
  intro e he x
  obtain ⟨em, hem, -⟩ := existsUnique_projector_mod_pow PF E fd r₀ hp7 ok hl (hk.trans h) hg hs
  obtain ⟨ek, -, huk⟩ := existsUnique_projector_mod_pow PF E fd r₀ hp7 ok hl hk hg hs
  have h1 : em.map (rdR E h) = ek := huk _ (by
    have := ArtinGaloisProofs.LiftingIterationStep.isProj_map (rdR E h) (reductionRingHom_surjective E h) hem
    rwa [map_reductionRingHom_push] at this)
  have h2 : e = ek := huk e he
  obtain ⟨x', rfl⟩ := reductionRingHom_surjective E h x
  have h3 : rdX E h (x' • em) = rdR E h x' • e := by
    ext i j
    rw [h2, ← h1]
    simp [reductionMatrix_apply, smul_eq_mul]
  apply up_inj h
  rw [← h3, ← dualInclusion_apply, down_spec E h z hz, hzφ em hem x']

end ArtinGaloisProofs.DualModuleBound
