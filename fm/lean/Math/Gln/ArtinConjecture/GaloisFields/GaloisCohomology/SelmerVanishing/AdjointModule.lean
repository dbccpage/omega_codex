import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.AdjointAtLevels
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.PushForward
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.Projectors
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt : ‖((p : ℕ) : Ql p)‖ < 1 := by
  have : ((p : ℕ) : Ql p) = (((p : ℕ) : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem p_mem_max (E : Cf p) : (p : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := by
  rw [LocalLiftingRing.mem_lam]
  simpa using (norm_p_lt (p := p))

theorem nontrivial_Om (E : Cf p) (m : ℕ) (hm : 1 ≤ m) : Nontrivial (IntegersModPrimePow₃ E m) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro h
  have h2 : (p : OE E) ^ m ∈ IsLocalRing.maximalIdeal (OE E) :=
    Ideal.pow_mem_of_mem _ (p_mem_max E) m (by omega)
  exact (IsLocalRing.maximalIdeal.isMaximal (OE E)).ne_top (Ideal.eq_top_of_isUnit_mem _ h2
    (Ideal.span_singleton_eq_top.1 h))

theorem modAm (E : Cf p) (δ s : Qb) (F : Fld) (r₀ : Rep p (OE E)) (m : ℕ) (hm : 1 ≤ m)
    (fd : FiniteDimensional ℚ_[p] E) (hfin : Finite (IntegersModPrimePow₃ E m)) (hp2 : p ≠ 2) (ok : Ok δ s F) (hl : IsLift δ s F r₀)
    (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) : ArtinGalois.Sel.Mod p m F (fun g => am E δ r₀ m g) := by
  have := nontrivial_Om E m hm
  have hF : FiniteDimensional ℚ F := ok.tr.1
  have hc : IsCompleteNoetherianLocal₅ p (IntegersModPrimePow₃ E m) := ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective (ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integers_of_finiteDimensional fd) _ Ideal.Quotient.mk_surjective
  have hl' : IsLift δ s F (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) :=
    ArtinGaloisProofs.LiftingIteration.lift_push hl _ Ideal.Quotient.mk_surjective
  have hu' := ArtinGaloisProofs.LiftingIteration.unr_push hu (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) fun _ h => h
  have hδ := ArtinGaloisProofs.AdjointCocycleLevel.sqrt_fix ok
  obtain ⟨N, hN, hN1⟩ := ArtinGaloisProofs.AdjointCocycleLevel.level ok hc hl' (Set.toFinite _) hu'
  refine ⟨inferInstance, hp2, hF, fun x => ?_, fun x => ?_, fun g hg h hh x => ?_,
    ⟨N, hN, fun g hg u hu => ?_⟩⟩
  · ext i j
    simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul]
    have : ((p ^ m : ℕ) : IntegersModPrimePow₃ E m) = 0 := by
      rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [this, zero_mul]
  · exact ArtinGaloisProofs.AdjointCocycleLevel.adjointAction_eq_self_of_trivial (ArtinGaloisProofs.AdjointCocycleLevel.twistedHom_apply_one hl'.hom) rfl x
  · exact ArtinGaloisProofs.AdjointCocycleLevel.adjointAction_mul₂ hl'.hom hδ hg hh x
  · refine AddMonoidHom.ext fun x => ?_
    have hu2 := (Subgroup.mem_inf.1 hu)
    show adM (A := IntegersModPrimePow₃ E m) (M := IntegersModPrimePow₃ E m) δ (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) (g * u) x =
      adM (A := IntegersModPrimePow₃ E m) (M := IntegersModPrimePow₃ E m) δ (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) g x
    rw [ArtinGaloisProofs.AdjointCocycleLevel.adjointAction_mul₂ hl'.hom hδ hg hu2.1, ArtinGaloisProofs.AdjointCocycleLevel.adjointAction_eq_self_of_trivial (hN1 u hu2.2).1 (hN1 u hu2.2).2]

end ArtinGaloisProofs.AdjointSelmerVanishing
