import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.CoboundaryConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.LowerCount
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.FiniteOrderElements
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem smoothCochain_reduction_mod_pow (E : Cf p) (δ s : Qb) (F : Fld) (r₀ : Rep p (OE E)) (m : ℕ) (fd : FiniteDimensional ℚ_[p] E)
    (hOm : Finite (IntegersModPrimePow₃ E m)) (ok : Ok δ s F) (hl : IsLift δ s F r₀) (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀)
    {H : Subgroup G} (hH : H ≤ Gal F) :
    IsLocallyConstantOnSubgroup H (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (IntegersModPrimePow₃ E 0) := by
      rw [Ideal.Quotient.subsingleton_iff]; simp
    exact ⟨⊥, inferInstance, fun _ _ _ _ => Subsingleton.elim _ _⟩
  have := nontrivial_Om E m hm
  have hc : IsCompleteNoetherianLocal₅ p (IntegersModPrimePow₃ E m) := ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective (ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integers_of_finiteDimensional fd) _ Ideal.Quotient.mk_surjective
  have hl' : IsLift δ s F (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) :=
    ArtinGaloisProofs.LiftingIteration.lift_push hl _ Ideal.Quotient.mk_surjective
  have hu' := ArtinGaloisProofs.LiftingIteration.unr_push hu (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) fun _ h => h
  obtain ⟨N, hN, hN1⟩ := ArtinGaloisProofs.AdjointCocycleLevel.level ok hc hl' (Set.toFinite _) hu'
  exact ⟨N, hN.1, fun g hg u hu => ArtinGaloisProofs.AdjointCocycleLevel.ghom_mul_right_of_eq_one hl'.hom (hH hg) (hH (Subgroup.mem_inf.1 hu).1)
    (hN1 u (Subgroup.mem_inf.1 hu).2).1⟩

theorem red_level (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) (m m' : ℕ) (hmm : m ≤ m')
    (u : G → Matrix (Fin p) (Fin p) (OE E)) (y : Matrix (Fin p) (Fin p) (OE E))
    (h : ∀ g ∈ Gal F, red E m' u g = am E δ r₀ m' g (y.map (Ideal.Quotient.mk _)) - y.map (Ideal.Quotient.mk _)) :
    ∀ g ∈ Gal F, red E m u g = am E δ r₀ m g (y.map (Ideal.Quotient.mk _)) - y.map (Ideal.Quotient.mk _) := by
  intro g hg
  have h1 := h g hg
  have e' := congrFun (red_cob E δ r₀ m' y) g
  have e := congrFun (red_cob E δ r₀ m y) g
  rw [← e'] at h1
  rw [← e]
  refine Matrix.ext fun i j => ?_
  have h2 := congrFun (congrFun h1 i) j
  simp only [ArtinGalois.Sel.red, Matrix.map_apply] at h2 ⊢
  rw [Ideal.Quotient.eq] at h2 ⊢
  exact (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hmm)) h2

theorem phi_cyc {ι : Type} {F : Fld} (Q : FrobeniusTameData ι) (m n : ℕ) (hmn : m ≤ n) (hQ : Q.Ok p n F) (i : ι) :
    Q.φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m)) := by
  have := frob_cyc m (hQ.max i).1 (hQ.max i).2 (hQ.frob i) ((hQ.norm i).of_dvd (pow_dvd_pow p hmn))
  simpa using (Gal (AutomorphyLiftingStatement.cyc (p ^ m))).inv_mem this

end ArtinGaloisProofs.AdjointSelmerVanishing
