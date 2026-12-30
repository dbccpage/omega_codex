import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.CompleteLocalAlgebra
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.Existence
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.jllat

theorem ringHom_apply_signMatrix {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (u : ℤˣ) (a b : Fin n) :
    φ (sg n R u a b) = sg n R' u a b := by
  simp only [sg, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem jac_eq (R : Type) [CommRing R] [IsLocalRing R] : Ring.jacobson R = maximalIdeal R := by
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem chi_ev (x : Qb) (g : ℕ → G) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), chi x (g n) = ultralimitQuadraticCharacter x g := by
  by_cases hc : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n x = x
  · rw [show ultralimitQuadraticCharacter x g = 1 from if_pos hc]
    exact hc.mono fun n h => if_pos h
  · rw [show ultralimitQuadraticCharacter x g = -1 from if_neg hc]
    exact ((hyperfilter ℕ).eventually_not.2 hc).mono fun n h => if_neg h

theorem lat_of (hB : ArtinGalois.JetResidueLattice.LatticeBound) : ArtinGalois.JetResidueLattice.LatticeC := by
  unfold ArtinGalois.JetResidueLattice.LatticeC Jets
  intro U V hF A _ _ _ hJ π hπ ρ hρ hred
  letI : Algebra (OE U.S.E) A := ((algebraMap U.S.E A).comp (toE U.S.E)).toAlgebra
  obtain ⟨B, r', hfin, hres, hread, hcont, hunr⟩ := hB U V hF A hJ π hπ ρ hρ hred
  haveI := hfin
  have hA : ∀ o, algebraMap (OE U.S.E) A o = algebraMap U.S.E A (toE U.S.E o) := fun _ => rfl
  letI hloc := isLocal hA B hres hJ.fin
  have hmax := mem_max_iff hA B hres hJ.fin
  have hcO := ArtinGaloisProofs.InitialLiftForm.isComplete_coefficientRing U.S.E U.S.fd
  have hpO : (U.B.p : OE U.S.E) ∈ maximalIdeal (OE U.S.E) := jac_eq (OE U.S.E) ▸ hcO.ch
  have hpB : (U.B.p : B) ∈ maximalIdeal B := (hmax _).2 ⟨U.B.p, hpO, by simp⟩
  have hfq : Module.Finite (OE U.S.E) (B ⧸ RingHom.ker (B.val : B →+* A)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (OE U.S.E) (RingHom.ker (B.val : B →+* A))).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (OE U.S.E) (RingHom.ker (B.val : B →+* A)))
  refine ⟨completeNoetherianLocalAlgebra₂ hA B hres hJ.fin U.S.fd, (B.val : B →+* A), r', ArtinGaloisProofs.GermSequence.readSeq r', ?_, hfq⟩
  refine ⟨fun o => rfl, ⟨(mem_maximalIdeal _).1 hpB, fun i j => ?_, hunr⟩, fun s h => ArtinGaloisProofs.GermSequence.readSeq_apply r' s h,
    fun g hg => ?_, fun g hg a b => ?_⟩
  · refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n t => ?_⟩
    filter_upwards [hcont i j n t] with t' ht'
    change _ ∈ Ring.jacobson B ^ n • (⊤ : Ideal B)
    rw [jac_eq, smul_eq_mul, Ideal.mul_top]
    refine (Ideal.span_le.2 ?_) ht'
    rintro _ rfl
    exact Ideal.pow_mem_pow hpB n
  · have h := hF g hg
    have key := ArtinGaloisProofs.GermSequence.readSeq_apply r' g h
    refine Units.ext ?_
    rw [hread g h]
    ext a b
    change _ = (B.val : B →+* A) ((ArtinGaloisProofs.GermSequence.readSeq (A := B) r' g).val a b)
    rw [key]; rfl
  · have h := hF g hg
    change (ArtinGaloisProofs.GermSequence.readSeq (A := B) r' g).val a b - sg U.B.p B (ultralimitQuadraticCharacter U.S.s g) a b ∈ maximalIdeal B
    rw [ArtinGaloisProofs.GermSequence.readSeq_apply r' g h]
    obtain ⟨n, h1, h2, h3⟩ := ((hred g hg 1).and ((chi_ev U.S.s g).and hg)).exists
    obtain ⟨o, ho1, ho2⟩ := h1 a b
    have hr0 := U.hAt.l0.red (g n) (CharactersWithLocalConditions.Gal_anti (show U.S.F ≤ kF U.S.δ U.S.F from le_sup_left) h3) a b
    rw [jac_eq] at hr0
    refine (hmax _).2 ⟨o - sg U.B.p (OE U.S.E) (chi U.S.s (g n)) a b, ?_, ?_⟩
    · have e : o - sg U.B.p (OE U.S.E) (chi U.S.s (g n)) a b =
          (o - (U.r₀ (g n)).val a b) + ((U.r₀ (g n)).val a b - sg U.B.p (OE U.S.E) (chi U.S.s (g n)) a b) := by ring
      rw [e]
      refine add_mem ((Ideal.span_le.2 ?_) ho1) hr0
      rintro _ rfl
      simpa using hpO
    · have hρab : (ρ g).val a b = ((r' ⟨_, h⟩ (a : ℕ) (b : ℕ) : B) : A) := by rw [hread g h]; rfl
      have e : (((Matrix.of fun a b : Fin U.B.p => r' ⟨_, h⟩ (a : ℕ) (b : ℕ)) a b -
          sg U.B.p B (ultralimitQuadraticCharacter U.S.s g) a b : B) : A) -
          algebraMap (OE U.S.E) A (o - sg U.B.p (OE U.S.E) (chi U.S.s (g n)) a b) =
          (ρ g).val a b - algebraMap U.S.E A ⟨o, o.2.1⟩ := by
        have hsg : ((sg U.B.p B (ultralimitQuadraticCharacter U.S.s g) a b : B) : A) =
            algebraMap (OE U.S.E) A (sg U.B.p (OE U.S.E) (ultralimitQuadraticCharacter U.S.s g) a b) := by
          rw [ringHom_apply_signMatrix (algebraMap (OE U.S.E) A)]; exact ringHom_apply_signMatrix (B.val : B →+* A) _ a b
        rw [hρab, map_sub, h2]
        simp only [Matrix.of_apply, Subalgebra.coe_sub, hsg]
        rw [show algebraMap (OE U.S.E) A o = algebraMap U.S.E A ⟨o, o.2.1⟩ from rfl]
        ring
      rw [e]; exact ho2

end ArtinGaloisProofs.jllat
