import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.WeilDeligneTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.IsobaricBlocks
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonOfTwist
open DworkFamily.St (Fld)

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun _ => by simp⟩

theorem prod_alg (q : ℂ) (hq : q ≠ 0) {ι : Type} [Fintype ι] (b : ι → ℂ) (f : ι → ℤ) (t : ι → ℝ) (s : ℂ) :
    ∏ a, (b a * (q ^ (-(s + (t a : ℂ) * I))) ^ f a) =
      (∏ a, b a) * Complex.exp ((∑ a, (-(f a : ℂ) * Complex.log q) * (t a : ℂ)) * I) *
        (q ^ (-s)) ^ (∑ a, f a) := by
  simp only [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_int_mul]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

section side
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem side (hLLC : LocalCorrespondence.LLC) (hLoc : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.LocSMO) (hGen : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.IsobaricComponentGeneric)
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) :
    ∃ (b : ℂ) (F : ℤ) (u : Fin c.1 → ℝ), b ≠ 0 ∧ ∀ (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k), ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S →
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ (m : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m),
        ArtinGalois.Aut.IsobaricHasFiniteParameter rr w S (rr _ m σ) → σ.Generic ∧ ∀ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ s : ℂ,
          (rr _ m σ).eps ε Φ D.ψ s =
            b * Complex.exp (((∑ a, u a * t a : ℝ) : ℂ) * I) * (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) ^ F := by
  obtain ⟨a₀, ε₀, rr₀, hL₀⟩ := hLLC.2.2.1
  obtain ⟨Φ₀, hΦ₀⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (LocalCorrespondence.lf w)
  have hcomp := fun a : Fin c.1 => (hGen a₀ ε₀ rr₀ hL₀ k w).1 (c.2.1 a).out.1 (c.2.1 a).out.2.1
  choose σA hσA using hcomp
  have hmono := fun a : Fin c.1 =>
    ArtinGaloisProofs.UnramifiedTwistGammaFactor.x_mono hL₀ D (σA a) (hσA a).2 (c.2.1 a).out.1.pos hΦ₀
  choose bA fA hbA hfA using hmono
  have hq0 : ((LocalCorrespondence.lf w).q : ℂ) ≠ 0 := LocalCorrespondence.LocalFieldBasicFacts.q_ne _
  refine ⟨∏ a, bA a, ∑ a, fA a, fun a => -(fA a : ℝ) * Real.log ((LocalCorrespondence.lf w).q : ℝ),
    Finset.prod_ne_zero_iff.2 fun a _ => hbA a, fun t S hP a ε rr hL m σ hsp => ?_⟩
  refine ⟨(hGen a ε rr hL k w).2 S hP.1 m σ hsp, fun Φ hΦ s => ?_⟩
  obtain ⟨e, he⟩ := blocks c t S hP
  obtain ⟨U, hUpar, hUsum⟩ := hsp
  have hx0 : (fun i => ((S.x i : ℝ) : ℂ)) = 0 := funext fun i => by simp [hP.1.1 i]
  rw [hx0] at hUsum
  have htr : (rr _ m σ).tr = ∑ i, (U i).tr := by
    rw [(ArtinGaloisProofs.e_ranks.tr_sum hUsum).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext y
    simp [ArtinGaloisProofs.e_s4.norm_character_zero]
  rw [ArtinGaloisProofs.e_s4.eps_isSum hL.2.1 D hUsum htr s]
  have hblk : ∀ i, (U i).eps ε Φ D.ψ s =
      bA (e i) * (((LocalCorrespondence.lf w).q : ℂ) ^ (-(s + (t (e i) : ℂ) * I))) ^ fA (e i) := by
    intro i
    have hpar : ArtinGalois.Aut.HasFiniteLocalParameter rr w (c.2.1 (e i)).out.1.φ (rr _ _ (σA (e i))) :=
      ⟨σA (e i), (hσA (e i)).1, iso_refl _⟩
    have h1 := hLoc a ε rr hL k (c.2.1 (e i)).out.1 (S.f i) (t (e i)) (c.2.1 (e i)).out.2.1 (hP.1.2 i) (he i) w
      _ (U i) hpar (hUpar i)
    rw [epsilon_eq_epsilon_add_of_isSum_single hL.2.1 D hΦ h1 s, eps_iso hL.2.1 D hΦ (rec_iso hLLC hL₀ hL (σA (e i))),
      eps_tri hLLC hL hL₀ D _ _ _, ArtinGaloisProofs.EpsilonGammaBounds.eps_phi _ (hΦ.trans hΦ₀.symm), hfA (e i)]
  rw [Finset.prod_congr rfl fun i _ => hblk i,
    Equiv.prod_comp e (fun a => bA a * (((LocalCorrespondence.lf w).q : ℂ) ^ (-(s + (t a : ℂ) * I))) ^ fA a), prod_alg _ hq0]
  have hu : (((∑ a, (-(fA a : ℝ) * Real.log ((LocalCorrespondence.lf w).q : ℝ)) * t a : ℝ)) : ℂ) =
      ∑ a, (-(fA a : ℂ) * Complex.log ((LocalCorrespondence.lf w).q : ℂ)) * (t a : ℂ) := by
    push_cast
    simp only [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hu]

end side
end ArtinGaloisProofs.EpsilonOfTwist
