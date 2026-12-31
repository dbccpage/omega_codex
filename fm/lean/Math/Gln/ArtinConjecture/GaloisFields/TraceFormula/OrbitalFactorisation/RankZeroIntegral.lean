import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.AdelicHaarMeasures
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]


theorem ab_one : ab (1 : RamanujanSelberg.G k 0) = 1 := by
  simp [ab, localAbsDet, cI]

instance yf0_empty (N : ℕ) : IsEmpty (QL.OffBlockIndex N 0) :=
  ⟨fun p => p.2.2.2.2 ⟨Nat.zero_le _, by simp⟩⟩

theorem unitOfMatrix_one {N : ℕ} : GlobalChoices.un (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = 1 := by
  unfold GlobalChoices.un; rw [dif_pos isUnit_one]; ext; simp

theorem H_zero (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) :
    g.H N 0 Φ ab 1 = ∫ b : QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c, Φ (g.act 1 (uM g N b)) * ((g.Z N).χ (uM g N b))⁻¹
      ∂Measure.pi fun _ => g.μm := by
  unfold GlobalChoices.H
  rw [ab_one]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  have hpi : (Measure.pi fun _ : QL.OffBlockIndex N 0 => g.μ) = Measure.dirac (isEmptyElim : QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k) := by
    rw [Measure.pi_of_empty]
  haveI := sigmaFinite_antiFixed_haarMeasure g
  rw [hpi, Measure.prod_dirac]
  let eq : ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ (QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) :=
    ⟨Equiv.prodUnique (QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k), measurable_fst, measurable_prodMk_right⟩
  have hmap : (fun x : QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c => (x, (isEmptyElim : QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k))) = eq.symm := by
    funext x; exact Prod.ext rfl (funext fun a => isEmptyElim a)
  rw [hmap, integral_map_equiv]
  · congr 1
    funext b
    have h1 : GlobalChoices.un ((blockSwapMatrix N 0).map (algebraMap k (RamanujanSelberg.Ad k))) = 1 := by
      convert unitOfMatrix_one (k := k) (N := N)
      ext i j; simp only [blockSwapMatrix, Matrix.map_apply, of_apply, Matrix.one_apply, not_lt_zero', if_false, Nat.sub_zero]
      have : ¬ N ≤ i.val := by simp
      rw [if_neg this]; split_ifs <;> simp
    have h2 : GlobalChoices.un (of fun i j : Fin N => if h : i.val < 0 ∧ j.val < 0 then (1 : RamanujanSelberg.G k 0).val ⟨i, h.1⟩ ⟨j, h.2⟩
        else if i = j then (1 : RamanujanSelberg.Ad k) else 0) = 1 := by
      convert unitOfMatrix_one (k := k) (N := N)
      ext i j; simp [Matrix.one_apply]
    rw [h1, h2, one_mul]
    have hM : ∀ A B : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k), A = B → Φ (g.act 1 (GlobalChoices.un A)) * ((g.Z N).χ (GlobalChoices.un A))⁻¹ =
        Φ (g.act 1 (GlobalChoices.un B)) * ((g.Z N).χ (GlobalChoices.un B))⁻¹ := by rintro A B rfl; rfl
    apply hM
    ext i j
    simp only [of_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      by_cases hlt : i < j
      · have hc : i < j ∧ ¬ j.val < 0 ∧ ¬ N - 0 ≤ i.val := ⟨hlt, by omega, by have := i.2; omega⟩
        have hc' : 0 ≤ i.val ∧ j.val < N - 0 := ⟨Nat.zero_le _, by have := j.2; omega⟩
        rw [dif_pos hc, dif_pos hc', dif_pos hlt]; rfl
      · have hc : ¬ (i < j ∧ ¬ j.val < 0 ∧ ¬ N - 0 ≤ i.val) := fun h => hlt h.1
        rw [dif_neg hc, dif_neg hlt]
theorem hZero : RankZeroKernelUnipotentIntegral := by
  intro k _ _ g N Φ
  exact H_zero g N Φ
end ArtinGaloisProofs.LocalOrbitalIntegrals
