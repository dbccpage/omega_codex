import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AbstractSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

def ch (ξ : ι → k) (x : ι → Ad k) : ℂ := psi (ra ξ ⬝ᵥ x)

theorem rationalVector_add₅ (ξ η : ι → k) : ra (ξ + η) = ra ξ + ra η := funext fun _ => map_add _ _ _
theorem rationalVector_zero₃ : ra (0 : ι → k) = 0 := funext fun _ => map_zero _
theorem rationalVector_dotProduct (ξ η : ι → k) : ra ξ ⬝ᵥ ra η = algebraMap k (Ad k) (ξ ⬝ᵥ η) := by
  simp [ra, dotProduct, map_sum, map_mul]
theorem rationalVector_single_dotProduct (i : ι) (c : k) (x : ι → Ad k) : ra (Pi.single i c) ⬝ᵥ x = algebraMap k (Ad k) c * x i := by
  have : ra (Pi.single i c) = Pi.single i (algebraMap k (Ad k) c) := by
    funext j
    by_cases h : j = i
    · subst h; simp [ra]
    · simp [ra, h]
  rw [this, single_dotProduct]

theorem chr (hp : St_psi) : Chr (ch (k := k) (ι := ι)) := by
  obtain ⟨ha, hn, hc, hr, -⟩ := hp k
  refine ⟨fun ξ => hc.comp ?_, fun x => ?_, fun ξ η x => ?_, fun ξ x => hn _⟩
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  · show psi (ra 0 ⬝ᵥ x) = 1
    rw [rationalVector_zero₃, zero_dotProduct, ← map_zero (algebraMap k (Ad k))]; exact hr 0
  · show psi _ = psi _ * psi _
    rw [rationalVector_add₅, add_dotProduct, ha]

theorem rationalCharacter_add (hp : St_psi) (ξ : ι → k) (x y : ι → Ad k) : ch ξ (x + y) = ch ξ x * ch ξ y := by
  show psi _ = psi _ * psi _
  rw [dotProduct_add, (hp k).1]

theorem ch_ra_eq_one (hp : St_psi) (ξ η : ι → k) : ch ξ (ra η) = 1 := by
  show psi _ = 1
  rw [rationalVector_dotProduct]; exact (hp k).2.2.2.1 _

theorem per_of_inv (hp : St_psi) (G : (ι → Ad k) → ℂ) (h : ∀ x y, (∀ ξ, ch ξ x = ch ξ y) → G x = G y) : Per G :=
  fun η x => h _ _ fun ξ => by rw [rationalCharacter_add hp, ch_ra_eq_one hp, one_mul]

theorem inv_of_per (hp : St_psi) (hsep : St_sep) (G : (ι → Ad k) → ℂ) (h : Per G) (x y : ι → Ad k)
    (hxy : ∀ ξ, ch ξ x = ch ξ y) : G x = G y := by
  have h1 : ∀ i, ∃ c : k, algebraMap k (Ad k) c = x i - y i := by
    intro i
    apply hsep k
    intro c
    have h2 := hxy (Pi.single i c)
    simp only [ch, rationalVector_single_dotProduct] at h2
    have h3 : psi (algebraMap k (Ad k) c * x i) =
        psi (algebraMap k (Ad k) c * (x i - y i)) * psi (algebraMap k (Ad k) c * y i) := by
      rw [← (hp k).1]; congr 1; ring
    have h0 : psi (algebraMap k (Ad k) c * y i) ≠ 0 := by
      rw [← norm_ne_zero_iff, (hp k).2.1]; exact one_ne_zero
    rw [h2] at h3
    exact (mul_right_cancel₀ h0 ((one_mul _).trans h3)).symm
  choose η hη using h1
  have : x = ra η + y := funext fun i => by simp [ra, hη]
  rw [this, h]

theorem psi_ne (hb : St_bas) (hp : St_psi) : ∃ z : Ad k, psi z ≠ 1 := by
  set d := Module.finrank ℝ (EE k) with hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := Module.finrank_pos
    positivity
  refine ⟨infiniteInclusion (algebraMap ℝ (EE k) (1 / (2 * d))), ?_⟩
  have h1 := (hb k).infiniteEmbeddingComponents (algebraMap ℝ (EE k) (1 / (2 * d)))
  rw [(hp k).2.2.2.2 _ (fun v => by rw [h1.2 v, norm_zero]; exact zero_le_one), h1.1]
  unfold ee
  rw [Algebra.trace_algebraMap, ← hd]
  have : (2 * (Real.pi : ℂ) * I * ((d • (1 / (2 * (d : ℝ))) : ℝ) : ℂ)) = Real.pi * I := by
    have : (d • (1 / (2 * (d : ℝ))) : ℝ) = 1 / 2 := by rw [nsmul_eq_mul]; field_simp
    rw [this]; push_cast; ring
  rw [this, Complex.exp_pi_mul_I]
  norm_num

theorem cover (hsa : St_sa) (hp : St_psi) : ∃ R : ℝ, ∀ x : ι → Ad k, ∃ y ∈ Set.univ.pi fun _ : ι => box (k := k) R,
    ∀ ξ, ch ξ x = ch ξ y := by
  obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := hsa k
  refine ⟨R, fun x => ?_⟩
  choose η hη _ using fun i => h1 (x i)
  exact ⟨ra η + x, fun i _ => hR (hη i), fun ξ => by rw [rationalCharacter_add hp, ch_ra_eq_one hp, one_mul]⟩

end GeneralLinearForms.Proofs₂.AdelicFourierSeries
