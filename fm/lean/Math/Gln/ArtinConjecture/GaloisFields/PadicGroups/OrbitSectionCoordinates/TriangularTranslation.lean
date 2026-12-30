import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
variable {ι K : Type} [Fintype ι] [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ]
  [μ.IsAddLeftInvariant]

theorem shearE (lv : ι → ℕ) (c : (ι → K) → ι → K) (hc : Continuous c)
    (hd : ∀ a b : ι → K, ∀ i, (∀ t, lv t < lv i → a t = b t) → c a i = c b i) :
    ∃ E : (ι → K) ≃ᵐ (ι → K), (∀ a i, E a i = a i - c a i) ∧
      MeasurePreserving E (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, lv i < N := ⟨Finset.univ.sup lv + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  let T : (ι → K) → (ι → K) → ι → K := fun a b i => a i + c b i
  let g : ℕ → (ι → K) → ι → K := fun k => Nat.rec (motive := fun _ => (ι → K) → ι → K) (fun a => a) (fun _ f a => T a (f a)) k
  have gs : ∀ k a i, g (k + 1) a i = a i + c (g k a) i := fun k a i => rfl
  have gc : ∀ k, Continuous (g k) := by
    intro k
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      exact continuous_pi fun i => (continuous_apply i).add ((continuous_apply i).comp (hc.comp ih))
  have st : ∀ k a i, lv i < k → g (k + 1) a i = g k a i := by
    intro k
    induction k with
    | zero => intro a i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro a i hi
      rw [gs (k + 1), gs k]
      congr 1
      exact hd _ _ i fun t ht => ih a t (by omega)
  have right : ∀ a i, g N a i - c (g N a) i = a i := by
    intro a i
    have := st N a i (hN i)
    rw [gs] at this
    rw [← this]; abel
  have left : ∀ k b i, lv i < k → g k (fun i => b i - c b i) i = b i := by
    intro k
    induction k with
    | zero => intro b i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro b i hi
      show (b i - c b i) + c (g k fun i => b i - c b i) i = b i
      rw [hd (g k fun i => b i - c b i) b i fun t ht => ih b t (by omega)]
      exact sub_add_cancel _ _
  let H : (ι → K) ≃ₜ (ι → K) :=
    { toFun := fun a i => a i - c a i
      invFun := g N
      left_inv := fun b => funext fun i => left N b i (hN i)
      right_inv := fun a => funext fun i => right a i
      continuous_toFun := continuous_pi fun i => (continuous_apply i).sub ((continuous_apply i).comp hc)
      continuous_invFun := gc N }
  exact ⟨H.toMeasurableEquiv, fun a i => rfl, ArtinGaloisProofs.InertUnramifiedVector.shear μ lv c hc hd⟩

end ArtinGaloisProofs.ThetaBlockAlgebra
