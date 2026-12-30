import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

section mat
variable {A : Type} [CommRing A] {n i : ℕ}

theorem blk_add (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b; simp only [blk, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem uni_add (x y : Blk n i → A) : uni (x + y) = uni x * uni y := by
  apply Units.ext
  show (1 + blk (x + y) : Matrix (Fin n) (Fin n) A) = (1 + blk x) * (1 + blk y)
  rw [blk_add]; simp only [add_mul, mul_add, one_mul, mul_one, blk_mul, add_zero]; abel
end mat

variable {k : Type} [Field k] [NumberField k]

theorem uni_rat {n i : ℕ} (ξ : Blk n i → k) :
    uni (fun p => algebraMap k (Ad k) (ξ p)) = rat (uni ξ) := by
  apply Units.ext; ext a b
  simp [rat, uni, blk]
  split_ifs <;> simp [Matrix.one_apply]

theorem cnt (k : Type) [Field k] [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

abbrev Gam (k : Type) [Field k] [NumberField k] (ι : Type) : AddSubgroup (ι → Ad k) :=
  AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 k) k

theorem gam_rat {ι : Type} (γ : Gam k ι) : ∃ ξ : ι → k, ra ξ = (γ : ι → Ad k) := by
  obtain ⟨x, hx⟩ := γ
  choose ξ hξ using fun p => hx p (Set.mem_univ p)
  exact ⟨ξ, funext hξ⟩

instance cntG {ι : Type} [Fintype ι] : Countable (Gam k ι) := by
  have := cnt k
  refine Function.Surjective.countable (f := fun ξ : ι → k => (⟨ra ξ, fun p _ => ⟨ξ p, rfl⟩⟩ : Gam k ι)) ?_
  intro γ
  obtain ⟨ξ, hξ⟩ := gam_rat γ
  exact ⟨ξ, Subtype.ext hξ⟩

section meas
variable [AdeleTopologyProperties k]

theorem fd_int {ι : Type} [Fintype ι] (hav : AdelicAverageProperties k ι) (f : (ι → Ad k) → ℂ)
    (hf : ∀ (ξ : ι → k) x, f (ra ξ + x) = f x) (h0 : avg f = 0) (μ : Measure (ι → Ad k)) [μ.IsAddHaarMeasure]
    (D : Set (ι → Ad k)) (hD : IsAddFundamentalDomain (Gam k ι) D μ) : ∫ x in D, f x ∂μ = 0 := by
  have := hav.haar
  have e := Measure.isAddLeftInvariant_eq_smul μ (muP k ι)
  have hinv : ∀ (γ : Gam k ι) x, f (γ +ᵥ x) = f x := by
    intro γ x
    obtain ⟨ξ, hξ⟩ := gam_rat γ
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hξ, hf]
  have hE : IsAddFundamentalDomain (Gam k ι) (Set.univ.pi fun _ => D0 k) μ := by
    refine hav.dom.mono ?_
    rw [e]; exact Measure.smul_absolutelyContinuous
  rw [hD.setIntegral_eq hE hinv, e, Measure.restrict_smul, integral_smul_nnreal_measure]
  have : ∫ x in Set.univ.pi (fun _ => D0 k), f x ∂muP k ι = 0 := h0
  rw [this, smul_zero]
end meas

end GeneralLinearForms.Proofs₂.AdelicCuspForms
