import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.FrobeniusOnRootsOfUnity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ResidueFieldAction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.FiniteOrbit
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section IV
variable {l : ℕ} [Fact l.Prime]

theorem norm_det_le_one_of_norm_entry_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ_[l]) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[l])‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  have h2 : ‖∏ i, M (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  nlinarith [norm_nonneg ((Equiv.Perm.sign σ : ℤ) : ℂ_[l]), norm_nonneg (∏ i, M (σ i) i)]

theorem norm_adjugate_le_one_of_norm_entry_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ_[l]) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : Fin n) :
    ‖M.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one_of_norm_entry_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h a b

theorem padicComplex_norm_eq_one_of_pow_eq_one₂ {N : ℕ} (hN : 0 < N) {z : ℂ_[l]} (hz : z ^ N = 1) : ‖z‖ = 1 := by
  have : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this

theorem padicComplex_norm_sub_le_max₅ (x y : ℂ_[l]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_sub_rootOfUnity_eq_one_of_not_dvd {N : ℕ} (hN : 0 < N) (hlN : ¬ l ∣ N) {x y : ℂ_[l]} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (hne : x ≠ y) : ‖x - y‖ = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun h => hne (rootOfUnity_eq_of_norm_sub_lt_one₂ hlN hx hy h))
  refine (padicComplex_norm_sub_le_max₅ x y).trans ?_
  rw [padicComplex_norm_eq_one_of_pow_eq_one₂ hN hx, padicComplex_norm_eq_one_of_pow_eq_one₂ hN hy, max_self]

theorem norm_det_vandermonde_rootsOfUnity_eq_one {N : ℕ} (hN : 0 < N) (hlN : ¬ l ∣ N) {n : ℕ} (v : Fin n → ℂ_[l]) (hv : Function.Injective v)
    (hv1 : ∀ j, v j ^ N = 1) : ‖(Matrix.vandermonde v).det‖ = 1 := by
  rw [Matrix.det_vandermonde, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [norm_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.1 hj
  exact norm_sub_rootOfUnity_eq_one_of_not_dvd hN hlN (hv1 j) (hv1 i) fun e => hij.ne' (hv e)
end IV
end PadicSections.G.LocalCurveModels
