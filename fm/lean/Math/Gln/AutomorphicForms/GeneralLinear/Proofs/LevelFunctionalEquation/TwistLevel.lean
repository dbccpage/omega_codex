import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.TwistSmoothness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Convolution.CoefficientTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem satake_twist₂ (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {u : Pl k} {f : G k n → ℂ} {a : Multiset ℂ} {e : ℂ} (h : Sat u f a) (he : IsUnramifiedWithValueAt χ u e) :
    Sat u (tx χ f) (a.map (· * e)) := by
  rw [twist_eq_twist_comp_det]; exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hB.uniformiserAndDetCompatibility₂ u h ((GeneralLinearForms.Proofs₂.IdeleClassCharacterCuspForm.main hB k χ hχ).2 u e he)

theorem isCuspForm_twist₂ (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {f : G k n → ℂ} (h : IsCuspForm f) : IsCuspForm (tx χ f) := by
  rw [twist_eq_twist_comp_det]; exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_cusp h (GeneralLinearForms.Proofs₂.IdeleClassCharacterCuspForm.main hB k χ hχ).1

section
variable (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a M : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ) (le : ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖)
include hB hD

theorem n2_le (v : Pl k) : ‖pv v (N ^ 2).val‖ ≤ ‖pv v N.val‖ := by
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, sq]
  exact mul_le_of_le_one_left (norm_nonneg _) (hD.md.2.1 v)

theorem md2 : IsModulus₂ Set.univ (N ^ 2) := by
  refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, hD.md.1, one_pow], fun v => (n2_le hB hD v).trans (hD.md.2.1 v), fun v hv => absurd (Set.mem_univ v) hv⟩

include le
theorem level_sq_twist {f : G k n → ℂ} (h : Lev Set.univ M f) : Lev Set.univ (N ^ 2) (tx χ f) := by
  intro y g hy
  simp only [tx]
  rw [h y g (near_up hy fun v => (n2_le hB hD v).trans (le v)), map_mul, map_mul, chi_near hB hD y hy, mul_one]

theorem closure_twist {e : Pl k → ℂ} (hC : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) (m : ℕ) (h0 : 0 < m) (φ : G k m → ℂ) (hφ : IsCuspForm φ) (v : G k m → ℂ)
    (h : InCuspidalClass ⟨m, h0, φ, hφ⟩ v) (hl : Lev Set.univ M v) : InCuspidalClass ⟨m, h0, tx χ φ, isCuspForm_twist₂ hB hD.ch hφ⟩ (tx χ v) := by
  obtain ⟨hc, hs, _⟩ := h
  refine ⟨isCuspForm_twist₂ hB hD.ch hc, ?_, N ^ 2, md2 hB hD, level_sq_twist hB hD le hl⟩
  have hS : ∀ᶠ u : Pl k in cofinite, u ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hs, hS] with u ⟨c, h1, h2⟩ hu
  exact ⟨_, satake_twist₂ hB hD.ch h1 (hC u hu), satake_twist₂ hB hD.ch h2 (hC u hu)⟩
end

theorem psi_neg (hB : ConverseTheoremPreliminaries.St_base) (z : Ad k) : psi (algebraMap k (Ad k) ((-1 : ℤ) : k) * z) = conj (psi z) := by
  have hψ := ps_of hB.psi k
  have h1 : psi (-z) * psi z = 1 := by rw [← hψ.add, neg_add_cancel, hψ.zero]
  have h2 := hψ.conj z
  have e : algebraMap k (Ad k) ((-1 : ℤ) : k) * z = -z := by simp
  rw [e]
  have h3 : psi z ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact mul_right_cancel₀ h3 (by rw [h1, mul_comm, h2])

theorem infinitePart_eq_one_of_near_zero₃ {T : Set (Pl k)} {M : (Ad k)ˣ} {x : G k n} (h : Near T 0 M x) : glInfiniteComponent x = 1 :=
  Units.ext (by simpa [sub_eq_zero] using norm_le_zero_iff.1 h.1)

theorem kap [IsTotallyReal k] [AdeleTopologyProperties k] (hB : ConverseTheoremPreliminaries.St_base) (hsd : ProductsFromTransfers.LebesgueMeasureSelfDual) (hnz : ArchimedeanParameters.St_nz) (hC : EisensteinSums.MirabolicCoefficientProperties) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (f : Form k) (M : (Ad k)ˣ)
    (L : (k →+* ℂ) → List CharacterEntry) (κ : G k f.n → ℂ) (hL : ∀ τ, (L τ).length = f.n) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (hU : IsClosedInvariantFormSpace f M 𝒰) (hK : MdK A L 𝒰 κ)
    (y x : G k f.n) (hy : Uni y) (hy' : IsTrivialOffPlaces S y) (hx : Near Set.univ 0 M x) : κ (y * x) = conj (psi (sup 0 y)) * κ 1 := by
  choose F hF hF1 using fun τ => hnz ℝ volume hsd f.n (-1) (L τ) (by norm_num) (hL τ)
  obtain ⟨v, hv, _, _, _, _, hfc⟩ := hK F hF
  have hP : (∏ i, Wf volume (-1) (L i) (F i) (A.gI i 1)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by rw [map_one]; exact hF1 i
  have gx := infinitePart_eq_one_of_near_zero₃ hx
  have e1 := hfc (y * x) 1 (by rw [map_mul, hy'.1, gx, one_mul])
  have e2 := hfc 1 1 (map_one _)
  rw [map_one, mul_one] at e1 e2
  obtain ⟨h1, h2, _, _⟩ := hU.2 v hv
  have hinv : IsInvariantRationalUnipotentFromRow 0 (v : G k f.n → ℂ) := by
    intro γ g _
    rcases h1 with h | h
    · rw [h]; rfl
    · exact h.1.inv γ g
  have c1 := (hC k f.n ((-1 : ℤ) : k) v 0 v.continuous hinv 0 le_rfl).2.2.1 y x (((hB.mat _ _).z0 y).2.2.1.1 hy)
  have c2 : co ((-1 : ℤ) : k) 0 v x = co ((-1 : ℤ) : k) 0 v 1 := by
    have := GeneralLinearForms.Proofs₂.ArchimedeanConvolutionFactor.coeff_comp_mul_right ((-1 : ℤ) : k) 0 v x 1
    rw [one_mul] at this
    rw [← this]
    congr 1
    funext g; exact h2 x g hx
  rw [psi_neg hB, c2, e1, e2] at c1
  exact mul_right_cancel₀ hP (by rw [c1]; ring)

end GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
