import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.ScalarMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.UnitMeans.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaTorusCharacterStage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem n1 (B : AdeleComponentProperties k) {x : v.adicCompletion k} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · have := ((B.nrm v (x - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := ((B.nrm v x).2.2 (-(x - 1))).2
    rw [show x + -(x - 1) = 1 by ring, norm_one, norm_neg] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · linarith

def od (v : Pl k) : (v.adicCompletion k)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp (Units.map (Valued.v : Valuation (v.adicCompletion k) (WithZero (Multiplicative ℤ))).toMonoidHom)

theorem valuationHom_eq_ofAdd (x : (v.adicCompletion k)ˣ) (j : ℤ) (h : Valued.v x.val = WithZero.exp j) : od v x = Multiplicative.ofAdd j := by
  have : ((od v x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = Valued.v x.val := by
    simp [od, WithZero.unitsWithZeroEquiv]
  rw [h] at this
  exact WithZero.coe_injective this

theorem label (B : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (hL : IsUniformiserAndLevel v ϖ t) (χ : (v.adicCompletion k)ˣ →* ℂˣ)
    (h : ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → χ x = 1) : ∃ ξ : CharactersOfLevelTrivialAt v ϖ t, ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ξ.1 u = χ u := by
  have hu : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → (χ * (zpowersHom ℂˣ (χ ϖ)).comp (od v)) u = χ u := by
    intro u hu
    have : od v u = Multiplicative.ofAdd 0 := valuationHom_eq_ofAdd u 0 (by
      have := ((B.nrm v u.val).2.1 0).2 (by simpa using hu)
      simpa using this)
    simp [this]
  refine ⟨⟨χ * (zpowersHom ℂˣ (χ ϖ)).comp (od v), ?_, fun x hx => ?_⟩, hu⟩
  · have : od v ϖ = Multiplicative.ofAdd (-1) := valuationHom_eq_ofAdd ϖ (-1) hL.1
    simp [this]
  · rw [hu x (n1 B (hx.trans_lt hL.2.2)), h x hx]

theorem eigen_translate_of_relations {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F = 0)
    (z : GL (Fin n) (v.adicCompletion k)) (c : ℂ) (h : ∀ y, φ (y * finitePlaceEmbedding v z) = c * φ y) (g : GL (Fin n) (v.adicCompletion k)) : F (g * z) = c * F g := by
  have h1 : aJ v (Finsupp.single z 1 + Finsupp.single 1 (-c)) φ = 0 := by
    funext y
    simp only [aJ, act, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [h y]
  have h2 := congrFun (rel _ h1) g
  simp only [act] at h2
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h2
  simp only [one_mul, mul_one, Pi.zero_apply] at h2
  linear_combination h2

theorem cuspForm_central_eigen {φ : G k n → ℂ} (hφ : IsCuspForm φ) (x : (v.adicCompletion k)ˣ) : ∃ c : ℂ, ∀ y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal n x)) = c * φ y := by
  obtain ⟨z, hz⟩ : ∃ z : (Ad k)ˣ, finitePlaceEmbedding v (blockScalarDiagonal n x : GL (Fin n) (v.adicCompletion k)) = blockScalarDiagonal n z := GeneralLinearForms.Proofs₂.ScalarMatricesCentral.embedding_scalarMatrix _ n x
  obtain ⟨c, hc⟩ := hφ.cen z
  exact ⟨c, fun y => by rw [hz, ← GeneralLinearForms.Proofs₂.ScalarMatricesCentral.scalarMatrix_mul_comm₉, hc]⟩

theorem ai_eq_dia_mul_diagonal {R : Type} [CommRing R] {i : ℕ} (h : i + 1 = n) (τ : Rˣ) : (ai n i τ : GL (Fin n) R) = blockScalarDiagonal n τ * dg fun j => if j.val < i then τ⁻¹ else 1 := by
  apply Units.ext
  ext a b
  have ha := a.2
  by_cases hab : a = b
  · subst hab
    by_cases h1 : a.val = i
    · simp [ai, dg, blockScalarDiagonal, h1]
    · have h2 : a.val < i := by omega
      simp [ai, dg, blockScalarDiagonal, h1, h2]
  · simp [ai, dg, blockScalarDiagonal, hab]

theorem singleEntryDiagonal_one_eq_one {R : Type} [CommRing R] (i : ℕ) : (ai n i 1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  ext a b
  by_cases hab : a = b
  · subst hab; simp [ai, dg]
  · simp [ai, dg, hab]

end GeneralLinearForms.Proofs₂.GammaTorusCharacterStage
