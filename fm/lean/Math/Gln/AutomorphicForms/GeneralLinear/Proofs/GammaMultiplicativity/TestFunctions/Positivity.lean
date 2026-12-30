import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.ProductDichotomy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TestFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (uni_inv)
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (unipotent_archEmbed superdiagonal_archEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem fin3 (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hom : BallOfRadiusHalfInclusion) {S' : Finset (Pl k)} (c : k) (M : (Ad k)ˣ) (F : G k m → ℂ) (κ' : G k m → ℂ)
    (a : GL (Fin m) (EE k) → ℂ) (z₀ K1 K1' : ℂ) (ε ε' : ℝ)
    (st1 : ∀ h, (∀ u ∉ S', NK u h) → F h = 0 ∨ (F h = a (glInfiniteComponent h) * z₀ * κ' (jE (glInfiniteComponent h)) ∧ ∃ Y o, Uni Y ∧ Y * h = jE (glInfiniteComponent h) * o ∧ glInfiniteComponent o = 1 ∧ ∀ u, gv u o ∈ KO u m))
    (st2 : ∀ y, Near Set.univ ε' M y → F y = a (glInfiniteComponent y) * z₀ * κ' (jE (glInfiniteComponent y)))
    (ha : ∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t)
    (hau : ∀ u h, Uni u → a (u * h) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * a h)
    (htyE : ∀ u σ, Uni u → κ' (jE (u * σ)) = psi (algebraMap k _ (-c) * infiniteInclusion (sup 0 u)) * κ' (jE σ))
    (hε : ε ≤ 1 / 2) (hεε : ε' ≤ ε) (h1 : K1 ≠ 0) (h1' : K1' ≠ 0) (hz : ‖z₀ / K1 - 1‖ ≤ 1 / 8)
    (hK' : ∀ σ : GL (Fin m) (EE k), ‖σ.val - 1‖ ≤ ε → ‖κ' (jE σ) / K1' - 1‖ ≤ 1 / 8) (haε : ∀ σ : GL (Fin m) (EE k), ‖σ.val - 1‖ ≤ ε' → ‖a σ - 1‖ ≤ 1 / 8) :
    (∀ h, (∀ u ∉ S', NK u h) → F h ≠ 0 → ∃ y, Uni y ∧ y * h ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) ∧ (∀ h, (∀ u ∉ S', NK u h) → 0 ≤ (F h / (K1 * K1')).re) ∧
    ∀ y, Near Set.univ ε' M y → 1 / 2 ≤ (F y / (K1 * K1')).re := by
  refine ⟨fun h hh hF => ?_, fun h hh => ?_, fun y hy => ?_⟩
  · rcases st1 h hh with h0 | ⟨e, Y, o, hY, eY, ho, hoK⟩
    · exact absurd h0 hF
    have ha0 : a (glInfiniteComponent h) ≠ 0 := by intro h0; rw [e, h0, zero_mul, zero_mul] at hF; exact hF rfl
    obtain ⟨u, σ, t, hu, hσ, eσ, _, _⟩ := ha _ ha0
    refine ⟨(jE u)⁻¹ * Y, uni_mul hm (uni_inv hm (unipotent_archEmbed hu)) hY, ?_⟩
    have : (jE u)⁻¹ * Y * h = jE σ * o := by rw [mul_assoc, eY, eσ, map_mul]; group
    rw [this]
    refine hom k m _ ?_ fun w => ?_
    · rw [map_mul, ((hc k m).jE σ).1, ho, mul_one]; exact hσ.trans hε
    · rw [map_mul, ((hc k m).jE σ).2 w, one_mul]; exact hoK w
  · rcases st1 h hh with h0 | ⟨e, _⟩
    · rw [h0]; simp
    by_cases ha0 : a (glInfiniteComponent h) = 0
    · rw [e, ha0]; simp
    obtain ⟨u, σ, t, hu, hσ, eσ, ht, hat⟩ := ha _ ha0
    have e2 : F h / (K1 * K1') = (t : ℂ) * ((z₀ / K1) * (κ' (jE σ) / K1')) := by
      rw [e, eσ, hau u σ hu, htyE u σ hu, hat]
      field_simp
      linear_combination ((t : ℂ) * z₀ * κ' (jE σ)) * psi_neg hp c (infiniteInclusion (sup 0 u))
    rw [e2, re_ofReal_mul]
    have := re_ge (nb hz (hK' σ hσ))
    exact mul_nonneg ht (by linarith)
  · have hy1 : ‖(glInfiniteComponent y).val - 1‖ ≤ ε' := hy.1
    have e2 : F y / (K1 * K1') = ((z₀ / K1) * (κ' (jE (glInfiniteComponent y)) / K1')) * a (glInfiniteComponent y) := by
      rw [st2 y hy]; field_simp
    rw [e2]
    have := re_ge (nb (nb hz (hK' _ (hy1.trans hεε))) (haε _ hy1))
    linarith

end GeneralLinearForms.Proofs₂.TestFunctionConstruction
