import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.DiagonalSigns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseTheoremData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport (cS_eq cS_l cS_r)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem coK [IsTotallyReal k] [AdeleTopologyProperties k] (hb : St_base) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (S : Finset (Pl k))
    (μ : G k n →₀ ℂ) (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) (Θ κ sh : G k n → ℂ) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (hF : WhittakerFactorsAtInfinity A 1 Θ κ w)
    (hfac : ∀ y x, IsTrivialOffPlaces S y → EisensteinSums.IsTrivialAtInfinityAndOn S x → κ (y * x) = κ y * sh x) (hdep : ∀ g h, (∀ v ∉ S, gv v g = gv v h) → sh g = sh h)
    (hL : co (1 : k) 0 (act μ Θ) = act μ (co (1 : k) 0 Θ)) (g : G k n) :
    co (1 : k) 0 (act μ Θ) g = ArchimedeanConverse.WhittakerProduct₂ w sh g * act μ (fun g => κ (EisensteinSums.cS S g)) (EisensteinSums.cS S g) := by
  have C := hb.cmp k n
  rw [hL]
  unfold act ArchimedeanConverse.WhittakerProduct₂
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun y hy => ?_
  have oy := hμ y hy
  have sp := cS_spec C S g
  set gS := EisensteinSums.cS S g with hgS
  have key : g * y = (gS * y * (gS⁻¹ * g * (jE (glInfiniteComponent g))⁻¹)) * jE (glInfiniteComponent g) := by
    refine C.ext _ _ ?_ fun v => ?_
    · simp only [map_mul, map_inv, sp.1, oy.1, (C.jE _).1]; group
    · simp only [map_mul, map_inv, sp.2, (C.jE _).2 v]
      by_cases hv : v ∈ S
      · rw [if_pos hv]; group
      · rw [if_neg hv, oy.2 v (by simpa using hv)]; group
  have o1 : IsTrivialOffPlaces S (gS * y) := ⟨by rw [map_mul, sp.1, oy.1, one_mul], fun v hv => by
    rw [map_mul, sp.2, if_neg (by simpa using hv), oy.2 v hv, one_mul]⟩
  have o2 : EisensteinSums.IsTrivialAtInfinityAndOn S (gS⁻¹ * g * (jE (glInfiniteComponent g))⁻¹) := ⟨by simp only [map_mul, map_inv, sp.1, (C.jE _).1]; group, fun v hv => by
    simp only [map_mul, map_inv, sp.2, (C.jE _).2 v, if_pos hv]; group⟩
  have f := hF.2 (gS * y * (gS⁻¹ * g * (jE (glInfiniteComponent g))⁻¹)) (glInfiniteComponent g) (by rw [map_mul, o1.1, o2.1, one_mul])
  simp only [Int.cast_one] at f
  have e3 : sh (gS⁻¹ * g * (jE (glInfiniteComponent g))⁻¹) = sh g := hdep _ _ fun v hv => by
    simp only [map_mul, map_inv, sp.2, (C.jE _).2 v, if_neg hv]; group
  have e4 : ∀ τ, gr τ g = A.gI τ (glInfiniteComponent g) := fun τ => by rw [← hA n τ]; rfl
  show μ y * co (1 : k) 0 Θ (g * y) = (∏ τ, w τ (gr τ g)) * sh g * (μ y * κ (EisensteinSums.cS S (gS * y)))
  rw [key, f, hfac _ _ o1 o2, e3, cS_on C S o1]
  simp only [e4]
  ring

theorem act_cont {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] (μ : H →₀ ℂ) (Θ : H → ℂ) (h : Continuous Θ) : Continuous (act μ Θ) := by
  unfold act Finsupp.sum
  exact continuous_finsetSum _ fun y _ => continuous_const.mul (h.comp (continuous_id.mul continuous_const))

theorem act_inv (μ : G k n →₀ ℂ) (Θ : G k n → ℂ) (p : ℕ) (h : IsInvariantRationalUnipotentFromRow p Θ) : IsInvariantRationalUnipotentFromRow p (act μ Θ) := by
  intro γ g hγ
  unfold act
  refine Finsupp.sum_congr fun y _ => ?_
  rw [mul_assoc, h γ _ hγ]

end GeneralLinearForms.Proofs₂.ConverseTheoremData
