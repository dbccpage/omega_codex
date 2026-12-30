import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]

variable [AdeleTopologyProperties k]

theorem E_one {ι : Type} [Fintype ι] (ξ : ι → k) (x : ι → Ad k) : E 1 ξ x = conj (psi (ra ξ ⬝ᵥ x)) := by simp [E]

theorem E_neg (hψ : AdelicCharacterRules k) {ι : Type} [Fintype ι] (ξ : ι → k) (x : ι → Ad k) : E (-1) ξ x = psi (ra ξ ⬝ᵥ x) := by
  simp [E, psi_neg hψ]

theorem E_zero (hψ : AdelicCharacterRules k) {ι : Type} [Fintype ι] (c : k) (x : ι → Ad k) : E c (0 : ι → k) x = 1 := by
  have : ra (0 : ι → k) = (0 : ι → Ad k) := by funext i; simp [ra]
  simp [E, this, psi_zero hψ]

theorem conv (hψ : AdelicCharacterRules k) {ι : Type} [Fintype ι] (hav : AdelicAverageProperties k ι) (h4 : St_four) (f h : (ι → Ad k) → ℂ) (hf : Continuous f)
    (hh : Continuous h) (pf : Per f)
    (hs : Summable fun ξ : ι → k => ‖avg (fun x => f x * E 1 ξ x) * avg (fun x => h x * E (-1) ξ x)‖) :
    HasSum (fun ξ : ι → k => avg (fun x => f x * E 1 ξ x) * avg (fun x => h x * E (-1) ξ x)) (avg fun x => f x * h x) := by
  set Φ : (ι → Ad k) → ℂ := fun y => avg fun x => f (x + y) * h x with hΦ
  have cΦ : Continuous Φ := by
    refine hav.cont (ι → Ad k) (fun y x => f (x + y) * h x) ?_
    exact (hf.comp (continuous_snd.add continuous_fst)).mul (hh.comp continuous_snd)
  have pΦ : Per Φ := by
    intro ξ y
    simp only [hΦ]
    congr 1; funext x
    rw [show x + (ra ξ + y) = ra ξ + (x + y) by abel, pf]
  have cfΦ : ∀ ξ, cf Φ ξ = avg (fun x => f x * E 1 ξ x) * avg (fun x => h x * E (-1) ξ x) := by
    intro ξ
    have s1 : cf Φ ξ = avg fun y => avg fun x => f (x + y) * h x * conj (psi (ra ξ ⬝ᵥ y)) := by
      unfold cf; congr 1; funext y; rw [avg_mul_const]
    rw [s1, hav.swap ι (fun y x => f (x + y) * h x * conj (psi (ra ξ ⬝ᵥ y))) ?_]
    · have s2 : ∀ x, (avg fun y => f (x + y) * h x * conj (psi (ra ξ ⬝ᵥ y))) =
          avg (fun x => f x * E 1 ξ x) * (h x * E (-1) ξ x) := by
        intro x
        rw [← hav.shift (fun z => f z * E 1 ξ z) x (hf.mul (E_cont hψ _ _))
          (fun η z => congrArg₂ (· * ·) (pf η z) (E_per hψ _ _ η z)), ← avg_mul_const]
        congr 1; funext y
        rw [E_one, E_neg hψ, dotProduct_add, hψ.add, map_mul, add_comm x y]
        linear_combination (-(f (y + x) * h x * conj (psi (ra ξ ⬝ᵥ y)))) * conj_mul_psi hψ (ra ξ ⬝ᵥ x)
      simp only [s2]
      rw [avg_const_mul]
    · exact ((hf.comp (continuous_snd.add continuous_fst)).mul (hh.comp continuous_snd)).mul
        (continuous_conj.comp (hψ.cont.comp ((cont_dot _).comp continuous_fst)))
  have := h4 k ι Φ cΦ pΦ (by simpa only [cfΦ] using hs) 0
  simp only [cfΦ, dotProduct_zero, psi_zero hψ, mul_one] at this
  have e : Φ 0 = avg fun x => f x * h x := by simp only [hΦ, add_zero]
  rwa [e] at this

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.St_four → ReductionTheory.St_mat → ReductionTheory.St_rep → ProductOfCoefficientTowers := by
  intro hψ hav h4 hm hrep k _ _ _ m a b Ha Hb hz
  replace hψ : AdelicCharacterRules k := ps_of hψ
  have hA := hm (Ad k) m
  have hk := hm k m
  refine ⟨fun p h => ((Ha.cont p h).mul (Hb.cont p h)).measurable, fun p h γ g hγ => ?_, fun p h y g hy => ?_, fun p h h0 g hs => ?_⟩
  · show a p _ * b p _ = a p g * b p g
    rw [Ha.invq p h γ g hγ, Hb.invq p h γ g hγ]
  · show a p _ * b p _ = a p g * b p g
    rw [Ha.unipotentEquivariant p h y g hy, Hb.unipotentEquivariant p h y g hy, map_neg, map_one, one_mul, neg_one_mul, psi_neg hψ]
    linear_combination (a p g * b p g) * conj_mul_psi hψ (sup p y)
  · have hp := hm k p
    set u : (Fin p → k) → ℂ := fun ξ => avg (fun x : Fin p → Ad k => a p (col p x * g) * E 1 ξ x) *
      avg (fun x : Fin p → Ad k => b p (col p x * g) * E (-1) ξ x) with hu
    have hu1 : ∀ ξ : NonzeroVector k p, u ξ.1 = a (p - 1) (rat (up h.le (rep ξ.1)) * g) * b (p - 1) (rat (up h.le (rep ξ.1)) * g) := by
      intro ξ
      have e := (hrep k m p h.le h0).1 ξ.1 ξ.2
      rw [← coef hψ (hav k _) hA hk hp Ha h0 h, ← coef hψ (hav k _) hA hk hp Hb h0 h, e]
    have hu0 : ∀ ξ ∉ Set.range (Subtype.val : NonzeroVector k p → Fin p → k), u ξ = 0 := by
      intro ξ hξ
      have : ξ = 0 := by
        by_contra hne; exact hξ ⟨⟨ξ, hne⟩, rfl⟩
      subst this
      simp only [hu, E_zero hψ, mul_one, hz p h h0 g, mul_zero]
    have hs' : Summable fun ξ => ‖u ξ‖ := by
      refine (Function.Injective.summable_iff (g := (Subtype.val : NonzeroVector k p → Fin p → k)) Subtype.val_injective (f := fun ξ => ‖u ξ‖) fun ξ hξ => by
        simp [hu0 ξ hξ]).1 ?_
      refine hs.congr fun ξ => ?_
      simp only [Function.comp, hu1]
    have := conv hψ (hav k _) h4 _ _ (f_cont Ha h g) (f_cont Hb h g) (f_per hA hk Ha h g) hs'
    have h2 := (Function.Injective.hasSum_iff Subtype.val_injective hu0).2 this
    have e : u ∘ (Subtype.val : NonzeroVector k p → Fin p → k) = fun ξ : NonzeroVector k p =>
        a (p - 1) (rat (up h.le (rep ξ.1)) * g) * b (p - 1) (rat (up h.le (rep ξ.1)) * g) := funext hu1
    rw [e] at h2
    exact h2

end GeneralLinearForms.Proofs₂.MirabolicTowerConvergence
