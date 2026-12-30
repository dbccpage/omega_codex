import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.PolynomialTranslation
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open MvPolynomial

section
variable {V : Type} {R : ℕ}

def evalFunctional (W : Submodule ℂ_[p] (MvPolynomial (Fin R) ℂ_[p])) (a : Fin R → ℂ_[p]) :
    Module.Dual ℂ_[p] W where
  toFun Φ := eval a (Φ : MvPolynomial (Fin R) ℂ_[p])
  map_add' Φ Ψ := by simp
  map_smul' c Φ := by simp [smul_eq_C_mul]

def coeffFunctional (W : Submodule ℂ_[p] (MvPolynomial (Fin R) ℂ_[p])) (s : Fin R →₀ ℕ) :
    Module.Dual ℂ_[p] W where
  toFun Φ := coeff s (Φ : MvPolynomial (Fin R) ℂ_[p])
  map_add' Φ Ψ := by simp
  map_smul' c Φ := by simp

theorem mvPolynomial_eq_of_eval_eq (x : Fin R → V → ℂ_[p])
    (hx : ∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ v : V, eval (fun i => x i v) Φ = 0) → Φ = 0)
    (Φ Ψ : MvPolynomial (Fin R) ℂ_[p]) (h : ∀ v : V, eval (fun i => x i v) Φ = eval (fun i => x i v) Ψ) :
    Φ = Ψ :=
  sub_eq_zero.mp (hx _ fun v => by rw [map_sub, h v, sub_self])

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_sum_eval_eq_coeff (S : Finset (Fin R →₀ ℕ)) (x : Fin R → V → ℂ_[p])
    (hx : ∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ v : V, eval (fun i => x i v) Φ = 0) → Φ = 0)
    (s : Fin R →₀ ℕ) : ∃ c : V →₀ ℂ_[p], ∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ t ∈ Φ.support, t ∈ S) →
      (c.sum fun v t => t * eval (fun i => x i v) Φ) = coeff s Φ := by
  classical
  have : FiniteDimensional ℂ_[p] (restrictSupport ℂ_[p] (S : Set (Fin R →₀ ℕ))) :=
    Module.Finite.of_basis (basisRestrictSupport ℂ_[p] _)
  let W := restrictSupport ℂ_[p] (S : Set (Fin R →₀ ℕ))
  let E : V → Module.Dual ℂ_[p] W := fun v => evalFunctional p W (fun i => x i v)
  let Wd : Submodule ℂ_[p] (Module.Dual ℂ_[p] W) := Submodule.span ℂ_[p] (Set.range E)
  have h0 : Wd.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]; intro Φ hΦ
    rw [Submodule.mem_dualCoannihilator] at hΦ
    have : (Φ : MvPolynomial (Fin R) ℂ_[p]) = 0 := hx _ fun v => hΦ (E v) (Submodule.subset_span ⟨v, rfl⟩)
    rw [Submodule.mem_bot]; exact Subtype.ext this
  have hD : FiniteDimensional ℂ_[p] (Module.Dual ℂ_[p] W) := Subspace.instModuleDualFiniteDimensional
  have : FiniteDimensional ℂ_[p] Wd := FiniteDimensional.finiteDimensional_submodule Wd
  have htop : Wd = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Wd), h0, Submodule.dualAnnihilator_bot]
  have hm : coeffFunctional p W s ∈ Wd := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨c, fun Φ hΦ => ?_⟩
  have hW : Φ ∈ W := fun t ht => hΦ t ht
  have := congrArg (fun φ : Module.Dual ℂ_[p] W => φ ⟨Φ, hW⟩) hc
  simpa [Finsupp.sum, LinearMap.sum_apply, E, evalFunctional, coeffFunctional] using this
end

def translationDifference {F : Type} [Mul F] (v : F) : Module.End ℂ_[p] (F → ℂ_[p]) where
  toFun f := fun y => f (v * y) - f v
  map_add' f g := by funext y; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

section
variable {F : Type} [Group F] {V : Subgroup F}

def translationDifferenceCombination (c : V →₀ ℂ_[p]) : Module.End ℂ_[p] (F → ℂ_[p]) :=
  c.sum fun v t => t • translationDifference p (v : F)

theorem translationDifferenceCombination_apply (c : V →₀ ℂ_[p]) (f : F → ℂ_[p]) (y : F) :
    translationDifferenceCombination p c f y = c.sum fun v t => t * (f (v * y) - f v) := by
  simp [translationDifferenceCombination, Finsupp.sum, LinearMap.sum_apply, translationDifference]

theorem translationDifferenceCombination_one (c : V →₀ ℂ_[p]) (f : F → ℂ_[p]) : translationDifferenceCombination p c f 1 = 0 := by
  simp [translationDifferenceCombination_apply, Finsupp.sum]

theorem translationDifferenceCombination_cont [TopologicalSpace F] [IsTopologicalGroup F] (c : V →₀ ℂ_[p]) (f : F → ℂ_[p])
    (hf : Continuous f) : Continuous (translationDifferenceCombination p c f) := by
  have : translationDifferenceCombination p c f = fun y => ∑ v ∈ c.support, c v * (f (v * y) - f v) := by
    funext y; rw [translationDifferenceCombination_apply]; rfl
  rw [this]
  exact continuous_finsetSum _ fun v _ =>
    continuous_const.mul ((hf.comp (continuous_const.mul continuous_id)).sub continuous_const)

theorem translationDifferenceCombination_coeff {R : ℕ} (x : Fin R → V → ℂ_[p]) (S : Finset (Fin R →₀ ℕ)) (s : Fin R →₀ ℕ)
    (c : V →₀ ℂ_[p]) (hc : ∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ t ∈ Φ.support, t ∈ S) →
      (c.sum fun v t => t * eval (fun i => x i v) Φ) = coeff s Φ)
    (f : F → ℂ_[p]) (y : F) (Φ : MvPolynomial (Fin R) ℂ_[p])
    (hΦ : ∀ v : V, dy p V f y v = eval (fun i => x i v) Φ) (hS : ∀ t ∈ Φ.support, t ∈ S) :
    translationDifferenceCombination p c f y = coeff s Φ := by
  rw [translationDifferenceCombination_apply, ← hc Φ hS]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun v _ => ?_
  show c v * (f (v * y) - f v) = c v * eval (fun i => x i v) Φ
  rw [← hΦ v]; rfl
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
