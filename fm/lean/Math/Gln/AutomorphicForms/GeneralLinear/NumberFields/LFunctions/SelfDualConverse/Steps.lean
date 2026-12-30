import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.QuarticTwistFamilies
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Equivalence

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

instance fnC : Fn ℂ := ⟨Complex.I, (·⁻¹), Complex.exp, Complex.log, fun z => z.re, fun z => z.im, fun z => ‖z‖⟩
section
variable {C : Type} [CommRing C] [TopologicalSpace C] [Fn C] (Ψ : C ≃+* ℂ)
structure Dic : Prop where
  iso : Iso Ψ
  i : Ψ Fn.i = Complex.I
  inv : ∀ x, Ψ (Fn.inv x) = (Ψ x)⁻¹
  re : ∀ x, Ψ (Fn.re x) = (Ψ x).re
  im : ∀ x, Ψ (Fn.im x) = (Ψ x).im
  nrm : ∀ x, Ψ (Fn.nrm x) = ‖Ψ x‖
  cj : ∀ x, Ψ (cj x) = starRingEnd ℂ (Ψ x)
  pw : ∀ t s (r : ℝ), 0 < r → Ψ t = r → Ψ (pw t s) = (r : ℂ) ^ Ψ s
  pos : ∀ x, Pos x ↔ ∃ r : ℝ, 0 < r ∧ Ψ x = r
  le : ∀ x y (a b : ℝ), Ψ x = a → Ψ y = b → (le x y ↔ a ≤ b)
  lt : ∀ x y (a b : ℝ), Ψ x = a → Ψ y = b → (lt x y ↔ a < b)
  ent : ∀ (f : C → C) (g : ℂ → ℂ), (∀ x, Ψ (f x) = g (Ψ x)) → (Entire f ↔ Differentiable ℂ g)
variable {E P : Type} [Field E] [NumberField E] (π : P ≃ Pl E)
def nm (v : P) : ℕ := (π v).asIdeal.absNorm
def mx (v : P) (x : E) : Prop := (π v).valuation E x < 1
def Loc (F : P → C → C) (A : Regular.Lists E) : Prop := ∀ v X, Ψ (F v X) = ((A (π v)).map fun z => 1 - z * Ψ X).prod
def ListsAgree (β : P → FiniteList C) (A : Regular.Lists E) : Prop := ∀ v, A (π v) = ms Ψ (β v).z
def Val {p : ℕ} [Fact p.Prime] (O : C → Prop) (ι : PadicAlgCl p ≃+* ℂ) : Prop := ∀ x, O x ↔ ‖ι.symm (Ψ x)‖ ≤ 1
def HasTwoAdicGaloisRep (n : ℕ) (β : Regular.Lists E) (ι : PadicAlgCl 2 ≃+* ℂ) : Prop := ∃ r : Gal(AlgebraicClosure E/E) →* GL (Fin n) (PadicAlgCl 2), Continuous r ∧
  ∀ᶠ v : Pl E in cofinite, ∀ σ, (Regular.Power v 1 σ → r σ = 1) ∧
    (Regular.Power v (Ideal.absNorm v.asIdeal) σ → (r σ⁻¹).val.charpoly.map (ι : PadicAlgCl 2 →+* ℂ) = Regular.monic (β v))

theorem ae_iff {p : P → Prop} {p' : Pl E → Prop} (h : ∀ v, p v ↔ p' (π v)) : ForAllButFinitelyMany p ↔ ∀ᶠ w in cofinite, p' w := by
  constructor
  · rintro ⟨l, s, hs⟩
    refine mem_of_superset (Set.finite_range fun i => π (s i)).compl_mem_cofinite fun w hw => ?_
    obtain ⟨v, rfl⟩ := π.surjective w
    exact (h v).1 (hs v fun i e => hw ⟨i, e ▸ rfl⟩)
  · intro H
    obtain ⟨l, s, -, hs⟩ := (eventually_cofinite.1 H).fin_param
    refine ⟨l, fun i => π.symm (s i), fun v hv => (h v).2 (by_contra fun n => ?_)⟩
    obtain ⟨i, e⟩ := hs.superset n
    exact hv i (by simp [e])
end
theorem prime_iff {p : ℕ} : Prime p ↔ p.Prime := by
  rw [Nat.Prime, irreducible_iff]
  simp only [Nat.isUnit_iff]
  refine ⟨fun h => ⟨by have := h.1; omega, fun a b e => h.2 a b e.symm⟩, fun h => ⟨?_, fun a b e => h.2 e.symm⟩⟩
  obtain _ | _ | _ := p
  · simpa using @h.2 0 0 rfl
  · exact (h.1 rfl).elim
  · omega

def St_fn : Prop := IsFn ![1, Complex.I] ∧ ∀ (C : Type) [CommRing C] [TopologicalSpace C] [Fn C] (c : Fin 2 → C), IsFn c → ∃ Ψ : C ≃+* ℂ, Dic Ψ
def EulerProductFunctionalEquation : Prop := ∀ (C E P : Type) [CommRing C] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] (Ψ : C ≃+* ℂ) (π : P ≃ Pl E) (V : P → Prop) (W : Finset (Pl E))
  (F F' : P → C → C) (A A' : Regular.Lists E) (a : C → C) (a' : ℂ → ℂ), Dic Ψ → (∀ v, V v ↔ π v ∈ W) → Loc Ψ π F A → Loc Ψ π F' A' → (∀ x, Ψ (a x) = a' (Ψ x)) →
    (Nice (nm π) V F F' a ↔ Regular.ConverseHypothesis W A A' a') ∧ ∀ (b : C → C) (b' : ℂ → ℂ) c N (N' : ℝ), (∀ x, Ψ (b x) = b' (Ψ x)) → 0 < N' → Ψ N = N' →
    (Eqn (nm π) V F F' a b c N ↔ Regular.EntireWithFunctionalEquation W A A' a' b' (Ψ c) N')
def St_fac : Prop := ∀ (C : Type) [CommRing C] [TopologicalSpace C] [Fn C] (Ψ : C ≃+* ℂ) (a : C → C) (a' : ℂ → ℂ), Dic Ψ → (∀ x, Ψ (a x) = a' (Ψ x)) →
  (Factor a ↔ Regular.Factor a')
def AuxiliaryIntegralProperty : Prop := ∀ (R R' A : Type) [CommRing R'] [CommRing A] (f : R → A) (g : R' →+* A) (x : A), Set.range f = Set.range g → (IsIntegralOverImage f x ↔ g.IsIntegralElem x)
def St_val : Prop := ∀ (C : Type) [CommRing C] (Ψ : C ≃+* ℂ) (p : ℕ) [Fact p.Prime] (O : C → Prop), IsVal p O ↔ ∃ ι : PadicAlgCl p ≃+* ℂ, Val Ψ O ι
def AlgebraicClosureProperties : Prop := ∀ (E : Type) [Field E] [CharZero E], IsClosure (algebraMap E (AlgebraicClosure E)) ∧
  ∀ (Ω : Type) [CommRing Ω] (κ : E → Ω), IsClosure κ → ∃ Θ : Ω ≃+* AlgebraicClosure E, ∀ x, Θ (κ x) = algebraMap E _ x
def St_pow : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [CommRing Ω] (κ : E → Ω) (Θ : Ω ≃+* AlgebraicClosure E), (∀ x, Θ (κ x) = algebraMap E _ x) →
  (∀ σ, Aut κ σ ↔ ∃ g : Gal(AlgebraicClosure E/E), σ = fun x => Θ.symm (g (Θ x))) ∧
  ∀ (v : Pl E) (a : ℕ) (g : Gal(AlgebraicClosure E/E)), Power κ (fun x => v.valuation E x < 1) a (fun x => Θ.symm (g (Θ x))) ↔ Regular.Power v a g
def St_gal : Prop := ∀ (C E Ω P : Type) [CommRing C] [Field E] [NumberField E] [CommRing Ω] (Ψ : C ≃+* ℂ) (π : P ≃ Pl E) (κ : E → Ω) (Θ : Ω ≃+* AlgebraicClosure E)
  (n : ℕ) (β : P → FiniteList C) (A : Regular.Lists E) (O : C → Prop) (ι : PadicAlgCl 2 ≃+* ℂ), (∀ x, Θ (κ x) = algebraMap E _ x) → ListsAgree Ψ π β A → Val Ψ O ι →
    (Gal κ (mx π) (nm π) n β O ↔ HasTwoAdicGaloisRep n A ι)
def St_arith : Prop := ∀ (C E Ω P : Type) [CommRing C] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] [CommRing Ω] (Ψ : C ≃+* ℂ) (π : P ≃ Pl E) (κ : E → Ω)
  (Θ : Ω ≃+* AlgebraicClosure E) (n : ℕ) (β : P → FiniteList C) (A : Regular.Lists E), Dic Ψ → (∀ x, Θ (κ x) = algebraMap E _ x) → ListsAgree Ψ π β A →
    (Arith (nm π) κ (mx π) n β ↔ Regular.Arith n A)

end GeneralLinearForms.QuarticTwistFamilies
