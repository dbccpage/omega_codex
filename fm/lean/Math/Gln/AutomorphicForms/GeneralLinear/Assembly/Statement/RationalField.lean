import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements

abbrev AdeleClass : Type := Ad ℚ ⧸ AdeleRing.principalSubgroup (𝓞 ℚ) ℚ
variable {n : ℕ}
def IsCuspidal (φ : G ℚ n → ℂ) : Prop := ∀ [MeasurableSpace AdeleClass] [BorelSpace AdeleClass] (μ : Measure (Fin n → Fin n → AdeleClass)) [μ.IsAddHaarMeasure] (i : ℕ),
  0 < i → i < n → ∀ g, ∫ x, φ (uni (fun p : Blk n i => Quotient.out (x p.1.1 p.1.2)) * g) ∂μ = 0
structure IsCusp (φ : G ℚ n → ℂ) : Prop where
  ne : φ ≠ 0
  cont : Continuous φ
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  inv : ∀ (γ : GL (Fin n) ℚ) g, φ (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * g) = φ g
  cusp : IsCuspidal φ
structure HasSatake (v : Pl ℚ) (φ : G ℚ n → ℂ) (α : Fin n → ℂ) : Prop where
  unr : ∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g
  eig : ∀ ϖ, Unif v ϖ → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    hecke v (blockScalarDiagonal j ϖ) φ g = (√(q v) ^ (j * (n - j)) * ∑ s ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ s, α i) * φ g
structure Eigenform (n : ℕ) where
  φ : G ℚ n → ℂ
  S : Finset (Pl ℚ)
  α : Pl ℚ → Fin n → ℂ
  cusp : IsCusp φ
  sat : ∀ v ∉ S, HasSatake v φ (α v)
def Eigenform.params (f : Eigenform n) (v : Pl ℚ) : Multiset ℂ := Finset.univ.val.map (f.α v)

def WeilReal : Subgroup (Quaternion ℝ)ˣ where
  carrier := {w | w.val.imJ = 0 ∧ w.val.imK = 0 ∨ w.val.re = 0 ∧ w.val.imI = 0}
  mul_mem' := by rintro a b (⟨h, h'⟩ | ⟨h, h'⟩) (⟨k, k'⟩ | ⟨k, k'⟩) <;> simp [h, h', k, k']
  one_mem' := by simp
  inv_mem' := by rintro a (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [Quaternion.inv_def, h, h']
def WeilReal.pos (w : WeilReal) : ℝ := Real.log (‖w.1.val‖ ^ 2)
def WeilReal.phase (w : WeilReal) : ℂ := (w.1.val.re + w.1.val.imI * I) / ‖w.1.val‖
inductive HasShifts : (WeilReal → ℂ) → Multiset ℂ → Prop
  | zero : HasShifts 0 0
  | add {χ μ ψ ν} : HasShifts χ μ → HasShifts ψ ν → HasShifts (χ + ψ) (μ + ν)
  | one (β : ℝ) : HasShifts (fun w => exp (β * WeilReal.pos w * I)) {-β * I}
  | sign (β : ℝ) : HasShifts (fun w => exp (β * WeilReal.pos w * I) * if WeilReal.phase w = 0 then -1 else 1) {1 - β * I}
  | induced (β : ℝ) {n : ℕ} : 0 < n → HasShifts (fun w => exp (β * WeilReal.pos w * I) * (2 * (WeilReal.phase w ^ n).re)) {n / 2 - β * I, n / 2 + 1 - β * I}
structure Completion (α : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) where
  extra : Multiset (Nat.Primes × ℂ × ℤ)
  le : ∀ e ∈ extra, ‖e.2.1‖ ≤ 1
  poles : Multiset ℝ
  Q : ℝ
  QPositive : 0 < Q
  η : ℂ
  unit : ‖η‖ = 1
  Ξ : ℂ → ℂ
  entire : Differentiable ℂ Ξ
  zeros : ∀ s, Ξ s = 0 → s.re = 1 / 2
  equation : ∀ s, Ξ s = η * conj (Ξ (1 - conj s))
  euler : ∀ s : ℂ, 1 < s.re → ∃ P, HasProd (fun p : Nat.Primes => ((α p).map fun x => (1 - x * ((p : ℕ) : ℂ) ^ (-s))⁻¹).prod) P ∧
    Ξ s = (poles.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod * (Q : ℂ) ^ s * (μ.map fun m => Gammaℝ (s + m)).prod *
      (extra.map fun e => (1 - e.2.1 * ((e.1 : ℕ) : ℂ) ^ (-s)) ^ e.2.2).prod * P

abbrev Param (H : Type) [Group H] [TopologicalSpace H] (d : ℕ) : Type := H →ₜ* unitaryGroup (Fin d) ℂ
def primeDegree (v : Pl ℚ) : ℕ := ArithmeticFunction.cardFactors (Ideal.absNorm v.asIdeal)
def tensor (a b : Multiset ℂ) : Multiset ℂ := (a ×ˢ b).map fun z => z.1 * z.2
def Represents {H : Type} [Group H] [TopologicalSpace H] (IsFrob : Pl ℚ → H → Prop) (α : Pl ℚ → Multiset ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Param H d), ∀ᶠ v in cofinite, ∀ u, IsFrob v u → (ρ u).val.charpoly.roots = α v

structure Frame : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
  pos : Z → ℝ
  IsFrobenius : Nat.Primes → Z → Prop
  group : Subgroup Z
  index : group.index = Module.finrank ℚ ℚ
  IsFrob : Pl ℚ → group → Prop
  prime : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
    ∃ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ∧ ∃ u : group, u.val = θ ^ primeDegree v ∧ IsFrob v u
  cover : ∀ n ≥ 1, ∀ f : Eigenform n, ∃ ρ : Param group n,
    (∀ᶠ v in cofinite, (∃ u, IsFrob v u) ∧ ∀ u, IsFrob v u → (ρ u).val.charpoly.roots = f.params v) ∧
    ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤
  Rep : (Pl ℚ → Multiset ℂ) → Prop
  rep : ∀ α, Represents IsFrob α → Rep α
  rep_tensor : ∀ α β, Rep α → Rep β → Rep fun v => tensor (α v) (β v)
  Cusp : Type
  α : Cusp → ℕ → Multiset ℂ
  forms : ∀ γ, Rep γ → ∃ l : Multiset Cusp, ∀ᶠ v : Pl ℚ in cofinite, γ v = l.bind fun π => α π (Ideal.absNorm v.asIdeal)
  realised : ∀ π, ∃ n ≥ 1, ∃ f : Eigenform n, ∀ᶠ v : Pl ℚ in cofinite, α π (Ideal.absNorm v.asIdeal) = f.params v
  ι : WeilReal →ₜ* Z
  Fr : Nat.Primes → Z
  frob : ∀ p, IsFrobenius p (Fr p)
  pos_ι : ∀ w, pos (ι w) = WeilReal.pos w
  completes : ∀ {d : ℕ} (π : Param Z d), ∃ μ, HasShifts (fun w => (π (ι w)).val.trace) μ ∧
    Nonempty (Completion (fun p => (π (Fr p)).val.charpoly.roots) μ)
attribute [instance] Frame.grp Frame.top

def RationalFieldConclusion : Prop := Frame → Main.Laplace ∧ Main.Everywhere ℚ ∧ Main.SelbergClass ℚ ℚ

end GeneralLinearForms.LanglandsGroupStatements
