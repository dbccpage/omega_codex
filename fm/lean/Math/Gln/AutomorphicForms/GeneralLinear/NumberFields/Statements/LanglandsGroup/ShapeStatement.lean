import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Topology RamanujanSelberg Matrix

set_option linter.dupNamespace false
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Shape
variable (L : Langlands)

def Frob {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar) (v : Pl K) (u : L.Z) : Prop := u ∈ L.sub ε ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (x : L.Z) (w : Weil p),
  L.IsPlace ((L.gal x : Qbar →+* Qbar).comp ε) p v ∧ HasDegree v (w, 1) 1 ∧ L.fin p (w, 1) = x * u * x⁻¹

structure Splitting : Type 1 where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [isGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [metrisable : TopologicalSpace.MetrizableSpace G]
  f : L.Z ≃ₜ* Multiplicative ℝ × G
  fin (p : ℕ) [Fact p.Prime] (g : WeilDeligne p) : (f (L.fin p g)).1.toAdd = g.1.val.2.toAdd * Real.log p
  inf (w : WeilReal) : (f (L.inf w)).1.toAdd = logNorm w
  dense (O : Set G) (δ : ℝ) : IsOpen O → O.Nonempty → 0 < δ → ∀ᶠ t in atTop, ∃ (p : ℕ) (_ : Fact p.Prime) (w : Weil p) (y : G),
    w.val.2.toAdd = 1 ∧ |Real.log p - t| < δ ∧ y * (f (L.fin p (w, 1))).2 * y⁻¹ ∈ O
attribute [instance] Splitting.group Splitting.topology Splitting.isGroup Splitting.compact Splitting.metrisable

structure Shape : Prop where
  split : Nonempty (Splitting L)
  components (z : L.Z) : L.gal z = 1 ↔ z ∈ connectedComponent 1
  generation : closure (Subgroup.normalClosure (L.inf '' {w | phase w ≠ 0}) : Set L.Z) = connectedComponent 1
  finite (H : Subgroup L.Z) (d : ℕ) (ρ : UnitaryRep H d) : IsOpen (H : Set L.Z) →
    (∀ (x : L.Z) (w : WeilReal) (u : H), phase w ≠ 0 → u.val = x * L.inf w * x⁻¹ → ρ u = 1) → (Set.range ρ).Finite
  frobenius (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) (v : Pl K) : ∃ u, Frob L ε v u
  chebotarev (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) (d e : ℕ) (ρ : UnitaryRep (L.sub ε) d) (σ : UnitaryRep (L.sub ε) e) :
    (∀ᶠ v in cofinite, ∀ u : L.sub ε, Frob L ε v u → (ρ u).val.trace = (σ u).val.trace) → ∀ z, (ρ z).val.trace = (σ z).val.trace

end GeneralLinearForms.MainStatements₂.Shape
