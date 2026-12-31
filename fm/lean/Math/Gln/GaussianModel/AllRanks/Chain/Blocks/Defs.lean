import Gln.GaussianModel.AllRanks.Chain.Radii
import Gln.GaussianModel.AllRanks.Chain.Blocks.Bounded

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n : ℕ}

namespace Radii

structure Begins (S : Radii n) : Prop where
  kind : S.BeginsSharp ∨ S.BeginsBlurred
  bounded (s t) : Blocks.Bounded (S.green s t)
  early_lt_top {K} (s) : IsCompact K → 0 ∉ K → S.early s K < ⊤
  integrableOn_norm {K} (s) : IsCompact K → IntegrableOn (fun x => ‖real x‖) K (S.early s)

def Grows (S : Radii n) : Prop :=
  ∀ y, ∃ s, ∃ U ∈ 𝓝 0, ∃ (k : ℕ) (C R : ℝ), ∀ a, R ≤ ‖a‖ → S.early s {x | x - vec a y ∈ U} ≤ .ofReal (C * (1 + ‖a‖) ^ k)

end Radii

variable (n) in
structure Loose where
  fwd : Radii n
  bwd : Radii n
  dim_ne_zero : n ≠ 0
  begins : fwd.Begins
  begins' : bwd.Begins
  dual (φ : Test (Fin n) ℝ) (s s') : ∫ x, Test.mirror φ x ∂fwd.green s s' = ∫ x, φ x ∂bwd.green (-s') (-s)
  dual' (φ : Test (Fin n) ℝ) (s s') : ∫ x, Test.mirror φ x ∂bwd.green s s' = ∫ x, φ x ∂fwd.green (-s') (-s)

namespace Loose

variable (c : Loose n)

@[simps] def mirror : Loose n := ⟨c.bwd, c.fwd, c.dim_ne_zero, c.begins', c.begins, c.dual', c.dual⟩

def toChain (h : c.fwd.Tempered) (h' : c.bwd.Tempered) : Chain n :=
  ⟨⟨c.fwd, h, c.begins.kind⟩, ⟨c.bwd, h', c.begins'.kind⟩, c.dim_ne_zero, c.dual, c.dual'⟩

end Loose

end Grand.Chain
