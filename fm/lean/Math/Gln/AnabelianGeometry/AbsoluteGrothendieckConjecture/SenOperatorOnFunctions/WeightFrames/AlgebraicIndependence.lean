import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.SpanOfValues
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def frame_homs (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {φ | isContinuousHomToCp p V φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, fun u v => by
    simp only [Pi.add_apply, hφ.2, hψ.2]; abel⟩
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, hφ.2, smul_add]⟩

theorem frame_hom_one {V : Subgroup F} {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) : φ 1 = 0 := by
  have := hφ.2 1 1
  simp only [mul_one] at this
  exact left_eq_add.mp this

def frame_vals {V : Subgroup F} {R : ℕ} (x : Fin R → V → ℂ_[p]) (hx : ∀ i, isContinuousHomToCp p V (x i)) :
    AddSubmonoid (Fin R → ℂ_[p]) where
  carrier := Set.range fun (v : V) (i : Fin R) => x i v
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, funext fun i => (hx i).2 u v⟩
  zero_mem' := ⟨1, funext fun i => frame_hom_one p (hx i)⟩

theorem frame_alg_indep {V : Subgroup F} {R : ℕ} (x : Fin R → V → ℂ_[p]) (hx : ∀ i, isContinuousHomToCp p V (x i))
    (hli : LinearIndependent ℂ_[p] x) (Φ : MvPolynomial (Fin R) ℂ_[p])
    (hΦ : ∀ v : V, MvPolynomial.eval (fun i => x i v) Φ = 0) : Φ = 0 := by
  apply frame_zero_of_span (frame_vals p x hx) _ Φ
  · rintro _ ⟨v, rfl⟩; exact hΦ v
  · exact frame_span_vals x hli
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
