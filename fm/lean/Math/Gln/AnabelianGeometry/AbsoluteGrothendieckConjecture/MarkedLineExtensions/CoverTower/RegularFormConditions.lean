import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Assembly.HolomorphicFormVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem regular_form_mem_nonunits (hOm : DifferentialOfCharacter p) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] (g1 : T.M ⊤)
    (hg : ∀ b : Place (Qb p) (T.M ⊤), 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g1) :
    (∀ (O : ValuationSubring T.KK) (a : Qb p), (∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ O) →
      T.x - algebraMap (Qb p) T.KK a ∈ O.nonunits → (g1 : T.KK) * (T.x - algebraMap (Qb p) T.KK a) ∈ O.nonunits) ∧
    ∀ O : ValuationSubring T.KK, (∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ O) → T.x ∉ O →
      (g1 : T.KK) * T.x ∈ O.nonunits := by
  obtain ⟨Dx, h1, h2⟩ := (hOm X A T ⊤ isOpen_univ).2
  let X1 : T.M ⊤ := algebraMap (RatFunc (Qb p)) (T.M ⊤) RatFunc.X
  have hX : (X1 : T.KK) = T.x := rfl
  have hd : ResiduesAndForms.C.Res.dx (Qb p) (T.M ⊤) X1 = 1 := Subtype.ext (by rw [← h2, hX, h1]; rfl)
  have hj : ∀ c : Qb p, ((algebraMap (Qb p) (T.M ⊤) c : T.M ⊤) : T.KK) = algebraMap (Qb p) T.KK c := fun c => rfl
  refine ⟨fun O a hO h => ?_, fun O hO h => ?_⟩
  · have := MarkedLineAssembly.as_pole (algebraMap (T.M ⊤) T.KK) (Or.inr hg)
      (y := X1 - algebraMap (Qb p) (T.M ⊤) a) (by rw [map_sub, hd, Derivation.map_algebraMap, sub_zero]) O
      (fun c => hO c) (Or.inl h)
    exact this
  · exact MarkedLineAssembly.as_pole (algebraMap (T.M ⊤) T.KK) (Or.inr hg) (y := X1) hd O (fun c => hO c)
      (Or.inr h)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
