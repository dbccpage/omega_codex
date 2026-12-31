import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TestLinearity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FactorBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Real (exp)
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors IsConvex units majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

variable {L : Lin} [World L] [Arith L] {n N d₀ d d' : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero d] [NeZero d'] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {Z : Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))} {P₀ P P' : Type}
  [Divisors P₀] [Divisors P] [Divisors P'] {pr : P₀ → Pair n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {h : Recurrence (Fld n)} {κ : Exact.TheoryConstantsCost} {X₀ : Summit.Model P₀ d₀}
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {ρ : P' → P}

variable (X X' ρ) in
structure Lifting : Prop where
  hom : Nonempty (X.Hom X' (· ∘ ρ))
  unit : ∀ u ∈ units P, u ∘ ρ ∈ units P'

omit [NeZero d] [NeZero d'] in
theorem Lifting.pulls (k : Lifting X X' ρ) : Exact.Pulls ρ := fun _ => k.hom.some.isPull.convex

variable (pr X₀ X) in
structure FactorWithLines where
  σ : P → P₀
  l : List ((P → P₀ × ℝ) × ℂ)
  spare : List (P → ℝ)
  {r : ℕ}
  s : Fin r → P → ℝ
  i : Fin r
  lifting : Lifting X₀ X σ
  factors : FactorBandData.AreFactors pr σ l spare
  few : l.length ≤ 2
  isSpare : Transport.IsSpare X
  grid : X.IsGrid (fun p => (pr (σ p)).det.z) s
  slow : s i = fun p => (pr (σ p)).det.mirror.z
  coords : ∀ υ ∈ l.map (fun x p => (x.1 p).2) ++ spare, ∃ j ≠ i, s j = υ ⊔ 0

namespace FactorWithLines
variable (w : FactorWithLines pr X₀ X) (K : FactorBandData N pr S φ κ)

def IsDeep : Prop := ∃ U₀ : P → ℝ, IsConvex U₀ ∧ ∀ U, IsConvex (U - U₀) →
  (K.pull w.factors.pulls).IsDeep (w.l.length + w.spare.length) X (fun p => (pr (w.σ p)).det.z) U w.s w.i ((K.plan w.σ w.l w.spare).test d)

variable (ρ) in
abbrev plan : FactorListData P' n := K.plan (w.σ ∘ ρ) (w.l.map fun x => (x.1 ∘ ρ, x.2)) (w.spare.map (· ∘ ρ))

def growth : ℝ := w.l.length * ((frank n - 1) / 2)

end FactorWithLines

variable (X X' ρ) in
def matching : Submodule ℝ (PolarisedTester P × PolarisedTester P') where
  carrier := {t | ∀ᶠ H in polars P, ∀ᶠ H' in polars P', Matches X X' ρ (t.1 H) (t.2 H')}
  zero_mem' := by simp [Matches, Transport.value]
  add_mem' a b := by
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [a, b] with H a b
    filter_upwards [a, b] with H' a b π e Y Y' F E x y z
    exact congrArg₂ (· + ·) (a π e F E x y z) (b π e F E x y z)
  smul_mem' c _ a := by
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [a] with H a
    filter_upwards [a] with H' a π e Y Y' F E x y z
    exact congrArg (c * ·) (a π e F E x y z)

namespace FactorWithLines
variable (w : FactorWithLines pr X₀ X) (K : FactorBandData N pr S φ κ) (factors : FactorBandData.AreFactors pr (w.σ ∘ ρ) (w.l.map fun x => (x.1 ∘ ρ, x.2)) (w.spare.map (· ∘ ρ)))
  (costs : Exact.modelConstantsCost d ≤ κ ∧ Exact.modelConstantsCost d' ≤ κ)
include factors costs

theorem test_matching (s) {D} (div : D ∈ (whole P).Div) : ((K.plan w.σ w.l w.spare).test d s D, (w.plan ρ K).test d' s (D ∘ ρ)) ∈ matching X X' ρ := by
  have true := (K.suits_pull w.factors).toIsTrue
  have e : ((K.plan w.σ w.l w.spare).classes s).map (fun x => (x.1.pull ρ, x.2 ∘ ρ)) = (w.plan ρ K).classes s := by
    simp only [FactorListData.classes, FactorBandData.plan, List.map_map, Function.comp_def, Exact.Class.pull_pull]; rfl
  have lines : ((K.plan w.σ w.l w.spare).classes s).map (·.2) ++ w.spare.map (exp s • ·) = (K.plan w.σ w.l w.spare).lines.map (exp s • ·) := by
    simp [FactorListData.classes, FactorListData.lines, FactorBandData.plan]
  have key := lineTest_pull (σ := ρ) (V := K.B s ∘ w.σ) (k := (K.plan w.σ w.l w.spare).classes s) (l := w.spare.map (exp s • ·))
    (fun x m => ⟨true.valid s x m, K.hasSomeNorm w.factors costs.1 s x m, by
      rw [← point_pull]; exact K.hasSomeNorm factors costs.2 s (x.1.pull ρ, x.2 ∘ ρ) (by rw [← e]; exact List.mem_map_of_mem m)⟩) (true.div s) div
    (lines ▸ List.forall_mem_map.2 fun υ i => Submodule.smul_mem _ _ (true.unit υ i)) X X'
  rw [e] at key
  have len : (w.plan ρ K).lines.length = (K.plan w.σ w.l w.spare).lines.length := by simp [FactorListData.lines, FactorBandData.plan]
  rw [show (w.spare.map (exp s • ·)).map (· ∘ ρ) = (w.plan ρ K).spare.map (exp s • ·) by simp only [FactorBandData.plan, List.map_map]; rfl] at key
  unfold FactorListData.test
  rw [len]
  refine Eventually.mono key fun H h => h.mono fun H' h π e Y Y' F E x y z => ?_
  exact congrArg (_ * ·) (h π e F E x y z)

end FactorWithLines
end FormsAsCovers.Summit.Fibres
