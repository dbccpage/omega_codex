import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetTheory (NameSampleSpace Ren variableMap₂ pair FZ)
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L}
def FixedPlaceWindow.pt {o : Pw io r} (w : FixedPlaceWindow m o) (t : ℕ → ℝ) (ι : ExponentialSizeIndexSets b) {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) : w.S.X ι :=
  w.D.red (W.S.par fun j _ => U.sc (t j) • FZ A.toLeveledPartitionPartyModel (Y j))
structure Chn (m : LevelwiseModuleStructure W.L) (io : K →+* ℂ_[p]) (r : ℕ → ℕ) (l : ℕ) [Fact l.Prime] (ϱ : ℕ) (c H η : ℝ) where
  R : Type
  [fin : Fintype R]
  Γ : Fin ϱ → R → ℤ_[l]
  ind : LinearIndependent ℤ_[l] Γ
  t : ℕ → ℝ
  t_top : Tendsto t b.U atTop
  ν : ℕ → ℕ
  s : ℕ → ℕ
  I : ℕ → ℕ
  le : ∀ e, ∀ᶠ j in (b.U : Filter ℕ), s j + I j + e ≤ ν j
  H_eq : Tendsto (fun j => I j * Real.log l / t j) b.U (𝓝 H)
  h : ℕ → ℝ
  bud : Bud b h ∧ Lil b h (r ·) ∧ ∀ j, (I j + 1) ^ 3 * b.H₀ j ≤ h j
  Z : ∀ j, NameSampleSpace → R → ZMod (l ^ ν j)
  X : ℕ → ℕ × Fin ϱ → NameSampleSpace → ℤ
  uni : ∀ J, ∀ᶠ j in (b.U : Filter ℕ), JetTheory.Unif (pair (Z j) fun ω (y : Fin J × Fin ϱ) => (X j (y.1, y.2) ω : ZMod (l ^ I j)))
  o : Option (Fin ϱ) → Pw io r
  w : ∀ k, FixedPlaceWindow m (o k)
  ι : Option (Fin ϱ) → ExponentialSizeIndexSets b
  M : ∀ k, (w k).S.X (ι k)
  M₀ : (w none).S.X (ι none)
  near : dist M₀ (M none) ^ 2 ≤ 16 * c * H
  low : ∀ f : ∀ j, (R → ZMod (l ^ ν j)) → Fin ϱ → ZMod (l ^ I j),
    nrm ((w none).pt t (ι none) fun j => f j ∘ Z j) ^ 2 ≤ ip M₀ ((w none).pt t (ι none) fun j => f j ∘ Z j)
  one : ∀ (ch : Chain) (Y : ∀ j, NameSampleSpace → Fin ϱ → ZMod (l ^ I j)) k, (∀ j, ch.n j * b.H₀ j ≤ h j) → (∀ᶠ j in (b.U : Filter ℕ), JetTheory.Unif (Y j)) →
    dist (((w k).g ch).D.red (M k)) (((w k).g ch).D.red ((w k).pt t _ Y)) = dist (((w none).g ch).D.red (M none)) (((w none).g ch).D.red ((w none).pt t _ Y))
  mv : ∀ (J i : ℕ) (k : Fin ϱ), ∃ (κ : ExponentialSizeIndexSets b) (θ : Mat (o k).O κ (ι k)) (θ' : Mat (o k).O κ κ) (d : ∀ j, κ.ι j → ℕ) (ρ : RenamingFamily κ), (w k).S.AsymptoticMatrixCondition θ ∧ (w k).S.AsymptoticMatrixCondition θ' ∧ IsConstantOnFibres d ρ ∧
    (w k).S.gr d 1 ((w k).S.op θ (M k)) = (w k).S.op θ (M k) ∧
    dist ((w k).S.op θ' ((w k).S.gr d ρ ((w k).S.op θ (M k)))) ((w k).S.op θ (M k)) ≤ η ∧
    ∀ᶠ j in (b.U : Filter ℕ), ∀ a, (∃ α : Fin ϱ → ℤ_[l], variableMap₂ (ρ j a) (Z j) = fun ω x =>
      Z j ω x + PadicInt.toZModPow (ν j) ((l : ℤ_[l]) ^ s j * (Γ k x + (l : ℤ_[l]) * ∑ k', α k' * Γ k' x)) * X j (i, k) ω) ∧
      ∀ y : ℕ × Fin ϱ, y.1 < J → variableMap₂ (ρ j a) (X j y) = if y = (i, k) then -X j y else X j y
def PeriodBoundChainProperty : Prop := AllC fun {_ _ _ K _ _ _} m => ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (l : ℕ) [Fact l.Prime] (ϱ : ℕ) (c H η : ℝ),
  Chn m io r l ϱ c H η → 0 < H → 4 * η ^ 2 ≤ H → ϱ ≤ 64 * c

end TranscendenceDegreeOne.E
