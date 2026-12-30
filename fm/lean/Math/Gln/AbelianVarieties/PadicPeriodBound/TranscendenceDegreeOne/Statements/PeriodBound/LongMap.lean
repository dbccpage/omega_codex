import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.IndexMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.GradedReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallerModulus
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.IntegralShears

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable (v : Win c.F)
def ht (e : BoxSides c.b c.V) (q : SignedMove) (D : ℕ → ℕ) (a : ℕ → Fin c.gens.κ → ℕ) : CarrierSpace v e → CarrierSpace v e :=
  @invFun _ _ ⟨0⟩ (mv e (moveMonomialMatrix v q (c.τ * D) 0)) ∘ mv e (moveMonomialMatrix v q (c.τ * D) a)
def Pi' (e : BoxSides c.b c.V) (x' : ℕ) (y : Lt) (z : CarrierSpace v e) : Prop :=
  ∀ h : c.IntegralMapPair, IntegralMapPairCondition h → (∀ j t, Pat (CopyIndexSet c {x'} j) {r | y.Has r.1 ∧ (r.2 : ℕ) = y.c} (h t j)) → Tm v e h z = z
def pat (b : Bool) (i a x x' j : ℕ) : c.Lp j := fun t => t.elim (cond b 1 (add 1 ⟨i, a, x⟩ ⟨i, a, x'⟩)) fun t => ⟨cond b (arr ⟨i, a, x⟩ ⟨2 * δ + i, δ + a, x'⟩
  fun r' r => if r'.1 (Fin.last _) = r.1 0 ∧ ∀ s, r'.1 s.castSucc = some (t s) then 1 else 0) 0, 0⟩
abbrev aD (i a x x' : ℕ) : c.IntegralMapPair := fun _ _ => (add (C := Unit) 1 ⟨i, a, x⟩ ⟨i, a, x'⟩).a
structure TwoLevelData where
  (e e' : BoxSides c.b c.V)
  (u M R R' u' M' m N : ℕ → ℕ)
  s : c.NodeClassWithJet
  o : BoxSides c.b (Fin n)
  Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)
  L : LevelScaleCondition v (4 * δ + 2) e u M R R'
  L' : LevelScaleCondition v (4 * δ + 2) e' u' M' R' R'
  le : ScaleComparison c 1 u u' ∧ ScaleComparison c 4 u' m ∧ ScaleComparison c 4 m M'
  jet : Side o (fun _ => m) ∧ IsJet s.z o 0 Ψ
  dvd : ∀ᶠ j in c.UU, N j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j ∧ R' j ^ (2 * δ + 1) ∣ N j ∧ c.μ () j ≤ N j * c.τ j ^ 2
variable {v}
namespace TwoLevelData
variable (H : TwoLevelData v)
abbrev Y := c.S.X (JetIndexSet (P v) H.o)
def r (y : CarrierSpace v H.e') : H.Y := @epsilon _ ⟨0⟩ (c.bk.Val H.Ψ y)
def G (b : Bool) (i a x x' : ℕ) : H.Y → H.Y := c.S.op (epsilon (IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (pat b i a x x'))))
abbrev lo (w : c.S.X (P v)) : CarrierSpace v H.e' := lf H.e' (cr H.e H.u H.M w)
abbrev hi (w : c.S.X (P v)) : CarrierSpace v H.e' := cr H.e' H.u' H.M' w
def LiesOverJets (f : CarrierSpace v H.e' → CarrierSpace v H.e') (f' : H.Y → H.Y) : Prop := Iso f' ∧ ∀ y, Fam H.e' y → H.r (f y) = f' (H.r y)
structure IsJetSystem : Prop where
  see : See {y | Fam H.e' y} H.r
  iso : ∀ b, ∀ i ≤ 1, ∀ a ≤ δ, ∀ x x', x ≠ x' → Iso (H.G b i a x x') ∧ (b = false → H.LiesOverJets (Tm v H.e' (aD i a x x')) (H.G b i a x x'))
  tm : ∀ X f, (∀ y ∈ X, f y ∉ X) → ∃ T, H.LiesOverJets (Tm v H.e' (sh c X f 1)) T ∧
    ∀ b, ∀ i ≤ 1, ∀ a ≤ δ, ∀ x ∉ X, ∀ x', x ≠ x' → (∀ y ∈ X, f y ≠ x') → Function.Commute (H.G b i a x x') T
  hat : ∀ (q : SignedMove) D, q.IsAdmissibleMove δ → ScaleComparison c 0 (c.wt (Rc.pw v 1)) D → ScaleComparison c 4 D H.u' → ∀ f ∈ Hat v H.e' q D, ∃ f', H.LiesOverJets f f' ∧ ∀ b, ∀ i ≤ 1, ∀ a ≤ δ, ∀ x x', x ≠ x' →
    ((∀ t ∈ q, t.2.2.c ≠ x ∧ t.2.1.c ≠ x') → Function.Commute (H.G b i a x x') f') ∧ ∀ i' ≤ 1, ∀ a' ≤ δ, ∀ y y', [x, x', y, y'].Nodup →
      q = [(1, ⟨2 * cond b δ 0 + i, cond b δ 0 + a, x'⟩, ⟨2 * cond b δ 0 + i', cond b δ 0 + a', y'⟩), (1, ⟨i, a, x⟩, ⟨i', a', y⟩)] →
      Function.Commute (H.G b i' a' y y' ∘ H.G b i a x x') f'
def LongMapFirstCondition : Prop := ∀ b, ∀ i ≤ 1, ∀ a ≤ δ, ∀ x x' z, x ≠ x' → Fam H.e' z → Pi' v H.e' x' ⟨i, a, x⟩ z → H.G b i a x x' (H.r z) = H.r z
def HasScalarTwist : Prop := (∀ w, lf H.e' (cn c.S H.e w : CarrierSpace v H.e) = cn c.S H.e' w) ∧ ∃ (𝒟 : Set (CarrierSpace v H.e)) (ρ : CarrierSpace v H.e → CarrierSpace v H.e'), See 𝒟 ρ ∧
  (∀ y ∈ 𝒟, Fam H.e' (ρ y) ∧ (∀ h, IntegralMapPairCondition h → Tm v H.e h y ∈ 𝒟 ∧ ρ (Tm v H.e h y) = Tm v H.e' h (ρ y)) ∧ ∀ (q : SignedMove) D a, q.IsAdmissibleMove δ → ScaleComparison c 0 (c.wt (Rc.pw v 1)) D →
    ScaleComparison c 4 D H.u → (∀ j i, a j i ≤ D j) → ht v H.e q D a y ∈ 𝒟 ∧ ρ (ht v H.e q D a y) = ht v H.e' q D a (ρ y)) ∧
  ∀ μ i a x w, w = k1 v H.N μ 0 δ x True ∨ w = k1 v H.N 1 i a x True → w ∈ CarrierDomain v H.e H.u H.M → w ∈ CarrierDomain v H.e' H.u' H.M' →
    cr H.e H.u H.M w ∈ 𝒟 ∧ ρ (cr H.e H.u H.M w) = H.hi w
def Bas : Prop := ∀ x x', x ≠ x' → Arr (H.G true 0 δ x x') (H.r (H.lo (k1 v H.N (H.N / H.R ^ (2 * δ)) (2 * δ) (2 * δ) x' True)))
  (H.r (H.hi (k1 v H.N (H.N / H.R' ^ (2 * δ)) 0 δ x True)))
def End : Prop := (∀ i a x, k1 v H.N H.N i a x True = letterAtom v H.N ⟨i, a, x⟩) ∧ ∀ x ≠ 0, ∀ (y : CarrierSpace v H.e) y' η i, Car H.u H.M (letterAtom v H.N (Uz δ)) y → Fam H.e' y' →
  Arr (H.G true 0 0 x 0) (H.r (lf H.e' y)) (H.r y') → Perp {lf H.e' y} {y', cn c.S H.e' (letterAtom v H.N ⟨0, 0, x⟩)} → dist y' (cn c.S H.e' (letterAtom v H.N ⟨0, 0, x⟩)) ≤ η →
  ∃ t z, IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (colP i)) t ∧ c.bk.Val H.Ψ y z ∧ dist (c.S.op t z) z ≤ 4 * η
end TwoLevelData
variable (v)
def LongMapSecondCondition : Prop := ∀ e s M N (σ : Type) [Fintype σ] ν (p : σ → LetterRow g δ × ℕ) B i a x x', L0 v e s M → IsPowerInCellRange (c := c) N → Injective p → (∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j) →
  kw v N ν p B ∈ CarrierDomain v e s M → ((∀ α, (p α).2 ≠ x') → Pi' v e x' ⟨i, a, x⟩ (cr e s M (kw v N ν p B))) ∧
    (x ≠ x' → (∀ α, (p α).2 ≠ x) → Pi' v e x' ⟨i, a, x⟩ (cr e s M (kw v N ν p B ⊞₂ k1 v N 1 i a x True)))
def HasTwistPowerCarriers : Prop := ∀ e s M R R' N μ x, LevelScaleCondition v (2 * δ) e s M R R' → (∀ᶠ j in c.UU, N j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j) → Cell (c := c) R' N μ →
  k1 v N μ 0 δ x True ∈ CarrierDomain v e s M ∧ k1 v N μ (2 * δ) (2 * δ) x True ∈ CarrierDomain v e s M
def LongMapThirdCondition : Prop := ∀ N μ i a x x' w w', IsPowerInCellRange (c := c) N → (∀ᶠ j in c.UU, μ j ∣ N j) → x ≠ x' → w = k1 v N μ i a x True → w' = k1 v N μ i a x' True →
  Cx.Cen (aD (c := c) i a x x') ∧ matrixMovePoint v (aD i a x x') w' ∈ K₁ v ∧ Arr (matrixMovePoint v (aD i a x x')) w' w ∧ w' ⊞₂ matrixMovePoint v (aD i a x x') w' = w' ⊞₂ w
def AllB (p : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax}, Win c.F → Prop) : Prop :=
  All fun {_ _ _ _ _ _ _ l _ _ _ _ _} c => ∀ [Fact l.Prime] v, CarrierHypotheses (c := c) v → c.Jets → Sds (c := c) v → Nest (c := c) v → p (c := c) v
def LongMapFirstPart : Prop := AllB fun v => ∀ H : TwoLevelData v, H.IsJetSystem
def LongMapShearPart : Prop := AllB fun v => LongMapSecondCondition v ∧ ∀ H : TwoLevelData v, H.LongMapFirstCondition
def ScalarTwistExists : Prop := AllB fun v => ∀ H : TwoLevelData v, H.HasScalarTwist
def TwistPowerCarriersExist : Prop := AllB fun v => HasTwistPowerCarriers v ∧ LongMapThirdCondition v
def LongMapBaseCase : Prop := AllB fun v => LongMapSecondCondition v → HasTwistPowerCarriers v → ∀ H : TwoLevelData v, H.IsJetSystem → H.LongMapFirstCondition → H.Bas
def LongMapEndPart : Prop := AllB fun v => LongMapSecondCondition v → ∀ H : TwoLevelData v, H.IsJetSystem → H.LongMapFirstCondition → H.End

end TranscendenceDegreeOne.E.Ca
