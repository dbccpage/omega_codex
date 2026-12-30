import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
section
variable {j : ℕ} {S : Type} [CommRing S]
def nA (h : c.LevelAffineMap j (c.Zn j)) : c.AffineMapsAtLevel j := ⟨h.a, fun r s => if s.1 then h.b r ((), s.2) else 0⟩
abbrev Lp (c : Cx A Φ K l k δ Ax) (j : ℕ) := Option (Fin (2 * δ) → Fin (g + g)) → c.LevelAffineMap j ℤ
def Lp.at (p : c.Lp j) (x : TensorCoordinates₂ g δ S) : c.LevelAffineMap j S := ⟨∑ t, t.elim 1 x • (p t).a.map (↑), ∑ t, t.elim 1 x • (p t).b.map (↑)⟩
def colP (i j : ℕ) : c.Lp j := fun t => t.elim 1 fun t => ⟨0, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (tn (Pi.single t 1) α)⟩
end
def Cov (p : ∀ j, c.Lp j) : Prop := ∃ C, ∀ᶠ j in c.UU, (∀ t r, (∀ r', |(p j t).a r r'| ≤ c.Q j ^ C) ∧ ∀ s, |(p j t).b r s| ≤ c.Q j ^ C) ∧
  ∀ (S : Type) [CommRing S] (x : TensorCoordinates₂ g δ S), IsUnit ((p j).at x) ∧ ∀ t u, tens t u * (p j).at x = (p j).at (u ^ δ • slotwiseTensorAction (fun _ => t) x) * tens t u
variable (v : Win c.F)
def bA (R : Type) [CommRing R] (h : ∀ j, c.LevelAffineMap j ℤ) : Mat (fun _ => R) (FrameProductIndex v) (FrameProductIndex v) := fun j =>
  c.pm R (nA (Aff.map (Int.castRingHom _) (h j))) ⊗ₖ tq v j (Aff.map (Int.castRingHom R) (h j))
abbrev JetMatrix₂ (o : BoxSides c.b (Fin n)) := Mat (fun _ => K) (JetIndexSet (P v) o) (JetIndexSet (P v) o)
def IsConstantInFlatFrames (z : Φ.T) (o : BoxSides c.b (Fin n)) (T : ComplexMatrixFamily (FrameProductIndex v) (FrameProductIndex v)) (t : JetMatrix₂ v o) : Prop := ∀ᶠ j in c.UU, IsUnit (t j) ∧ IsUnit (rd v z o j) ∧
  T j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) * rd v z o j = rd v z o j * (t j).map (algebraMap K ℂ)
def IsLowMatrix {ι : ExponentialSizeIndexSets c.b} (m : ℕ → ℕ) (t : Mat (fun _ => K) ι ι) : Prop := ∀ H, Bud c.b H → Le' (c := c) 3 (m ·) H → ∀ x, c.S.op t x ∈ c.g.K.K H _ ↔ x ∈ c.g.K.K H _
abbrev NodeClassWithJet.bA (s : c.NodeClassWithJet) (v : Win c.F) (R : Type) [CommRing R] (p : ∀ j, c.Lp j) := Cx.bA v R fun j => (p j).at s.e
structure Sds : Prop where
  ex : ∀ (s : c.NodeClassWithJet) p o m, Cov p → Ord o m → Le' (c := c) 2 (c.wt (pw v 1) ·) (m ·) → ∃ t, IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t ∧ IsLowMatrix m t
  uniq : ∀ z o T T' t t', IsConstantInFlatFrames v z o T t → IsConstantInFlatFrames v z o T' t' → (∀ᶠ j in c.UU, T j = T' j) → ∀ᶠ j in c.UU, t j = t' j
  mul : ∀ z o T T' t t', IsConstantInFlatFrames v z o T t → IsConstantInFlatFrames v z o T' t' → IsConstantInFlatFrames v z o (T * T') (t * t')
  cen : ∀ z ∈ c.Z, ∀ o h, Cen h → IsConstantInFlatFrames v z o (both v ℂ h) fun j => both v K h j ⊗ₖ 1
  bA_mul : ∀ (R : Type) [CommRing R] h h' j, IsUnit (h j) → IsUnit (h' j) → bA v R (h * h') j = bA v R h' j * bA v R h j
  inducedMatrix_linear : ∀ (R : Type) [CommRing R] (h : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ), bA v R (fun j => .lin (h j)) = both v R fun _ => h
  col : ∀ i, Cov (c := c) (colP i) ∧ ∀ (s : c.NodeClassWithJet) o t, s.IsSheetwiseShift o (true, i, 1) (M := P v) (fun j => tq v j ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (s.f α)⟩) t ↔
    IsConstantInFlatFrames v s.z o (s.bA v ℂ (colP i)) t
  hat : ∀ (s : c.NodeClassWithJet) p o w Ψ t (m m' : SignedMove) W a, Cov p → IsJet s.z o w Ψ → IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t →
    (∀ᶠ j in c.UU, ∀ (S : Type) [CommRing S] B μ (x : TensorCoordinates₂ g δ S), m.sh B μ * (p j).at x = (p j).at x * m'.sh B μ) →
    ∀ᶠ j in c.UU, t j * onM Ψ (moveMonomialMatrix v m W a) j = onM Ψ (moveMonomialMatrix v m' W a) j * t j
  car : ∀ (s : c.NodeClassWithJet) p o m Ψ t e u M w w' (y y' : c.S.X (c.SideAuxiliaryType (P v) e)) x x', Cov p → Thin v e u → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → Side o (fun _ => m) → IsJet s.z o 0 Ψ →
    Le' (c := c) 4 (u ·) (m ·) → Le' (c := c) 4 (m ·) (M ·) → IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t → Car u M w y → Car u M w' y' → c.bk.Val Ψ y x → c.bk.Val Ψ y' x' →
    dist (c.S.op t x) x' ≤ dist (c.S.op (s.bA v K p) (ind c.S w)) (ind c.S w')
  atm : ∀ (s : c.NodeClassWithJet) i N', IsPowerInCellRange (c := c) N' → (∀ᶠ j in c.UU, c.μ () j ≤ N' j * c.τ j ^ 2) →
    c.S.op (s.bA v K (colP i)) (ind c.S (letterAtom v N' (Uz δ))) = ind c.S (letterAtom v N' (Uz δ))
def Map3 (C : ℝ) : Prop := ∀ v e u M R R' N' (y : c.S.X (c.SideAuxiliaryType (P v) e)) m, c.WindowInRange v → Lev v e u M R R' → (∀ᶠ j in c.UU, N' j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j ∧ c.μ () j ≤ N' j * c.τ j ^ 2) →
  Car u M (letterAtom v N' (Uz δ)) y → ∀ s : c.NodeClassWithJet, Le' (c := c) 8 (M ·) (m ·) → Le' (c := c) 12 (m ·) (R' ·) →
    (∀ᶠ j in c.UU, R' j ≤ m j * c.τ j ^ 14 ∧ R' j * c.τ j ^ c.C ≤ c.Q j ^ (2 * k)) → s.Thn v y m √(C * (δ + 1))
end Cx
open Cx
def IndexMapProposition : Prop := All fun {_ _ _ _ _ _ _ l _ _ _ _ _} c => ∀ [Fact l.Prime] v, c.WindowInRange v → Sds (c := c) v
def IndexMapStatement : Prop := ∃ C, AllS fun c _ _ => Map3 (c := c) C

end TranscendenceDegreeOne.E
