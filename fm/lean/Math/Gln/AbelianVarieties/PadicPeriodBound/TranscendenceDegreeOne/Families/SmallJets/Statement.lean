import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LocalDataStatementEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms.LU.S (Tiny Shows zi shiftedRename)
section
variable {k n p : ℕ} [Fact p.Prime] {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {K V : Type} [Field K] [NumberField K] [Fintype V]
  {c : Rc A (cF K) k ℛ 𝒞} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {o : Pw io r} (w : FixedPlaceWindow c.g.m o)
def FixedPlaceWindow.SmallJetsCondition : Prop := (∀ ι, IsoOn (c.BoundedElements₂ (c.sc 1) ι) w.D.red) ∧ w.S.AsymptoticMatrixCondition (ι := one c.b) (κ := one c.b) fun j => ((c.sc 2 j).factorial : o.O j) • 1
abbrev FixedPlaceWindow.wi (h : w.SmallJetsCondition) : LowDistanceReduction c :=
  { O := fun j => (PadicFieldIntegerSubring (o.k j)).comap io, R := o.O, f := fun _ => Subring.subtype _, ρ := o.ρ, inj := fun _ => Subtype.val_injective, S := w.S, D := w.D, iso := h.1, fac := h.2 }
def IsJ (e : BoxSides c.b (Fin n)) (ψ : PolynomialModuleFamily c.F.L (Fin n) e.ix) : Prop := ∀ j i, ψ j (.X i) = jm (e.e j) (MvPowerSeries.X i)
def Nr' (io : K →+* ℂ_[p]) (r : ℕ) (e : Fin n → ℕ) (W : V → MvPowerSeries (Fin n) ℂ_[p]) (a : V → MvPolynomial (Fin n) K) : Prop :=
  ∀ u (β : Fin n →₀ ℕ), (∀ i, β i < e i) → ‖io ((a u).coeff β) - MvPowerSeries.coeff β (W u)‖ ≤ ((p : ℝ) ^ r)⁻¹
def InC (io : K →+* ℂ_[p]) (L : ℕ) (W : V → MvPowerSeries (Fin n) ℂ_[p]) : Prop :=
  ∀ u β, MvPowerSeries.coeff β (W u) ∈ closure (Set.range io) ∧ ‖MvPowerSeries.coeff β (W u)‖ ≤ p ^ L
structure HullContext.Ats (h : HullContext c V) : Prop where
  dp : Lil c.b (fun j => max (c.b.H₀ j ^ 2) (c.sc 1 j)) (r ·) → w.SmallJetsCondition
  ex : ∀ (e : BoxSides c.b (Fin n)), (∃ ψ, IsJ e ψ) ∧ ∀ j L (W : V → _), InC io L W → ∃ a, Nr' io (r j) (e.e j) W a
  br : ∀ (d : w.SmallJetsCondition) (e : BoxSides c.b (Fin n)) ψ (L : ℕ → ℕ) (W : ℕ → V → _) a, IsJ e ψ → Lil c.b (fun j => L j * c.sc 2 j) (r ·) →
    (∀ᶠ j in c.UU, InC io (L j) (W j) ∧ Nr' io (r j) (e.e j) (W j) (a j)) → h.Br w.S.ren ((w.wi d).bar h (pull a ψ)) ∧
      ∀ a' 𝒯, (∀ᶠ j in c.UU, Nr' io (r j) (e.e j) (W j) (a' j)) → ∀ y ∈ h.Eqv 𝒯, (w.wi d).bar h (pull a' ψ) y = (w.wi d).bar h (pull a ψ) y
  star : ∃ C : ℕ, ∀ (d : w.SmallJetsCondition) (e : BoxSides c.b (Fin n)) ψ (L s : ℕ → ℕ) (W : ℕ → V → _) a (σ σ' : Type) [Fintype σ] [Fintype σ'] (B : ℕ)
    (U : Fin ((card (Fin n) + 2) * (B + 1) + 3) ↪ V) (M : c.PartialDegreeName V σ) (g : NameMap₂ V σ σ') (R : Nam V σ'), IsJ e ψ → Lil c.b (fun j => (L j + 1) * (s j + 1) * c.sc 2 j) (r ·) →
    c.IsLowMap M.K g → M.Fit R → M.Fit (g.ap R) → (∀ᶠ j in c.UU, InC io (L j) (W j) ∧ Nr' io (r j) (e.e j) (W j) (a j) ∧
      C * (s j + 1) ^ 2 * (r j + L j + ∑ i, e.e j i + 1) ≤ c.κ j ^ B ∧ c.κ j ^ B * c.Q₀ j ≤ c.Q j ∧ c.κ j ^ 5 ≤ M.K j ∧
      (∀ i x', (∀ x, (g j x x').degreeOf (U i) = 0) ∧ ∀ ω, (R j ω x').degreeOf (U i) = 0) ∧
      ∀ x x', Low (s j) (g j x x') ∧ Tiny (W j) (2 * k) (4 * k * e.e j ·) ((p : ℝ) ^ (C * (r j + 1)))⁻¹ (g j x x')) →
    w.S.ren (M.add (g.ap R)) ((w.wi d).bar h (pull a ψ) (h.hp false (fun _ => 2 * k) M.G)) = (w.wi d).bar h (pull a ψ) (h.hp false (fun _ => 2 * k) M.G)
end
def AtomsStatement : Prop := ∀ (k n p : ℕ) [Fact p.Prime] (ℛ 𝒞 : Type) [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] (A : Arith) (K V : Type) [Field K] [NumberField K]
  [Fintype V] (c : Rc A (cF K) k ℛ 𝒞) (io : K →+* ℂ_[p]) r (o : Pw io r) (w : FixedPlaceWindow c.g.m o) (h : HullContext c V), h.Nms → h.Hul → h.HullReadingLaws → h.Star → h.Ats (n := n) w
def OrdStmt : Prop := ∀ (K S J V : Type) [Field K] [CommRing S] [Algebra K S] [Fintype V] (d : ℕ) (w : J → MvPolynomial Empty K) (G : MvPolynomial (Empty ⊕ J) ℤ) (x : K)
  (ι : J → V) (s : V → ℤ) (a : V → S), Shows d Empty.elim w ∅ (zi K G) (.C x) → (∀ u, a (ι u) = algebraMap K S ((w u).coeff 0) + s (ι u)) →
  ∀ m : ℤ, Ord a true d (shiftedRename Empty.elim ι s G * .C m)

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
def renamedCopies {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem b R CoverAuxTypeFamily) {ι ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ι) (y : S.X ((one b).mul ν)) : S.X (ι.mul ν) :=
  S.op (ι := ((one b).mul ν).mul ι) (fun _ => mx _ fun x => (x.2, x.1.2)) (S.cp ρ y)
namespace Cx.Pt.Loc
variable (Λ : π.Loc)
def ctr (j : ℕ) (q : Λ.B.ι j) : c.V → MvPowerSeries (Fin n) ℂ_[p] := Sum.elim (fun i => .C (π.φ j ((c.X j).y i)) + .X i) fun u => Λ.w j u + (q.2 u : ℕ)
def Brg (e : BoxSides c.b c.V) (h : HullContext c.toRc c.V) : Prop := ∀ (d : π.w.SmallJetsCondition) E ψ (a : ∀ j, Λ.B.ι j → c.V → MvPolynomial (Fin n) K) (t : BoxSides c.b c.V) (ι : ExponentialSizeIndexSets c.b) (ρ : RenamingFamily ι) 𝒯 u,
  Λ.SidesAgreeExceptOrderOne e E → IsJ (c := c.toRc) Λ.o ψ → Lil c.b (fun j => Λ.N j * c.sc 2 j) (π.r ·) →
  (∀ᶠ j in c.UU, ∀ q, InC π.io (Λ.N j) (Λ.ctr j q) ∧ Nr' π.io (π.r j) (Λ.o.e j) (Λ.ctr j q) (a j q)) → c.S.AsymptoticMatrixCondition (upM (one c.b) e h.e (blk _ h.e t)) →
  ∀ y ∈ h.Eqv 𝒯, u = renamedCopies c.S (ι := ι.mul c.β) (fun j x => ρ j x.1) (c.S.op (upM (one c.b) e h.e (blk _ h.e t)) (c.S.cp 1 y)) → Fam e u → Λ.Grd u (Λ.bar u) →
    π.w.S.IsDirectSumOfPieces (Λ.bar u) fun q => renamedCopies π.w.S ρ ((π.w.wi d).bar h (pull (fun j => a j (q j)) ψ) y)
end Cx.Pt.Loc
def SmallJetsStatement : Prop := AllP fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c _ _} π e => Cx.Le' (c := c) 4 1 (π.r ·) → ∀ (h : HullContext c.toRc c.V) (Λ : π.Loc), h.HullReadingLaws → Λ.Brg e h

end TranscendenceDegreeOne.E
