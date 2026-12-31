import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.FullFamilies

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {k S ι κ σ ν μ τ : Type} [CommRing k] [CommRing S] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype μ] [Fintype τ] [Fintype ν] [DecidableEq ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {M : FiniteLengthSystem.{0} k} (o : k →+* S)
def FiniteRankModule (ν : Type) [Fintype ν] [DecidableEq ν] := {ψ : S →+* Matrix ν ν k // ∀ r, ψ (o r) = r • 1}
variable {o}
def FiniteRankModule.cp (μ : Type) [Fintype μ] [DecidableEq μ] (ψ : FiniteRankModule o ν) : FiniteRankModule o (μ × ν) :=
  ⟨{ toFun := fun f => oneKronecker μ (ψ.1 f), map_one' := by rw [map_one]; exact one_kronecker_one
     map_mul' := fun f g => by rw [map_mul, ← mul_kronecker_mul, Matrix.one_mul]
     map_zero' := by rw [map_zero]; exact kronecker_zero _
     map_add' := fun f g => by rw [map_add]; exact kronecker_add _ _ _ }, fun r => by
    change oneKronecker μ _ = _; rw [ψ.2, oneKronecker, kronecker_smul, one_kronecker_one]⟩
def atS (ψ : FiniteRankModule o ν) (θ : Matrix κ ι S) : Matrix (κ × ν) (ι × ν) k := fun y x => ψ.1 (θ y.1 x.1) y.2 x.2
def rowS (ι : Type) [DecidableEq ι] {σ : Type} (p : σ → ι) (t : σ → S) : Matrix ι σ S := fun i s => if i = p s then t s else 0
variable (o) in
def Ind (t : τ → S) : Prop := ∀ c : τ → k, ∑ s, o (c s) * t s = 0 → c = 0
variable (o) in
def Dom : Prop := ∀ (τ ν : Type) [Fintype τ] [DecidableEq τ] [Nonempty τ] [Fintype ν] [DecidableEq ν] (t : τ → S) (ψ : FiniteRankModule o ν) (ε : ℝ), Ind o t → 0 < ε →
  ∃ (n m : ℕ) (ψ' : FiniteRankModule o (Fin (n + 1) × ν)) (w : Matrix (Fin (n + 1) × ν) (Fin m) k) (L : Matrix (τ × Fin m) (Fin (n + 1) × ν) k),
    (∀ f, Tri (fun y => y.1) (fun y => y.1) (ψ'.1 f) ((ψ.cp _).1 f)) ∧ L * (Matrix.of fun y (x : τ × Fin m) => (ψ'.1 (t x.1) * w) y x.2) = 1 ∧
      (n + 1) * card ν ≤ (1 + ε) * (card τ * m)
variable (o ι M) in
structure FamilyByValues where
  Φ : ∀ {ν : Type} [Fintype ν] [DecidableEq ν], FiniteRankModule o ν → M.Sub (ι × ν)
  hom : ∀ {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] (ψ : FiniteRankModule o ν) (ψ' : FiniteRankModule o ν') (c : Matrix ν' ν k),
    (∀ p, c * ψ.1 p = ψ'.1 p * c) → (Φ ψ).map (oneKronecker ι c) ≤ Φ ψ'
  tri : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (ψ ψ₀ : FiniteRankModule o ν) (d : ν → ℕ) (c : ℕ), (∀ p, Tri d d (ψ.1 p) (ψ₀.1 p)) →
    (Φ ψ₀).map (oneKronecker ι (pjR k (d · = c))) ≤ pcR (fun y => d y.2) c (Φ ψ)
abbrev ValueSubmodule (θ : Matrix κ σ S) (x : M.Sub σ) (ψ : FiniteRankModule o ν) : M.Sub (κ × ν) := (cpS ν x).map (atS ψ θ)
def FamilyByValues.Has (F : FamilyByValues ι M o) (θ : Matrix ι σ S) (x : M.Sub σ) : Prop := ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : FiniteRankModule o ν), ValueSubmodule θ x ψ ≤ F.Φ ψ
def FamilyByValues.Rk (F : FamilyByValues ι M o) (r : ℝ) : Prop := ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : FiniteRankModule o ν), lg (F.Φ ψ) ≤ r * card ν
end
def CoverFamilyValuesStatement : Prop := ∀ (k S V β : Type) [Field k] [Infinite k] [CommRing S] [IsDomain S] [Fintype V] [Fintype β] [Nonempty β] (y : MvPolynomial V k →+* S) (fr : β → S), Tay y →
  (∀ p : β → _, ∑ i, y (p i) * fr i = 0 → p = 0) → (∀ f, ∃ q ≠ 0, ∃ p : β → _, y q * f = ∑ i, y (p i) * fr i) → Dom (y.comp C)
def IndependentMultiplesContained : Prop := ∀ {k S G κ σ σ' τ ν : Type} [CommRing k] [CommRing S] [Group G] [Fintype κ] [Fintype σ] [Fintype σ'] [Fintype τ] [Fintype ν]
  [DecidableEq ν] {M : FiniteLengthSystem.{0} k} (_ : FiniteLengthSystem.Act G M) {o : k →+* S} (t : τ → S) (θ : Matrix κ σ S) (θ' : Matrix κ σ' S) (x : M.Sub σ) (Y : M.Sub σ')
  (B : σ → Prop) (ψ : FiniteRankModule o ν), M.mass = 1 → Dom o → Ind o t → x ≤ vanishingOnSubmodule M B →
  (∀ s, ∃ g : Matrix σ' σ k, x.map g ≤ Y ∧ ∀ i a, ¬B a → (θ' * g.map o) i a = t s * θ i a) → card τ * lg (ValueSubmodule θ x ψ) ≤ card ν * lg Y

variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι β ν : ExponentialSizeIndexSets b}
namespace Cov
variable (c : Cov R V β) (S : UltrafilterModuleSystem b R G)
abbrev o (j : ℕ) : R j →+* c.S j := (c.y j).comp C
abbrev CoverModuleFamily.at {c : Cov R V β} (Ψ : c.CoverModuleFamily ν) (j : ℕ) : FiniteRankModule (c.o j) (ν.ι j) := ⟨Ψ.ψ j, Ψ.lin j⟩
def gen (j : ℕ) (ι : Type) [DecidableEq ι] (e : V → ℕ) : Matrix ι ((ι × β.ι j) × ExponentBox₅ e) (c.S j) :=
  rowS ι (·.1.1) fun x => c.fr j x.1.2 * c.y j (monomial (mon x.2) 1)
abbrev FamiliesOverIndex (ι : ExponentialSizeIndexSets b) := ∀ j, FamilyByValues (ι.ι j) (S.M j) (c.o j)
variable {S}
def Gd (e : BoxSides b V) (a : S.N ((ι.mul β).mul e.ix)) (F : c.FamiliesOverIndex S ι) : Prop := ∃ (w : S.SubobjectSequence ((ι.mul β).mul e.ix)) (f : ℕ → ℝ), cl _ w = a ∧
  Tendsto f b.U (𝓝 (val a)) ∧ ∀ᶠ j in (b.U : Filter ℕ), (F j).Has (c.gen j _ _) (w j) ∧ (F j).Rk (f j * card (ι.ι j))
def CoverFamilyCondition (e : BoxSides b V) (u : S.X ((ι.mul β).mul e.ix)) : Prop := ∀ t, ∃ F, c.Gd e (u.step t) F
variable {c} in
def Val {e : BoxSides b V} (Ψ : c.CoverModuleFamily ν) (u : S.X ((ι.mul β).mul e.ix)) (z : S.X (ι.mul ν)) : Prop := c.Fam S e u ∧ ∀ t, val (z.step t) = val (u.step t) ∧
  ∃ F, c.Gd e (u.step t) F ∧ (cl (ι.mul ν) fun j => (F j).Φ (Ψ.at j)) = z.step t
end Cov
def AllCov (p : ∀ {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {β : ExponentialSizeIndexSets b},
    Cov R V β → UltrafilterModuleSystem b R G → Prop) : Prop := ∀ {b : Base} {R G : ℕ → Type} [∀ j, Field (R j)] [∀ j, CharZero (R j)] [∀ j, Group (G j)] {V : Type}
  [Fintype V] [DecidableEq V] {β : ExponentialSizeIndexSets b} (c : Cov R V β) (S : UltrafilterModuleSystem b R G), Tendsto b.H₀ b.U atTop → p c S
def SmallSpreadSmallDefect : Prop := AllCov fun c S => ∀ ι e u, c.Fam S (ι := ι) e u → c.CoverFamilyCondition e u
def FamiliesDeterminedByFullModule : Prop := AllCov fun {b R _ _ _ V _ _ β} c S => ∀ (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) u, c.Good e → S.Mod e u →
  (∀ (ν μ : ExponentialSizeIndexSets b) (Ψ : c.CoverModuleFamily ν) (w : Mat R ν μ) z, S.AsymptoticMatrixCondition (Ψ.cyc ι e w) → z = S.op (Ψ.cyc ι e w) (S.cp 1 u) → S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν) fun j =>
    {t | ∃ s, Ψ.Hom Ψ j s ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ s}) z z → c.Fam S e u) ∧
  ∀ e' r, S.AsymptoticMatrixCondition (upM (ι.mul β) e' e (blk R e r)) → c.Fam S e' (S.op (upM (ι.mul β) e' e (blk R e r)) (S.cp 1 u)) → c.Fam S e u

end TranscendenceDegreeOne.E
