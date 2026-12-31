import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.Statement
import Gln.AbcConjecture.Foundations.JetTheory.Lifts
import Gln.AbcConjecture.Foundations.JetTheory.BandCurves

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

variable {A : Arith} {dg : Degree A}
section
open JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p]
def sm {W : ResData p} (σ : ℕ → (JetTheory.NameSampleSpace → ZMod p) → W.M.F) {J : ℕ} {ι : Type} [Fintype ι]
    (E : JetTheory.NameSampleSpace → Fin J × ι → ZMod p) : W.M.F := finsetBoxSum Finset.univ fun x : Fin J × ι => σ x.1 fun ω => E ω x
structure Bnd (W : ResData p) (J a : ℕ) (ν : ℝ) where
  σ : ℕ → (JetTheory.NameSampleSpace → ZMod p) → W.M.F
  eqv : ∀ j, Eqv (σ j)
  nrm : ∀ {ι : Type} [Fintype ι] (E : _ → Fin J × ι → _), JetTheory.Unif E → nrm (sm σ E) ^ 2 = J * card ι * ν ∧ HasSubGaussianMoments (sm σ E)
  flat : ∀ {ι : Type} [Fintype ι] (E : _ → Fin J × ι → _), JetTheory.Unif E → ∃ K, FlatCone K ∧ ∀ x, σ x.1 (fun ω => E ω x) ∈ K
  one : ∀ j < J, ∀ E E', JetTheory.Unif (pair E E') → HCone.nrm (σ j E) ^ 2 = ν ∧ HasSubGaussianMoments (σ j E) ∧ ip (σ j E) (σ j E') = 0
  gl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (E : _ → Fin J × ι → _) (g : Matrix ι ι (ZMod p)), JetTheory.Unif E → IsUnit g →
    sm σ (fun ω x => (g *ᵥ fun k => E ω (x.1, k)) x.2) = sm σ E
  md : ∀ {ι : Type} [Fintype ι] (E E' : _ → Fin J × ι → _), JetTheory.Unif E → JetTheory.Unif E' →
    dist (sm σ E) (sm σ E') ≤ 4 * √(JetTheory.H fun ω => E ω - E' ω)
  mean : ∀ {ι Γ : Type} [Fintype ι] [Fintype Γ] (q : ℕ) (Y : _ → Fin J × Option ι → ZMod p) (U : Fin q → _ → ι → ZMod p)
    (f : Fin q → JetTheory.NameSampleSpace → Γ) (l : Γ → ZMod p), 0 < q → JetTheory.Unif (fun ω => (Y ω, fun k => (U k ω, f k ω))) →
    dist ((q : ℝ≥0)⁻¹ • HCone.boxSum (fun k => if h : k < q then
      sm σ (fun ω x => Y ω x - x.2.elim (l (f ⟨k, h⟩ ω)) (U ⟨k, h⟩ ω)) ⊞₂ FZ W (f ⟨k, h⟩) else 0) q)
      (sm σ fun ω (x : Fin J × Unit) => Y ω (x.1, none)) ^ 2 ≤ (J * card ι * ν + Real.log (card Γ)) / q
  curve : ∀ j < J, ∀ E E' (N : Finset (OnePoint (ZMod p))) (s : ZMod p), JetTheory.Unif (pair E E') → 4 ≤ N.card →
    dist (hR p N (fun v => ((2 ^ j * a : ℕ) : ℝ≥0) • σ j (v.elim E' fun c ω => E ω + c * E' ω)) s)
      (((N.card * (2 ^ j * a) : ℕ) : ℝ≥0) • σ j fun ω => E ω + s * E' ω) ≤ 3 * (2 ^ j * a)
end
def WOn {G : Type} [Fintype G] (I : Finset Name) (S : A.M.Sub G) : Prop := PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) G S
def StepsAreWordsOn {G : Type} [Fintype G] [Nonempty G] (I : Finset Name) (z : Fil (Tm A.toLeveledPartitionPartyModel G)) : Prop :=
  (Set.range z.step).Finite ∧ ∀ b, WOn I (z.step b ())
abbrev Bns (A : Arith) (P J a : ℕ) (ν : ℝ) := ∀ p : Nat.Primes, P < p.1 → p.1 ≤ 2 * P → Bnd (p := p.1) (A.res p) J a ν
open JetTheory in
def IsL (dg : Degree A) {P J a : ℕ} {ν : ℝ} (Bn : Bns A P J a ν) (j : ℕ) (V : JetTheory.NameSampleSpace → ℤ) (I : Finset Name) (y : A.M.F) : Prop :=
  (Set.range y.step).Finite ∧ y.mean = 0 ∧ InRange y (Real.log P ^ 4) ∧
    (∀ b, WOn I (y.step b) ∧ -dg.deg (y.step b) ≤ (P : ℝ) ^ (1 / 8 : ℝ)) ∧ ∃ bad : Finset ℕ, bad.card * Real.log P ^ 30 ≤ P ∧
      ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ E, JetTheory.Unif E → pr (fun ω => E ω ≠ rs p.1 V ω) ≤ (√P)⁻¹ →
        dist (A.reduceFiltration p y) ((Bn p h h').σ j E) ≤ (Real.log P)⁻¹ ^ 20
open JetTheory in
def LiftB : Prop := ∀ {A : Arith} (dg : Degree A), ∃ c > (0 : ℝ), ∃ C : ℕ, ∀ᶠ P : ℕ in atTop, ∀ J a : ℕ, Real.log P ^ C ≤ a →
  ((2 ^ J * a : ℕ) : ℝ) ≤ (P : ℝ) ^ (c : ℝ) → ∃ ν ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ Bn : Bns A P J a ν,
    ∀ j < J, ∀ (V : JetTheory.NameSampleSpace → ℤ) (I I' : Finset Name), DependsOn V (I : Set Name) → (∀ ω, |V ω| ≤ P ^ 9) →
      (∀ p : Nat.Primes, P < p.1 → p.1 ≤ 2 * P → ∃ E, JetTheory.Unif E ∧ pr (fun ω => E ω ≠ rs p.1 V ω) ≤ (√P)⁻¹) →
      ∃ y I'', Disjoint I'' I' ∧ IsL dg Bn j V (I ∪ I'') y
open JetTheory in
def CurveB : Prop := ∃ C : ℝ, ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ {A : Arith} (dg : Degree A) (R : Type) [Fintype R] [DecidableEq R] (r₀ : R),
  ∀ᶠ P : ℕ in atTop, ∀ (J a T n : ℕ) (ν : ℝ) (Bn : Bns A P J a ν), ∀ j < J, ∀ (l : Option R ↪ ℕ) (I : Finset Name)
    (g : W1 R T → ℤ → A.M.F) (y : Fil (Tm A.toLeveledPartitionPartyModel (W0 R T × W1 R T))), ν ≤ 1 → Real.log P ≤ a → (2 ^ j * n) ^ 8 ≤ P →
    P ≤ T ^ 5 → T ^ 4 ≤ P → a ≤ n * ε ^ 6 → (∀ m (s : ℤ), |s| ≤ T → if ∀ c, m.1 (r₀, .inr c) = 0 then g m s = 0 else IsL dg Bn j
      (fun ω => ∑ c, m.1 (r₀, .inr c) * iv (coord (P ^ 3) (l (some c))) ω + s * iv (coord (P ^ 3) (l none)) ω) I (g m s)) →
    (∀ b, y.step b () = (HarderNarasimhan.directSumSub fun s : W0 R T × W1 R T => (g s.2 (s.1.1 (r₀, .inl ()))).step b).comap
      (evM T (ptM ℚ) ⊗ₖ evM T (ptM ℚ))) →
    ∃ x x' : Fil (Tm A.toLeveledPartitionPartyModel (W0 R T × W1 R T)), StepsAreWordsOn I x ∧ x.mean = 0 ∧ HasWordHeightLE dg P x ∧ (Set.range x.step).ncard ≤ T ∧
      dist x y ≤ C * ε ∧ (∀ (α : W0 R T) b, (x.step b ()).map (blockDegreePart (T + 1) fun d e => if e.1 = d.1 + α.1 then
        ∏ v, ((e.1 v).choose (α.1 v) : ℚ) else 0) ≤ x.step (b - α.1 (r₀, .inl ()) / (2 ^ j * a)) ()) ∧
      (∀ b, x'.step b () = PeriodBoundGradedLattices.Gr.cuts (bit fun s => T - s.1.1.degree / (2 ^ j * n)) (Nat.log 2 T + 1) (x.step b ())) ∧
      ip ((mvV A.toLeveledPartitionPartyModel 1 (blockDegreePart (2 ^ j * n) ((Aff.tr fun r (_ : Unit) => (Pi.single r₀ 1 : R → ℚ) r).1.tau Empty T))).fil x') x' ≤ C * ε
open JetTheory in
def AtomGridInvariance : Prop := ∃ C : ℝ, ∀ (P : Nat.Primes) (W : ResData P.1) (J a : ℕ) (ν : ℝ) (Bn : Bnd (p := P.1) W J a ν), ∀ j < J,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E₀ : JetTheory.NameSampleSpace → ZMod P.1) (E : V → JetTheory.NameSampleSpace → ZMod P.1) (T : ℕ) (η : ℝ) (V₁ : Set V)
    (c : (V → ZMod P.1) → V → ZMod P.1), 0 < η → (card V + 1) * η ≤ 1 → ν ≤ 1 → 1 ≤ η ^ (80 * (card V + 1)) * a → 2 ^ j * a ≤ η ^ (80 * (card V + 1)) * T → T < P.1 →
    JetTheory.Unif E₀ → Indep E₀ (fun ω v => E v ω) → (∀ v, E v = 0 ∨ JetTheory.Unif (E v)) →
    (∀ x, ∀ v ∉ V₁, c x v = 0) → (∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x') →
    ∀ y y' : Fil (Tm W (Mon V T)), (∀ b, ∀ z ∈ [(y, ptM _), (y', fun s => ptM _ s + c (ptM _ s))], z.1.step b () =
      (HarderNarasimhan.directSumSub fun s => (Bn.σ j (E₀ + ∑ v, z.2 s v • E v)).step b).comap (evM T fun s v => ((z.2 s v).val : Kbar P))) →
    dist y y' ≤ C ^ (card V + 1) * (card V).factorial * η
def ProdB : Prop := ∀ (A : Arith) (J : ℕ) (W : Type) [Fintype W] [Nonempty W] (I : Fin J → Finset Name)
  (x : Bool → Fin J → Fil (Tm A.toLeveledPartitionPartyModel W)) (y : Bool → ℕ → Fil (Tm A.toLeveledPartitionPartyModel (Fin J → W))),
  (∀ j k, j ≠ k → Disjoint (I j) (I k)) → (∀ t j, StepsAreWordsOn (I j) (x t j) ∧ (x t j).mean = 0 ∧ ∀ b v, v ∈ ((y t j).step b ()).1 ↔
    ∀ f : Fin J → W, (fun s => v (Function.update f j s)) ∈ ((x t j).step b ()).1) →
  dist (boxSum (y true) J) (boxSum (y false) J) ^ 2 = ∑ j, dist (x true j) (x false j) ^ 2 ∧
    ∀ j : Fin J, ip (boxSum (y true) J) (y false j) = ip (x true j) (x false j)

end PeriodBoundJetGap.Gap
