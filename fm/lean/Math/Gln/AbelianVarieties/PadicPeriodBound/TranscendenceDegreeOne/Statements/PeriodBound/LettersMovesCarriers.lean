import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
abbrev LetterRow (g δ : ℕ) := (Fin (2 * δ + 1) → Option (Fin (g + g))) × Fin (2 * δ + 1)
structure Lt where
  i : ℕ
  a : ℕ
  c : ℕ
section
variable {g δ J : ℕ} [NeZero J] {S C : Type} [CommRing S]
def Lt.Has (y : Lt) (r : LetterRow g δ) : Prop := (r.2 : ℕ) = y.a ∧ ∀ s, (r.1 s).isSome ↔ (s : ℕ) < y.i
abbrev Lt.σ (y : Lt) (g δ : ℕ) := {r : LetterRow g δ // y.Has r}
def Lt.at (y : Lt) (J : ℕ) [NeZero J] (r : y.σ g δ) : LetterRow g δ × Fin J := (r.1, Fin.ofNat J y.c)
def Lt.IsAdmissibleLetter₃ (δ : ℕ) (y : Lt) : Prop := y.i ≤ 2 * δ + 1 ∧ y.a ≤ 2 * δ
def tens (t : Mx g S) (u : S) : Aff (LetterRow g δ × Fin J) C S := .lin fun r r' => if r.2 = r'.2 ∧ r.1.2 = r'.1.2 then
  u ^ (r.1.2 : ℕ) * ∏ s, (r.1.1 s).elim ((r'.1.1 s).elim 1 fun _ => 0) fun a => (r'.1.1 s).elim 0 (t a) else 0
def arr (y y' : Lt) (t : LetterRow g δ → LetterRow g δ → S) : Matrix (LetterRow g δ × Fin J) (LetterRow g δ × Fin J) S := fun r' r =>
  if y'.Has r'.1 ∧ y.Has r.1 ∧ r'.2 = Fin.ofNat J y'.c ∧ r.2 = Fin.ofNat J y.c then t r'.1 r.1 else 0
def fill (μ : Fin (g + g) → S) (r r' : LetterRow g δ) : S := ∑ s, ∑ a, if r'.1 s = none ∧ r.1 = Function.update r'.1 s (some a) then μ a else 0
abbrev SignedMove := List (ℤ × Lt × Lt)
def SignedMove.nil (m : SignedMove) (B : Mx g ℤ) (μ : Fin (g + g) → S) : Matrix (LetterRow g δ × Fin J) (LetterRow g δ × Fin J) S :=
  (m.map fun x => x.1 • arr x.2.1 x.2.2 fun r' r => fill μ r' r + fill (μ ᵥ* B.map (↑)) r r').sum
def SignedMove.sh (m : SignedMove) (B : Mx g ℤ) (μ : Fin (g + g) → S) : Aff (LetterRow g δ × Fin J) C S := .lin (1 + m.nil B μ)
def SignedMove.IsAdmissibleMove (δ : ℕ) (m : SignedMove) : Prop := m ≠ [] ∧ (m.map (·.2)).Nodup ∧ ∀ x ∈ m, IsUnit x.1 ∧ x.2.1.IsAdmissibleLetter₃ δ ∧ x.2.2.IsAdmissibleLetter₃ δ ∧ (∀ x' ∈ m, x.2.2 ≠ x'.2.1) ∧
  (x.2.2.i = x.2.1.i + 1 ∧ x.2.2.a = x.2.1.a ∨ x.2.2.i + 1 = x.2.1.i ∧ x.2.2.a + 1 = x.2.1.a)
def add (u : S) (y y' : Lt) : Aff (LetterRow g δ × Fin J) C S := .lin (1 + arr y y' fun r' r => if r' = r then u else 0)
def StandardIntegerMatrix (g : ℕ) : Mx g ℤ := fun a a' => if (a' : ℕ) = a + g then 1 else if (a : ℕ) = a' + g then -1 else 0
def jm {n : ℕ} (e : Fin n → ℕ) (F : MvPowerSeries (Fin n) S) : Matrix (ExponentBox₅ e) (ExponentBox₅ e) S :=
  fun y x => MvPowerSeries.coeff (mon y) (F * MvPowerSeries.monomial (mon x) 1)
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
def TowerFunctionSubring {N : ℕ} (X : Tow Φ K N) : Subring (BaseFunction Φ) := .closure (X.S ∪ Set.range fun (r : K) _ => r)
def VariableIndexType (n : ℕ) (Ax : Type) := Fin n ⊕ Ax
instance {Ax : Type} [Fintype Ax] : Fintype (VariableIndexType n Ax) := inferInstanceAs (Fintype (Fin n ⊕ Ax))

structure Cx {γ : ℕ} (A : Arith) (Φ : Raw K₀ n γ) (K : IntermediateField ℚ ℂ) [NumberField K] (l k δ : ℕ) (Ax : Type) [Fintype Ax] [DecidableEq Ax]
    extends Rc A (cF K) k (LetterRow γ δ) Unit where
  std : l.Prime ∧ Φ.Fam l ∧ K₀ ≤ K ∧ MumfordTateTateForms.ee (1 / (16 * l)) ∈ K ∧ 0 < γ
  Z : Set Φ.T
  Z_finite_nonempty_le : Z.Finite ∧ Z.Nonempty ∧ ∀ z ∈ Z, Φ.fld z ≤ K
  gens : Gens Φ K Z
  ν : ℕ → ℕ
  [neN : ∀ j, NeZero (l ^ ν j)]
  μ' : ℕ → ℕ
  ν_eq : ∀ᶠ j in (b.U : Filter ℕ), Q j ^ (5 * lam) ≤ l ^ (2 * ν j) ∧ l ^ ν j ≤ Q j ^ (3 * lam) ∧ μ () j ∣ l ^ ν j ∧ μ' j ∣ l ^ ν j
  X : ∀ j, Tow Φ K (l ^ ν j)
  C₀ : ℕ
  fr : ∀ j, (X j).Frame (C₀ * ν j) (C₀ * ν j ^ 2)
  nice : ∀ j, (∀ m i α, (X j).Nice (C₀ * ν j) (C₀ * ν j * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, (X j).fibreDerivative_mem m i α⟩) ∧
    card (X j).G ≤ l ^ (C₀ * ν j) ∧ ∀ φ : (X j).S →+* ℂ, (∃ z ∈ Z, ∀ i, φ ((X j).y i) = Φ.y z i) → (∀ f (r : ℂ), f.1 = (fun _ => r) → r ∈ K → φ f = r) → (fr j).Tame (X j) φ
  d₀ : ℕ
  base : ∃ C₁ C : ℕ, ∀ j s (f : (X j).S), f.1 ∈ RegK Φ K → (X j).HasIntegralSize s f → ∃ P : Fin d₀ → MvPolynomial (Fin n) K,
    (∀ τ, (bd Φ ^ (s + C₁) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) ∧
    ∀ i, (P i).totalDegree ≤ C * (s + 1) ∧ ∀ μ, MumfordTateTateForms.IsSmallAlgebraicInteger (2 ^ (C * (s + 1))) ((P i).coeff μ)
  Gx : ExponentialSizeIndexSets b
  eG : ∀ j, Gx.ι j ≃ (X j).G
  β : ExponentialSizeIndexSets b
  eβ : ∀ j, β.ι j ≃ (X j).G × Fin d₀
  Fx : ExponentialSizeIndexSets b
  eF : ∀ j, Fx.ι j ≃ (Aff (LetterRow γ δ × Fin (J j)) (Bool × Fin (J j)) (ZMod (l ^ ν j)))ˣ
  cov : Cov (fun _ => K) (VariableIndexType n Ax) β
  iso : ∀ j, MvPolynomial Ax (TowerFunctionSubring (X j)) ≃+* cov.S j
  iso_eq : ∀ j, (∀ u, iso j (.X u) = cov.y j (.X (Sum.inr u))) ∧ ∀ f, (∀ i, f.1 = yy Φ i → iso j (.C f) = cov.y j (.X (Sum.inl i))) ∧
    (∀ r : K, f.1 = (fun _ => (r : ℂ)) → iso j (.C f) = cov.y j (.C r)) ∧
    (∀ a, f.1 = (bd Φ ^ (C₀ * ν j ^ 2 + C₀) * ((fr j).b (eβ j a).1).1 * fun τ : Φ.T => Φ.a τ ^ ((eβ j a).2 : ℕ)) → iso j (.C f) = cov.fr j a)
  good : ∀ e : BoxSides b (VariableIndexType n Ax), (∀ᶠ j in (b.U : Filter ℕ), ∀ i, τ j ^ 3 ≤ e.e j (Sum.inl i)) → cov.Good e
  a_int : ∃ θ : ∀ j, Option (β.ι j) → Matrix (β.ι j) (β.ι j) (MvPolynomial (VariableIndexType n Ax) (𝓞 K)), ∀ᶠ j in (b.U : Filter ℕ), ∀ i,
    (θ j i).map (MvPolynomial.map (algebraMap _ K)) = cov.a j i ∧ ∀ x, HasEntriesOfHouseLe (τ j ^ 3) ((θ j i).map (·.coeff x))
  h_eq : ∀ j, ∃ s ≤ 4 * C₀ * (ν j ^ 2 + 1), ∀ f, f.1 = bd Φ ^ s * (fr j).h.1 → iso j (.C f) = cov.h j
  bk : Blk cov g.m.ms
  nl : ∀ j, LetterRow γ δ × Fin (J j) ⊕ Fin (J j) ↪ ℕ
  nl_ne_nc : ∀ j x s, nl j x ≠ nc j s
  π : ∀ j, (Aff (LetterRow γ δ × Fin (J j)) (Bool × Fin (J j)) (ZMod (l ^ ν j)))ˣ →* Ren
  π_eq : ∀ j h ω, (fun e => coord (l ^ ν j) (nl j (.inl e)) ((π j h).1 ω)) = h.1.app (fun e => coord (l ^ ν j) (nl j (.inl e)) ω)
      (fun s => ((cond s.1 (toRc.ξ j ((), s.2) ω) (iv (coord (μ' j) (nl j (.inr s.2))) ω) : ℤ) : ZMod (l ^ ν j))) ∧
    ∀ a, (∀ e, a ≠ nm (l ^ ν j) (nl j (.inl e))) → (π j h).1 ω a = ω a
attribute [instance] Cx.neN
variable {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
abbrev V (_ : Cx A Φ K l k δ Ax) := VariableIndexType n Ax
abbrev Zn (j : ℕ) := ZMod (l ^ c.ν j)
abbrev AffineMapsAtLevel (j : ℕ) := Aff (c.LevelRowIndex j) (Bool × Fin (c.J j)) (c.Zn j)
abbrev S := c.g.m.ms
abbrev SideAuxiliaryType (M : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) := ((c.Fx.mul M).mul c.β).mul e.ix
def LetterResidueMap (j : ℕ) (e : c.LevelRowIndex j) : NameSampleSpace → c.Zn j := coord (l ^ c.ν j) (c.nl j (.inl e))
def pm (R : Type) [CommRing R] {j : ℕ} (h : c.AffineMapsAtLevel j) : Matrix (c.Fx.ι j) (c.Fx.ι j) R := mx R fun x => (c.eF j).symm (c.eF j x * PeriodBoundGradedLattices.unitOrOne₂ h)
def em (j : ℕ) (f : BaseFunction Φ) : c.cov.S j := if h : f ∈ TowerFunctionSubring (c.X j) then c.iso j (.C ⟨f, h⟩) else 0
variable {c} {M M' ι κ ν : ExponentialSizeIndexSets c.b}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily)
def ind (y : S.X M) : S.X (c.Fx.mul M) := S.op (ι := M.mul c.Fx) (κ := c.Fx.mul M) (fun _ => mx _ Prod.swap) (S.cp (fun j x => c.π j (c.eF j x)) y)
def o₁ (ν : ExponentialSizeIndexSets c.b) (t : Mat R κ ι) : S.X (ι.mul ν) → S.X (κ.mul ν) := S.op (ι := ι.mul ν) (κ := κ.mul ν) fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (R j))
def o₂ (e : BoxSides c.b c.V) (t : Mat R κ ι) : S.X ((ι.mul c.β).mul e.ix) → S.X ((κ.mul c.β).mul e.ix) :=
  o₁ S (ι := ι.mul c.β) (κ := κ.mul c.β) e.ix fun j => t j ⊗ₖ (1 : Matrix (c.β.ι j) (c.β.ι j) (R j))
def cn (e : BoxSides c.b c.V) (y : S.X M) : S.X (c.SideAuxiliaryType M e) := S.cp 1 (S.cp 1 (ind S y))
end
abbrev Fam (e : BoxSides c.b c.V) (u : c.S.X ((ι.mul c.β).mul e.ix)) := c.cov.Fam c.S e u
def Rep (e : BoxSides c.b c.V) (t : Mat c.cov.S κ ι) (θ : PM (fun _ => K) c.V (κ.mul c.β) (ι.mul c.β)) : Prop := e.HasLittleODegrees θ ∧
  c.S.AsymptoticMatrixCondition (ι := (ι.mul c.β).mul e.ix) (κ := (κ.mul c.β).mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) ∧ ∀ᶠ j in c.UU, ∃ f, ∀ a i x,
    f * t j a i * c.cov.fr j x = ∑ x', c.cov.y j (θ j (a, x') (i, x)) * c.cov.fr j x'
def mv (e : BoxSides c.b c.V) (t : Mat c.cov.S κ ι) : c.S.X ((ι.mul c.β).mul e.ix) → c.S.X ((κ.mul c.β).mul e.ix) :=
  c.S.op (ι := (ι.mul c.β).mul e.ix) (κ := (κ.mul c.β).mul e.ix) fun j => truncatedMulMatrix _ _ (epsilon (Rep e t) j)
def Up {e e' : BoxSides c.b c.V} (u : c.S.X ((ι.mul c.β).mul e.ix)) (u' : c.S.X ((ι.mul c.β).mul e'.ix)) : Prop := Fam e u ∧ ∃ r : BoxSides c.b c.V,
  c.S.AsymptoticMatrixCondition (upM (ι.mul c.β) e' e (blk (fun _ => K) e r)) ∧ u' = c.S.op (upM (ι.mul c.β) e' e (blk (fun _ => K) e r)) (c.S.cp 1 u)
def Side {V : Type} [Fintype V] [DecidableEq V] (e : BoxSides c.b V) (s : V → ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, ∀ v, e.e j v = s v j
def sr (z : Φ.T) {j : ℕ} (σ : c.Gx.ι j) (f : (c.X j).S) : MvPowerSeries (Fin n) ℂ := Φ.ser z (ext Φ ((c.eG j σ).1 f).1)
def Sh (z : Φ.T) (o : BoxSides c.b (Fin n)) {j : ℕ} (f : (c.X j).S) : Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) ℂ :=
  fun y x => jm _ (sr z y.1 (f * (c.fr j).b (c.eG j x.1))) y.2 x.2
def IsJet (z : Φ.T) (o : BoxSides c.b (Fin n)) (w : ℕ → Ax → MvPowerSeries (Fin n) K) (Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)) : Prop := ∀ᶠ j in c.UU,
  (∀ f : (c.X j).S, Sh z o 1 * (Ψ.ψ j (c.em j f)).map (algebraMap K ℂ) = Sh z o f) ∧ ∀ u, Ψ.ψ j (c.cov.y j (.X (Sum.inr u))) = (1 : Matrix (c.Gx.ι j) (c.Gx.ι j) K) ⊗ₖ jm _ (w j u)

section
variable (v : Win c.F)
abbrev P := Rc.WindowMonomialIndex (c := c.toRc) v
abbrev FrameProductIndex := c.Fx.mul (P v)
def tq (j : ℕ) {R : Type} [CommRing R] (h : c.LevelAffineMap j R) : Matrix ((P v).ι j) ((P v).ι j) R := Rc.affM v j fun _ => h
abbrev IntegralMapPair (c : Cx A Φ K l k δ Ax) := Bool → ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ
def both (R : Type) [CommRing R] (h : c.IntegralMapPair) : Mat (fun _ => R) (FrameProductIndex v) (FrameProductIndex v) :=
  fun j => c.pm R (.lin ((h true j).map (↑))) ⊗ₖ tq v j (.lin ((h false j).map (↑)))
def num' (W : ℕ) (a : Fin c.gens.κ → ℕ) (j : ℕ) (m : Fin (g + g) → c.Zn j) (d : Fin (g + g) →₀ ℕ) : c.cov.S j := c.em j fun τ =>
  Φ.Y (l ^ c.ν j) (fun i => (m i).val) Φ.o τ ^ W * (∏ i, (d i).factorial : ℕ) *
    MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j) (fun i => (m i).val) τ)
def moveMonomialMatrix (m : SignedMove) (W : ℕ → ℕ) (a : ℕ → Fin c.gens.κ → ℕ) : Mat c.cov.S (FrameProductIndex v) (FrameProductIndex v) := fun j => ∑ x : Fin (g + g) → c.Zn j,
  (∑ μ : Fin (g + g) → c.Zn j, c.em j (fun _ => MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ)) ^ (-8 * (x ⬝ᵥ Φ.E.map (↑) *ᵥ μ)).val) • c.pm (c.cov.S j) (m.sh Φ.E μ)) ⊗ₖ
    (tq v j (R := MvPolynomial (Fin (g + g)) ℤ) (m.sh (StandardIntegerMatrix g) (-((StandardIntegerMatrix g).map (↑) *ᵥ MvPolynomial.X)))).map fun P : MvPolynomial _ ℤ => ∑ d ∈ P.support, P.coeff d • num' (W j) (a j) j x d
def Hat (e : BoxSides c.b c.V) (m : SignedMove) (D : ℕ → ℕ) : Set (c.S.X (c.SideAuxiliaryType (P v) e) → c.S.X (c.SideAuxiliaryType (P v) e)) := {f | ∃ a, (∀ j s, a j s ≤ D j) ∧
  f = @Function.invFun _ _ ⟨0⟩ (mv e (moveMonomialMatrix v m (c.τ * D) 0)) ∘ mv e (moveMonomialMatrix v m (c.τ * D) a)}
def Ωs (z : Φ.T) : Mx g (MvPowerSeries (Fin n) ℂ) := fun a a' => Φ.ser z fun τ => 2 * Real.pi * Complex.I * Φ.per τ a a'
def θ (j : ℕ) (σ : c.Gx.ι j) : c.AffineMapsAtLevel j := tens ((c.X j).r (c.eG j σ)⁻¹) ((c.X j).χ (c.eG j σ))
def rd (z : Φ.T) (o : BoxSides c.b (Fin n)) : ComplexMatrixFamily ((FrameProductIndex v).mul (c.Gx.mul o.ix)) ((FrameProductIndex v).mul (c.Gx.mul o.ix)) := fun j y x => c.pm ℂ (θ j y.2.1) y.1.1 x.1.1 *
  jm _ (sr z y.2.1 ((c.fr j).b (c.eG j x.2.1)) * tq v j (tens (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹)) y.1.2 x.1.2) y.2.2 x.2.2
abbrev ScalePairCondition (et r : ℕ → ℝ) := Eye c.g.m (algebraMap K ℂ) et r
def Le' (i : ℕ) (f f' : ℕ → ℝ) : Prop := ∀ᶠ j in c.UU, f j * c.τ j ^ i ≤ f' j
def Thin (e : BoxSides c.b c.V) (s : ℕ → ℕ) : Prop := Side e (Sum.elim (fun _ => s) 1) ∧ Le' (c := c) c.C (c.wt (Rc.pw v 1) ·) (s ·) ∧ Le' (c := c) c.C (s ·) (c.Q · ^ (2 * k))
structure At (s M : ℕ → ℕ) where
  z : Φ.T
  mem : z ∈ c.Z
  o : BoxSides c.b (Fin n)
  m : ℕ → ℕ
  Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)
  et : ℕ → ℝ
  r : ℕ → ℝ
  E : ScalePairCondition (c := c) et r
  ok : Side o (fun _ => m) ∧ IsJet z o 0 Ψ ∧ Le' (c := c) 4 (s ·) (m ·) ∧ Le' (c := c) 3 (m ·) et ∧ Lil c.b et r ∧ Le' (c := c) 0 r (M ·) ∧ Bud c.b et ∧ ∀ j, et j ≤ r j
variable {v} {s M : ℕ → ℕ} {e : BoxSides c.b c.V}
def At.see (α : At (c := c) s M) (y : c.S.X (c.SideAuxiliaryType (P v) e)) := α.E.act (rd v α.z α.o) (α.E.red (@epsilon _ ⟨0⟩ (c.bk.Val α.Ψ y)))
def At.pl (α : At (c := c) s M) (w : c.S.X (P v)) : α.E.Y ((FrameProductIndex v).mul (c.Gx.mul α.o.ix)) := α.E.red (c.S.cp 1 (ind c.S w))
abbrev Lo (s : ℕ → ℕ) (e : BoxSides c.b c.V) : Set (c.S.X (c.SideAuxiliaryType (P v) e)) := {y | Fam e y ∧ y ∈ c.BoundedElements₂ (s * c.τ ^ 3) _}
abbrev K₁ (v : Win c.F) : Set (c.S.X (P v)) := c.BoundedElements₂ (fun j => c.wt (Rc.pw v 1) j * c.τ j ^ 2) _
def Car (s M : ℕ → ℕ) (w : c.S.X (P v)) (y : c.S.X (c.SideAuxiliaryType (P v) e)) : Prop := y ∈ Lo s e ∧ ∀ α : At (c := c) s M, α.see y = α.pl w
def IntegralMapPairCondition (h : c.IntegralMapPair) : Prop := ∀ᶠ j in c.UU, ∀ t, IsUnit (h t j) ∧ ∀ x y, |h t j x y| ≤ l ^ (2 * c.ν j)
def Cen (h : c.IntegralMapPair) : Prop := IntegralMapPairCondition h ∧ ∀ᶠ j in c.UU, ∀ (S : Type) [CommRing S] (t : Mx g S) u i, Commute ((h i j).map (↑)) (tens (C := Unit) t u).a
abbrev shE (m : SignedMove) (μ : ℕ → Fin (g + g) → ℤ) : c.IntegralMapPair := fun _ j => 1 + m.nil Φ.E (μ j)
variable (v)
def letterCount₂ (N : ℕ → ℕ) (y : Lt) (j : ℕ) (α : y.σ g δ) (ω : NameSampleSpace) : ℕ := (c.LetterResidueMap j (y.at _ α) ω).val % N j
def cell₃ (N μ : ℕ → ℕ) (y : Lt) : c.S.X (P v) := c.K.pt _ fun j ω α => letterCount₂ (c := c) N y j α ω / μ j
def letterAtom (N : ℕ → ℕ) (y : Lt) : c.S.X (P v) := Rc.run v 0 (2 * k) (c.sg fun _ => y.at _) fun j α ω => -(letterCount₂ (c := c) N y j α ω : ℤ)
def kap (N μ : ℕ → ℕ) (y : Lt) : c.S.X (P v) := cell₃ v N μ y ⊞₂ letterAtom v N y
structure SideOperationFacts (e : BoxSides c.b c.V) (s M : ℕ → ℕ) : Prop where
  ex : Le' (c := c) 8 (s ·) (M ·) → ∀ z ∈ c.Z, ∃ α : At (c := c) s M, α.z = z
  see : ∀ α : At (c := c) s M, Tame α.et (rd v α.z α.o) ∧ IsoOn (Lo (v := v) s e) α.see ∧ IsoOn (K₁ v) α.pl ∧
    ∀ y y' : c.S.X (c.SideAuxiliaryType (P v) e), Fam e y → Fam e y' → (∃ z, c.bk.Val α.Ψ y z) ∧ nrm (α.see y) = nrm y ∧ dist (α.see y) (α.see y') ≤ dist y y'
  con : ∀ w ∈ K₁ v, (∀ σ : ∀ j, c.Gx.ι j, o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (θ j (σ j))) (ind c.S w) = ind c.S w) →
    (∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.op (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) (c.S.cp 1 w) = c.S.cp 1 w) →
    Car s M w (cn c.S e w)
  cen : ∀ h, Cen h → Iso (o₂ c.S e (both v K h)) ∧ Set.BijOn (o₂ c.S e (both v K h)) {y | Fam e y} {y | Fam e y} ∧ Set.BijOn (o₂ c.S e (both v K h)) (Lo s e) (Lo s e) ∧
    (∀ (α : At (c := c) s M) y, Fam e y → α.see (o₂ c.S e (both v K h) y) = α.E.act (ι := (FrameProductIndex v).mul (c.Gx.mul α.o.ix)) (κ := (FrameProductIndex v).mul (c.Gx.mul α.o.ix)) (fun j => both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) ((c.Gx.mul α.o.ix).ι j) ℂ)) (α.see y)) ∧
    ∀ (m m' : SignedMove) W a y, Fam e y → (∀ᶠ j in c.UU, ∀ B μ t, m.nil B μ * h t j = h t j * m'.nil B μ) → (∃ θ, Rep e (moveMonomialMatrix v m W a) θ) →
      o₂ c.S e (both v K h) (mv e (moveMonomialMatrix v m W a) y) = mv e (moveMonomialMatrix v m' W a) (o₂ c.S e (both v K h) y)
  ren : ∀ (α : At (c := c) s M) r (y : c.S.X (c.SideAuxiliaryType (P v) e)), Fam e y → α.see (c.S.ren r y) = α.E.ren r (α.see y)
  hat : ∀ (m : SignedMove) D, m.IsAdmissibleMove δ → Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·) → Le' (c := c) 4 (D ·) (s ·) → (∀ a, (∀ j i, a j i ≤ D j) → ∃ θ, Rep e (moveMonomialMatrix v m (c.τ * D) a) θ) ∧
    ∀ f ∈ Hat v e m D, Iso f ∧ Set.BijOn f {y | Fam e y} {y | Fam e y} ∧ Set.BijOn f (Lo s e) (Lo s e) ∧
      (∀ m' : SignedMove, (m ++ m').IsAdmissibleMove δ → m' ≠ [] → ∀ f' ∈ Hat v e m' D, ∀ y, Fam e y → f (f' y) = f' (f y)) ∧
      ∀ w ∈ K₁ v, (∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → c.S.op (both v K (shE m μ)) (ind c.S w) = ind c.S w) →
        ∀ (α : At (c := c) s M) y, Fam e y → dist (α.see (f y)) (α.pl w) = dist (α.see y) (α.pl w)
  add : ∀ (m m' m'' : SignedMove) (ε : ℤˣ) D y, m.IsAdmissibleMove δ → m'.IsAdmissibleMove δ → m''.IsAdmissibleMove δ → (∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) → (∃ x ∈ m', ∀ x' ∈ m, x.2 ≠ x'.2) →
    (∀ᶠ j in c.UU, ∀ B μ, (m''.nil B μ : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) = m.nil B μ + ε • m'.nil B μ) → Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·) →
    Le' (c := c) 4 (D ·) (s ·) → Fam e y → (∀ f ∈ Hat v e m D ∪ Hat v e m' D, f y = y) → ∀ f ∈ Hat v e m'' D, f y = y
  up : ∀ e' s' w (y : c.S.X (c.SideAuxiliaryType (P v) e)) (y' : c.S.X (c.SideAuxiliaryType (P v) e')), Thin v e' s' → Le' (c := c) 0 (s ·) (s' ·) → Up y y' → (Car s M w y → Car s' M w y') ∧
    ∀ (m : SignedMove) D, m.IsAdmissibleMove δ → Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·) → Le' (c := c) 4 (D ·) (s ·) → ((∀ f ∈ Hat v e m D, f y = y) ↔ ∀ f ∈ Hat v e' m D, f y' = y')
structure Und (e : BoxSides c.b c.V) (D : ℕ → ℕ) : Type 2 where
  Y : Type 1
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  f : c.S.X (c.SideAuxiliaryType (P v) e) → Y
  pl : c.S.X (FrameProductIndex v) → Y
  act : c.IntegralMapPair → Y → Y
  ren : (ℕ → Ren) → Y → Y
  lip : ∀ y y' (r : ℝ≥0), Fam e y → Fam e y' → nrm (f y) = nrm y ∧ f (r • y) = r • f y ∧ dist (f y) (f y') ≤ dist y y'
  iso : IsoOn (c.BoundedElements₂ (fun j => c.wt (Rc.pw v 1) j * c.τ j ^ 2) _) pl
  act_isometry_compatible : ∀ h, IntegralMapPairCondition h → Iso (act h) ∧ (∀ w, act h (pl w) = pl (c.S.op (both v K h) w)) ∧
    (∀ h' y, IntegralMapPairCondition h' → IntegralMapPairCondition (h * h') → act (h * h') y = act h' (act h y)) ∧
    (Cen h → ∀ y, Fam e y → f (o₂ c.S e (both v K h) y) = act h (f y))
  rename_isometry_compatible : ∀ r, Iso (ren r) ∧ (∀ w, ren r (pl w) = pl (c.S.ren r w)) ∧ ∀ y, Fam e y → f (c.S.ren r y) = ren r (f y)
  car : ∀ e₀ s₀ w (y₀ : c.S.X (c.SideAuxiliaryType (P v) e₀)) y, Thin v e₀ s₀ → Le' (c := c) 12 (s₀ ·) (D ·) → Car s₀ D w y₀ → Up y₀ y → f y = pl (ind c.S w)
  fix : ∀ (m : SignedMove) y (μ : ℕ → ℕ) i, m.IsAdmissibleMove δ → Fam e y → (∀ f ∈ Hat v e m D, f y = y) → Le' (c := c) 4 (μ ·) (D ·) →
    act (shE m fun j => Φ.E⁻¹ *ᵥ Pi.single i (μ j : ℤ)) (f y) = f y
def IsPowerInCellRange (μ : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, μ j ∣ l ^ c.ν j
def Lev (e : BoxSides c.b c.V) (s M R R' : ℕ → ℕ) : Prop := Thin v e s ∧ Le' (c := c) (c.C + 16 * (4 * δ + 2)) (c.wt (Rc.pw v 1) ·) (s ·) ∧ Le' (c := c) 8 (s ·) (M ·) ∧
  Le' (c := c) 2 (M ·) (R ·) ∧ IsPowerInCellRange (c := c) R ∧ IsPowerInCellRange (c := c) R' ∧ ∃ C, ∀ᶠ j in c.UU, R j ≤ s j * c.τ j ^ C ∧ R j ≤ R' j ∧ R' j ≤ c.Q j ^ (2 * k) ∧ R' j ^ (8 * δ + 8) ≤ c.Q j ^ c.lam
def AuxiliaryLevelNumber (R' : ℕ → ℕ) (i j : ℕ) : ℕ := l ^ c.ν j / R' j ^ (2 * i)
def Cell (R' N μ : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, μ j ∣ N j ∧ R' j ≤ μ j
def Down : Prop := ∀ e s M R R', Lev v e s M R R' → ∀ i ≤ 2 * δ, ∀ x μ, Cell (c := c) R' (AuxiliaryLevelNumber (c := c) R' i) μ →
  ∃ y : c.S.X (c.SideAuxiliaryType (P v) e), Car s M (kap v (AuxiliaryLevelNumber (c := c) R' i) μ ⟨i, i, x⟩) y
def ChainToWeightZero : Prop := ∀ e s M R R' N, Lev v e s M R R' → N = AuxiliaryLevelNumber (c := c) R' (2 * δ) → ∀ i ≤ 2 * δ, ∀ x,
  ∃ y : c.S.X (c.SideAuxiliaryType (P v) e), Car s M (kap v N (fun j => N j / R j ^ (2 * δ - i)) ⟨2 * δ + i % 2, 2 * δ - i / 2, x⟩) y
def Nest : Prop := ∀ e s M R e' s' M' R' N μ μ', Lev v e s M R R' → Lev v e' s' M' R' R' → Le' (c := c) 1 (s ·) (s' ·) → ∀ i ≤ 2 * δ, N = AuxiliaryLevelNumber (c := c) R' i → Cell (c := c) R' N μ → Cell (c := c) R' N μ' →
  (∀ᶠ j in c.UU, μ' j * R' j ^ i ≤ μ j * R j ^ i) → ∀ x x' (y₀ : c.S.X (c.SideAuxiliaryType (P v) e)) (y y' : c.S.X (c.SideAuxiliaryType (P v) e')), x ≠ x' → Car s M (kap v N μ ⟨i, i, x⟩) y₀ → Up y₀ y →
    Car s' M' (kap v N μ' ⟨i, i, x'⟩) y' → ip y y' = 0 ∧ o₂ c.S e' (both v K fun _ _ => (add (C := Unit) 1 ⟨i, i, x'⟩ ⟨i, i, x⟩).a) (y ⊞₂ y') = y ⊞₂ y'
end
end Cx
def All (p : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} {Ax : Type} [Fintype Ax] [DecidableEq Ax], Cx A Φ K l k δ Ax → Prop) : Prop :=
  ∀ (k : ℕ) (A : Arith) (dg : Degree A) 𝒮 𝒮₁, ∀ᶠ C : ℕ in atTop, ∀ K₀ n g (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] l δ (Ax : Type) [Fintype Ax]
    [DecidableEq Ax] (c : Cx A Φ K l k δ Ax), c.g.dg = dg → c.𝒮 = 𝒮 → c.𝒮₁ = 𝒮₁ → c.C = C → 2 * c.h ≤ C → p c
open Cx
def BasicLawsStatement : Prop := All fun c => ∀ v, c.WindowInRange v → ∀ e s M, Thin v e s → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → SideOperationFacts v e s M
def MovesAndCarriersStatement : Prop := All fun c => ∀ v, c.WindowInRange v → ∀ e s D, Thin v e s → Le' (c := c) (c.C + 12) (c.wt (Rc.pw v 1) ·) (D ·) → Le' (c := c) 4 (D ·) (s ·) → Nonempty (Und v e D)
def CarrierStatement : Prop := All fun c => ∀ v, c.WindowInRange v → Down v ∧ ChainToWeightZero v ∧ Nest v

end TranscendenceDegreeOne.E
