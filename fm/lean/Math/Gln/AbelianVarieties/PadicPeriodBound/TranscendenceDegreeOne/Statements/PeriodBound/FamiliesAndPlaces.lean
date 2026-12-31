import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement
import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
variable {b : Base} {A : Arith} {F : Fld} {dg : Degree A} {W : BoundedHeightWordSystem dg b F}
abbrev CoverAuxTypeFamily : ℕ → Type := fun _ => GG Name
def Lil (b : Base) (f g : ℕ → ℝ) : Prop := Tendsto (fun j => f j / g j) b.U (𝓝 0)
abbrev cF (K : Type) [Field K] [NumberField K] : Fld := { L := fun _ => K }

def UnitValuesStatement : Prop := ForAllModuleSystems fun {b R G _ _} S => ∀ (ι : ExponentialSizeIndexSets b) (σ : Type) [Fintype σ] (n n' : ℕ → ℕ) (x : S.X ι)
  (u : ∀ j, Multiplicative (σ → ℤ) →* G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ), Lil b (n' ·) (n · + 1) →
  (∀ a : ℕ → σ → ℤ, (∀ j s, |a j s| ≤ n j) → S.op (fun j => (u j (.ofAdd (a j))).2.1) (S.ren (fun j => (u j (.ofAdd (a j))).1) x) = x) →
  S.Into (fun j => {p | ∃ a : σ → ℤ, (∀ s, |a s| ≤ n' j) ∧ p = ((u j (.ofAdd a)).1, (u j (.ofAdd a)).2.1)}) x x

def Tay {k S V : Type} [CommRing k] [CommRing S] (y : MvPolynomial V k →+* S) : Prop :=
  ∃ J : S →+* MvPowerSeries V S, (∀ f, MvPowerSeries.constantCoeff (J f) = f) ∧ (∀ r, J (y (.C r)) = .C (y (.C r))) ∧ ∀ v, J (y (.X v)) = .C (y (.X v)) + .X v
section
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι β ν ν' μ : ExponentialSizeIndexSets b}
structure Cov (R : ℕ → Type) [∀ j, CommRing (R j)] (V : Type) (β : ExponentialSizeIndexSets b) : Type 1 where
  S : ℕ → Type
  [ring : ∀ j, CommRing (S j)]
  y : ∀ j, MvPolynomial V (R j) →+* S j
  fr : ∀ j, β.ι j → S j
  h : ∀ j, S j
  a : ∀ j, Option (β.ι j) → Matrix (β.ι j) (β.ι j) (MvPolynomial V (R j))
  a_eq : ∀ j c i, h j * c.elim 1 (fr j) * fr j i = ∑ i', y j (a j c i' i) * fr j i'
attribute [instance] Cov.ring
variable (c : Cov R V β)
structure Cov.CoverModuleFamily (ν : ExponentialSizeIndexSets b) where
  ψ : ∀ j, c.S j →+* Matrix (ν.ι j) (ν.ι j) (R j)
  lin : ∀ j r, ψ j (c.y j (.C r)) = r • 1
variable {c}
def Cov.CoverModuleFamily.cyc (Ψ : c.CoverModuleFamily ν) (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (w : Mat R ν μ) : Mat R (ι.mul ν) (((ι.mul β).mul e.ix).mul μ) := fun j z x =>
  if z.1 = x.1.1.1 then (Ψ.ψ j (c.fr j x.1.1.2 * c.y j (.monomial (mon x.1.2) 1)) * w j) z.2 x.2 else 0
def Cov.CoverModuleFamily.ev (Ψ : c.CoverModuleFamily ν) (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) : RenamingMatrixPairSets R G (ι.mul ν) ((ι.mul β).mul e.ix) := RenamingMatrixPairSets.of fun j => Set.range
  fun (w : ν.ι j → R j) z x => if z.1 = x.1.1 then (Ψ.ψ j (c.fr j x.1.2 * c.y j (.monomial (mon x.2) 1)) *ᵥ w) z.2 else 0
def Cov.CoverModuleFamily.Hom (Ψ : c.CoverModuleFamily ν) (Ψ' : c.CoverModuleFamily ν') (j : ℕ) (t : Matrix (ν'.ι j) (ν.ι j) (R j)) : Prop := ∀ f, t * Ψ.ψ j f = Ψ'.ψ j f * t
variable (c) (S : UltrafilterModuleSystem b R G)
def Cov.Good (e : BoxSides b V) : Prop := (∀ i : ∀ j, Option (β.ι j), e.HasLittleODegrees (ι := β) (κ := β) fun j => c.a j (i j)) ∧ ∀ j, IsDomain (c.S j) ∧ c.h j ≠ 0 ∧
  Tay (c.y j) ∧ (∀ p : β.ι j → _, ∑ i, c.y j (p i) * c.fr j i = 0 → p = 0) ∧ ∀ f, ∃ q ≠ 0, ∃ p : β.ι j → _, c.y j q * f = ∑ i, c.y j (p i) * c.fr j i
def Cov.Fam (e : BoxSides b V) (u : S.X ((ι.mul β).mul e.ix)) : Prop := c.Good e ∧ S.Mod e u ∧
  S.Into (RenamingMatrixPairSets.of fun j => Set.range fun i => truncatedMulMatrix (e.e j) (e.e j) ((1 : Matrix (ι.ι j) (ι.ι j) _) ⊗ₖ c.a j i)) u u
structure Blk where
  Val : ∀ {ι ν : ExponentialSizeIndexSets b} {e : BoxSides b V}, c.CoverModuleFamily ν → S.X ((ι.mul β).mul e.ix) → S.X (ι.mul ν) → Prop
  cn : ∀ ι e, c.Good e → IsClosedUnderAddSmul {u | c.Fam S (ι := ι) e u} ∧ IsClosed {u | c.Fam S (ι := ι) e u}
  fam : ∀ {e : BoxSides b V} {ι ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (w : Mat R ν μ) u z, c.Good e → S.AsymptoticMatrixCondition (Ψ.cyc ι e w) → S.Mod e u → z = S.op (Ψ.cyc ι e w) (S.cp 1 u) →
    (c.Fam S e u ↔ S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν) fun j => {t | ∃ s, Ψ.Hom Ψ j s ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ s}) z z) ∧ (c.Fam S e u → Val Ψ u z)
  into : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) u z, Val (ι := ι) (e := e) Ψ u z → c.Fam S e u ∧ S.Into (Ψ.ev ι e) u z ∧ z.law = u.law
  lip : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) u z u' z', Val (ι := ι) (e := e) Ψ u z → Val Ψ u' z' → dist z z' ≤ dist u u' ∧
    (dist z z' = dist u u' → ∀ z'', Val Ψ (u ⊞₂ u') z'' → z'' = z ⊞₂ z')
  ren : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) u z g (r : ℝ≥0), Val (ι := ι) (e := e) Ψ u z → Val Ψ (S.ren g u) (S.ren g z) ∧ Val Ψ (r • u) (r • z)
  op : ∀ {e : BoxSides b V} {ι κ ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (t : Mat c.S κ ι) (θ : PM R V (κ.mul β) (ι.mul β)) (s : Mat R (κ.mul ν) (ι.mul ν)) u z, c.Good e → e.HasLittleODegrees θ →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ k i, (∀ x, t j k i * c.fr j x = ∑ x', c.y j (θ j (k, x') (i, x)) * c.fr j x') ∧ ∀ q q', s j (k, q) (i, q') = Ψ.ψ j (t j k i) q q') →
    S.AsymptoticMatrixCondition s → S.AsymptoticMatrixCondition (ι := (ι.mul β).mul e.ix) (κ := (κ.mul β).mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) ∧
      (c.Fam S e (S.op (ι := (ι.mul β).mul e.ix) (κ := (κ.mul β).mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) u) ↔ c.Fam S e u) ∧
      (Val Ψ u z → Val Ψ (e := e) (S.op (ι := (ι.mul β).mul e.ix) (κ := (κ.mul β).mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) u) (S.op s z))
  hom : ∀ {e : BoxSides b V} {ι ν ν' : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (Ψ' : c.CoverModuleFamily ν') u z z', Val (ι := ι) (e := e) Ψ u z → Val Ψ' u z' →
    S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν') fun j => {t | ∃ s, Ψ.Hom Ψ' j s ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ s}) z z'
  part : ∀ {e : BoxSides b V} {ι ν ν' : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (Ψ' : c.CoverModuleFamily ν') (C : ℕ) u z, Val (ι := ι) (e := e) Ψ u z → (∀ᶠ j in (b.U : Filter ℕ), card (ν.ι j) ≤ C * card (ν'.ι j) ∧
    ∃ s s', Ψ.Hom Ψ' j s ∧ Ψ'.Hom Ψ j s' ∧ s * s' = 1) → (∃ y, Val Ψ' u y) ∧
      ∀ u' z' y y', Val Ψ u' z' → Val Ψ' u y → Val Ψ' u' y' → dist z z' = dist u u' → dist y y' = dist u u'
  pc : ∀ {e : BoxSides b V} {ι ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily (ν.mul μ)) (φ : (∀ j, μ.ι j) → c.CoverModuleFamily ν) u z, (∀ q j f a a' q', Ψ.ψ j f (a, q j) (a', q') = if q' = q j then (φ q).ψ j f a a' else 0) →
    Val (ι := ι) (e := e) Ψ u z → ∃ y, S.IsDirectSumOfPieces (S.op (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2)) z) y ∧
      ∀ᶠ q in most μ, Val (φ q) u (y q)
  tri : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ Ψ₀ : c.CoverModuleFamily ν) (d : ∀ j, ν.ι j → ℕ) u z₀, (∀ j f, Tri (d j) (d j) (Ψ.ψ j f) (Ψ₀.ψ j f)) → Val (ι := ι) (e := e) Ψ₀ u z₀ →
    ∃ z, Val Ψ u z ∧ S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 z = z₀
  gen : ∀ {e : BoxSides b V} {ι : ExponentialSizeIndexSets b} (v : V) u u', c.Fam S (ι := ι) e u → c.Fam S e u' → ∃ E : ∀ j, Finset (R j), ∀ {ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (w : Mat R ν μ) (e' : BoxSides b V) (r : ∀ j, R j),
    (∀ᶠ j in (b.U : Filter ℕ), r j ∉ E j ∧ Ψ.ψ j (c.y j (.X v)) = r j • 1 ∧ e'.e j = Function.update (e.e j) v 1) → S.AsymptoticMatrixCondition (Ψ.cyc ι e' w) →
      ∃ z z', Val Ψ u z ∧ Val Ψ u' z' ∧ dist z z' = dist u u'
  up : ∀ {e e' r : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) u z, c.Good e → c.Good e' → S.AsymptoticMatrixCondition (upM (ι.mul β) e' e (blk R e r)) →
    (Val (ι := ι) Ψ u z ↔ Val Ψ (S.op (upM (ι.mul β) e' e (blk R e r)) (S.cp 1 u)) z)
  const : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (x : S.X ι), c.Good e → Val (e := e) Ψ (S.cp 1 (S.cp 1 x)) (S.cp 1 x)
  cp : ∀ {e : BoxSides b V} {ι ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (ρ : Rg G μ) u z, Val (ι := ι) (e := e) Ψ u z → Val (ι := ι.mul μ) (e := e) Ψ
    (S.op (ι := ((ι.mul β).mul e.ix).mul μ) (fun _ => mx _ fun a => (((a.1.1.1, a.2), a.1.1.2), a.1.2)) (S.cp ρ u)) (S.op (swM R ι ν μ) (S.cp ρ z))
  dup : ∀ {e : BoxSides b V} {ι ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (Ψ' : c.CoverModuleFamily (ν.mul μ)) u z, (∀ j f, Ψ'.ψ j f = Ψ.ψ j f ⊗ₖ 1) → Val (ι := ι) (e := e) Ψ u z →
    Val Ψ' u (S.op (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) (fun _ => mx _ fun a => (a.1.1, a.1.2, a.2)) (S.cp 1 z))
end
def FamilyBlocksStatement : Prop := AllK fun {_ _ b F} _ m => Tendsto b.H₀ b.U atTop → ∀ (V : Type) [Fintype V] [DecidableEq V] (β : ExponentialSizeIndexSets b) (c : Cov F.L V β),
  Nonempty (Blk c m.ms)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
def PadicFieldIntegerSubring (k : IntermediateField ℚ_[p] ℂ_[p]) : Subring ℂ_[p] := .closure {x | x ∈ k ∧ ‖x‖ ≤ 1}
structure Pw (io : K →+* ℂ_[p]) (r : ℕ → ℕ) : Type 1 where
  k : ℕ → IntermediateField ℚ_[p] ℂ_[p]
  fin : ∀ j, FiniteDimensional ℚ_[p] (k j) ∧ 0 < r j ∧ ∀ x, io x ∈ k j
  O : ℕ → Type
  [ring : ∀ j, CommRing (O j)]
  π : ∀ j, PadicFieldIntegerSubring (k j) →+* O j
  surj : ∀ j, Function.Surjective (π j)
  ker : ∀ j x, π j x = 0 ↔ ‖x.1‖ ≤ ((p : ℝ) ^ r j)⁻¹
  ρ : ∀ j, (PadicFieldIntegerSubring (k j)).comap io →+* O j
  ρ_eq : ∀ j x, ρ j x = π j ⟨_, x.2⟩
  ρ₀ : ∀ j, 𝓞 K →+* O j
  ρ₀_eq : ∀ j (x : 𝓞 K) h, ρ₀ j x = ρ j ⟨x, h⟩
attribute [instance] Pw.ring
variable {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ}
inductive LowPointMatrixWord (W : BoundedHeightWordSystem dg b (cF K)) : ExponentialSizeIndexSets b → Type 1
  | leaf {ι : ExponentialSizeIndexSets b} (x : W.L.X ι) : LowPointMatrixWord W ι
  | op {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool κ ι) (w : LowPointMatrixWord W ι) : LowPointMatrixWord W κ
  | inv {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool ι κ) (w : LowPointMatrixWord W ι) : LowPointMatrixWord W κ
  | gr {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) (w : LowPointMatrixWord W ι) : LowPointMatrixWord W ι
  | box {ι : ExponentialSizeIndexSets b} (c : ℝ≥0) (w w' : LowPointMatrixWord W ι) : LowPointMatrixWord W ι
  | pc {ι ν : ExponentialSizeIndexSets b} (q : ∀ j, ν.ι j) (w : LowPointMatrixWord W (ι.mul ν)) : LowPointMatrixWord W ι
structure Rdg (W : BoundedHeightWordSystem dg b (cF K)) : Type 2 where
  R : ℕ → Type
  [ring : ∀ j, CommRing (R j)]
  S : UltrafilterModuleSystem b R CoverAuxTypeFamily
  red : ∀ {ι}, W.L.X ι → S.X ι
  Ω : ExponentialSizeIndexSets b
  ψ : ∀ j, MvPolynomial Bool (𝓞 K) →+* Matrix (Ω.ι j) (Ω.ι j) (R j)
attribute [instance] Rdg.ring
namespace Rdg
variable (ϱ : Rdg W)
def on {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool κ ι) : Mat ϱ.R (κ.mul ϱ.Ω) (ι.mul ϱ.Ω) := fun j y x => ϱ.ψ j (t j y.1 x.1) y.2 x.2
def ev : ∀ {ι}, LowPointMatrixWord W ι → ϱ.S.X (ι.mul ϱ.Ω)
  | _, .leaf x => ϱ.S.cp 1 (ϱ.red x)
  | _, .op t w => ϱ.S.op (ϱ.on t) (ev w)
  | _, .inv t w => @Function.invFun _ _ ⟨0⟩ (ϱ.S.op (ϱ.on t)) (ev w)
  | ι, .gr d ρ w => ϱ.S.gr (ι := ι.mul ϱ.Ω) (fun j a => d j a.1) (fun j a => ρ j a.1) (ev w)
  | _, .box c w w' => c • (ev w ⊞₂ ev w')
  | ι, .pc (ν := ν) q w => @epsilon _ ⟨fun _ => 0⟩ (ϱ.S.IsDirectSumOfPieces (ϱ.S.gr (ι := (ι.mul ϱ.Ω).mul ν) (fun _ a => equivFin _ a.2) 1 (ϱ.S.op (swM _ ι ν ϱ.Ω) (ev w)))) q
def Low (H : ℕ → ℝ) {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool κ ι) : Prop := ϱ.S.AsymptoticMatrixCondition (ϱ.on t) ∧
  ∀ᶠ j in (b.U : Filter ℕ), ∀ μ, (∀ y x, ((t j y x).totalDegree : ℝ) ≤ H j) ∧ HasEntriesOfHouseLe (H j) ((t j).map (·.coeff μ))
def Fit (H : ℕ → ℝ) : ∀ {ι}, LowPointMatrixWord W ι → Prop
  | ι, .leaf x => x ∈ W.K H ι
  | _, .op t w => ϱ.Low H t ∧ Fit H w
  | _, .inv t w => ϱ.Low H t ∧ Fit H w
  | _, .gr d ρ w => Fib d ρ ∧ Fit H w
  | _, .box _ w w' => Fit H w ∧ Fit H w'
  | _, .pc (ν := ν) _ w => (∃ C, ∀ j, card (ν.ι j) ≤ C) ∧ Fit H w
def IsModuleOnCurveFibre (f : MvPolynomial Bool (𝓞 K)) (ρ : ∀ j, 𝓞 K →+* ϱ.R j) (x : ∀ j, ϱ.R j) : Prop := ∃ C, ∀ᶠ j in (b.U : Filter ℕ),
  card (ϱ.Ω.ι j) ≤ C ∧ ϱ.ψ j f = 0 ∧ ϱ.ψ j (.X false) = x j • 1 ∧ ∀ a, ϱ.ψ j (.C a) = ρ j a • 1
end Rdg
structure FixedPlaceWindow (m : LevelwiseModuleStructure W.L) (o : Pw io r) where
  S : UltrafilterModuleSystem b o.O CoverAuxTypeFamily
  D : Dg m.ms S (fun j => ((PadicFieldIntegerSubring (o.k j)).comap io).subtype) o.ρ (fun _ => MonoidHom.id _) fun _ => MonoidHom.id _
  rk : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (o.O j)),
    S.rk θ = Real.log (Nat.card (LinearMap.range θ.mulVecLin)) / Real.log (Nat.card (o.O j))
  g : ∀ c : Chain, GrW S (fun j i => D.r j Unit (m.chn c j i)) fun j => 2 * c.n j
  red_iso : ∀ H ι, Bud b H → Lil b H (r ·) → IsoOn (W.K H ι) D.red
  red_gr : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Lil b H (r ·) → Fib d ρ → ∀ x ∈ W.K H ι, D.red (W.S.gr d ρ x) = S.gr d ρ (D.red x)
  red_Gr : ∀ H ι (c : Chain), Bud b H → Lil b H (r ·) → (∀ j, c.n j * b.H₀ j ≤ H j) → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι,
    dist ((g c).D.red (D.red x)) ((g c).D.red (D.red y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y)
  plc : ∀ j (L ι ν : Type) [Field L] [Algebra K L] [Fintype ι] [Fintype ν] (ψ : L →ₐ[K] Matrix ν ν K) (s : L →+* ℂ_[p]) (lam : ν → PadicFieldIntegerSubring (o.k j))
    (U : (m.ms.M j).Sub (ι × ν)), card ν = Module.finrank K L → (∀ x, s (algebraMap K L x) = io x) →
    (∀ x, (fun a => (lam a).1) ᵥ* (ψ x).map io = s x • fun a => (lam a).1) → (∀ x, U.map ((1 : Matrix ι ι K) ⊗ₖ ψ x) ≤ U) →
    card ν * lg ((D.r j _ U).map (fun i y => if i = y.1 then o.π j (lam y.2) else 0 : Matrix ι (ι × ν) (o.O j)) : (S.M j).Sub ι) ≤ lg U
abbrev FixedPlaceWindow.fixedPlaceWindowReading {m : LevelwiseModuleStructure W.L} {o : Pw io r} (w : FixedPlaceWindow m o) (Ω : ExponentialSizeIndexSets b) (ψ : ∀ j, MvPolynomial Bool (𝓞 K) →+* Matrix (Ω.ι j) (Ω.ι j) (o.O j)) : Rdg W :=
  { R := o.O, S := w.S, red := w.D.red, Ω := Ω, ψ := ψ }
abbrev readingOverField (m : LevelwiseModuleStructure W.L) (Ω : ExponentialSizeIndexSets b) (ψ : ∀ j, MvPolynomial Bool (𝓞 K) →+* Matrix (Ω.ι j) (Ω.ι j) K) : Rdg W :=
  { R := fun _ => K, S := m.ms, red := id, Ω := Ω, ψ := ψ }
def FixedPlaceWindow.Gen {m : LevelwiseModuleStructure W.L} {o : Pw io r} (w : FixedPlaceWindow m o) (c : ℕ) : Prop := ∀ (f : MvPolynomial Bool (𝓞 K)) (x : ℂ_[p]) (hx : ∀ j, x ∈ PadicFieldIntegerSubring (o.k j))
  (s ρ₀ : ℕ → ℕ) (H : ℕ → ℝ) (ι : ExponentialSizeIndexSets b) (u u' : LowPointMatrixWord W ι) (ch : Chain), Prime (f.map (algebraMap _ K)) →
  (∃ n, 0 < n ∧ (f - .X true ^ n).degreeOf true < n) → Bud b H → Tendsto H b.U atTop → (∀ j, ch.n j * b.H₀ j ≤ H j) →
  (∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (H j) ≤ C * b.H₀ j) →
  (∀ᶠ j in (b.U : Filter ℕ), MumfordTateTateForms.LG.Free x (s j) (ρ₀ j) ∧ (H j + Real.log (r j * Module.finrank ℚ_[p] (o.k j))) ^ c ≤ s j ∧ s j * (ρ₀ j + s j) ≤ r j) →
  ∃ E : ℕ → Finset K, ∀ Ω ψ Ω' ψ' (a : ℕ → K), (∀ j, a j ∉ E j) → (w.fixedPlaceWindowReading Ω ψ).IsModuleOnCurveFibre f o.ρ₀ (fun j => o.π j ⟨x, hx j⟩) →
    (readingOverField m Ω' ψ').IsModuleOnCurveFibre f (fun _ => algebraMap _ K) a → (w.fixedPlaceWindowReading Ω ψ).Fit H u → (w.fixedPlaceWindowReading Ω ψ).Fit H u' → (readingOverField m Ω' ψ').Fit H u ∧
    dist ((w.fixedPlaceWindowReading Ω ψ).ev u) ((w.fixedPlaceWindowReading Ω ψ).ev u') = dist ((readingOverField m Ω' ψ').ev u) ((readingOverField m Ω' ψ').ev u') ∧
    dist ((w.g ch).D.red ((w.fixedPlaceWindowReading Ω ψ).ev u)) ((w.g ch).D.red ((w.fixedPlaceWindowReading Ω ψ).ev u')) =
      dist ((W.S.Gr ch _).f ((readingOverField m Ω' ψ').ev u)) ((W.S.Gr ch _).f ((readingOverField m Ω' ψ').ev u'))
def AllC (P : ∀ {A : Arith} {dg : Degree A} {b : Base} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)}, LevelwiseModuleStructure W.L → Prop) : Prop :=
  ∀ (A : Arith) (dg : Degree A) (b : Base) (K : Type) [Field K] [NumberField K] (W : BoundedHeightWordSystem dg b (cF K)) (m : LevelwiseModuleStructure W.L), W.Laws → P m
def FixedPlaceWindowProperty : Prop := ∃ c, AllC fun {_ _ _ K _ _ _} m => ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (o : Pw io r), ∃ w : FixedPlaceWindow m o, w.Gen c

section
variable (et r : ℕ → ℝ) {ι κ : ExponentialSizeIndexSets b}
abbrev ComplexMatrixFamily (κ ι : ExponentialSizeIndexSets b) := Mat (fun _ => ℂ) κ ι
def Tame (t : ComplexMatrixFamily κ ι) : Prop := ι.Lil (fun j => card (ι.ι j) - card (κ.ι j)) ∧ ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ),
  Up (ε * card (ι.ι j)) (C * et j) (t j) ∧ Lo (ε * card (ι.ι j)) (C * et j) (t j)
def Off (t t' : ComplexMatrixFamily κ ι) : Prop := ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), Up (ε * card (ι.ι j)) (C * et j - r j) (t j - t' j)
end
structure Eye (m : LevelwiseModuleStructure W.L) (σ : K →+* ℂ) (et r : ℕ → ℝ) where
  Y : ExponentialSizeIndexSets b → Type 1
  [met : ∀ ι, MetricSpace (Y ι)]
  [had : ∀ ι, Hadamard (Y ι)]
  [cone : ∀ ι, HCone (Y ι)]
  red : ∀ {ι}, W.L.X ι → Y ι
  act : ∀ {ι κ}, ComplexMatrixFamily κ ι → Y ι → Y κ
  ren : ∀ {ι}, (ℕ → GG Name) → Y ι → Y ι
  cp : ∀ {ι ν}, RenamingFamily ν → Y ι → Y (ι.mul ν)
  red_lip : ∀ ι, LipschitzWith 1 (red (ι := ι)) ∧ ∀ x : W.L.X ι, nrm (red x) = nrm x ∧ ∀ c : ℝ≥0, red (c • x) = c • red x
  red_iso : ∀ ι, IsoOn (W.K et ι) red
  act_iso : ∀ {ι κ} (t : ComplexMatrixFamily κ ι), Tame et t → Iso (act t) ∧ Function.Surjective (act t)
  act_one : ∀ {ι} (y : Y ι), act (fun _ => 1) y = y
  act_mul : ∀ {ι κ μ} (t' : ComplexMatrixFamily μ κ) (t : ComplexMatrixFamily κ ι), Tame et t' → Tame et t → Tame et (fun j => t' j * t j : ComplexMatrixFamily μ ι) ∧
    ∀ y, act (fun j => t' j * t j) y = act t' (act t y)
  act_off : ∀ {ι κ} (t t' : ComplexMatrixFamily κ ι), Tame et t → Off et r t t' → Tame et t' ∧ act t' = act t
  rename_iso : ∀ ι g g', Iso (ren (ι := ι) g) ∧ (∀ y : Y ι, ren (g * g') y = ren g (ren g' y)) ∧ ∀ x : W.L.X ι, ren g (red x) = red (W.S.ren g x)
  rename_action_comm : ∀ {ι κ} g (t : ComplexMatrixFamily κ ι) y, Tame et t → ren g (act t y) = act t (ren g y)
  cp_iso : ∀ ι ν (ρ : RenamingFamily ν), Iso (cp (ι := ι) ρ) ∧ ∀ x : W.L.X ι, cp ρ (red x) = red (W.S.cp ρ x)
  cp_act : ∀ {ι κ ν} (ρ : RenamingFamily ν) (t : ComplexMatrixFamily κ ι) y, Tame et t →
    cp ρ (act t y) = act (ι := ι.mul ν) (κ := κ.mul ν) (fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) (cp ρ y)
  alg : ∀ {ι κ} (𝒱 : RenamingMatrixPairSets _ CoverAuxTypeFamily κ ι) x y g (t : ComplexMatrixFamily κ ι), m.ms.Into 𝒱 x y → y.mean ≤ x.mean → Tame et t →
    (∀ᶠ j in (b.U : Filter ℕ), t j ∈ Submodule.span ℂ {s | ∃ θ, (g j, θ) ∈ 𝒱 j ∧ s = θ.map σ}) → act t (ren g (red x)) = red y
  low : ∀ {ι κ : ExponentialSizeIndexSets b} (θ : Mat (fun _ => 𝓞 K) κ ι) (H : ℕ → ℝ), Bud b H → Lil b H et → IsQuasiIsomorphism₂ (k := fun _ => K) (ι := ι) (κ := κ) (fun j => up (θ j)) →
    (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (H j) (θ j)) → Tame (ι := ι) (κ := κ) et fun j => (up (θ j)).map σ
attribute [instance] Eye.met Eye.had Eye.cone
def SinglePlaceStatement : Prop := AllC fun {_ _ b K _ _ _} m => ∀ (σ : K →+* ℂ) (et r : ℕ → ℝ), Complex.I ∈ σ.range → Bud b et → (∀ j, et j ≤ r j) → Lil b et r →
  Nonempty (Eye m σ et r)

end TranscendenceDegreeOne.E
