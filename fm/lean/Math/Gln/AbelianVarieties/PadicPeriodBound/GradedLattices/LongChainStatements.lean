import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Setup
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {s ρ t : ℕ}

structure Long (D : Rd S s) (ρ : ℕ) where
  l : ℕ
  I : ℕ → ℕ
  n : ℕ → ℕ
  z : Rd.Fm S ρ
  two : 2 ≤ l
  pos : 0 < ρ
  pow : ∀ j, S.P₀ j = l ^ I j
  good : D.Good z
  n_ge : ∀ j, S.LevelLogScale j ^ 4 ≤ n j
  few : Tendsto (fun j => n j * S.H₀ j / (S.Pm j).card) S.U (𝓝 0)
namespace Long
variable {D : Rd S s} (Λ : Long D ρ)
def lo (j b : ℕ) : Setoid (S.Ω j) := Setoid.ker fun ω k => (Λ.z j k ⬝ᵥ ω.1).val % (D.Nf j * Λ.l ^ b)
def St (j : ℕ) : Set (S.G j) := {k | ∀ b, Setoid.comap (ResiduesAndBoxes.mv k.1) (Λ.lo j b) = Λ.lo j b}
def Same (z : Rd.Fm S ρ) : Prop := D.Good z ∧ ∀ᶠ j in (S.U : Filter ℕ),
  Submodule.span (ZMod (S.N j)) (Set.range (z j)) = Submodule.span (ZMod (S.N j)) (Set.range (Λ.z j))
open Classical in
structure Laws (Pl : Plain S) (d : Pl.Y → Pl.Y → ℝ) : Prop where
  near : ∀ z (k : Fin ρ) (f : ∀ j, R → ZMod (S.N j)), Λ.Same z → (∀ᶠ j in (S.U : Filter ℕ), ∃ a : Fin ρ → ZMod (S.N j),
    f j = z j k + ∑ k', (Λ.l * a k') • z j k') → d (Pl.pt (D.hi f)) (D.Fk Pl z k) = 0
  flat : ∀ z {ι : Type} [Fintype ι] {Γ : ι → S.LevelPrimeIndex → Type} [∀ k i, Fintype (Γ k i)] (f : ∀ k i, S.RowsResiduesBoxes i → Γ k i) (c : ι → ℝ),
    Λ.Same z → (∀ ε > 0, ∀ᶠ i in S.F, IsNearUniform ε fun ω => ((fun k => f k i ω),
      Set.rangeFactorization (fun (Z : R → ZMod (S.N i.1)) k => z i.1 k ⬝ᵥ Z) ω.2.1)) →
    (∀ k, Tendsto (fun i => Real.log (card (Γ k i)) / S.LevelLogScale i.1) S.F (𝓝 (c k))) →
    ∃ C, IsClosedUnderAddSmul C ∧ (∀ J : Set ι, Pl.pt (fun i => Setoid.ker fun ω (k : J) => f k i ω) ∈ C) ∧ Pl.pt (D.lo z 0) ∈ C ∧
      (∀ k, D.Fk Pl z k ∈ C) ∧ ∀ x ∈ C, ∀ y ∈ C, d x y = dist x y
end Long

structure Pre (S : Setup R Kd) : Type 1 where
  Pl : Plain S
  d : Pl.Y → Pl.Y → ℝ
  St : ∀ j, Set (S.G j)
  n : ℕ → ℕ
  y : Pl.Y
  h : ℕ → S.IntegralAffineSequences
  nb : ℕ → ℕ
abbrev Pre.src (P : Pre S) : Src S.reg :=
  { X := P.Pl.Y, K := P.Pl.K, mv := P.Pl.mv, d := P.d, St := P.St, y := P.y, k := fun w => dg (P.h w)
    t := fun w j => S.τ j (P.h w j).1, nb := P.nb }
structure Arena (A : Arith) (S : Setup R Kd) extends Pre S where
  X : Ext S.reg
  up : Upper A X toPre.src n
namespace Arena
variable (Ar : Arena A S)
abbrev W := Ar.up.W
abbrev io : Ar.Pl.Y → Ar.W.X := Ar.up.io
abbrev Sight := Ar.X.reg.tower.Sight
abbrev Lk (V : Ar.Sight) := Look Ar.toPre.src Ar.W Ar.up.io Ar.up.gr Ar.up.dW V
variable {Ar} {V : Ar.Sight}
def mat (V : Ar.Sight) (k : ∀ j, V.P j → S.G j) (h : S.AC) : V.Mat :=
  fun j p => kr ℂ (k j p) (S.τ j (h j).1 ⊗ₖ (1 : Matrix (Ar.X.μ j) (Ar.X.μ j) ℂ))
def sub (Lk : Ar.Lk V) (k : ∀ j, V.P j → S.G j) (h : S.AC) : Lk.Y → Lk.Y := Lk.act (mat V k h)
def both (Lk : Ar.Lk V) (h : S.IntegralAffineSequences) : Lk.Y → Lk.Y := sub Lk (fun j _ => dg h j) (cx h)
def c (Lk : Ar.Lk V) (Y : S.Var) : Lk.Y := Lk.φ.fam fun _ => Ar.Pl.pt Y
end Arena
open Arena
variable {Ar : Arena A S} {V : Ar.Sight}
structure SubLaws (Lk : Ar.Lk V) : Prop where
  tame : ∀ (k : ∀ j, V.P j → S.G j) h, PolC h → Tower.Sight.Tame (mat V k h)
  pol : (∀ h ∈ S.BoundedTranslationShearSubgroup, PolC (cx h)) ∧ (∀ a, PolC (S.gl a)) ∧ (∀ r ψ, PolC (S := S) fun _ => addRow r ψ) ∧
    ∀ h h' : S.AC, PolC h → PolC h' → PolC (h * h') ∧ PolC h⁻¹
  el : ∀ (a : ℕ → Matrix R R ℤ) (R₂ : Set R) (e : ∀ j, a j * a j = 0), S.Pol (fun j (p : R × R) => a j p.1 p.2) →
    (∀ j r r', a j r r' ≠ 0 → r ∈ R₂ ∧ r' ∉ R₂) → (fun j => Aff.nil (a j) (e j)) ∈ S.BoundedTranslationShearSubgroup
  iso : ∀ k h, PolC h → Iso (sub Lk k h)
  one : ∀ y, sub Lk 1 1 y = y
  mul : ∀ k k' h h', PolC h → PolC h' → ∀ y, sub Lk (k * k') (h * h') y = sub Lk k' h' (sub Lk k h y)
  fam : ∀ (k : ∀ j, V.P j → S.G j), ∀ h ∈ S.BoundedTranslationShearSubgroup, ∀ y : _ → Ar.Pl.Y, Lk.φ.In y →
    Lk.φ.In (fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)) ∧
    sub Lk k (cx h) (Lk.φ.fam y) = Lk.φ.fam fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)
  row : ∀ (y : _ → Ar.Pl.Y) r (ψ : R → ℂ), Lk.φ.In y → (∀ p r', ψ r' ≠ 0 → ShFix Ar.Pl (y p) r r') →
    sub Lk 1 (fun _ => addRow r ψ) (Lk.φ.fam y) = Lk.φ.fam y
  sl : ∀ (y : _ → Ar.Pl.Y) (R₂ : Set R) (a : (Matrix R R ℂ)ˣ), Lk.φ.In y → (∀ p, ∀ r ∈ R₂, ∀ r' ∈ R₂, ShFix Ar.Pl (y p) r r') →
    a.1.det = 1 → (∀ r r', r ∉ R₂ ∨ r' ∉ R₂ → a.1 r r' = (1 : Matrix R R ℂ) r r') → sub Lk 1 (S.gl a) (Lk.φ.fam y) = Lk.φ.fam y
  gr : ∀ k h, PolC h → (∀ᶠ j in (S.U : Filter ℕ), ∀ p, k j p ∈ Ar.St j) → ∀ x y,
    dist (Lk.g.f (sub Lk k h x)) (Lk.g.f (sub Lk k h y)) = dist (Lk.g.f x) (Lk.g.f y)
variable (D : Rd S s)
def LongChainPointOfVectors (Lk : Ar.Lk V) (ψ : Fin t → R → ℂ) : Lk.Y :=
  boxSum (fun k => sub Lk 1 (fun _ => addRow (D.sp 1) (Rd.pad ψ k)) (c Lk (atom (D.sp 1) 0))) (t + 1)
def Read (Lk : Ar.Lk V) : Prop := ∀ {ρ t : ℕ} (z : (∀ j, V.P j) → Rd.Fm S ρ) (k : Fin ρ) (v : R → ℤ) (ψ : Fin t → R → ℂ),
  (∀ p, D.Good (z p) ∧ D.Nr (z p) k fun _ r => v r) → Lk.φ.In (fun p => Ar.Pl.pt (D.lo (z p) 0)) → D.On v → (∀ i, D.On (ψ i)) →
  LinearIndependent ℂ ψ → (fun r => (v r : ℂ)) ∈ Submodule.span ℂ (Set.range ψ) →
  1 ≤ ip ((c Lk D.κ ⊞₂ Lk.φ.fam fun p => Ar.Pl.pt (D.lo (z p) 0)) ⊞₂ LongChainPointOfVectors D Lk ψ) (c Lk (D.hi fun _ r => v r))
variable {D}
def Fits (Λ : Long D ρ) (P : Pre S) : Prop := Λ.Laws P.Pl P.d ∧ P.St = Λ.St ∧ P.n = Λ.n
def Sharp (Λ : Long D ρ) (Lk : Ar.Lk V) : Prop := ∀ {t : ℕ} (z : (∀ j, V.P j) → Rd.Fm S ρ) (ψ : Fin t → R → ℂ) (lam : Fin s → R → ℤ),
  (∀ p, Λ.Same (z p)) → (∀ j k i, Λ.z j k ⬝ᵥ (fun r => (lam i r : ZMod _)) = 0) →
  (∀ k, Lk.φ.In fun p => D.Fk Ar.Pl (z p) k) → (∀ i, D.On (lam i)) → (∀ i, D.On (ψ i)) → LinearIndependent ℂ ψ →
  LinearIndependent ℂ (fun i k => ψ k ⬝ᵥ fun r => (lam i r : ℂ)) → s < t →
    ∑ k ∈ Finset.range ρ, ip (Lk.g.f ((c Lk D.κ ⊞₂ c Lk (D.lo Λ.z 0)) ⊞₂ LongChainPointOfVectors D Lk ψ))
      (Lk.g.f (Lk.φ.fam fun p => D.Fk Ar.Pl (z p) k)) ≤ √ρ * √(t - s)
end

def LatticeSettingStatement : Prop := ∀ A : Arith, Degree A → Slow fun S => ∀ (s ρ : ℕ) (D : Rd S s) (Λ : Long D ρ),
  ∃ (Pl : Plain S) (d : _), Λ.Laws Pl d ∧ ∀ y ∈ Pl.K, ∀ h : ℕ → S.IntegralAffineSequences, (∀ w, h w ∈ S.BoundedTranslationShearSubgroup ∧ Pl.m (dg (h w)) (h w) y = y) →
    ∃ nb : ℕ → ℕ, Tendsto nb S.U atTop ∧ ∀ X : Ext S.reg, Nonempty (Upper A X (Pre.src ⟨Pl, d, Λ.St, Λ.n, y, h, nb⟩) Λ.n)
def LongChainAuxStatement : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
  {V} (Lk : Ar.Lk V), (∀ j, Ar.X.H₁ j ≤ V.s.et j) → SubLaws Lk

end PeriodBoundGradedLattices
