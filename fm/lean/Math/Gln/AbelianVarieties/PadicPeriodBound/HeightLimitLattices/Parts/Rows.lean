import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

def PartsDef24 : Prop := ∀ (Y : Type v) [MetricSpace Y] [Hadamard Y] [HCone Y] (C C' : Set Y), IsClosedUnderAddSmul C → IsClosedUnderAddSmul C' →
  (∀ x ∈ C, ∀ y ∈ C', ip x y = 0) → ∀ x ∈ C, ∀ x' ∈ C, ∀ y ∈ C', ∀ y' ∈ C',
  dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y')
def ReadCone : Prop := ∀ (Y : Type v) [MetricSpace Y] [Hadamard Y] [HCone Y] (κ F Q f a b c t t' : Y) (ϑ : Y → Y)
  (D C₁ C₂ : Set Y), Iso ϑ → IsClosedUnderAddSmul D → FlatCone C₁ → FlatCone C₂ → {κ, F, Q, f} ⊆ D → {a, b, c} ⊆ C₁ → {c, b, t} ⊆ C₂ →
  (∀ x ∈ ({κ, F, Q, f} : Set Y), ∀ y ∈ ({a, b, c, t} : Set Y), 0 ≤ ip x y) → (∀ x ∈ D, ip x ((a ⊞₂ b) ⊞₂ c) ≤ 0) →
  (a ⊞₂ b) ⊞₂ c = (c ⊞₂ b) ⊞₂ t → ip c t = 0 → ip b t = 0 → nrm t = 1 → ϑ (κ ⊞₂ a) = κ ⊞₂ a → ϑ (F ⊞₂ b) = F ⊞₂ b →
  ϑ (Q ⊞₂ c) = Q ⊞₂ c → ϑ t = t' → t ⊞₂ t' = t ⊞₂ f → 1 ≤ ip ((κ ⊞₂ F) ⊞₂ Q) f
def EndCone : Prop := ∀ (X : Type) [MetricSpace X] [Hadamard X] [HCone X] (w T : X) (F : ℕ → X) (ρ : ℕ) (C : Set X) (η Δ : ℝ),
  0 < ρ → 0 ≤ Δ → FlatCone C → T ∈ C → (∀ k < ρ, F k ∈ C) → nrm (boxSum F ρ) ^ 2 = ρ →
  (∀ k < ρ, ∀ s : ℝ≥0, dist (w ⊞₂ s • T) (s • F k ⊞₂ s • T) ^ 2 ≤ nrm w ^ 2 + (s * nrm (F k)) ^ 2 - 2 * s * (1 - η)) →
  (∀ s s' : ℝ≥0, s' * √ρ - Δ ≤ dist (w ⊞₂ s • T) (s' • boxSum F ρ ⊞₂ s • T)) → (1 - η) * √ρ ≤ Δ

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
abbrev AC (S : Setup R Kd) := ∀ j, (Aff R (S.C j) ℂ)ˣ
def PolC (h : S.AC) : Prop := S.Pol (fun j (p : Bool × R × (R ⊕ S.C j)) =>
  Sum.elim ((if p.1 then h j else (h j)⁻¹).1.a p.2.1) ((if p.1 then h j else (h j)⁻¹).1.b p.2.1) p.2.2)
def cx (h : S.IntegralAffineSequences) : S.AC := fun j => Units.map (Aff.map (Int.castRingHom ℂ)) (h j)
def gl (S : Setup R Kd) (a : (Matrix R R ℂ)ˣ) : S.AC := fun _ => Units.map Aff.lin a
def addRow {C F : Type} [CommRing F] (r : R) (ψ : R → F) : (Aff R C F)ˣ :=
  Aff.nil (vecMulVec (Pi.single r 1) (Function.update ψ r 0)) (by
    ext i k; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply])
def kap (R₁ : Set R) (ν : ℕ → R → ℕ) : S.Var := fun i => Setoid.ker fun w (r : R₁) =>
  (w.1 r - ((w.2.1 r).val : ZMod _), (w.2.1 r).val / ν i.1 r)
def sym (R₁ : Set R) (f : ∀ j, S.Ω j → R → ℤ) {Γ : ℕ → Type} (y : ∀ j, S.Ω j → Γ j) : S.Var := fun i =>
  Setoid.ker fun w => (fun r : R₁ => w.1 r - (f i.1 w.2 r : ZMod _), y i.1 w.2)
def cl (S : Setup R Kd) (k : Kd) (a j : ℕ) : S.C j := (k, Fin.ofNat _ a)
open Classical in
def trc (x : ℕ → R → ℤ) (k : Kd) (a : ℕ) : S.IntegralAffineSequences := fun j => Aff.tr (vecMulVec (x j) (Pi.single (S.cl k a j) 1))
end Setup
open Setup
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
def Plain.m (Pl : Plain S) (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) : Pl.Y → Pl.Y := Pl.mv k fun j => S.τ j (h j).1
abbrev Arena.Lk (Ar : Arena A S) (V : S.reg.tower.Sight) := Look (R := S.reg) Ar.W V Ar.Pl.K Ar.io Ar.Pl.mv
variable {Ar : Arena A S} {V : S.reg.tower.Sight}
def Arena.sub (Lk : Ar.Lk V) (k : ∀ j, V.P j → S.G j) (h : S.AC) : Lk.Y → Lk.Y :=
  Lk.act fun j p => kr ℂ (k j p) (S.τ j (h j).1)
def Arena.both (Lk : Ar.Lk V) (h : S.IntegralAffineSequences) : Lk.Y → Lk.Y := Arena.sub Lk (fun j _ => dg h j) (cx h)
def Arena.c (Lk : Ar.Lk V) (Y : S.Var) : Lk.Y := Lk.φ.fam fun _ => Ar.Pl.pt Y
def ShFix (Pl : Plain S) (y : Pl.Y) (r r' : R) : Prop :=
  ∀ (e : r ≠ r') (c : ℕ → ℤ), S.Pol (fun j (_ : Unit) => c j) → Pl.m 1 (fun j => Aff.sh e (c j)) y = y
open Arena
structure SubLaws (Lk : Ar.Lk V) : Prop where
  tame : ∀ (k : ∀ j, V.P j → S.G j) h, PolC h → Tower.Sight.Tame (S := V) fun j p => kr ℂ (k j p) (S.τ j (h j).1)
  pol : (∀ h ∈ S.BoundedTranslationShearSubgroup, PolC (cx h)) ∧ (∀ a, PolC (S.gl a)) ∧ (∀ r ψ, PolC (S := S) fun _ => addRow r ψ) ∧
    ∀ h h' : S.AC, PolC h → PolC h' → PolC (h * h') ∧ PolC h⁻¹
  el : ∀ (a : ℕ → Matrix R R ℤ) (R₂ : Set R) (e : ∀ j, a j * a j = 0), S.Pol (fun j (p : R × R) => a j p.1 p.2) →
    (∀ j r r', a j r r' ≠ 0 → r ∈ R₂ ∧ r' ∉ R₂) → (fun j => Aff.nil (a j) (e j)) ∈ S.BoundedTranslationShearSubgroup
  iso : ∀ k h, PolC h → Iso (sub Lk k h)
  one : ∀ y, sub Lk 1 1 y = y
  mul : ∀ k k' h h', PolC h → PolC h' → ∀ y, sub Lk (k * k') (h * h') y = sub Lk k' h' (sub Lk k h y)
  fam : ∀ (k : ∀ j, V.P j → S.G j), ∀ h ∈ S.BoundedTranslationShearSubgroup, ∀ y, Lk.φ.In y → Lk.φ.In (fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)) ∧
    sub Lk k (cx h) (Lk.φ.fam y) = Lk.φ.fam fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)
  row : ∀ y r (ψ : R → ℂ), Lk.φ.In y → (∀ p r', ψ r' ≠ 0 → ShFix Ar.Pl (y p) r r') →
    sub Lk 1 (fun _ => addRow r ψ) (Lk.φ.fam y) = Lk.φ.fam y
  sl : ∀ y (R₂ : Set R) (a : (Matrix R R ℂ)ˣ), Lk.φ.In y → (∀ p, ∀ r ∈ R₂, ∀ r' ∈ R₂, ShFix Ar.Pl (y p) r r') → a.1.det = 1 →
    (∀ r r', r ∉ R₂ ∨ r' ∉ R₂ → a.1 r r' = (1 : Matrix R R ℂ) r r') → sub Lk 1 (S.gl a) (Lk.φ.fam y) = Lk.φ.fam y

open Classical in
structure KapLaws (Pl : Plain S) : Prop where
  sym : ∀ R₁ (f : ∀ j, S.Ω j → R → ℤ) {Γ : ℕ → Type} [∀ j, Fintype (Γ j)] (y : ∀ j, S.Ω j → Γ j), (∀ j ω r, |f j ω r| ≤ S.N j) →
    (∀ᶠ j in (S.U : Filter ℕ), Unif (y j)) → S.Pol (fun j (_ : Unit) => (card (Γ j) : ℝ)) →
    Sml (sym R₁ f y) ∧ Pl.pt (sym R₁ f y) ∈ Pl.K ∧ ∀ k, ∀ h ∈ S.BoundedTranslationShearSubgroup, Pl.m k h (Pl.pt (sym R₁ f y)) = Pl.pt (pb k h (sym R₁ f y))
  kap : ∀ R₁ (ν : ℕ → R → ℕ), (∀ j r, ν j r ∣ S.N j) → Sml (S := S) (kap R₁ ν) ∧ Pl.pt (kap R₁ ν) ∈ Pl.K ∧
    ∀ k, ∀ h ∈ S.BoundedTranslationShearSubgroup, Pl.m k h (Pl.pt (kap R₁ ν)) = Pl.pt (pb k h (kap R₁ ν))
  fix : ∀ R₁ (ν : ℕ → R → ℕ) (c : ℕ), ∀ h ∈ S.BoundedTranslationShearSubgroup, (∀ j r, ν j r ∣ S.N j) → (∀ᶠ j in (S.U : Filter ℕ), ∀ h' ∈ ({h j, (h j)⁻¹} : Set _), ∀ r ∈ R₁,
    (∀ r' ∉ R₁, h'.1.a r r' = 0) ∧ ∑ r', |h'.1.a r r'| * ν j r' + ∑ x, |h'.1.b r x| * S.M j x.1 ≤ c * ν j r) →
    Pl.m (dg h) h (Pl.pt (Setup.kap R₁ ν)) = Pl.pt (Setup.kap R₁ ν)
  full : ∀ R₁ (k : ∀ j, S.G j), ∀ h ∈ S.BoundedTranslationShearSubgroup, (∀ j, ∀ r ∈ R₁, (k j).1.b r = 0 ∧ (h j).1.b r = 0 ∧
    ∀ r' ∉ R₁, (k j).1.a r r' = 0 ∧ (h j).1.a r r' = 0) → Pl.m k h (Pl.pt (Setup.kap R₁ 1)) = Pl.pt (Setup.kap R₁ 1)
  ip : ∀ R₁ (ν : ℕ → R → ℕ), (∀ j r, ν j r ∣ S.N j) → ip (Pl.pt (Setup.kap R₁ 1)) (Pl.pt (Setup.kap R₁ ν)) = nrm (Pl.pt (Setup.kap R₁ ν)) ^ 2 ∧
    Tendsto (fun j => ∑ r : R₁, (1 + Real.log (S.N j / ν j r) / S.LevelLogScale j)) S.U (𝓝 (nrm (Pl.pt (Setup.kap R₁ ν)) ^ 2))
def UpperP (Pl : Plain S) : Prop := ∀ (R₁ : Set R) (r₀ : R) (lv : R → ℕ) (k : R → ℕ → Kd) (m : ℕ → ℕ) (h : ℕ → S.IntegralAffineSequences),
  (∀ r ∈ R₁, ∀ r' ∈ R₁, r ≠ r₀ → r' ≠ r₀ → ∀ c ≤ lv r, ∀ c' ≤ lv r', (k r c = k r' c' → r = r' ∧ c = c')) →
  (∀ j, 2 ≤ m j ∧ ∀ r ∈ R₁, r ≠ r₀ → S.M j (k r 0) * m j ^ lv r ∣ S.N j ∧ m j ∣ S.M j (k r 0) ∧
    ∀ c ≤ lv r, S.M j (k r c) = S.M j (k r 0)) → (∀ a, h a ∈ S.BoundedTranslationShearSubgroup ∧ ∀ j, (h a j).1.a = 1 ∧ ∀ r ∈ R₁, ∀ ξ : S.C j → ℤ,
      (h a j).1.b r ⬝ᵥ ξ = if r = r₀ then 0 else ∑ c ∈ Finset.range (lv r + 1), (m j : ℤ) ^ c * ξ (S.cl (k r c) a j)) →
  ∃ C : ℝ, ∀ J : ℕ, nrm (boxSum (fun a => Pl.m (dg (h a)) (h a) (Pl.pt (kap R₁ 1))) J) ^ 2 ≤
    J ^ 2 * nrm (Pl.pt (kap R₁ fun j r => if r = r₀ then 1 else S.M j (k r 0) * m j ^ lv r)) ^ 2 + C * J

structure Rd (S : Setup R Kd) (s : ℕ) where
  R₁ : Set R
  Tp : Set R
  sp : Fin 3 ↪ R
  ν : ℕ → R → ℕ
  kd : Fin s ⊕ Fin 3 ↪ Kd
  q : ℕ → ℕ
  I : ℕ
  Nf : ℕ → ℕ
  rows : Tp ⊆ R₁ ∧ sp 0 ∈ R₁ ∧ sp 0 ∉ Tp ∧ sp 1 ∉ R₁ ∧ sp 2 ∉ R₁
  num : ∀ j, S.P₀ j = q j ^ I ∧ S.N j = Nf j * S.P₀ j ∧ (∀ k, S.M j (kd k) = S.N j) ∧
    ∀ r, ν j r ∣ S.N j ∧ (r ∈ Tp → ν j r = S.N j)
namespace Rd
variable {s ρ t : ℕ} (D : Rd S s)
abbrev Fm (S : Setup R Kd) (ρ : ℕ) := ∀ j, Fin ρ → R → ZMod (S.N j)
def On {F : Type} [_root_.Zero F] (x : R → F) : Prop := ∀ r ∉ D.Tp, x r = 0
def Good (z : Fm S ρ) : Prop := ∃ c : ℕ, ∀ᶠ j in (S.U : Filter ℕ), c ∣ D.Nf j ∧ (∀ k, D.On (z j k)) ∧
  ∀ y : Fin ρ → ZMod (S.N j), ∃ Z, ∀ k, z j k ⬝ᵥ Z = c * y k
def Nr (z : Fm S ρ) (k : Fin ρ) (f : ∀ j, R → ZMod (S.N j)) : Prop :=
  ∀ᶠ j in (S.U : Filter ℕ), ∃ a : Fin ρ → ZMod (S.N j), f j = z j k + ∑ k', (D.q j * a k') • z j k'
def κ : S.Var := kap D.R₁ D.ν
def lo (z : Fm S ρ) (b : ℕ) : S.Var := partitionVariable fun j => Setoid.ker fun ω k => (z j k ⬝ᵥ ω.1).val % (D.Nf j * D.q j ^ b)
def hi (f : ∀ j, R → ZMod (S.N j)) : S.Var := partitionVariable fun j => Setoid.ker fun ω => (f j ⬝ᵥ ω.1).val / D.Nf j
def TT (Pl : Plain S) (z : Fm S ρ) : Pl.Y := boxSum (fun b => Pl.pt (D.lo z b)) D.I
def Fk (Pl : Plain S) (z : Fm S ρ) (k : ℕ) : Pl.Y := if h : k < ρ then Pl.pt (D.hi fun j => z j ⟨k, h⟩) else 0
def pad {F : Type} [_root_.Zero F] (ψ : Fin t → F) (k : ℕ) : F := if h : k < t then ψ ⟨k, h⟩ else 0
def Q (Lk : Ar.Lk V) (ψ : Fin t → R → ℂ) : Lk.Y :=
  boxSum (fun k => sub Lk 1 (fun _ => addRow (D.sp 1) (pad ψ k)) (c Lk (atom (D.sp 1) 0))) (t + 1)
structure Digit (Pl : Plain S) (z : Fm S ρ) : Prop where
  sm : (∀ (z : Fm S ρ) b, Sml (D.lo z b)) ∧ ∀ f, Sml (D.hi f)
  flat : ∃ C ⊆ Pl.K, FlatCone C ∧ D.TT Pl z ∈ C ∧ (∀ k, D.Fk Pl z k ∈ C) ∧ nrm (boxSum (D.Fk Pl z) ρ) ^ 2 = ρ ∧
    ∀ k < ρ, nrm (D.Fk Pl z k) = 1
  near : ∀ k f, D.Nr z k f → nrm (Pl.pt (D.hi f)) = 1 ∧ Pl.pt (D.hi f) ⊞₂ D.TT Pl z = D.Fk Pl z k ⊞₂ D.TT Pl z
  far : ∀ a a' : ℝ≥0, a' * √ρ ≤ dist ((Pl.pt D.κ ⊞₂ Pl.pt (D.lo z 0)) ⊞₂ a • D.TT Pl z) (a' • boxSum (D.Fk Pl z) ρ ⊞₂ a • D.TT Pl z)
def Read (Lk : Ar.Lk V) : Prop := ∀ {ρ t : ℕ} (z : (∀ j, V.P j) → Fm S ρ) (k : Fin ρ) (v : R → ℤ) (ψ : Fin t → R → ℂ),
  (∀ p, D.Good (z p) ∧ D.Nr (z p) k fun _ r => v r) → Lk.φ.In (fun p => Ar.Pl.pt (D.lo (z p) 0)) → D.On v → (∀ i, D.On (ψ i)) →
  LinearIndependent ℂ ψ → (fun r => (v r : ℂ)) ∈ Submodule.span ℂ (Set.range ψ) →
  1 ≤ ip ((c Lk D.κ ⊞₂ Lk.φ.fam fun p => Ar.Pl.pt (D.lo (z p) 0)) ⊞₂ D.Q Lk ψ) (c Lk (D.hi fun _ r => v r))
def Sharp (Lk : Ar.Lk V) : Prop := ∀ {ρ t : ℕ} (z : (∀ j, V.P j) → Fm S ρ) (ψ : Fin t → R → ℂ) (lam : Fin s → R → ℤ),
  (∀ p, D.Good (z p) ∧ ∀ j k i, z p j k ⬝ᵥ (fun r => (lam i r : ZMod _)) = 0) → (∀ b, Lk.φ.In fun p => Ar.Pl.pt (D.lo (z p) b)) →
  (∀ k, Lk.φ.In fun p => D.Fk Ar.Pl (z p) k) → (∀ i, D.On (lam i)) → (∀ i, D.On (ψ i)) → LinearIndependent ℂ ψ →
  LinearIndependent ℂ (fun i k => ψ k ⬝ᵥ fun r => (lam i r : ℂ)) → s < t → ∀ a a' : ℝ≥0, a' * √ρ - √(t - s) ≤
    dist (((c Lk D.κ ⊞₂ Lk.φ.fam fun p => Ar.Pl.pt (D.lo (z p) 0)) ⊞₂ D.Q Lk ψ) ⊞₂ a • Lk.φ.fam fun p => D.TT Ar.Pl (z p))
      (a' • Lk.φ.fam (fun p => boxSum (D.Fk Ar.Pl (z p)) ρ) ⊞₂ a • Lk.φ.fam fun p => D.TT Ar.Pl (z p))
end Rd
end

def SubStmt : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
  {V} (Lk : Ar.Lk V), (∀ j, S.H₀ j ≤ V.s.et j) → SubLaws Lk
def PartsDef10 : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} (Pl : Plain S), KapLaws Pl
def UpStmt : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} (Pl : Plain S), UpperP Pl
def DigitStmt : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} (Pl : Plain S) {s ρ : ℕ}
  (D : Rd S s) (z : Rd.Fm S ρ), D.Good z → D.Digit Pl z
def ReadStmt : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
  {V} (Lk : Ar.Lk V) {s : ℕ} (D : Rd S s), SubLaws Lk → D.Read Lk
def SharpStmt : Prop := ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
  {V} (Lk : Ar.Lk V) {s : ℕ} (D : Rd S s), SubLaws Lk → D.Sharp Lk

end HeightLimitLattices
