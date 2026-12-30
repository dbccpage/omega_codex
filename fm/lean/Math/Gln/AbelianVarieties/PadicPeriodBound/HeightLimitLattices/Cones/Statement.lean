import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitConeStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]
def Iso (f : X → Y) : Prop := Isometry f ∧ (∀ (c : ℝ≥0) x, f (c • x) = c • f x) ∧ ∀ x y, f (x ⊞₂ y) = f x ⊞₂ f y
def IsClosedUnderAddSmul (K : Set X) : Prop := (0 : X) ∈ K ∧ (∀ (c : ℝ≥0), ∀ x ∈ K, c • x ∈ K) ∧ ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
def IsoOn (K : Set X) (f : X → Y) : Prop := (∀ (c : ℝ≥0), ∀ x ∈ K, f (c • x) = c • f x) ∧
  ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y ∧ f (x ⊞₂ y) = f x ⊞₂ f y
structure FamSys (Sel : Type) (K : Set X) (Y : Type v) [MetricSpace Y] [Hadamard Y] [HCone Y] where
  In : (Sel → X) → Prop
  fam : (Sel → X) → Y
  const : ∀ x ∈ K, In fun _ => x
  mem : ∀ y, In y → ∀ p, y p ∈ K
  box : ∀ y z, In y → In z → In (fun p => y p ⊞₂ z p) ∧ fam (fun p => y p ⊞₂ z p) = fam y ⊞₂ fam z
  smul : ∀ (c : ℝ≥0) y, In y → In (fun p => c • y p) ∧ fam (fun p => c • y p) = c • fam y
  dist_le : ∀ y z c, In y → In z → (∀ p, dist (y p) (z p) ≤ c) → dist (fam y) (fam z) ≤ c
  le_dist : ∀ y z c, In y → In z → (∀ p, c ≤ dist (y p) (z p)) → c ≤ dist (fam y) (fam z)
  ip_eq : ∀ y z c, In y → In z → (∀ p, ip (y p) (z p) = c) → ip (fam y) (fam z) = c
end

structure Reg : Type 1 where
  U : Ultrafilter ℕ
  le : (U : Filter ℕ) ≤ atTop
  L : ℕ → Type
  [fld : ∀ j, Field (L j)]
  [nf : ∀ j, NumberField (L j)]
  G : ℕ → Type
  [grp : ∀ j, Group (G j)]
  [fin : ∀ j, Fintype (G j)]
  π : ∀ j, G j →* GG Name
  σ : ℕ → Type
  [groupSigma : ∀ j, Group (σ j)]
  [sfin : ∀ j, Fintype (σ j)]
  [sdec : ∀ j, DecidableEq (σ j)]
  H : ℕ → ℝ
  H₀ : ℕ → ℝ
  H₀_ge : ∀ j, 1 ≤ H₀ j
  H₀_le : ∀ j, H₀ j ≤ H j
  small : ∃ C : ℝ, ∀ᶠ j in (U : Filter ℕ), Small (L j) (C * H₀ j) ∧
    Real.log (2 * card ((G j × σ j) × B (L j)) + 2) ≤ C * H₀ j
  Pm : ℕ → Finset Nat.Primes
  Pm_ne : ∀ j, (Pm j).Nonempty
  many : Tendsto (fun j => H₀ j / (Pm j).card) U (𝓝 0)
attribute [instance] Reg.fld Reg.nf Reg.grp Reg.fin Reg.groupSigma Reg.sfin Reg.sdec

theorem Small.mono {L : Type} [Field L] [NumberField L] {a b : ℝ} (l : a ≤ b) : Small L a → Small L b
  | ⟨ω, h, k⟩ => ⟨ω, h, fun x σ => (k x σ).trans (Real.exp_le_exp.2 l)⟩

namespace Reg
variable (R : Reg)
abbrev tower : Tower where
  U := R.U
  le := R.le
  L := R.L
  G j := R.G j × R.σ j
  π j := (R.π j).comp (MonoidHom.fst _ _)
  H := R.H
  H_ge j := (R.H₀_ge j).trans (R.H₀_le j)
  small := let ⟨C, h⟩ := R.small
    ⟨|C|, h.mono fun j a =>
      have l : C * R.H₀ j ≤ |C| * R.H j := mul_le_mul (le_abs_self C) (R.H₀_le j) (zero_le_one.trans (R.H₀_ge j)) (abs_nonneg C)
      ⟨a.1.mono l, a.2.trans l⟩⟩
abbrev PrimePointIndex := Σ j, R.Pm j × R.σ j
open Classical in
def most : Filter R.PrimePointIndex := Filter.generate {s | Tendsto (fun j =>
  ((Finset.univ.filter fun i : R.Pm j × R.σ j => (⟨j, i⟩ : R.PrimePointIndex) ∉ s).card : ℝ) / card (R.Pm j × R.σ j)) R.U (𝓝 0)}
variable {R}
def IsInvertibleOfBoundedSize {P : ℕ → Type} (t : ∀ j, P j → Matrix (R.σ j) (R.σ j) ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in (R.U : Filter ℕ), ∀ p, (t j p).det ≠ 0 ∧ ∀ a b, |(t j p a b : ℝ)| ≤ Real.exp (C * R.H₀ j)
def RationalMatrixSequenceCondition (t : ∀ j, Matrix (R.σ j) (R.σ j) ℚ) : Prop := ∀ᶠ j in (R.U : Filter ℕ), IsUnit (t j)
def Par {A : Arith} (z : ∀ j, R.σ j → A.M.F) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in (R.U : Filter ℕ), ∀ a, IsPar A (z j a) ∧ nrm (z j a) ≤ C
abbrev FamilyAtPrimes (R : Reg) (A : Arith) := ∀ i : R.PrimePointIndex, (A.res i.2.1).M.F
abbrev OperatorFamilyAtPrimes (R : Reg) := ∀ j (P : R.Pm j), Matrix (R.σ j) (R.σ j) (Kbar P)
def UnB (t : R.OperatorFamilyAtPrimes) : Prop := ∀ᶠ j in (R.U : Filter ℕ), ∀ P, IsUnit (t j P)
def Tight {A : Arith} (z : R.FamilyAtPrimes A) : Prop := ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in R.most, dist (z i) ((z i).clip a) ≤ ε
end Reg

open Reg in
structure Zero (A : Arith) (R : Reg) where
  X : Type
  [met : MetricSpace X]
  [had : Hadamard X]
  [cone : HCone X]
  K : Set X
  closed : IsClosed K
  cn : IsClosedUnderAddSmul K
  par : (∀ j, R.σ j → A.M.F) → X
  par_mem : ∀ z, Par z → par z ∈ K
  mv : (ℕ → GG Name) → (∀ j, Matrix (R.σ j) (R.σ j) ℚ) → X → X
  mv_iso : ∀ g t, RationalMatrixSequenceCondition t → Iso (mv g t)
  mv_one : ∀ g t, (∀ᶠ j in (R.U : Filter ℕ), g j = 1 ∧ t j = 1) → ∀ x, mv g t x = x
  mv_mul : ∀ g g' t t', RationalMatrixSequenceCondition t → RationalMatrixSequenceCondition t' → ∀ x, mv (g * g') (t * t') x = mv g t (mv g' t' x)
  mv_mem : ∀ g (t : ∀ j, Matrix (R.σ j) (R.σ j) ℤ), IsInvertibleOfBoundedSize (P := fun _ => Unit) (fun j _ => t j) →
    ∀ x, mv g (fun j => intCastMatrix₂ ℚ (t j)) x ∈ K ↔ x ∈ K
attribute [instance] Zero.met Zero.had Zero.cone

open Reg in
structure Bar {A : Arith} {R : Reg} (Z : Zero A R) where
  Y : Type
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  φ : FamSys (∀ j, R.Pm j) Z.K Y
  act : (∀ j, R.Pm j → GG Name) → R.OperatorFamilyAtPrimes → Y → Y
  act_iso : ∀ g t, UnB t → Iso (act g t)
  act_one : ∀ g t, (∀ᶠ j in (R.U : Filter ℕ), g j = 1 ∧ t j = 1) → ∀ x, act g t x = x
  act_mul : ∀ g g' t t', UnB t → UnB t' → ∀ x, act (g * g') (t * t') x = act g t (act g' t' x)
  act_fam : ∀ g (t : ∀ j, R.Pm j → Matrix (R.σ j) (R.σ j) ℤ), UnB (fun j P => intCastMatrix₂ _ (t j P)) → ∀ x ∈ Z.K, ∀ x' ∈ Z.K,
    (∀ p : ∀ j, R.Pm j, Z.mv (fun j => g j (p j)) (fun j => intCastMatrix₂ ℚ (t j (p j))) x = x') →
    act g (fun j P => intCastMatrix₂ _ (t j P)) (φ.fam fun _ => x) = φ.fam fun _ => x'
  par : R.FamilyAtPrimes A → Y
  par_red : ∀ z, Par z → φ.fam (fun _ => Z.par z) = par fun i => A.reduceFiltration i.2.1 (z i.1 i.2.2)
  par_box : ∀ z z', Tight z → Tight z' → Tight (fun i => z i ⊞₂ z' i) ∧ par (fun i => z i ⊞₂ z' i) = par z ⊞₂ par z'
  par_smul : ∀ (c : ℝ≥0) z, Tight z → Tight (fun i => c • z i) ∧ par (fun i => c • z i) = c • par z
  par_dist : ∀ z z' c, Tight z → Tight z' → Tendsto (fun i => dist (z i) (z' i)) R.most (𝓝 c) → dist (par z) (par z') = c
  inner_partitionPoint_of_tight : ∀ z z' c, Tight z → Tight z' → Tendsto (fun i => ip (z i) (z' i)) R.most (𝓝 c) → ip (par z) (par z') = c
  partition_rename : ∀ g z, Tight z → act g 1 (par z) = par fun i => (A.res i.2.1).mv (g i.1 i.2.1) (z i)
  par_near : ∀ t z z', UnB t → Tight z → Tight z' → (∀ ε > 0, ∀ᶠ j in (R.U : Filter ℕ), ∀ (P : R.Pm j) (a : ℝ),
    ValLat.d1 ((HarderNarasimhan.directSumSub fun s => (z ⟨j, P, s⟩).step a).map (t j P) : (A.res P).M.Sub (R.σ j))
      (HarderNarasimhan.directSumSub fun s => (z' ⟨j, P, s⟩).step a) ≤ ε * card (R.σ j)) → act 1 t (par z) = par z'
attribute [instance] Bar.met Bar.had Bar.cone

def kr (S : Type) [CommRing S] {G σ : Type} [Group G] (k : G) (t : Matrix σ σ S) : Matrix (G × σ) (G × σ) S :=
  rightTranslationMatrix₂ S k⁻¹ ⊗ₖ t

open Tower Tower.Sight Reg in
structure Look {A : Arith} {R : Reg} (W : LimitConeOverField A R.tower) (S : R.tower.Sight) {X₀ : Type} [MetricSpace X₀]
    [Hadamard X₀] [HCone X₀] (K₀ : Set X₀) (io : X₀ → W.X)
    (mv : (∀ j, R.G j) → (∀ j, Matrix (R.σ j) (R.σ j) ℤ) → X₀ → X₀) where
  Y : Type 1
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  red : W.X → Y
  red_lip : LipschitzWith 1 red
  red_nrm : ∀ x, nrm (red x) = nrm x
  red_iso : S.s.NormalizedTendsto (fun j => R.H j * card ((R.G j × R.σ j) × B (R.L j))) 0 → IsoOn W.K red
  φ : FamSys (∀ j, S.P j) K₀ Y
  reduce_inclusion : ∀ x ∈ K₀, red (io x) = φ.fam fun _ => x
  act : S.Mat → Y → Y
  act_iso : ∀ t, Tame t → Iso (act t)
  act_mul : ∀ t t' t'', Tame t → Tame t' → (∀ᶠ j in (R.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) →
    ∀ y, act t'' y = act t (act t' y)
  off_red : ∀ t θ, Tame t → Tower.Inv θ → Off t (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, act t (red x) = red (W.op θ x)
  act_fam : ∀ (k : ∀ j, S.P j → R.G j) (t : ∀ j, (Matrix (R.σ j) (R.σ j) ℤ)ˣ) y,
    IsInvertibleOfBoundedSize (P := fun _ => Bool) (fun j b => if b then (t j).1 else (t j)⁻¹.1) → φ.In y →
    φ.In (fun p => mv (fun j => k j (p j)) (fun j => (t j).1) (y p)) ∧
    act (fun j p => kr ℂ (k j p) (intCastMatrix₂ ℂ (t j).1)) (φ.fam y) = φ.fam fun p => mv (fun j => k j (p j)) (fun j => (t j).1) (y p)
  span : ∀ (n : ℕ) (k : ∀ j, (Fin n → ℤ) → R.G j) (t : ∀ j, (Fin n → ℤ) → Matrix (R.σ j) (R.σ j) ℤ) (ϱ ϱ' : ℕ → ℕ)
    (c : ∀ j, S.P j → (Fin n → ℤ) → ℂ) (θ : S.Mat) y, φ.In y →
    (∀ j a b, k j (a + b) = k j a * k j b ∧ t j (a + b) = t j a * t j b ∧ t j 0 = 1) →
    Tendsto (fun j => ((ϱ j : ℝ) + 1) / (ϱ' j + 1)) R.U (𝓝 0) →
    IsInvertibleOfBoundedSize (P := fun j => {a : Fin n → ℤ // ∀ i, |a i| ≤ ϱ' j}) (fun j a => t j a) →
    (∀ p (a : ℕ → Fin n → ℤ), (∀ j i, |a j i| ≤ ϱ' j) → mv (fun j => k j (a j)) (fun j => t j (a j)) (y p) = y p) → Tame θ →
    Off θ (fun j p => ∑ a ∈ Finset.Icc (fun _ => -(ϱ j : ℤ)) (fun _ => ϱ j), c j p a • kr ℂ (k j a) (intCastMatrix₂ ℂ (t j a))) →
    act θ (φ.fam y) = φ.fam y
attribute [instance] Look.met Look.had Look.cone

def GroundStatement : Prop := ∀ (A : Arith), Degree A → ∀ R : Reg, ∃ (Z : Zero A R) (_ : Bar Z) (W : LimitConeOverField A R.tower)
  (io : Z.X → W.X), IsoOn Z.K io ∧ (∀ x ∈ Z.K, io x ∈ W.K) ∧ ∀ S : R.tower.Sight, (∀ j, R.H₀ j ≤ S.s.et j) →
    Nonempty (Look W S Z.K io fun k t => Z.mv (fun j => R.π j (k j)⁻¹) fun j => intCastMatrix₂ ℚ (t j))

end HeightLimitLattices
