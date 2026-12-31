import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.LatticeDefs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr FiniteLengthSystem

section
variable {L : Type u} [RkLat L]
def Chn (c : ℕ → L) (n : ℕ) : Prop := Antitone c ∧ c 0 = ⊤ ∧ c n = ⊥
def jt (c : ℕ → L) (n : ℕ) (x y : L) : ℝ := ∑ b ∈ Finset.range n, (val (x ⊓ c b ⊔ y ⊓ c b ⊔ c (b + 1)) - val (c (b + 1)))
structure Grd (c : ℕ → L) (n : ℕ) where
  G : Type u
  [rk : RkLat G]
  e : LengthPreservingMonotoneMap L G
  joint : ∀ x y, val (e.f x ⊔ e.f y) = jt c n x y
attribute [instance] Grd.rk
open Classical in
def dG (c : ℕ → L) (n : ℕ) (x y : Fil L) : ℝ :=
  if h : Nonempty (Grd c n) then dist (h.some.e.fil x) (h.some.e.fil y) else 0
def chn (T : Fil L) (n b : ℕ) : L := if b = 0 then ⊤ else if b < 2 * n then T.step ((b : ℝ) - n) else ⊥
end
structure GrdLaws : Prop where
  ex : ∀ {L : Type} [RkLat L] (c : ℕ → L) n, Chn c n → Nonempty (Grd c n)
  chn : ∀ {L : Type} [RkLat L] (T : Fil L) n, 0 < n → Chn (chn T n) (2 * n)
  near : ∀ {L : Type} [RkLat L] (T x y : Fil L) (n : ℕ), 0 < n → dG (PeriodBoundGradedLattices.chn T n) (2 * n) x y ≤
    dist (x ⊞₂ T) (y ⊞₂ T) + 2 * (dist T (T.clip n) + √(mass L))
  flat : ∀ {L : Type} [RkLat L] (T x y : Fil L) (n : ℕ), 0 < n → Continuous (fun a => val (T.step a)) →
    (∀ a : ℝ≥0, dist (x ⊞₂ a • T) (y ⊞₂ a • T) = dist x y) → dG (PeriodBoundGradedLattices.chn T n) (2 * n) x y = dist x y
def JoinProperty : Prop := ∀ {L : Type u} {L' : Type v} [RkLat L] [RkLat L'] (x y : Fil L) (x' y' : Fil L'), mass L = mass L' →
  (∀ a, val (x.step a) = val (x'.step a)) → (∀ a, val (y.step a) = val (y'.step a)) →
  (∀ a b, val (x.step a ⊔ y.step b) ≤ val (x'.step a ⊔ y'.step b)) → dist x y ≤ dist x' y'

structure Sho (X : Type 1) [MetricSpace X] [Hadamard X] [HCone X] where
  Y : Type 1
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  f : X → Y
  lip : LipschitzWith 1 f
  nrm : ∀ x, nrm (f x) = nrm x
  smul : ∀ (c : ℝ≥0) x, f (c • x) = c • f x
attribute [instance] Sho.met Sho.had Sho.cone

structure Ext (R : Reg) : Type 1 where
  L : ℕ → Type
  [fld : ∀ j, Field (L j)]
  [nf : ∀ j, NumberField (L j)]
  μ : ℕ → Type
  [grp : ∀ j, Group (μ j)]
  [fin : ∀ j, Fintype (μ j)]
  [dec : ∀ j, DecidableEq (μ j)]
  deg : ∀ j, μ j → ℕ
  deg_lt : ∀ j q, deg j q < card (μ j)
  H : ℕ → ℝ
  H₁ : ℕ → ℝ
  ge : ∀ j, R.H₀ j ≤ H₁ j
  le : ∀ j, H₁ j ≤ H j
  sq : ∀ j, H₁ j ^ 2 ≤ H j
  small : ∃ C : ℝ, ∀ᶠ j in (R.U : Filter ℕ), Small (L j) (C * H₁ j) ∧
    Real.log (2 * card ((R.G j × (R.σ j × μ j)) × B (L j)) + 2) ≤ C * H₁ j
  Pm : ℕ → Finset Nat.Primes
  Pm_ne : ∀ j, (Pm j).Nonempty
  many : Tendsto (fun j => H₁ j / (Pm j).card) R.U (𝓝 0)
attribute [instance] Ext.fld Ext.nf Ext.grp Ext.fin Ext.dec
abbrev Ext.reg {R : Reg} (X : Ext R) : Reg :=
  { U := R.U, le := R.le, L := X.L, G := R.G, π := R.π, σ := fun j => R.σ j × X.μ j, H := X.H, H₀ := X.H₁
    H₀_ge := fun j => (R.H₀_ge j).trans (X.ge j), H₀_le := X.le, small := X.small, Pm := X.Pm, Pm_ne := X.Pm_ne
    many := X.many }
def Fine {T : Tower} (S : T.Sight) (n : ℕ → ℕ) (H₁ : ℕ → ℝ) : Prop :=
  ∀ j, (n j + H₁ j) * (H₁ j + Real.log (S.s.r j)) ≤ S.s.et j
def Deep {T : Tower} (S : T.Sight) : Prop := S.s.NormalizedTendsto (fun j => T.H j * card (T.G j × B (T.L j))) 0
def Tri {G : Type} (d : G → ℕ) (t t₀ : Matrix G G ℂ) : Prop :=
  ∀ a b, (d a < d b → t a b = 0) ∧ t₀ a b = if d a = d b then t a b else 0
def blk {G σ μ : Type} [Group G] [DecidableEq σ] [Fintype μ] [DecidableEq μ] (k : μ → G) : Matrix (G × σ × μ) (G × σ × μ) ℂ :=
  ∑ q, kr ℂ (k q) ((1 : Matrix σ σ ℂ) ⊗ₖ single q q 1)

structure Src (R : Reg) : Type 1 where
  X : Type
  [met : MetricSpace X]
  [had : Hadamard X]
  [cone : HCone X]
  K : Set X
  mv : (∀ j, R.G j) → (∀ j, Matrix (R.σ j) (R.σ j) ℤ) → X → X
  d : X → X → ℝ
  St : ∀ j, Set (R.G j)
  y : X
  k : ℕ → ∀ j, R.G j
  t : ℕ → ∀ j, Matrix (R.σ j) (R.σ j) ℤ
  nb : ℕ → ℕ
attribute [instance] Src.met Src.had Src.cone

open Tower Tower.Sight Reg in
structure Look {A : Arith} {R : Reg} {X : Ext R} (P : Src R) (W : LimitConeOverField A X.reg.tower) (io : P.X → W.X) (gr : W.X → W.X)
    (dW : W.X → W.X → ℝ) (S : X.reg.tower.Sight) where
  Y : Type 1
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  red : W.X → Y
  red_lip : LipschitzWith 1 red
  red_nrm : ∀ x, nrm (red x) = nrm x
  red_iso : Deep S → IsoOn W.K red
  φ : FamSys (∀ j, S.P j) P.K Y
  reduce_inclusion : ∀ x ∈ P.K, red (io x) = φ.fam fun _ => x
  act : S.Mat → Y → Y
  act_iso : ∀ t, Tame t → Iso (act t)
  act_mul : ∀ t t' t'', Tame t → Tame t' → (∀ᶠ j in (R.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) →
    ∀ y, act t'' y = act t (act t' y)
  off_red : ∀ t θ, Tame t → Tower.Inv θ → Off t (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, act t (red x) = red (W.op θ x)
  act_fam : ∀ (k : ∀ j, S.P j → R.G j) (t : ∀ j, (Matrix (R.σ j) (R.σ j) ℤ)ˣ) y,
    IsInvertibleOfBoundedSize (P := fun _ => Bool) (fun j b => if b then (t j).1 else (t j)⁻¹.1) → φ.In y →
    φ.In (fun p => P.mv (fun j => k j (p j)) (fun j => (t j).1) (y p)) ∧
    act (fun j p => kr ℂ (k j p) (intCastMatrix₂ ℂ (t j).1 ⊗ₖ (1 : Matrix (X.μ j) (X.μ j) ℂ))) (φ.fam y) =
      φ.fam fun p => P.mv (fun j => k j (p j)) (fun j => (t j).1) (y p)
  span : ∀ (n : ℕ) (k : ∀ j, (Fin n → ℤ) → R.G j) (t : ∀ j, (Fin n → ℤ) → Matrix (R.σ j) (R.σ j) ℤ) (ϱ ϱ' : ℕ → ℕ)
    (c : ∀ j, S.P j → (Fin n → ℤ) → Matrix (X.μ j) (X.μ j) ℂ) (θ : S.Mat) y, φ.In y →
    (∀ j a b, k j (a + b) = k j a * k j b ∧ t j (a + b) = t j a * t j b ∧ t j 0 = 1) →
    Tendsto (fun j => ((ϱ j : ℝ) + 1) / (ϱ' j + 1)) R.U (𝓝 0) →
    IsInvertibleOfBoundedSize (P := fun j => {a : Fin n → ℤ // ∀ i, |a i| ≤ ϱ' j}) (fun j a => t j a) →
    (∀ p (a : ℕ → Fin n → ℤ), (∀ j i, |a j i| ≤ ϱ' j) → P.mv (fun j => k j (a j)) (fun j => t j (a j)) (y p) = y p) → Tame θ →
    Off θ (fun j p => ∑ a ∈ Finset.Icc (fun _ => -(ϱ j : ℤ)) (fun _ => ϱ j), kr ℂ (k j a) (intCastMatrix₂ ℂ (t j a) ⊗ₖ c j p a)) →
    act θ (φ.fam y) = φ.fam y
  words : ∀ (c : ∀ j, S.P j → ℕ → Matrix (X.μ j) (X.μ j) ℂ) (θ : S.Mat), Tame θ →
    Off θ (fun j p => ∑ w ∈ Finset.range (P.nb j), kr ℂ (P.k w j) (intCastMatrix₂ ℂ (P.t w j) ⊗ₖ c j p w)) →
    act θ (φ.fam fun _ => P.y) = φ.fam fun _ => P.y
  block : ∀ (k : ∀ j, S.P j → X.μ j → R.G j), Tame (S := S) (fun j p => blk (k j p)) ∧ ∀ y ∈ P.K,
    (∀ (p : ∀ j, S.P j) (q : ∀ j, X.μ j), P.mv (fun j => k j (p j) (q j)) 1 y = y) →
    act (fun j p => blk (k j p)) (φ.fam fun _ => y) = φ.fam fun _ => y
  grade : Deep S → ∀ θ θ₀ : S.Mat, Tame θ → Tame θ₀ → (∀ j p, Tri (fun a => X.deg j a.2.2) (θ j p) (θ₀ j p)) →
    ∀ x ∈ W.K, ∀ y ∈ P.K, dist (act θ₀ (red (gr x))) (φ.fam fun _ => y) ≤ dist (act θ (red x)) (φ.fam fun _ => y)
  g : Sho Y
  g_red : Deep S → ∀ x ∈ W.K, ∀ y ∈ W.K, dist (g.f (red x)) (g.f (red y)) = dW x y
  g_eq : ∀ y z, φ.In y → φ.In z → (∀ p, P.d (y p) (z p) = 0) → g.f (φ.fam y) = g.f (φ.fam z)
  g_iso : ∀ y z, φ.In y → φ.In z → (∀ p, P.d (y p) (z p) = dist (y p) (z p)) →
    dist (g.f (φ.fam y)) (g.f (φ.fam z)) = dist (φ.fam y) (φ.fam z)
  g_act : ∀ (k : ∀ j, S.P j → R.G j) (t : ∀ j, (Matrix (R.σ j) (R.σ j) ℂ)ˣ) (C : ℝ), (∀ᶠ j in (R.U : Filter ℕ),
    (∀ p, k j p ∈ P.St j) ∧ ∀ a b, ‖(t j).1 a b‖ ≤ Real.exp (C * X.H₁ j) ∧ ‖(t j)⁻¹.1 a b‖ ≤ Real.exp (C * X.H₁ j)) →
    ∀ θ, θ = (fun j p => kr ℂ (k j p) ((t j).1 ⊗ₖ (1 : Matrix (X.μ j) (X.μ j) ℂ))) →
    ∀ x y, dist (g.f (act θ x)) (g.f (act θ y)) = dist (g.f x) (g.f y)
attribute [instance] Look.met Look.had Look.cone

structure Upper (A : Arith) {R : Reg} (X : Ext R) (P : Src R) (n : ℕ → ℕ) where
  W : LimitConeOverField A X.reg.tower
  io : P.X → W.X
  gr : W.X → W.X
  dW : W.X → W.X → ℝ
  inclusion_isoOn : IsoOn P.K io
  io_mem : ∀ x ∈ P.K, io x ∈ W.K
  gr_mem : ∀ x ∈ W.K, gr x ∈ W.K
  look : ∀ S : X.reg.tower.Sight, Fine S n X.H₁ → Nonempty (Look P W io gr dW S)

structure GradedDistanceAtPrimes {A : Arith} {R : Reg} {Z : Zero A R} (B : Bar Z) (x : ℕ → LeveledPartitionParty Name) (n : ℕ → ℕ) (dZ : Z.X → Z.X → ℝ)
    (dB : B.Y → B.Y → ℝ) : Prop where
  bar : ∀ y ∈ Z.K, ∀ z ∈ Z.K, dB (B.φ.fam fun _ => y) (B.φ.fam fun _ => z) = dZ y z
  act : ∀ t, Reg.UnB t → ∀ y z, dB (B.act 1 t y) (B.act 1 t z) = dB y z
  par : ∀ z z' c, Reg.Tight z → Reg.Tight z' → Tendsto (fun i : R.PrimePointIndex =>
    dG (chn ((A.res i.2.1).F (x i.1)) (n i.1)) (2 * n i.1) (z i) (z' i)) R.most (𝓝 c) → dB (B.par z) (B.par z') = c
def Few (R : Reg) (x : ℕ → LeveledPartitionParty Name) (n : ℕ → ℕ) : Prop :=
  (∀ j, (x j).Plus ∧ 0 < n j) ∧ Tendsto (fun j => n j * R.H₀ j / (R.Pm j).card) R.U (𝓝 0)
abbrev src {A : Arith} {R : Reg} (Z : Zero A R) (x : ℕ → LeveledPartitionParty Name) (d : Z.X → Z.X → ℝ) (y : Z.X) (k : ℕ → ∀ j, R.G j)
    (t : ℕ → ∀ j, Matrix (R.σ j) (R.σ j) ℤ) (nb : ℕ → ℕ) : Src R :=
  { X := Z.X, K := Z.K, mv := fun k t => Z.mv (fun j => R.π j (k j)⁻¹) fun j => intCastMatrix₂ ℚ (t j), d := d
    St := fun j => {g | A.mv (R.π j g) (A.F (x j)) = A.F (x j)}, y := y, k := k, t := t, nb := nb }
def Over {A : Arith} {R : Reg} (Z : Zero A R) (x : ℕ → LeveledPartitionParty Name) (n : ℕ → ℕ) (d : Z.X → Z.X → ℝ) : Prop :=
  ∀ y ∈ Z.K, ∀ (k : ℕ → ∀ j, R.G j) (t : ℕ → ∀ j, Matrix (R.σ j) (R.σ j) ℤ), (∀ w j, IsUnit (t w j)) →
    (∀ w, Z.mv (fun j => R.π j (k w j)⁻¹) (fun j => intCastMatrix₂ ℚ (t w j)) y = y) →
    ∃ nb : ℕ → ℕ, Tendsto nb R.U atTop ∧ ∀ X : Ext R, Nonempty (Upper A X (src Z x d y k t nb) n)
def GroundStatement : Prop := ∀ (A : Arith), Degree A → ∀ (R : Reg) x n, Few R x n →
  ∃ (Z : Zero A R) (B : Bar Z) (dZ : _) (dB : _), GradedDistanceAtPrimes B x n dZ dB ∧ Over Z x n dZ

def IsD {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R) (x : ℕ → LeveledPartitionParty Name) (n : ℕ → ℕ) (d : Fil Z.N → Fil Z.N → ℝ) : Prop :=
  ∀ y z, Fil.UniformlySquareIntegrable R.U y → Fil.UniformlySquareIntegrable R.U z → Tendsto (fun j => dG (fun b => (Z.ds j).f fun _ => chn (A.F (x j)) (n j) b) (2 * n j)
    (y j) (z j)) R.U (𝓝 (d (Z.U.lim y) (Z.U.lim z)))
def BarGoal : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R) x n, Few R x n →
  ∃ (B : Bar Z.zero) (dZ : _) (dB : _), IsD Z x n dZ ∧ GradedDistanceAtPrimes B x n dZ dB
def OverGoal : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R) x n d, Few R x n → IsD Z x n d → Over Z.zero x n d
def Mid (T : Tower) (H₁ : ℕ → ℝ) : Prop := (∀ j, 1 ≤ H₁ j ∧ H₁ j ^ 2 ≤ T.H j) ∧ ∃ C : ℝ, ∀ᶠ j in (T.U : Filter ℕ),
  Small (T.L j) (C * H₁ j) ∧ Real.log (2 * card (T.G j × B (T.L j)) + 2) ≤ C * H₁ j
abbrev pf {A : Arith} {dg : Degree A} {T : Tower} {W : LatW dg T} {S : T.Sight} (V : LatV W S)
    (z : ∀ j, S.P j → A.M.Sub (T.G j)) : V.Λ.W := V.Λ.cls fun j => Obj.plain (fam (z j))
open Classical Tower.Sight in
def GradeGoal : Prop := ∀ {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T) (H₁ : ℕ → ℝ) (d : ∀ j, T.G j → ℕ), Mid T H₁ →
  (∀ j a, d j a < card (T.G j)) → ∃ gr : LengthPreservingMonotoneMap W.N W.N, (∀ x ∈ W.K, gr.f x ∈ W.K) ∧ ∀ (S : T.Sight) (V : LatV W S) (θ θ₀ : S.Mat)
    (z : ∀ j, S.P j → A.M.Sub (T.G j)), Deep S → Tame θ → Tame θ₀ → (∀ j p, Tri (d j) (θ j p) (θ₀ j p)) →
    (∀ᶠ j in (T.U : Filter ℕ), ∀ p, A.Word (z j p) ∧ ∀ i, (z j p).map (diagonal fun a => if d j a = i then (1 : ℚ) else 0) ≤ z j p) →
    ∀ x ∈ W.K, val (V.act θ₀ (V.red (gr.f x)) ⊔ pf V z) ≤ val (V.act θ (V.red x) ⊔ pf V z)
open Classical Tower.Sight in
def PlaceGoal : Prop := ∀ {A : Arith} {dg : Degree A} {T : Tower} {W : LatW dg T} {S : T.Sight} (V : LatV W S) (H₁ : ℕ → ℝ)
  (n : ℕ → ℕ) (c : ∀ j, ℕ → A.M.Sub (T.G j)) (C₀ : ℝ), Mid T H₁ → Fine S n H₁ → (∀ j, Chn (c j) (2 * n j) ∧
    ∀ b, A.Word (c j b) ∧ -dg.deg (c j b) ≤ C₀ * card (T.G j)) → ∃ (G : Type 1) (_ : RkLat G) (g : LengthPreservingMonotoneMap V.Λ.W G),
  (Deep S → ∀ (c' : ∀ j, ℕ → W.Tj j) (x y : ∀ j, W.Tj j) (C : ℝ), (∀ j b, W.e j (c' j b) = ext (T.L j) (c j b)) →
    (∀ᶠ j in (T.U : Filter ℕ), ∀ u ∈ ({x j, y j} : Set _), A.Word (W.e j u) ∧
      HeightForForm dg (W.e j u) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ C * (T.H j * card (T.G j × B (T.L j)))) →
    Tendsto (fun j => jt (c' j) (2 * n j) (x j) (y j)) T.U (𝓝 (val (g.f (V.red (W.U.cls x)) ⊔ g.f (V.red (W.U.cls y)))))) ∧
  (∀ (x y : ∀ j, S.P j → A.M.Sub (T.G j)) (C : ℝ), (∀ᶠ j in (T.U : Filter ℕ), ∀ p, ∀ u ∈ ({x j p, y j p} : Set _),
      A.Word u ∧ -dg.deg u ≤ C * (H₁ j * card (T.G j))) →
    Tendsto (fun j => (∑ p, jt (c j) (2 * n j) (x j p) (y j p)) / (card (S.P j) * card (T.G j))) T.U
      (𝓝 (val (g.f (pf V x) ⊔ g.f (pf V y))))) ∧
  ∀ (t : S.Mat) (C : ℝ) (N : ℕ → Type) [∀ j, Fintype (N j)] (u : ∀ j, S.P j → N j → Matrix (T.G j) (T.G j) ℚ)
    (a : ∀ j, S.P j → N j → ℂ), (∀ᶠ j in (T.U : Filter ℕ), ∀ p, CBdOn (C * H₁ j) (t j p) 0 ∧
      (∃ t', t' * t j p = 1 ∧ CBdOn (C * H₁ j) t' 0) ∧ t j p = ∑ i, a j p i • (u j p i).map (fun q => (q : ℂ)) ∧
      ∀ i b, (c j b).map (u j p i) ≤ c j b) → ∀ x y, val (g.f (V.act t x) ⊔ g.f (V.act t y)) = val (g.f x ⊔ g.f y)

end PeriodBoundGradedLattices
