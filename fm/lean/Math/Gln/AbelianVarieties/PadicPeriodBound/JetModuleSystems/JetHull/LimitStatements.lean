import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements

open Filter Topology Matrix Fintype
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory PeriodBoundConeSystems Classical
open PeriodBoundJetGap (Fld)

variable {A : Arith} {w : ℕ} {b : Base}
def sc (t : ℝ) : ℝ≥0 := (NNReal.sqrt t.toNNReal)⁻¹
def Hat (t : ℝ) {σ : Type} [Fintype σ] {m : ℕ} [NeZero m] (E : σ → NameSampleSpace → ZMod m) (V : σ → NameSampleSpace → ℤ) : Prop :=
  JetTheory.Unif (fun ω α => E α ω) ∧ ∀ α, Loc (V α) ∧ pr (fun ω => E α ω ≠ JetTheory.rs m (V α) ω) ≤ t⁻¹ ^ 4
def zs (𝒮 : PrimeJetSystems A w) (q : Nat.Primes) (t a T : ℝ) {σ : Type} [Fintype σ] (d : σ → ℕ) (E : σ → NameSampleSpace → ZMod (q.1 ^ w)) : (A.res q).M.F :=
  if h : 7 ≤ q.1 then sc t • zt (𝒮 q h).1 a T d E else 0
def zh (𝒮 : PrimeJetSystems A w) (q : Nat.Primes) (t a T : ℝ) (j : ℕ) (V : NameSampleSpace → ℤ) : (A.res q).M.F :=
  if h : ∃ E : Unit → NameSampleSpace → ZMod (q.1 ^ w), Hat t E fun _ => V then zs 𝒮 q t a T (fun _ => j) h.choose else 0
def Adm (t : ℝ) (β : ℕ) (V : NameSampleSpace → ℤ) : Prop := Loc V ∧ ∀ S : Set ℤ, pr (fun ω => iv (coord β 0) ω ∈ S) - pr (fun ω => V ω ∈ S) ≤ t⁻¹ ^ 5
def IsLogPrimeScale (b : Base) (q : ℕ → Nat.Primes) (t : ℕ → ℝ) : Prop := Tendsto t b.U atTop ∧ ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), 7 ≤ (q j).1 ∧ Real.log (q j).1 ≤ C * t j
def AtomSumsOnJointHats : Prop := ∀ {A : Arith} {w : ℕ} (𝒮 : PrimeJetSystems A w) (b : Base) (q : ℕ → Nat.Primes) (t : ℕ → ℝ) (σ : Type) [Fintype σ] (d : σ → ℕ), IsLogPrimeScale b q t →
  (∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ a T E, JetTheory.Unif (fun ω α => E α ω) → nrm (zs 𝒮 (q j) (t j) a T d E) ≤ C ∧
    ∀ r : ℝ≥0, r * dist (zs 𝒮 (q j) (t j) a T d E) ((zs 𝒮 (q j) (t j) a T d E).clip r) ≤ C) ∧
  ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ a T E V, Hat (t j) E V →
    dist (finsetBoxSum Finset.univ fun α => zh 𝒮 (q j) (t j) a T (d α) (V α)) (zs 𝒮 (q j) (t j) a T d E) ≤ ε
structure IndexedModules (k : ℕ → Type) [∀ j, Field (k j)] (τ : ℕ → Type) (i : ℕ → ℕ) (ι : ExponentialSizeIndexSets b) where
  w : ∀ j, ι.ι j → τ j → ℤ
  φ : ∀ j, MvPolynomial (τ j) ℤ →+* Matrix (ι.ι j) (ι.ι j) (k j)
  blk : ∀ᶠ j in (b.U : Filter ℕ), (∀ v x y, φ j (.X v) x y ≠ 0 → ∀ u, (w j x u : k j) = w j y u) ∧
    ∀ v, (φ j (.X v) - diagonal fun x => (w j x v : k j)) ^ i j = 0
def TwI {k : ℕ → Type} [∀ j, Field (k j)] {τ : ℕ → Type} {i : ℕ → ℕ} {ι κ : ExponentialSizeIndexSets b} (m : IndexedModules k τ i ι) (m' : IndexedModules k τ i κ) (θ : Mat k κ ι) (ν : ℕ → ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∃ U : Submodule (k j) (ι.ι j → k j), (1 - η) * card (ι.ι j) ≤ Module.finrank (k j) U ∧
    ∀ P : MvPolynomial (τ j) ℤ, (∀ v, P.degreeOf v ≤ ν j) → ∀ u ∈ U, θ j *ᵥ m.φ j P *ᵥ u = m'.φ j P *ᵥ θ j *ᵥ u
def CvSys (𝒮 : PrimeJetSystems A w) (C : ℕ) {q : ℕ → Nat.Primes} {k : ℕ → Type} [∀ j, Field (k j)] (S : Sys (fun j => A.res (q j)) b k) : Prop :=
  ∀ (t a T : ℕ → ℝ) (τ : ℕ → Type) [∀ j, Fintype (τ j)] (𝓜 : ∀ j, Finset (τ j → ℕ)) (D ν i : ℕ → ℕ) (n c : ℕ) (G : ∀ j, NameSampleSpace → 𝓜 j → ZMod ((q j).1 ^ w)) (ι κ : ExponentialSizeIndexSets b)
    (m : IndexedModules k τ i ι) (m' : IndexedModules k τ i κ) (θ : Mat k κ ι) (z : ∀ j, (τ j → ℤ) → (A.res (q j)).M.F), IsLogPrimeScale b q t → n ≤ w →
    (∀ᶠ j in (b.U : Filter ℕ), card (τ j) ≤ t j ∧ (card (τ j) + 1) ^ (n - 1) ≤ c ∧ t j ^ C ≤ a j ∧ IsLowerSet (𝓜 j : Set (τ j → ℕ)) ∧ (∀ x ∈ 𝓜 j, ∀ v, x v ≤ D j) ∧ D j * T j * t j ^ C ≤ ν j ∧ ν j < (q j).1 ∧
      i j * t j ^ C ≤ a j ∧ JetTheory.Unif (G j)) → IsQuasiIsomorphism₂ θ → TwI m m' θ ν →
    (∀ j s, z j s = zs 𝒮 (q j) (t j) (a j) (T j) (fun α : 𝓜 j => n - ∑ v, α.1 v) fun α ω => tay (G j ω) s α) →
    Tight _ (ι := ι) (fun j x => z j (m.w j x)) ∧ S.op θ (S.par fun j x => z j (m.w j x)) = S.par fun j x => z j (m'.w j x)
def JetWindowLimitStatement : Prop := ∀ w, ∃ C, ∀ {A : Arith} (𝒮 : PrimeJetSystems A w) (b : Base) (q : ℕ → Nat.Primes) (k : ℕ → Type) [∀ j, Field (k j)]
  (rp : ∀ j, FieldMatrixRepresentation (Kbar (q j)) (k j)) (L : StableSubobjectLattices (fun j => A.res (q j)) rp b) (h : L.Laws), CvSys 𝒮 C (L.sys h)

variable {F : Fld}
abbrev IndexedVariables (ι : ExponentialSizeIndexSets b) := ∀ j, ι.ι j → NameSampleSpace → ℤ
def AdmI (t : ℕ → ℝ) (β : ℕ → ℕ) {ι : ExponentialSizeIndexSets b} (V : IndexedVariables ι) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ x, Adm (t j) (β j) (V j x)
def mo (b : Base) (F : Fld) (H : ℕ → ℝ) (𝒬 : ℕ → Finset Nat.Primes) : Filter (Win F) := Most b F H ⊓ 𝓟 {v | ∀ᶠ j in (b.U : Filter ℕ), (v j).p ∈ 𝒬 j}
def Shows (W : GlobalLocalConeSystem A b F) (𝒮 : PrimeJetSystems A w) (l : Filter (Win F)) (t a T : ℕ → ℝ) (n : ℕ) (β : ℕ → ℕ) (y : ℕ → (NameSampleSpace → ℤ) → A.M.F) : Prop :=
  ∀ᶠ v in l, ∀ (ι : ExponentialSizeIndexSets b) (V : IndexedVariables ι), AdmI t β V → W.red v (W.S.par fun j x => y j (V j x)) = (W.Z v).par fun j x => zh 𝒮 (v j).p (t j) (a j) (T j) n (V j x)
structure AtomData (W : GlobalLocalConeSystem A b F) (H t : ℕ → ℝ) (β : ℕ → ℕ) where
  y : ℕ → (NameSampleSpace → ℤ) → A.M.F
  tight : ∀ (ι : ExponentialSizeIndexSets b) (V : IndexedVariables ι), Tight (fun _ => A.toLeveledPartitionPartyModel) fun j x => y j (V j x)
  mean : ∀ j V, (y j V).mean = 0
  word : ∀ j V, (Set.range (y j V).step).Finite ∧ ∀ I I' : Finset Name, DependsOn V (I : Set Name) → Disjoint I I' →
    ∃ (g : Ren) (J : Finset Name), variableMap₂ g V = V ∧ Disjoint J I' ∧ ∀ c, PeriodBoundJetGap.Gap.WOn J ((g • y j V).step c)
  mem : ∀ (ι : ExponentialSizeIndexSets b) (V : IndexedVariables ι), W.S.par (fun j x => y j (V j x)) ∈ W.K H ι
  ren : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ (g : Ren) V V', Adm (t j) (β j) V → Loc V' → pr (fun ω => variableMap₂ g V ω ≠ V' ω) ≤ (t j)⁻¹ ^ 5 →
    Adm (t j) (β j) V' → dist (g • y j V) (y j V') ≤ ε
def IsLiftScale (b : Base) (e : ℕ → ℝ) (X : ℕ → ℕ) (𝒬 : ℕ → Finset Nat.Primes) (h H H' : ℕ → ℝ) : Prop := Tendsto X b.U atTop ∧ Bud b H ∧
  ∀ᶠ j in (b.U : Filter ℕ), PrimesInRange (X j) (2 * X j) (𝒬 j) ∧ h j * X j ^ (2 * e (X j)) ≤ min (X j) (𝒬 j).card ∧ h j * X j ^ e (X j) ≤ H j ∧
    (𝒬 j).card * Real.log (X j) ≤ H' j * Real.log (Real.log (X j))
def AtomStatement : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w), ∃ C : ℕ, ∀ c : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
  ∀ (b : Base) (F : Fld) (W : BoundedHeightWordSystem dg b F) (h : W.Laws) (v : W.Win) (Q β : ℕ → ℕ) (𝒬 : ℕ → Finset Nat.Primes) (t a T H H' : ℕ → ℝ) (n : ℕ), n ≤ w →
    IsLiftScale b e Q 𝒬 (fun j => T j * Real.log (β j)) H H' →
    (∀ᶠ j in (b.U : Filter ℕ), t j = Real.log (Q j) ∧ t j ^ C ≤ a j ∧ a j ≤ t j ^ c ∧ a j ≤ T j ∧ Q j ^ (4 * w + 4) ≤ β j) →
    ∃ x : AtomData (W.globalLocalSystemOfLaws h v) H t β, Shows (W.globalLocalSystemOfLaws h v) 𝒮 (mo b F H' 𝒬) t a T n β x.y
def RegisterStatement : Prop := ∀ {A : Arith} (dg : Degree A) (w : ℕ) (𝒮 : PrimeJetSystems A w) (𝒮₁ : PrimeJetSystems A 1), ∃ C : ℕ, ∀ c : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
  ∀ (b : Base) (F : Fld) (W : BoundedHeightWordSystem dg b F) (h : W.Laws) (v : W.Win) (Q L β : ℕ → ℕ) (𝒬 𝓛 : ℕ → Finset Nat.Primes) (t a T H H' HL : ℕ → ℝ),
    IsLiftScale b e Q 𝒬 T H H' → (∀ᶠ j in (b.U : Filter ℕ), t j = Real.log (Q j) ∧ t j ^ C ≤ a j ∧ a j ≤ t j ^ c ∧ a j ≤ T j ∧ Q j ^ (2 * w + 2) ≤ L j ∧
      L j ^ 9 ≤ β j ∧ β j ≤ Q j ^ c ∧ PrimesInRange (L j) (2 * L j) (𝓛 j) ∧ Q j ^ (w + 2) ≤ (𝓛 j).card ∧ (𝓛 j).card * t j ≤ HL j * Real.log (t j)) →
    ∃ x : ∀ r : ℕ, AtomData (W.globalLocalSystemOfLaws h v) (fun j => (Q j + 1) ^ r * H j) t β,
      (∀ r < w, Shows (W.globalLocalSystemOfLaws h v) 𝒮₁ (mo b F HL 𝓛) t (fun j => Q j ^ r * a j) (fun j => Q j ^ r * T j) 1 β (x r).y) ∧
      ∀ i n, i + n ≤ w → Shows (W.globalLocalSystemOfLaws h v) 𝒮 (mo b F H' 𝒬) t a T n β fun j V => JetTheory.boxSum (fun r => (x (i + r)).y j V) n

structure FzLaws {K : Type} [Field K] (W : LeveledPartitionPartyModel K) : Prop where
  nrm : ∀ {Γ : Type} (Z : NameSampleSpace → Γ), Loc Z → nrm (FZ W Z) ^ 2 = JetTheory.H Z ∧ (FZ W Z).mean = 0 ∧ Fix Z (FZ W Z) ∧ HasWordLimitSteps W (FZ W Z) ∧
    ∀ g : Ren, g • FZ W Z = FZ W (variableMap₂ g Z)
  ip_le : ∀ {Γ Δ : Type} (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ), Loc Z → FunOf Z' Z → ip (FZ W Z) (FZ W Z') = JetTheory.H Z'
  det : ∀ {Γ Δ : Type} (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ), Loc Z → Loc Z' → dist (FZ W Z) (FZ W Z') ≤
    √(JetTheory.H (pair Z Z') - JetTheory.H Z) + √(JetTheory.H (pair Z Z') - JetTheory.H Z')
  flat : ∀ {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, NameSampleSpace → Γ α), IndepF Z → ∃ 𝒦, FlatCone 𝒦 ∧ (∀ α, FZ W (Z α) ∈ 𝒦) ∧
    (∀ α γ, α ≠ γ → ip (FZ W (Z α)) (FZ W (Z γ)) = 0) ∧ ∀ s : Finset σ, finsetBoxSum s (fun α => FZ W (Z α)) = FZ W fun ω (α : s) => Z α ω
  proj : ∀ {Γ Δ Θ : Type} (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) (Y : NameSampleSpace → Θ), FunOf Z Y → Indep Z' Y → prZ Y (FZ W (pair Z Z')) = FZ W Z
def JetLimitLawsStatement : Prop := ∀ (K : Type) [Field K] [Infinite K] (W : LeveledPartitionPartyModel K), FzLaws W

end JetModuleSystems.U
