import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LiftStatements

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)

section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
def pi (x : κ → IndexedFiltrationSpace W ι) : IndexedFiltrationSpace W (ι × κ) := if h : ∃ y : IndexedFiltrationSpace W (ι × κ), ∀ c, y.step c () = PP.Sub.pi fun k => (x k).step c () then h.choose else 0
def pcS [LinearOrder ι] (s : ι) (S : W.M.Sub ι) : W.M.Sub Unit :=
  (S ⊓ PP.Sub.comap (fun a b : ι => if a = b ∧ a < s then (1 : K) else 0) ⊥).map fun _ b => if b = s then (1 : K) else 0
def gr [LinearOrder ι] (x : IndexedFiltrationSpace W ι) (s : ι) : W.M.F := if h : ∃ y : W.M.F, ∀ c, y.step c = pcS s (x.step c ()) then h.choose else 0
abbrev rn (g : Ren) (x : IndexedFiltrationSpace W ι) : IndexedFiltrationSpace W ι := (mvV W g 1).fil x
end
structure OneLevelFiltrationLaws {K : Type} [Field K] (W : LeveledPartitionPartyModel K) : Prop where
  exists_map_inducing_directSum : ∀ (ι) [Fintype ι] [Nonempty ι], ∃ e : LengthPreservingMonotoneMap (FamT (weightAux ι) ι (W.M.Sub Unit)) (Tm W ι), e.Inf ∧ (∀ x, e.f x () = HarderNarasimhan.directSumSub x) ∧
    ∀ z, ds z = e.fil (FamT.toFil _ z)
  ds_step : ∀ {ι} [Fintype ι] [Nonempty ι] (z : ι → W.M.F) c, (ds z).step c () = HarderNarasimhan.directSumSub fun a => (z a).step c
  dist_sq_directSum : ∀ {ι} [Fintype ι] [Nonempty ι] (z z' : ι → W.M.F), dist (ds z) (ds z') ^ 2 = (∑ a, dist (z a) (z' a) ^ 2) / card ι
  ds_le : ∀ {ι} [Fintype ι] [Nonempty ι] (z z' : ι → W.M.F) e, (∀ a, dist (z a) (z' a) ≤ e) → dist (ds z) (ds z') ≤ e
  directSum_inner : ∀ {ι} [Fintype ι] [Nonempty ι] (z z' : ι → W.M.F), ip (ds z) (ds z') = (∑ a, ip (z a) (z' a)) / card ι
  ds_box : ∀ {ι} [Fintype ι] [Nonempty ι] (z z' : ι → W.M.F), ds (fun a => z a ⊞₂ z' a) = ds z ⊞₂ ds z'
  directSum_smul_comm : ∀ {ι} [Fintype ι] [Nonempty ι] (c : ℝ≥0) (z : ι → W.M.F), ds (fun a => c • z a) = c • ds z
  directSum_clip : ∀ {ι} [Fintype ι] [Nonempty ι] (c : ℝ≥0) (z : ι → W.M.F), ds (fun a => (z a).clip c) = (ds z).clip c
  directSum_rename : ∀ {ι} [Fintype ι] [Nonempty ι] (g : Ren) (z : ι → W.M.F), ds (fun a => g • z a) = rn g (ds z)
  rn_iso : ∀ {ι} [Fintype ι] [Nonempty ι] (g : Ren), Iso (rn (W := W) (ι := ι) g)
  exists_map_inducing_operator : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K), Bij θ →
    ∃ e : LengthPreservingMonotoneMap (Tm W ι) (Tm W κ), e.Inf ∧ (∀ x, e.f x () = (x ()).map θ) ∧ op θ = e.fil
  op_iso : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K), Bij θ → Iso (op (W := W) θ)
  op_one : ∀ {ι} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : IndexedFiltrationSpace W ι), op 1 x = x
  op_mul : ∀ {ι κ μ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype μ] [Nonempty μ] (θ' : Matrix μ κ K) (θ : Matrix κ ι K),
    Bij θ' → Bij θ → ∀ x : IndexedFiltrationSpace W ι, op (θ' * θ) x = op θ' (op θ x)
  operator_clip : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K), Bij θ → ∀ c (x : IndexedFiltrationSpace W ι), op θ (x.clip c) = (op θ x).clip c
  op_rn : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K), Bij θ → ∀ g (x : IndexedFiltrationSpace W ι), op θ (rn g x) = rn g (op θ x)
  operator_directSum : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K) (z : ι → W.M.F) z', Bij θ →
    (∀ a' a, θ a' a ≠ 0 → z' a' = z a) → op θ (ds z) = ds z'
  nr : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ θ' : Matrix κ ι K) (x : IndexedFiltrationSpace W ι) (R : ℝ≥0) (η : ℝ), Bij θ → Bij θ' →
    x.Within R → (θ - θ').rank ≤ η * card ι → dist (op θ x) (op θ' x) ≤ 4 * R * √η
  pi_step : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (x : κ → IndexedFiltrationSpace W ι) c, (pi x).step c () = PP.Sub.pi fun k => (x k).step c ()
  pi_dist : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (x y : κ → IndexedFiltrationSpace W ι), dist (pi x) (pi y) ^ 2 = (∑ k, dist (x k) (y k) ^ 2) / card κ
  pi_directSum : ∀ {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (z : ι × κ → W.M.F), pi (fun k => ds fun a => z (a, k)) = ds z
  pi_op : ∀ {ι ι' κ} [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι'] [Fintype κ] [Nonempty κ] [DecidableEq κ] (θ : κ → Matrix ι' ι K)
    (x : κ → IndexedFiltrationSpace W ι), (∀ k, Bij (θ k)) → Bij (blockDiagonal θ) ∧ op (blockDiagonal θ) (pi x) = pi fun k => op (θ k) (x k)
  blocks : ∀ {ι κ B : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (θ : Matrix κ ι K) (f : ι → B) (f' : κ → B) (z : ι → W.M.F) z' (e : ℝ), Bij θ →
    (∀ a' a, θ a' a ≠ 0 → f' a' = f a) → (∀ b [Nonempty {a // f a = b}] [Nonempty {a // f' a = b}], Bij (θ.toBlock (f' · = b) (f · = b)) →
      dist (op (θ.toBlock (f' · = b) (f · = b)) (ds fun a => z a.1)) (ds fun a => z' a.1) ≤ e) → dist (op θ (ds z)) (ds z') ≤ e
  gr_step : ∀ {ι} [Fintype ι] [Nonempty ι] [LinearOrder ι] (x : IndexedFiltrationSpace W ι) s c, (gr x s).step c = pcS s (x.step c ())
  gr_lip : ∀ {ι} [Fintype ι] [Nonempty ι] [LinearOrder ι] (x y : IndexedFiltrationSpace W ι), dist (ds (gr x)) (ds (gr y)) ≤ dist x y ∧ nrm (ds (gr x)) = nrm x
  graded_directSum : ∀ {ι} [Fintype ι] [Nonempty ι] [LinearOrder ι] (z : ι → W.M.F), gr (ds z) = z
def BasicLawsStatement : Prop := ∀ (K : Type) [Field K] (W : LeveledPartitionPartyModel K), OneLevelFiltrationLaws W

section
variable {A : Arith} (dg : Degree A) {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
def rd (q : Nat.Primes) (x : IndexedFiltrationSpace A.toLeveledPartitionPartyModel ι) : IndexedFiltrationSpace (A.res q) ι :=
  if h : ∃ y : IndexedFiltrationSpace (A.res q) ι, ∀ c, y.step c () = A.red q (x.step c ()) then h.choose else 0
def IsLowFamily (I : Finset Name) (H R : ℝ) (x : IndexedFiltrationSpace A.toLeveledPartitionPartyModel ι) : Prop :=
  (Set.range x.step).encard ≤ ⌊R⌋₊ ∧ x.Within R ∧ ∀ c, WOn I (x.step c ()) ∧ -dg.deg (x.step c ()) ≤ H * card ι
def HasTotalWeightAtMost (H : ℝ) (f : Nat.Primes → ℝ) : Prop := ∀ 𝒬 : Finset Nat.Primes, ∑ q ∈ 𝒬, Real.log q.1 * f q ≤ H
def Ent (h : ℝ) (t : Matrix κ ι ℤ) : Prop := ∀ a b, |(t a b : ℝ)| ≤ Real.exp h
end
structure HeightReductionLaws {A : Arith} (dg : Degree A) (C : ℕ) : Prop where
  reduction_eq_filtrationMap : ∀ q (ι) [Fintype ι] [Nonempty ι], ∃ e : LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel ι) (Tm (A.res q) ι), (∀ x, e.f x () = A.red q (x ())) ∧ rd q = e.fil
  reduction_directSum₂ : ∀ q {ι} [Fintype ι] [Nonempty ι] (z : ι → A.M.F), rd q (ds z) = ds fun a => A.reduceFiltration q (z a)
  rd_op : ∀ q {ι κ} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (t : Matrix κ ι ℤ), Bij (intCastMatrix₂ (Kbar q) t) →
    Bij (intCastMatrix₂ ℚ t) ∧ ∀ x : IndexedFiltrationSpace A.toLeveledPartitionPartyModel ι, rd q (op (intCastMatrix₂ ℚ t) x) = op (intCastMatrix₂ _ t) (rd q x)
  red_rn : ∀ q (g : Ren) (y : A.M.F), A.reduceFiltration q (g • y) = g • A.reduceFiltration q y
  lo_rn : ∀ (I : Finset Name) (H R : ℝ) (g : Ren) y, Renaming g.1 I → Lo dg I H R y → Lo dg I H R (g • y)
  low_exchange : ∀ I I₁ I₂ H R (g : Ren) y, ExchangesNames g I₁ I₂ → Disjoint I (I₁ ∪ I₂) → Lo dg (I ∪ I₁) H R y → Lo dg (I ∪ I₂) H R (g • y)
  lo_any : ∀ (I : Finset Name) (H R : ℝ) (g : Ren) y, Lo dg I H R y → ∃ I', Lo dg I' H R (g • y)
  lo_mono : ∀ I I' H H' R R' y, I ⊆ I' → H ≤ H' → R ≤ R' → Lo dg I H R y → Lo dg I' H' R' y
  lo_on : ∀ (I : Finset Name) (H R : ℝ) y, Lo dg I H R y → LivesOn I y
  lo_smul : ∀ (I : Finset Name) (H R : ℝ) (c : ℝ≥0) y, 2 ≤ R → c ≤ 1 → Lo dg I H R y → Lo dg I H R (c • y)
  lo_norm : ∀ (I : Finset Name) (H R : ℝ) (r : ℝ≥0) y, 3 ≤ r → Lo dg I H R y → ∃ y', Lo dg I H (r ^ 3) y' ∧ y'.Within (r + 1) ∧ dist y' (y.clip r) ≤ (r : ℝ)⁻¹ ∧
    Lo dg I H (r ^ 3) (y'.addConst (-y'.mean))
  lo_F : ∀ (I : Finset Name) (r : ℝ≥0) {Γ : Type} (Z : NameSampleSpace → Γ), 3 ≤ r → DependsOn Z (I : Set Name) → ∃ y, Lo dg I 1 (r ^ 3) y ∧ y.mean = 0 ∧
    dist y (FZ A.toLeveledPartitionPartyModel Z) ≤ C * (1 + JetTheory.H Z) / r
  orth : ∀ I I' H R y y', Disjoint I I' → Lo dg I H R y → Lo dg I' H R y' → ip y y' = y.mean * y'.mean
  lo_box : ∀ (I : Finset Name) (H R : ℝ) y y', 2 ≤ R → 1 ≤ H → Lo dg I H R y → Lo dg I H R y' → Lo dg I (R ^ C * H) (R ^ 2) (y ⊞₂ y') ∧
    HasTotalWeightAtMost (R ^ C * H) (fun q => dist (A.reduceFiltration q (y ⊞₂ y')) (A.reduceFiltration q y ⊞₂ A.reduceFiltration q y') ^ 2) ∧
    HasTotalWeightAtMost (R ^ C * H) fun q => dist y y' ^ 2 - dist (A.reduceFiltration q y) (A.reduceFiltration q y') ^ 2
  lo_sum : ∀ (I : Finset Name) (H R : ℝ) (N : ℕ) (y : ℕ → A.M.F), 2 ≤ R → N ≤ R → 1 ≤ H → (∀ i < N, Lo dg I H R (y i)) → ∃ x, Lo dg I (R ^ (C * N) * H) (R ^ C) x ∧
    x.mean = ∑ i ∈ Finset.range N, (y i).mean ∧ dist x (JetTheory.boxSum y N) ≤ R⁻¹ ∧ ∃ f : Nat.Primes → ℝ, HasTotalWeightAtMost (R ^ (C * N) * H) (fun q => f q ^ 2) ∧
      ∀ q, dist (A.reduceFiltration q x) (JetTheory.boxSum (fun i => A.reduceFiltration q (y i)) N) ≤ R⁻¹ + f q
  low_directSum : ∀ (I : Finset Name) (H R : ℝ) {ι} [Fintype ι] [Nonempty ι] (g : ι → Ren) y, (∀ a, Renaming (g a).1 I) → Lo dg I H R y → IsLowFamily dg I H R (ds fun a => g a • y)
  lo_op : ∀ (I : Finset Name) (H R : ℝ) {ι} [Fintype ι] [Nonempty ι] (t : Matrix ι ι ℤ) x, Real.log (card ι) ≤ H → 1 ≤ H → Ent H t → Bij (intCastMatrix₂ ℚ t) →
    (IsLowFamily dg I H R x → IsLowFamily dg I (C * H) R (op (intCastMatrix₂ ℚ t) x)) ∧ (IsLowFamily dg I H R (op (intCastMatrix₂ ℚ t) x) → IsLowFamily dg I (C * H) R x)
  lowFamily_smul : ∀ (I : Finset Name) (H R : ℝ) (c : ℝ≥0) {ι} [Fintype ι] [Nonempty ι] (x : IndexedFiltrationSpace _ ι), 2 ≤ R → c ≤ 1 → IsLowFamily dg I H R x → IsLowFamily dg I H R (c • x)
  lowFamily_box : ∀ (I : Finset Name) (H R : ℝ) {ι} [Fintype ι] [Nonempty ι] (x y : IndexedFiltrationSpace _ ι), 2 ≤ R → Real.log (card ι) ≤ H → 1 ≤ H → IsLowFamily dg I H R x → IsLowFamily dg I H R y →
    IsLowFamily dg I (R ^ C * H) (R ^ 2) (x ⊞₂ y) ∧ HasTotalWeightAtMost (R ^ C * H) (fun q => dist (rd q (x ⊞₂ y)) (rd q x ⊞₂ rd q y) ^ 2) ∧
    HasTotalWeightAtMost (R ^ C * H) fun q => dist x y ^ 2 - dist (rd q x) (rd q y) ^ 2
  lo_gr : ∀ (I : Finset Name) (H R : ℝ) {ι} [Fintype ι] [Nonempty ι] [LinearOrder ι] (x : IndexedFiltrationSpace _ ι), 2 ≤ R → Real.log (card ι) ^ 2 ≤ H → 1 ≤ H → IsLowFamily dg I H R x →
    (∃ h : ι → ℝ, ∑ s, h s ≤ R ^ C * H * card ι ∧ ∀ s, 0 ≤ h s ∧ Lo dg I (h s) R (gr x s)) ∧
    HasTotalWeightAtMost (R ^ C * H) fun q => dist (ds fun s => A.reduceFiltration q (gr x s)) (ds (gr (rd q x))) ^ 2
def OneLevelLawsStatement : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C, HeightReductionLaws dg C

structure ZtLaws {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (a b : ℝ) : Prop where
  flat : ∀ {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ w)), JetTheory.Unif (fun ω α => E α ω) → ∃ 𝒦, FlatCone 𝒦 ∧
    (∀ a' b' d, zt 𝒥 a' b' d E ∈ 𝒦) ∧ ∀ a' b' j α, z1 𝒥 a' b' j (E α) ∈ 𝒦
  split : ∀ {σ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)), JetTheory.Unif (fun ω α => E α ω) →
    zt 𝒥 a b d E = finsetBoxSum Finset.univ fun α => z1 𝒥 a b (d α) (E α)
  fib : ∀ {σ B : Type} [Fintype σ] (f : σ → B) (s : Finset B) d (E : σ → NameSampleSpace → ZMod (p ^ w)), JetTheory.Unif (fun ω α => E α ω) → (∀ α, d α ≠ 0 → f α ∈ s) →
    zt 𝒥 a b d E = finsetBoxSum s fun x => zt 𝒥 a b (fun α : {α // f α = x} => d α.1) fun α => E α.1
  sub : ∀ {σ σ' : Type} [Fintype σ] [Fintype σ'] (e : σ' ↪ σ) d (E : σ → NameSampleSpace → ZMod (p ^ w)), JetTheory.Unif (fun ω α => E α ω) →
    (∀ α, d α ≠ 0 → α ∈ Set.range e) → zt 𝒥 a b d E = zt 𝒥 a b (d ∘ e) (E ∘ e)
  win : ∀ {σ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)) m, JetTheory.Unif (fun ω α => E α ω) → a ≤ m → m ≤ b →
    zt 𝒥 a b d E = zt 𝒥 a m d E ⊞₂ zt 𝒥 m b d E
  gram : ∀ {σ : Type} [Fintype σ] d d' (E : σ → NameSampleSpace → ZMod (p ^ w)) a' b', JetTheory.Unif (fun ω α => E α ω) → (∀ α, d α ≤ w ∧ d' α ≤ w) → 2 * b ≤ p →
    ip (zt 𝒥 a b d E) (zt 𝒥 a' b' d' E) = (∑ α, min (d α) (d' α) : ℕ) * om (max a a') (min b b')
  nrm_le : ∀ {σ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)), JetTheory.Unif (fun ω α => E α ω) →
    nrm (zt 𝒥 a b d E) ^ 2 ≤ (∑ α, d α : ℕ) * Real.log p ∧ (zt 𝒥 a b d E).mean = 0 ∧ FixX W (fun ω α => E α ω) (zt 𝒥 a b d E) ∧
    ∀ r : ℝ≥0, 0 < r → dist (zt 𝒥 a b d E) ((zt 𝒥 a b d E).clip r) ≤ 4 * nrm (zt 𝒥 a b d E) ^ 2 / r
  eqv : ∀ {σ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)) (g : Ren), JetTheory.Unif (fun ω α => E α ω) → g • zt 𝒥 a b d E = zt 𝒥 a b d fun α => variableMap₂ g (E α)
  tri : ∀ {σ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)) (o : σ → ℕ) (u : σ → (ZMod (p ^ w))ˣ) (c : Matrix σ σ (ZMod (p ^ w))),
    JetTheory.Unif (fun ω α => E α ω) → (∀ α, d α ≤ w) → (∀ α γ, c α γ ≠ 0 → o γ < o α ∧ (d α ≤ d γ ∨ (p : ZMod (p ^ w)) ∣ c α γ ∧ d α ≤ d γ + 1 ∨ (p : ZMod (p ^ w)) ^ d α ∣ c α γ)) →
    JetTheory.Unif (fun ω α => u α * E α ω + ∑ γ, c α γ * E γ ω) ∧ zt 𝒥 a b d (fun α ω => u α * E α ω + ∑ γ, c α γ * E γ ω) = zt 𝒥 a b d E
  hat : ∀ j (E E' : NameSampleSpace → ZMod (p ^ w)) (m : ℝ), JetTheory.Unif E → JetTheory.Unif E' → pr (fun ω => E ω ≠ E' ω) ≤ m →
    dist (z1 𝒥 a b j E) (z1 𝒥 a b j E') ^ 2 ≤ 16 * (2 * √m + m * w * Real.log p)
  proj : ∀ {σ Γ : Type} [Fintype σ] d (E : σ → NameSampleSpace → ZMod (p ^ w)) (s : σ → Prop) (Z : NameSampleSpace → Γ), JetTheory.Unif (fun ω α => E α ω) →
    (∀ α, s α → FunOf (E α) Z) → Indep (fun ω (α : {α // ¬s α}) => E α.1 ω) Z → prZ Z (zt 𝒥 a b d E) = zt 𝒥 a b (fun α => if s α then d α else 0) E
  mass : ∀ {Γ : Type} j (E : NameSampleSpace → ZMod (p ^ w)) (Z : NameSampleSpace → Γ), JetTheory.Unif E → Indep E Z → j ≤ w → 2 * b ≤ p →
    ip (z1 𝒥 a b j E) (FZ W (pair E Z)) = j * om a b ∧ ip (z1 𝒥 a b j E) (FZ W fun ω => (E ω).val % p ^ j) = j * om a b
  jet : ∀ {τ : Type} [Fintype τ] {𝓜 : Finset (τ → ℕ)} (G : NameSampleSpace → 𝓜 → ZMod (p ^ w)) j (s s' : τ → ℤ), IsLowerSet (𝓜 : Set (τ → ℕ)) → JetTheory.Unif G → j ≤ w →
    JetTheory.Unif (fun ω => tay (G ω) s) ∧ zj 𝒥 a b j G (s + s') = zj 𝒥 a b j (fun ω => tay (G ω) s') s ∧
    ((∀ v, (s v : ZMod p) = s' v) → zj 𝒥 a b j G s = zj 𝒥 a b j G s')
def JetSumStatement : Prop := (∀ a b : ℝ, 2 ≤ a → a ≤ b → |om a b - Real.log (b / a)| ≤ 1) ∧
  ∀ (p w : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) (a b : ℝ), ZtLaws 𝒥 a b

structure TwoPresentations (𝒬 : Finset Nat.Primes) (I : Finset Name) (H : ℝ) where
  n : ℕ
  g : Bool → Fin (n + 1) → Ren
  t : Bool → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ
  ren : ∀ e s, Renaming (g e s).1 I
  ent : Real.log (n + 1) ^ 2 ≤ H ∧ ∀ e, Ent H (t e)
  bij : ∀ e, ∀ q ∈ 𝒬, Bij (intCastMatrix₂ (Kbar q) (t e))
def TwoPresentations.d {𝒬 I H} (m : TwoPresentations 𝒬 I H) {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (u : W.M.F) : ℝ :=
  dist (op (intCastMatrix₂ K (m.t true))⁻¹ (ds fun s => m.g true s • u)) (op (intCastMatrix₂ K (m.t false))⁻¹ (ds fun s => m.g false s • u))
def MeanOverPrimesAndTests (𝒬 : Finset Nat.Primes) {k : Type} [Fintype k] (f : Nat.Primes → k → ℝ) : ℝ := (∑ q ∈ 𝒬, ∑ i, f q i) / (𝒬.card * card k)
def LowPointNearlyNearest : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℕ, ∀ (𝒬 : Finset Nat.Primes) (I : Finset Name) (H R B δ : ℝ) (N : ℕ) (k : Type) [Fintype k] [Nonempty k]
  (z : ∀ q, k → (A.res q).M.F) (P : A.M.F), 1 ≤ B → B * N ≤ R → 3 ≤ N → 1 ≤ H → 0 ≤ δ → δ ≤ B → R ^ (C * N) * H ≤ 𝒬.card → (∀ q ∈ 𝒬, ∀ i, nrm (z q i) ≤ B) →
  Lo dg I H R P → nrm P ≤ B → ∃ u, Lo dg I (R ^ (C * N) * H) (R ^ C) u ∧ nrm u ≤ 3 * B ∧
    dist u P ^ 2 + MeanOverPrimesAndTests 𝒬 (fun q i => dist (A.reduceFiltration q u) (z q i) ^ 2) ≤ MeanOverPrimesAndTests 𝒬 (fun q i => dist (A.reduceFiltration q P) (z q i) ^ 2) + C * B ^ 2 / √N ∧
    ∀ m : TwoPresentations 𝒬 I H, MeanOverPrimesAndTests 𝒬 (fun q i => m.d (z q i) ^ 2) ≤ δ ^ 2 → m.d u ^ 2 ≤ C * (B ^ 2 / N + B * δ)

end JetModuleSystems.U
