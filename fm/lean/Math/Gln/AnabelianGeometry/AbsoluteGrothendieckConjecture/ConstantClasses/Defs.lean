import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section Series
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

abbrev IteratedPowerSeries (K : Type) [Semiring K] : Type := PowerSeries (PowerSeries K)
def co (f : IteratedPowerSeries K) (i j : ℕ) : K := PowerSeries.coeff j (PowerSeries.coeff i f)
def T2 (r ρ : ℝ) (f : IteratedPowerSeries K) : Prop :=
  Tendsto (fun q : ℕ × ℕ => ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2) cofinite (𝓝 0)
def g2 (r ρ : ℝ) (f : IteratedPowerSeries K) : ℝ := ⨆ q : ℕ × ℕ, ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2
def g1 (ρ : ℝ) (f : PowerSeries K) : ℝ := ⨆ j : ℕ, ‖PowerSeries.coeff j f‖ * ρ ^ j
def TT (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (ρ : ℝ) : Subring (PowerSeries K) :=
  PowerSeries.IsRestricted.subring ρ
def InF (F : Subfield K) (f : IteratedPowerSeries K) : Prop := ∀ i j : ℕ, co f i j ∈ F
def ex (b c : K) : IteratedPowerSeries K := PowerSeries.mk fun i : ℕ => PowerSeries.C (b ^ i / (i.factorial : K)) * es c
def kC : K →+* IteratedPowerSeries K := (PowerSeries.C (R := PowerSeries K)).comp (PowerSeries.C (R := K))
def restrictYZero : IteratedPowerSeries K →+* PowerSeries K := PowerSeries.map (PowerSeries.constantCoeff (R := K))
def PlaneEulerOperator (f : IteratedPowerSeries K) : IteratedPowerSeries K := PowerSeries.X * PowerSeries.derivative (R := PowerSeries K) f
def io2 : IteratedPowerSeries K →+* IteratedPowerSeries K :=
  (PowerSeries.rescale (-1 : PowerSeries K)).comp (PowerSeries.map (PowerSeries.rescale (-1 : K)))
def coeffMapRescale (σ : K →+* K) (c : K) : IteratedPowerSeries K →+* IteratedPowerSeries K :=
  (PowerSeries.rescale (PowerSeries.C c : PowerSeries K)).comp (PowerSeries.map (PowerSeries.map σ))
def Deg (k : ℕ) (f : IteratedPowerSeries K) : Prop := ∀ i j : ℕ, i + j ≤ k → co f i j = 0
def toPlaneSeries (f : MvPowerSeries (Fin 2) K) : IteratedPowerSeries K := PowerSeries.mk fun i : ℕ => PowerSeries.mk fun j : ℕ =>
  MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f

variable {B : Type} {R : ℕ}
def IsConvergentDecomposition (β γ : B → K) (r ρ : ℝ) (F : Subfield K) (f : IteratedPowerSeries K) (T : Finset B) (g : B → IteratedPowerSeries K) : Prop :=
  f = ∑ a ∈ T, ex (β a) (γ a) * g a ∧ ∀ a ∈ T, T2 r ρ (g a) ∧ InF F (g a)
def AA (β γ : B → K) (r ρ : ℝ) (F : Subfield K) (f : IteratedPowerSeries K) : Prop := ∃ T g, IsConvergentDecomposition β γ r ρ F f T g
def gn (β γ : B → K) (r ρ : ℝ) (f : IteratedPowerSeries K) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ T g, IsConvergentDecomposition β γ r ρ ⊤ f T g ∧ ∀ a ∈ T, g2 r ρ (g a) ≤ c}
def sp (β γ : B → K) (r ρ : ℝ) (f : IteratedPowerSeries K) : ℝ := ⨅ k : ℕ, gn β γ r ρ (f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))
def IsSeparatedModRadius (p : ℕ) [Sub B] (β : B → K) (r : ℝ) (T : Finset B) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, r * ‖β (a - b)‖ < expConvergenceRadius p → a = b
def ThP (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (v : Fin R → IteratedPowerSeries K) : Fin R → IteratedPowerSeries K := fun i => PlaneEulerOperator (v i) + (T *ᵥ v) i
def IsThetaEigenvector (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (x : K) (v : Fin R → IteratedPowerSeries K) : Prop :=
  ∀ i, ThP T v i = (1 + kC x * PowerSeries.X) * v i
def dP (β γ : B → K) (δ : Fin R → B) (v : Fin R → IteratedPowerSeries K) : IteratedPowerSeries K := ∑ r, v r * (ex (β (δ r)) (γ (δ r)) - 1)
def bP (Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (v v' : Fin R → IteratedPowerSeries K) : IteratedPowerSeries K := v ⬝ᵥ (Bm *ᵥ fun r => io2 (v' r))
def b0 (Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (w w' : Fin R → PowerSeries K) : PowerSeries K :=
  w ⬝ᵥ (Bm.map restrictYZero *ᵥ fun r => PowerSeries.rescale (-1 : K) (w' r))
end Series

structure PB (p : ℕ) [Fact p.Prime] (h : ℕ) where
  K : Type
  [iNF : NontriviallyNormedField K]
  [iUD : IsUltrametricDist K]
  [iCS : CompleteSpace K]
  [iCZ : CharZero K]
  [iAC : IsAlgClosed K]
  p3 : 3 ≤ p
  hFun : FunAuxiliaryStatement p
  hInd : IndependenceStatement p
  norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹
  io : ℂ_[p] →+* K
  io_norm : ∀ a, ‖io a‖ = ‖a‖
  F : Subfield K
  F_closed : IsClosed (F : Set K)
  io_mem_field : ∀ a, io a ∈ F
  β : (Fin h → ℤ_[p]) → K
  γ : (Fin h → ℤ_[p]) → K
  β_lin : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)
  γ_lin : ∀ a, γ a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * γ (Pi.single i 1)
  β_F : ∀ a, β a ∈ F
  γ_F : ∀ a, γ a ∈ F
  β_low : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖β a‖
  cr : K
  radius_mem_field : cr ∈ F
  planeConstantNeZero : cr ≠ 0
  dom : ∀ a, ‖γ a‖ ≤ ‖cr‖ * ‖β a‖
  ne_expConvergenceRadius : ∀ (n : ℕ) (a : Fin h → ℤ_[p]), (p : ℝ) ^ n * ‖cr‖ * ‖β a‖ ≠ expConvergenceRadius p
  Γ : Type
  [iG : Group Γ]
  [iA : MulSemiringAction Γ K]
  isom : ∀ (σ : Γ) (c : K), ‖σ • c‖ = ‖c‖
  planePadicIntFixed : ∀ (σ : Γ) (a : ℤ_[p]), σ • io (GaussFieldAbelConverse.zc p a) = io (GaussFieldAbelConverse.zc p a)
  F_stab : ∀ (σ : Γ), ∀ c ∈ F, σ • c ∈ F
  χ : Γ →* ℤ_[p]ˣ
  act : Γ →* ((Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
  β_act : ∀ σ a, β (act σ a) = io (GaussFieldAbelConverse.zc p (χ σ : ℤ_[p])) * σ • β a
  γ_act : ∀ σ a, γ (act σ a) = σ • γ a
  De : Subgroup Γ
  Mem_field_of_fixed : ∀ c : K, (∀ σ ∈ De, σ • c = c) → c ∈ F
  Chi_act_trivial_on_De : ∀ σ ∈ De, χ σ = 1 ∧ act σ = 1
  ax : ∀ (c : K) (ε : ℝ), (∀ σ : Γ, ‖σ • c - c‖ ≤ ε) →
    ∃ c0 : K, (∀ σ : Γ, σ • c0 = c0) ∧ ‖c - c0‖ ≤ (p : ℝ) ^ 3 * ε
  tf : ∀ i : ℕ, 1 ≤ i → ∃ cT : ℝ, ∀ (ν : ℕ), ∀ c ∈ F, ∀ ε : ℝ,
    (∀ σ : Γ, (∀ a j, ‖(act σ a - a) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) → ‖(χ σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖io (GaussFieldAbelConverse.zc p (χ σ : ℤ_[p])) ^ i * σ • c - c‖ ≤ ε) → ‖c‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε
  gen : ∃ y : ℕ → K, (∀ k, y k ∈ F ∧ ‖y k‖ = 1 ∧ ∀ σ : Γ, σ • y k = y k) ∧ ∀ k l, k ≠ l → ‖y k - y l‖ = 1

attribute [instance] PB.iNF PB.iUD PB.iCS PB.iCZ PB.iAC PB.iG PB.iA

namespace PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)
def r (n : ℕ) : ℝ := (p : ℝ) ^ n * ‖D.cr‖
def ρ (_ : PB p h) (n : ℕ) : ℝ := (p : ℝ) ^ n
def br (a : Fin h → ℤ_[p]) : IteratedPowerSeries D.K := ex (D.β a) (D.γ a)
def A (n : ℕ) (F : Subfield D.K) (f : IteratedPowerSeries D.K) : Prop := AA D.β D.γ (D.r n) (D.ρ n) F f
def IsLevelDecomposition₂ (n : ℕ) (F : Subfield D.K) (f : IteratedPowerSeries D.K) (T : Finset (Fin h → ℤ_[p])) (g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) : Prop :=
  IsConvergentDecomposition D.β D.γ (D.r n) (D.ρ n) F f T g
def IsConvergentOverSubfield (n : ℕ) (f : IteratedPowerSeries D.K) : Prop := T2 (D.r n) (D.ρ n) f ∧ InF D.F f
def ga (n : ℕ) (f : IteratedPowerSeries D.K) : ℝ := g2 (D.r n) (D.ρ n) f
def gn (n : ℕ) (f : IteratedPowerSeries D.K) : ℝ := ConstantClassPlane.gn D.β D.γ (D.r n) (D.ρ n) f
def sp (n : ℕ) (f : IteratedPowerSeries D.K) : ℝ := ConstantClassPlane.sp D.β D.γ (D.r n) (D.ρ n) f
def InLevelSublattice (n : ℕ) (a : Fin h → ℤ_[p]) : Prop := D.r n * ‖D.β a‖ < expConvergenceRadius p
def IsLevelTransversal (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])) : Prop := 0 ∈ Ξ ∧ ∀ a, ∃! ξ, ξ ∈ Ξ ∧ D.InLevelSublattice n (a - ξ)
def ck (σ : D.Γ) : D.K := D.io (GaussFieldAbelConverse.zc p (D.χ σ : ℤ_[p]))
def a2 (σ : D.Γ) : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K := coeffMapRescale (MulSemiringAction.toRingHom D.Γ D.K σ) (D.ck σ)
def Norm : Prop := ∃ (CF : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
  (∀ f g, D.A n D.F f → D.A n D.F g → D.sp n (f * g) = D.sp n f * D.sp n g) ∧
  ∀ f T g, D.IsLevelDecomposition₂ n D.F f T g → IsSeparatedModRadius p D.β (D.r n) T → ∀ a ∈ T, D.ga n (g a) ≤ CF * D.sp n f
def AlmostInvariantIsSmall : Prop := ∃ cR : ℝ, ∀ (n : ℕ) (a : Fin h → ℤ_[p]), ¬ D.InLevelSublattice n a → ∀ g k : IteratedPowerSeries D.K, D.IsConvergentOverSubfield n g → D.IsConvergentOverSubfield n k →
  k ≠ 0 → ∀ ε : ℝ, (∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) →
    D.ga n (D.a2 σ g * D.br (D.act σ a - a) * k - g * D.a2 σ k) ≤ ε * D.ga n k ^ 2) →
  D.ga n g ≤ cR * ε * D.ga n k
end PB

open Classical in
structure PlaneClassData (p : ℕ) [Fact p.Prime] (h R : ℕ) extends PB p h where
  T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  δ : Fin R → Fin h → ℤ_[p]
  U : Γ → Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  x : K
  κ : Γ → Fin h → ℤ_[p]
  Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  nrm : toPB.Norm
  T_A : ∀ n i j, toPB.A n F (T i j)
  idem : ∃ C : Matrix (Fin R) (Fin R) (IteratedPowerSeries K), (1 - T) * T = (PowerSeries.X : IteratedPowerSeries K) • C
  dTh : ∀ v, dP β γ δ (ThP T v) = PlaneEulerOperator (dP β γ δ v)
  U_A : ∀ σ n i j, toPB.A n F (U σ i j) ∧ toPB.gn n (U σ i j) ≤ 1
  U_one : U 1 = 1
  U_mul : ∀ σ τ, U (σ * τ) = U σ * (U τ).map (toPB.a2 σ)
  U_T : ∀ σ, U σ * T.map (toPB.a2 σ) = (U σ).map PlaneEulerOperator + T * U σ
  U_d : ∀ σ v, dP β γ δ (U σ *ᵥ fun r => toPB.a2 σ (v r)) = toPB.a2 σ (dP β γ δ v)
  x_F : x ∈ F
  κ_β : ∀ σ, β (κ σ) = toPB.ck σ * σ • x - x
  Trivial_on_De : ∀ σ ∈ De, U σ = 1 ∧ κ σ = 0
  jets : ∀ k : ℕ, ∃ H : Subgroup Γ, H.FiniteIndex ∧ (k = 1 → H = ⊤) ∧
    ∃ (N : ℕ) (v : Fin N → Fin R → IteratedPowerSeries K) (w : Fin N → ℕ),
      (∀ σ ∈ H, ∀ l r, Deg k ((U σ *ᵥ fun r' => toPB.a2 σ (v l r')) r - kC (toPB.ck σ ^ w l) * v l r)) ∧
      (∀ l r, Deg k (ThP T (v l) r - (w l : IteratedPowerSeries K) * v l r)) ∧
      ∀ u : Fin R → IteratedPowerSeries K, ∃ c : Fin N → K, ∀ r, Deg k (u r - ∑ l, kC (c l) * v l r)
  eb : ∃ xs ws, EigBasis p β (T.map restrictYZero) xs ws
  w0 : ∃ w, IsEig β (T.map restrictYZero) 0 w ∧ dd β δ w = PowerSeries.X
  B_A : ∀ n i j, toPB.A n F (Bm i j) ∧ toPB.gn n (Bm i j) ≤ 1
  D1 : ∀ v v', dP β γ δ v = 0 → dP β γ δ v' = 0 →
    PlaneEulerOperator (bP Bm v v') + bP Bm v v' = bP Bm (ThP T v) v' + bP Bm v (ThP T v')
  D2 : ∃ (nc : ℕ) (xc : Fin nc → Fin h → ℤ_[p]), (∀ c, xc c ≠ 0) ∧ ∀ (kk : Fin nc → ℕ) (r0 : Fin R),
    ∃ η : Fin R → IteratedPowerSeries K, (∀ n r, toPB.A n F (η r) ∧ toPB.gn n (η r) ≤ 1) ∧ dP β γ δ η = 0 ∧
      ∀ v, dP β γ δ v = 0 → bP Bm v η = (∏ c, (toPB.br ((p : ℤ_[p]) ^ kk c • xc c) - 1)) * v r0
  pairing_nondegenerate : ∀ w ∈ KK β (T.map restrictYZero) δ x, (∀ w' ∈ KK β (T.map restrictYZero) δ x, b0 Bm w w' = 0) → w = 0
  pairing_symm : ∀ w ∈ KK β (T.map restrictYZero) δ x, ∀ w' ∈ KK β (T.map restrictYZero) δ x, b0 Bm w w' = b0 Bm w' w
  kernelPairCondition₂ : ∀ w ∈ KK β (T.map restrictYZero) δ x, ∀ w' ∈ KK β (T.map restrictYZero) δ x,
    (∀ r, PowerSeries.constantCoeff (w r) = 0) → (∀ r, PowerSeries.constantCoeff (w' r) = 0) → b0 Bm w w' = 0
  lft : ∃ L : Matrix (Fin R) (Fin h) K, (∀ i j, L i j ∈ F) ∧
    L * (Matrix.of fun (i : Fin h) (r : Fin R) => io (GaussFieldAbelConverse.zc p (δ r i))) * T.map (fun f => co f 0 0) =
      T.map (fun f => co f 0 0)
  lg : ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset K), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv β x y → y = x) ∧ ∀ n, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin R → IteratedPowerSeries K) (xs : Fin N → K),
      (∀ j, xs j ∈ XX ∧ (∀ r, toPB.A n ⊤ (w j r)) ∧ IsThetaEigenvector T (xs j) (w j)) ∧
      (∀ k : Fin R, ∃ f : Fin N → IteratedPowerSeries K, (∀ j, toPB.A n ⊤ (f j)) ∧ ∀ r, T r k = ∑ j, f j * w j r) ∧
      ∀ k : Fin R, ∃ f : Fin N → IteratedPowerSeries K, (∀ j, toPB.A n ⊤ (f j)) ∧
        (∀ r, (if r = k then (PowerSeries.X : IteratedPowerSeries K) else 0) = ∑ j, f j * w j r) ∧
        ∀ r, toPB.sp n (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j * w j r) ≤ CE * (p : ℝ) ^ n

namespace PlaneClassData
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassData p h R)
def Kx : Submodule D.K (Fin R → PowerSeries D.K) := KK D.β (D.T.map restrictYZero) D.δ D.x
def KernelZeroConstantTerm : Submodule D.K (Fin R → PowerSeries D.K) :=
  Submodule.span D.K {w | w ∈ D.Kx ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0}
def m : ℕ := Module.finrank D.K D.Kx
def d (v : Fin R → IteratedPowerSeries D.K) : IteratedPowerSeries D.K := dP D.β D.γ D.δ v
def IsHorizontalCycle₃ (n : ℕ) (F' : Subfield D.K) (w : Fin R → IteratedPowerSeries D.K) : Prop :=
  (∀ r, D.A n F' (w r)) ∧ IsThetaEigenvector D.T D.x w ∧ D.d w = 0
def star (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : Fin R → IteratedPowerSeries D.K :=
  (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • (D.U σ *ᵥ fun r => D.a2 σ (v r))
def Frame (n n' : ℕ) (F' : Subfield D.K) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) : Prop :=
  (∀ i, D.IsHorizontalCycle₃ n F' (e i) ∧ (fun r => restrictYZero (e i r)) ∈ D.Kx) ∧
  LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)) ∧ IsUnit g.det ∧
  (∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K)) ∧
  ∀ η : Fin R → IteratedPowerSeries D.K, (∀ r, D.A n' ⊤ (η r) ∧ D.gn n' (η r) ≤ 1) → D.d η = 0 →
    ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      (∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∀ r, D.sp n ((∑ k, μ k • e k) r) ≤ CE * (p : ℝ) ^ n
def Tri (n : ℕ) (C : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n)))
    (V : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K)) (q : IteratedPowerSeries D.K) : Prop :=
  (∀ i k, D.IsConvergentOverSubfield n (V i k)) ∧ D.IsConvergentOverSubfield n q ∧ q ≠ 0 ∧ V.det ≠ 0 ∧
  (∀ k r T u, D.IsLevelDecomposition₂ n D.F (∑ i, V i k * e i r) T u → IsSeparatedModRadius p D.β (D.r n) T → ∀ a ∈ T, D.ga n (u a) ≤ C * D.ga n q) ∧
  ∀ G : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K),
    G = Vᵀ * g.map (fun f => (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K)) * V.map io2 →
    ∀ i k, D.ga n (G.adjugate i k) * D.ga n q ^ 2 ≤ C * (p : ℝ) ^ n * D.ga n G.det
end PlaneClassData

end
end AbsoluteGrothendieck.ConstantClassPlane
