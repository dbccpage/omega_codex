import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane Filter Topology Matrix
noncomputable section

def wg {S : Type} [CommRing S] {R : ℕ} (c v : Fin R → S) : Fin (R * R) → S :=
  fun q => v q.divNat * c q.modNat - v q.modNat * c q.divNat
def IsPlaneEigenvectorModulo {K : Type} [NontriviallyNormedField K] [CharZero K] {R : ℕ} (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K))
    (c : Fin R → IteratedPowerSeries K) (x : K) (v : Fin R → IteratedPowerSeries K) : Prop :=
  wg c (ThP T v - (1 + kC x * PowerSeries.X : IteratedPowerSeries K) • v) = 0
def IsHolomorphicEigencycleModulo {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [CharZero K] {h R : ℕ}
    (β : (Fin h → ℤ_[p]) → K) (T : Matrix (Fin R) (Fin R) (PowerSeries K)) (δ : Fin R → Fin h → ℤ_[p])
    (c : Fin R → PowerSeries K) (x : K) (w : Fin R → PowerSeries K) : Prop :=
  (∀ r, Hol β (w r)) ∧ dd β δ w = 0 ∧
    wg c (ThetaConnection T w - (1 + PowerSeries.C x * PowerSeries.X : PowerSeries K) • w) = 0

open Classical in
structure ConstantClassModuloVectorData (p : ℕ) [Fact p.Prime] (h R : ℕ) extends PB p h where
  T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  δ : Fin R → Fin h → ℤ_[p]
  U : Γ → Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  x : K
  κ : Γ → Fin h → ℤ_[p]
  Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)
  cu : Fin R → IteratedPowerSeries K
  lam : K
  lg1 : Γ → K
  Z : Set (Fin R → IteratedPowerSeries K)
  S : Finset (Fin h → ℤ_[p])
  nn : Fin R → (Fin h → ℤ_[p]) → ℤ_[p]
  nrm : toPB.Norm
  T_A : ∀ n i j, toPB.A n F (T i j)
  idem : T.map (fun f => co f 0 0) * T.map (fun f => co f 0 0) = T.map (fun f => co f 0 0)
  dTh : ∀ v, dP β γ δ v = 0 → dP β γ δ (ThP T v) = 0
  U_A : ∀ σ n i j, toPB.A n F (U σ i j) ∧ toPB.gn n (U σ i j) ≤ 1
  U_one : U 1 = 1
  U_mul : ∀ σ τ, U (σ * τ) = U σ * (U τ).map (toPB.a2 σ)
  U_T : ∀ σ, U σ * T.map (toPB.a2 σ) = (U σ).map PlaneEulerOperator + T * U σ
  U_d : ∀ σ v, dP β γ δ (U σ *ᵥ fun r => toPB.a2 σ (v r)) = toPB.a2 σ (dP β γ δ v)
  MulVec_cusp_eq_smul : ∀ σ, (U σ *ᵥ fun r => toPB.a2 σ (cu r)) = (kC (toPB.ck σ) : IteratedPowerSeries K) • cu
  x_F : x ∈ F
  κ_β : ∀ σ, β (κ σ) = toPB.ck σ * σ • x - x
  Trivial_on_De : ∀ σ ∈ De, U σ = 1 ∧ κ σ = 0
  lg1_mul : ∀ σ τ, lg1 (σ * τ) = lg1 σ + σ • lg1 τ
  jets : ∀ k : ℕ, ∃ H : Subgroup Γ, H.FiniteIndex ∧ (k ≤ 2 → H = ⊤) ∧
    ∃ (N : ℕ) (v : Fin N → Fin R → IteratedPowerSeries K) (w : Fin N → ℕ) (y0 : Fin R → IteratedPowerSeries K) (Y : Γ → Fin R → IteratedPowerSeries K),
      (∀ σ ∈ H, ∀ l q, Deg k (wg cu ((ex 0 (lg1 σ) : IteratedPowerSeries K) • (U σ *ᵥ fun r => toPB.a2 σ (v l r)) -
        toPB.a2 σ (dP β γ δ (v l)) • Y σ - (kC (toPB.ck σ ^ w l) : IteratedPowerSeries K) • v l) q)) ∧
      (∀ l q, Deg k (wg cu (ThP T (v l) - dP β γ δ (v l) • y0 - (w l : IteratedPowerSeries K) • v l) q)) ∧
      ∀ u : Fin R → IteratedPowerSeries K, ∃ c : Fin N → K, ∀ q, Deg k (wg cu (u - ∑ l, (kC (c l) : IteratedPowerSeries K) • v l) q)
  classVectorEqSum : ∀ r, cu r = ∑ a ∈ S, kC (io (GaussFieldAbelConverse.zc p (nn r a))) * toPB.br a
  nn_0 : ∀ r, ∑ a ∈ S, nn r a = 0
  omegaLinearIndependent : LinearIndependent ℤ_[p] fun (i : Fin h) (r : Fin R) => ∑ a ∈ S, nn r a * a i
  form_alternating : ∀ i j : Fin h, ∑ r, (δ r i * ∑ a ∈ S, nn r a * a j + δ r j * ∑ a ∈ S, nn r a * a i) = 0
  h_pos : 0 < h
  classVectorDerivEqZero : dP β γ δ cu = 0
  cusp_eigen_or_tower : ThP T cu = (1 + kC lam * PowerSeries.C PowerSeries.X : IteratedPowerSeries K) • cu
  lam_F : lam ∈ F
  eb : ∃ (N : ℕ) (xs : Fin N → K) (ws : Fin N → Fin R → PowerSeries K),
    (∀ i, IsHolomorphicEigencycleModulo β (T.map restrictYZero) δ (fun r => restrictYZero (cu r)) (xs i) (ws i)) ∧
    LinearIndependent (PowerSeries K) (fun i => wg (fun r => restrictYZero (cu r)) (ws i)) ∧
    ∀ v : Fin R → PowerSeries K, dd β δ v = 0 → ∃ (c : PowerSeries K) (f : Fin N → PowerSeries K), c ≠ 0 ∧
      wg (fun r => restrictYZero (cu r)) (c • v - ∑ i, f i • ws i) = 0
  B_A : ∀ n i j, toPB.A n F (Bm i j) ∧ toPB.gn n (Bm i j) ≤ 1
  D0 : ∀ v v', dP β γ δ v = 0 → dP β γ δ v' = 0 → bP Bm v v' = - io2 (bP Bm v' v) ∧ bP Bm v cu = 0
  D1 : ∀ v v', dP β γ δ v = 0 → dP β γ δ v' = 0 →
    PlaneEulerOperator (bP Bm v v') + bP Bm v v' = bP Bm (ThP T v) v' + bP Bm v (ThP T v')
  Z_A : ∀ η ∈ Z, dP β γ δ η = 0 ∧ ∀ n r, toPB.A n F (η r) ∧ toPB.gn n (η r) ≤ 1
  Z_kos : ∀ r l : Fin R, ((toPB.br (δ r) - 1) • (Pi.single l 1 : Fin R → IteratedPowerSeries K) -
    (toPB.br (δ l) - 1) • (Pi.single r 1 : Fin R → IteratedPowerSeries K)) ∈ Z
  δ_ne : ∃ r, δ r ≠ 0
  D2 : ∀ q : Fin (R * R), ∃ η ∈ Z, ∀ v, dP β γ δ v = 0 → bP Bm v η = wg cu v q
  lft : ∃ (L : Matrix (Fin R) (Fin h) K) (TB : Matrix (Fin h) (Fin h) K),
    L * (Matrix.of fun (i : Fin h) (r : Fin R) => io (GaussFieldAbelConverse.zc p (δ r i))) * T.map (fun f => co f 0 0) =
      T.map (fun f => co f 0 0) ∧
    (Matrix.of fun (i : Fin h) (r : Fin R) => io (GaussFieldAbelConverse.zc p (δ r i))) * T.map (fun f => co f 0 0) =
      TB * Matrix.of fun (i : Fin h) (r : Fin R) => io (GaussFieldAbelConverse.zc p (δ r i))
  a12 : (∀ i : Fin h, ∑ r, io (GaussFieldAbelConverse.zc p (δ r i)) * co (cu r) 1 0 = 0) → ∀ r, co (cu r) 0 1 = 0
  lg : ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset K), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv β x y → y = x) ∧ ∀ n, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin R → IteratedPowerSeries K) (xs : Fin N → K),
      (∀ j, xs j ∈ XX ∧ (∀ r, toPB.A n ⊤ (w j r)) ∧ dP β γ δ (w j) = 0 ∧ IsPlaneEigenvectorModulo T cu (xs j) (w j)) ∧
      ∀ η ∈ Z, ∃ f : Fin N → IteratedPowerSeries K, (∀ j, toPB.A n ⊤ (f j)) ∧
        wg cu ((PowerSeries.X : IteratedPowerSeries K) • η - ∑ j, f j • w j) = 0 ∧
        ∀ q, toPB.sp n (wg cu (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j • w j) q) ≤ CE * (p : ℝ) ^ n

namespace ConstantClassModuloVectorData
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorData p h R)
def cu0 : Fin R → PowerSeries D.K := fun r => restrictYZero (D.cu r)
def Kx : Submodule D.K (Fin (R * R) → PowerSeries D.K) :=
  Submodule.span D.K (wg D.cu0 '' {w | IsHolomorphicEigencycleModulo D.β (D.T.map restrictYZero) D.δ D.cu0 D.x w})
def WedgeVanishingKernel : Submodule D.K (Fin (R * R) → PowerSeries D.K) :=
  Submodule.span D.K {e | e ∈ D.Kx ∧ ∀ q, PowerSeries.coeff 1 (e q) = 0}
def m : ℕ := Module.finrank D.K D.Kx
def d (v : Fin R → IteratedPowerSeries D.K) : IteratedPowerSeries D.K := dP D.β D.γ D.δ v
def IsHorizontalCycle₂ (n : ℕ) (F' : Subfield D.K) (w : Fin R → IteratedPowerSeries D.K) : Prop :=
  (∀ r, D.A n ⊤ (w r)) ∧ IsPlaneEigenvectorModulo D.T D.cu D.x w ∧ D.d w = 0 ∧ ∀ q, D.A n F' (wg D.cu w q)
def star (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : Fin R → IteratedPowerSeries D.K :=
  (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • (D.U σ *ᵥ fun r => D.a2 σ (v r))
end ConstantClassModuloVectorData

def kernelAtLeastHalfDimension (p : ℕ) [Fact p.Prime] : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorData p h R), D.m ≤ 2 * Module.finrank D.K D.WedgeVanishingKernel ∧
    ((∀ e ∈ D.WedgeVanishingKernel, ∀ ψ : AddChar (Fin h → ℤ_[p]) D.K, Tors D.β ψ → ∀ q, val D.β ψ (e q) = 0) → D.m = 0)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
