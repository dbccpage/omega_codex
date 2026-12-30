import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane Filter Topology Matrix
noncomputable section


open Classical in
structure PDc (p : ℕ) [Fact p.Prime] (h R : ℕ) extends PB p h where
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
  cu : Fin R → IteratedPowerSeries K
  cuspVectorBounded : ∀ n r, toPB.A n F (cu r) ∧ toPB.gn n (cu r) ≤ 1
  cuspVectorClosed : dP β γ δ cu = 0
  cusp_eigen_or_tower : IsThetaEigenvector T 0 cu
  x_ne : ¬ Eqv β 0 x
  D2 : ∃ (a : Fin h → ℤ_[p]) (la : Fin R → IteratedPowerSeries K) (η : Fin R → Fin R → IteratedPowerSeries K), a ≠ 0 ∧
    (∀ n r, toPB.A n F (la r)) ∧ ∑ r, la r * cu r = toPB.br a - 1 ∧
    (∀ n k r, toPB.A n F (η k r) ∧ toPB.gn n (η k r) ≤ 1) ∧ (∀ k, dP β γ δ (η k) = 0) ∧
    ∀ v, dP β γ δ v = 0 → ∃ t : IteratedPowerSeries K, ∀ k, bP Bm v (η k) = (toPB.br a - 1) * v k - t * cu k
  pairing_nondegenerate : ∀ w ∈ KK β (T.map restrictYZero) δ x, (∀ w' ∈ KK β (T.map restrictYZero) δ x, b0 Bm w w' = 0) → w = 0
  pairing_symm : ∀ w ∈ KK β (T.map restrictYZero) δ x, ∀ w' ∈ KK β (T.map restrictYZero) δ x, b0 Bm w w' = b0 Bm w' w
  kernelPairCondition : ∀ w ∈ KK β (T.map restrictYZero) δ x, ∀ w' ∈ KK β (T.map restrictYZero) δ x,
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

namespace PDc
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDc p h R)
def Kx : Submodule D.K (Fin R → PowerSeries D.K) := KK D.β (D.T.map restrictYZero) D.δ D.x
def OneCuspConstantCoeffKernel : Submodule D.K (Fin R → PowerSeries D.K) :=
  Submodule.span D.K {w | w ∈ D.Kx ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0}
def m : ℕ := Module.finrank D.K D.Kx
def d (v : Fin R → IteratedPowerSeries D.K) : IteratedPowerSeries D.K := dP D.β D.γ D.δ v
def IsHorizontalCycle (n : ℕ) (F' : Subfield D.K) (w : Fin R → IteratedPowerSeries D.K) : Prop :=
  (∀ r, D.A n F' (w r)) ∧ IsThetaEigenvector D.T D.x w ∧ D.d w = 0
def star (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : Fin R → IteratedPowerSeries D.K :=
  (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • (D.U σ *ᵥ fun r => D.a2 σ (v r))
def OnCuspLine (w : Fin R → PowerSeries D.K) : Prop := ∀ ψ : AddChar (Fin h → ℤ_[p]) D.K, Tors D.β ψ →
  ∃ c : D.K, ∀ r, val D.β ψ (w r) = c * val D.β ψ (restrictYZero (D.cu r))
end PDc

def oneCuspVectorKernelBound (p : ℕ) [Fact p.Prime] : Prop := ∀ (h R : ℕ) (D : PDc p h R), D.m ≤ 2 * Module.finrank D.K D.OneCuspConstantCoeffKernel ∧
    ((∀ w ∈ D.OneCuspConstantCoeffKernel, D.OnCuspLine w) → D.m = 0)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
