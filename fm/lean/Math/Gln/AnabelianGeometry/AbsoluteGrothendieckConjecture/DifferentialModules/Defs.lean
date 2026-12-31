import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable (CC : Type) [NontriviallyNormedField CC] (μ0 : ℝ) (r : ℕ)

structure Point where
  Ψ : Type
  [i1 : NontriviallyNormedField Ψ]
  [i2 : IsUltrametricDist Ψ]
  [i3 : CompleteSpace Ψ]
  [i4 : NormedAlgebra CC Ψ]
  D : Derivation CC Ψ Ψ
  D_le : ∀ f, ‖D f‖ ≤ μ0 * ‖f‖
  A : Matrix (Fin r) (Fin r) Ψ

attribute [instance] Point.i1 Point.i2 Point.i3 Point.i4
variable {CC μ0 r}

def PolynomialBoundedOnDiscs (Γ : Finset CC) (μ : ℝ) (P : Polynomial CC) (B : ℝ) : Prop :=
  ∀ γ ∈ Γ, ∀ k, ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k ≤ B
def IsSeparatedPointSet (Γ : Finset CC) (μ : ℝ) : Prop := ∀ x ∈ Γ, ∀ x' ∈ Γ, x ≠ x' → μ < ‖x - x'‖

namespace Point
variable (y : Point CC μ0 r)

def na : Module.End CC (Fin r → y.Ψ) where
  toFun w := (fun i => y.D (w i)) + y.A.mulVec w
  map_add' w w' := by
    funext i; simp [Matrix.mulVec_add]; ring
  map_smul' c w := by
    funext i; simp [Matrix.mulVec_smul]
def sh (x : CC) : Module.End CC (Fin r → y.Ψ) := y.na - x • 1
def Acts (Γ : Finset CC) (μ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (w : Fin r → y.Ψ), PolynomialBoundedOnDiscs Γ μ P B → ‖Polynomial.aeval y.na P w‖ ≤ K * B * ‖w‖
def GrowthSpace₂ (x : CC) (lam : ℝ) : Set (Fin r → y.Ψ) :=
  {w | ∀ s : ℝ, lam < s → ∃ K : ℝ, ∀ k : ℕ, ‖(y.sh x ^ k) w‖ ≤ K * s ^ k}
def IsGrowthSpaceCharPoly (x : CC) (lam : ℝ) (l : CC) (P : Polynomial y.Ψ) : Prop :=
  ∃ (m : ℕ) (b : Fin m → Fin r → y.Ψ) (U : Matrix (Fin m) (Fin m) y.Ψ), LinearIndependent y.Ψ b ∧
    (Submodule.span y.Ψ (Set.range b) : Set (Fin r → y.Ψ)) = y.GrowthSpace₂ x lam ∧
    (∀ j, y.sh x (b j) = l • ∑ i, U i j • b i) ∧ (∀ i j, ‖U i j‖ ≤ 1) ∧ P = U.charpoly
def Gauge (B A' : Matrix (Fin r) (Fin r) y.Ψ) : Prop := IsUnit B.det ∧ B.map y.D + y.A * B = B * A'
end Point

abbrev T1 (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : Type := tateAlgebraEqualRadius K 1 1

structure Edge (y : Point CC μ0 r) where
  K : Type
  [i1 : NontriviallyNormedField K]
  [i2 : IsUltrametricDist K]
  [i3 : CompleteSpace K]
  ι : T1 K →+* y.Ψ
  ι_norm : ∀ f, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) K)
  dense : ∀ (z : y.Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 K,
    (∃ pa : MvPolynomial (Fin 1) K, (a : MvPowerSeries (Fin 1) K) = pa) ∧
    (∃ pb : MvPolynomial (Fin 1) K, (b : MvPowerSeries (Fin 1) K) = pb) ∧ b ≠ 0 ∧ ‖z - ι a / ι b‖ < ε
  al : CC →+* T1 K
  embeddingAlgebraMap : ∀ c, ι (al c) = algebraMap CC y.Ψ c
  D : T1 K → T1 K
  ι_D : ∀ f, ι (D f) = y.D (ι f)
  A : Matrix (Fin r) (Fin r) (T1 K)
  gauge : ∃ B, y.Gauge B (A.map ι)

attribute [instance] Edge.i1 Edge.i2 Edge.i3

structure Tgt {y : Point CC μ0 r} (E : Edge y) (y' : Point CC μ0 r) where
  φ : T1 E.K →+* y'.Ψ
  φ_le : ∀ f, ‖φ f‖ ≤ ‖E.ι f‖
  phi_algebraMap₂ : ∀ c, φ (E.al c) = algebraMap CC y'.Ψ c
  φ_D : ∀ f, φ (E.D f) = y'.D (φ f)
  gauge : ∃ B, y'.Gauge B (E.A.map φ)

structure Ext (y y' : Point CC μ0 r) where
  j : y.Ψ →+* y'.Ψ
  j_norm : ∀ f, ‖j f‖ = ‖f‖
  j_algebraMap : ∀ c, j (algebraMap CC y.Ψ c) = algebraMap CC y'.Ψ c
  j_D : ∀ f, j (y.D f) = y'.D (j f)
  gauge : ∃ B, y'.Gauge B (y.A.map j)

structure Sym (y : Point CC μ0 r) (σ : CC ≃+* CC) (v : CC) where
  τ : y.Ψ →+* y.Ψ
  τ_norm : ∀ f, ‖τ f‖ = ‖f‖
  tau_algebraMap : ∀ c, τ (algebraMap CC y.Ψ c) = algebraMap CC y.Ψ (σ c)
  J : Matrix (Fin r) (Fin r) y.Ψ
  J_unit : IsUnit J.det
  comm : ∀ w, J.mulVec (fun i => τ (y.na w i)) = v • y.na (J.mulVec fun i => τ (w i))

structure Ix (m : ℕ) where
  n : ℕ
  a : Fin m → ℕ∞
  ok : ∀ i, a i = ⊤ ∨ a i ≤ n

def Adj {m : ℕ} (i : Fin m) (z z' : Ix m) : Prop := z'.n = z.n ∧ (∀ j, j ≠ i → z'.a j = z.a j) ∧ z.a i ≤ z'.a i

variable (CC μ0 r)
structure Fam (m : ℕ) where
  pt : Ix m → Point CC μ0 r
  ed : ∀ (z : Ix m) (i : Fin m), z.a i ≠ ⊤ → Edge (pt z)
  tg : ∀ (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (z' : Ix m), Adj i z z' → Tgt (ed z i hi) (pt z')
  dk : ∀ z : Ix m, z.a = ⊤ → Edge (pt z)
  td : ∀ (z : Ix m) (hz : z.a = ⊤) (z' : Ix m), z'.a = ⊤ → z'.n ≤ z.n → Tgt (dk z hz) (pt z')
  ev : ∀ (z : Ix m) (hz : z.a = ⊤), T1 (dk z hz).K →+* CC
  ev_le : ∀ z hz f, ‖ev z hz f‖ ≤ ‖(dk z hz).ι f‖
  ev_const₃ : ∀ z hz c, ev z hz ((dk z hz).al c) = c
  ev_res : ∀ z hz z' hz' hn f, ∃ f', (td z hz z' hz' hn).φ f = (dk z' hz').ι f' ∧ ev z' hz' f' = ev z hz f
  ph : ∀ z : Ix m, (∀ i, z.a i ≠ ⊤) → Point CC μ0 r
  ex : ∀ z hz, Ext (ph z hz) (pt z)
  G : Type
  Op : Set G → Prop
  Op_inter : ∀ H H', Op H → Op H' → Op (H ∩ H')
  ac : G → CC ≃+* CC
  ac_norm : ∀ σ c, ‖ac σ c‖ = ‖c‖
  v : G → CC
  v_near : ∀ η : ℝ, 0 < η → ∃ H, Op H ∧ ∀ σ ∈ H, ‖v σ - 1‖ ≤ η
  ac_near : ∀ (x : CC) (η : ℝ), 0 < η → ∃ H, Op H ∧ ∀ σ ∈ H, ‖ac σ x / v σ - x‖ ≤ η
  sP : ∀ z hz σ, Sym (ph z hz) (ac σ) (v σ)
  sD : ∀ z : Ix m, z.a = ⊤ → ∀ σ, Sym (pt z) (ac σ) (v σ)
  sD_ev : ∀ z hz σ f, ∃ f', (sD z hz σ).τ ((dk z hz).ι f) = (dk z hz).ι f' ∧ ev z hz f' = ac σ (ev z hz f)
variable {CC μ0 r}

namespace Fam
variable {m : ℕ} (S : Fam CC μ0 r m)

def HasUniformDiscAtZero : Prop := ∃ la : ℝ, 0 < la ∧ ∀ z : Ix m, z.a = 0 → (S.pt z).Acts {0} la

def AlmostInvariantAlmostConstant₂ : Prop := ∀ H, S.Op H → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ε' : ℝ, ε' < 1 ∧ ∀ a : Fin m → ℕ,
    ∃ (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop) (a1 n1 : ℕ),
    (∀ (z : Ix m) (hz : ∀ i, z.a i ≠ ⊤), (∀ i, z.a i = a i) → n1 ≤ z.n → ∀ (κ : CC) (f : (S.ph z hz).Ψ), κ ≠ 0 →
      ‖f‖ ≤ ‖κ‖ → (∀ σ ∈ H, ‖(S.sP z hz σ).τ f - f‖ ≤ ε * ‖κ‖) → Low z (κ⁻¹ • (S.ex z hz).j f)) ∧
    (∀ z f f', Low z f → ‖f'‖ ≤ 1 → ‖f - f'‖ ≤ ε → Low z f') ∧
    (∀ z i hi z' (h : Adj i z z') f, z'.a i = ⊤ → Low z ((S.ed z i hi).ι f) → Low z' ((S.tg z i hi z' h).φ f) ∧
      ∀ z'' (h'' : Adj i z z''), (a1 : ℕ∞) ≤ z''.a i → ∀ c : CC,
        ‖(S.tg z i hi z'' h'').φ f - algebraMap CC _ c‖ ≤ max ε' ‖(S.tg z i hi z' h).φ f - algebraMap CC _ c‖) ∧
    ∀ (z' : Ix m) (hz' : z'.a = ⊤), ∃ ν : ℕ, ∀ (z : Ix m) (hz : z.a = ⊤) (hn : z'.n ≤ z.n) f, ν ≤ z.n →
      Low z ((S.dk z hz).ι f) → ‖(S.td z hz z' hz' hn).φ f - algebraMap CC _ (S.ev z hz f)‖ ≤ ε'

def Splits (μ : ℝ) : Prop := ∃ (Γ : Finset CC) (a : Fin m → ℕ) (n2 : ℕ),
  ∀ z : Ix m, (∀ i, (a i : ℕ∞) ≤ z.a i) → n2 ≤ z.n → (S.pt z).Acts Γ μ
end Fam

def FamilySplitting₂ : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 μ : ℝ) (r m : ℕ) (S : Fam CC μ0 r m), 0 < μ0 → μ0 < μ → S.HasUniformDiscAtZero → S.AlmostInvariantAlmostConstant₂ → S.Splits μ

end
end AbsoluteGrothendieck.DifferentialModuleFamily
