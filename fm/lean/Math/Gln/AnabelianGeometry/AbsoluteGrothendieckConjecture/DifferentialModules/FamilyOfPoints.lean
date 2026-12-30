import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormalGroupConnection

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {m : ℕ}
def dead (a : Fin m → ℕ∞) : Fin (m + 1) → Prop := fun j => ∃ i : Fin m, j = i.succ ∧ a i = ⊤
def Ix.top (z : Ix m) (i : Fin m) : Ix m :=
  ⟨z.n, Function.update z.a i ⊤, fun j => by
    by_cases h : j = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using z.ok j⟩
theorem adj_refl (i : Fin m) (z : Ix m) : Adj i z z := ⟨rfl, fun _ _ => rfl, le_rfl⟩
@[reducible] def Point.wi (y : Point CC μ0 0) {r : ℕ} (A : Matrix (Fin r) (Fin r) y.Ψ) : Point CC μ0 r :=
  { Ψ := y.Ψ, D := y.D, D_le := y.D_le, A := A }
end

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

structure Tw0 (S : Con p CC μ0 m k r) where
  fd : Ix m → Point CC μ0 0
  pl : ∀ z : Ix m, FaceGaussPointField (CC := CC) (fd z).Ψ (dead z.a) (S.rad z.n z.a)
  D_ev : ∀ z, ∀ y ∈ (pl z).L, S.D y ∈ (pl z).L ∧ (fd z).D ((pl z).ev y) = (pl z).ev (S.D y)
  τ : ∀ z, S.G → ((fd z).Ψ →+* (fd z).Ψ)
  τ_norm : ∀ z σ y, ‖τ z σ y‖ = ‖y‖
  τ_ev : ∀ z σ, ∀ y ∈ (pl z).L, S.τK σ y ∈ (pl z).L ∧ τ z σ ((pl z).ev y) = (pl z).ev (S.τK σ y)
  tau_algebraMap : ∀ z σ c, τ z σ (algebraMap CC _ c) = algebraMap CC _ (S.ac σ c)
  τ_D : ∀ z σ y, τ z σ ((fd z).D y) = S.v σ • (fd z).D (τ z σ y)

structure Tw1 (S : Con p CC μ0 m k r) extends Tw0 S where
  Φ : Ix m → Point CC μ0 0
  j : ∀ z, (Φ z).Ψ →+* (fd z).Ψ
  j_norm : ∀ z y, ‖j z y‖ = ‖y‖
  j_algebraMap : ∀ z c, j z (algebraMap CC _ c) = algebraMap CC _ c
  j_D : ∀ z y, j z ((Φ z).D y) = (fd z).D (j z y)
  τΦ : ∀ z, S.G → ((Φ z).Ψ →+* (Φ z).Ψ)
  j_τ : ∀ z σ y, j z (τΦ z σ y) = τ z σ (j z y)
  j_range : ∀ z, Set.range (j z) = closure {y | ∃ f ∈ S.Dg, ∃ g ∈ S.Dg, y = (pl z).ev (ik f) / (pl z).ev (ik g)}

structure Tw2 (S : Con p CC μ0 m k r) extends Tw1 S where
  ϱ : Ix m → Fin (m + 1) → CC
  ϱ_norm : ∀ z i, ‖ϱ z i‖ = S.rad z.n z.a i
  φ : ∀ (z : Ix m) (i : Fin m), z.a i ≠ ⊤ → ∀ z' : Ix m, Adj i z z' → (T1 (fd (z.top i)).Ψ →+* (fd z').Ψ)
  φ_is : ∀ z i hi z' h, IsPhi (pl (z.top i)) (pl z') i.succ (ϱ z i.succ) (φ z i hi z' h)
  φ_norm : ∀ z i hi t, ‖φ z i hi z (adj_refl i z) t‖ = nT t
  φ_dense : ∀ z i hi (y : (fd z).Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 (fd (z.top i)).Ψ,
    (∃ pa : MvPolynomial (Fin 1) (fd (z.top i)).Ψ, (a : MvPowerSeries (Fin 1) (fd (z.top i)).Ψ) = pa) ∧
    (∃ pb : MvPolynomial (Fin 1) (fd (z.top i)).Ψ, (b : MvPowerSeries (Fin 1) (fd (z.top i)).Ψ) = pb) ∧ b ≠ 0 ∧
    ‖y - φ z i hi z (adj_refl i z) a / φ z i hi z (adj_refl i z) b‖ < ε
  phi_algebraMap₂ : ∀ z i hi z' h c, φ z i hi z' h (cT _ (algebraMap CC _ c)) = algebraMap CC _ c
  φ_top : ∀ z i hi h t, φ z i hi (z.top i) h t = z0 _ t
  φ_lift : ∀ z i hi f, Cv (dead z.a) (S.rad z.n z.a) f → ∃ t, ∀ z' h, φ z i hi z' h t = (pl z').ev (ik f)
  φ_q : ∀ z i hi, ∃ t, ∀ z' h, φ z i hi z' h t * (pl z').ev (ik S.q) = 1
  DT : ∀ (z : Ix m) (i : Fin m), z.a i ≠ ⊤ → T1 (fd (z.top i)).Ψ → T1 (fd (z.top i)).Ψ
  φ_D : ∀ z i hi z' h t, φ z i hi z' h (DT z i hi t) = (fd z').D (φ z i hi z' h t)
  p0 : FaceGaussPointField (CC := CC) (m := m) CC (fun _ => True) fun _ => 1
  ψ : ∀ z : Ix m, z.a = ⊤ → ∀ z' : Ix m, z'.a = ⊤ → z'.n ≤ z.n → (T1 CC →+* (fd z').Ψ)
  ψ_is : ∀ z hz z' hz' hn, IsPhi p0 (pl z') 0 (ϱ z 0) (ψ z hz z' hz' hn)
  ψ_norm : ∀ z hz t, ‖ψ z hz z hz le_rfl t‖ = nT t
  ψ_dense : ∀ z hz (y : (fd z).Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 CC,
    (∃ pa : MvPolynomial (Fin 1) CC, (a : MvPowerSeries (Fin 1) CC) = pa) ∧
    (∃ pb : MvPolynomial (Fin 1) CC, (b : MvPowerSeries (Fin 1) CC) = pb) ∧ b ≠ 0 ∧
    ‖y - ψ z hz z hz le_rfl a / ψ z hz z hz le_rfl b‖ < ε
  psi_algebraMap₃ : ∀ z hz z' hz' hn c, ψ z hz z' hz' hn (cT CC c) = algebraMap CC _ c
  ψ_lift : ∀ z hz f, Cv (dead z.a) (S.rad z.n z.a) f → ∃ t, z0 CC t = MvPowerSeries.constantCoeff f ∧
    ∀ z' hz' hn, ψ z hz z' hz' hn t = (pl z').ev (ik f)
  ψ_res : ∀ z hz z' hz' hn t, ∃ t', ψ z hz z' hz' hn t = ψ z' hz' z' hz' le_rfl t' ∧ z0 CC t' = z0 CC t
  ψ_τ : ∀ z hz σ t, ∃ t', τ z σ (ψ z hz z hz le_rfl t) = ψ z hz z hz le_rfl t' ∧ z0 CC t' = S.ac σ (z0 CC t)
  DD : ∀ z : Ix m, z.a = ⊤ → T1 CC → T1 CC
  ψ_D : ∀ z hz z' hz' hn t, ψ z hz z' hz' hn (DD z hz t) = (fd z').D (ψ z hz z' hz' hn t)
  z0_le : ∀ t : T1 CC, ‖z0 CC t‖ ≤ nT t

namespace Tw0
variable {S : Con p CC μ0 m k r} (W : Tw0 S)
def mat (z : Ix m) (M : Matrix (Fin k) (Fin k) (PS m CC)) : Matrix (Fin k) (Fin k) (W.fd z).Ψ :=
  (S.mK 0 M).map (W.pl z).ev
def Frame (z : Ix m) (b : Matrix (Fin k) (Fin r) (W.fd z).Ψ) (c : Matrix (Fin r) (Fin k) (W.fd z).Ψ) : Prop :=
  c * b = 1 ∧ b * c = W.mat z S.e
def pt (z : Ix m) (b : Matrix (Fin k) (Fin r) (W.fd z).Ψ) (c : Matrix (Fin r) (Fin k) (W.fd z).Ψ) : Point CC μ0 r :=
  (W.fd z).wi (c * (b.map (W.fd z).D + W.mat z S.A * b))
end Tw0

structure GaussPointFamilyWithModules (S : Con p CC μ0 m k r) extends Tw2 S where
  b : ∀ z, Matrix (Fin k) (Fin r) (fd z).Ψ
  c : ∀ z, Matrix (Fin r) (Fin k) (fd z).Ψ
  frame : ∀ z, toTw0.Frame z (b z) (c z)
  AT : ∀ (z : Ix m) (i : Fin m), z.a i ≠ ⊤ → Matrix (Fin r) (Fin r) (T1 (fd (z.top i)).Ψ)
  AT_g : ∀ z i hi z' h, ∃ B, (toTw0.pt z' (b z') (c z')).Gauge B ((AT z i hi).map (φ z i hi z' h))
  AD : ∀ z : Ix m, z.a = ⊤ → Matrix (Fin r) (Fin r) (T1 CC)
  AD_g : ∀ z hz z' hz' hn, ∃ B, (toTw0.pt z' (b z') (c z')).Gauge B ((AD z hz).map (ψ z hz z' hz' hn))
  AP : ∀ z, Matrix (Fin r) (Fin r) (Φ z).Ψ
  AP_g : ∀ z, ∃ B, (toTw0.pt z (b z) (c z)).Gauge B ((AP z).map (j z))
  sP : ∀ z σ, Sym ((Φ z).wi (AP z)) (S.ac σ) (S.v σ)
  symmetry_tau : ∀ z σ, (sP z σ).τ = τΦ z σ
  sD : ∀ z σ, Sym (toTw0.pt z (b z) (c z)) (S.ac σ) (S.v σ)
  sD_τ : ∀ z σ, (sD z σ).τ = τ z σ

def GaussPointFamilyWithModules.fam {S : Con p CC μ0 m k r} (W : GaussPointFamilyWithModules S) : Fam CC μ0 r m where
  pt z := W.toTw0.pt z (W.b z) (W.c z)
  ed z i hi :=
    { K := (W.fd (z.top i)).Ψ
      ι := W.φ z i hi z (adj_refl i z)
      ι_norm := W.φ_norm z i hi
      dense := W.φ_dense z i hi
      al := (cT _).comp (algebraMap CC _)
      embeddingAlgebraMap := W.phi_algebraMap₂ z i hi z _
      D := W.DT z i hi
      ι_D := W.φ_D z i hi z _
      A := W.AT z i hi
      gauge := W.AT_g z i hi z _ }
  tg z i hi z' h :=
    { φ := W.φ z i hi z' h
      φ_le := fun t => ((W.φ_is z i hi z' h).1 t).trans (W.φ_norm z i hi t).ge
      phi_algebraMap₂ := W.phi_algebraMap₂ z i hi z' h
      φ_D := W.φ_D z i hi z' h
      gauge := W.AT_g z i hi z' h }
  dk z hz :=
    { K := CC
      ι := W.ψ z hz z hz le_rfl
      ι_norm := W.ψ_norm z hz
      dense := W.ψ_dense z hz
      al := cT CC
      embeddingAlgebraMap := W.psi_algebraMap₃ z hz z hz _
      D := W.DD z hz
      ι_D := W.ψ_D z hz z hz _
      A := W.AD z hz
      gauge := W.AD_g z hz z hz _ }
  td z hz z' hz' hn :=
    { φ := W.ψ z hz z' hz' hn
      φ_le := fun t => ((W.ψ_is z hz z' hz' hn).1 t).trans (W.ψ_norm z hz t).ge
      phi_algebraMap₂ := W.psi_algebraMap₃ z hz z' hz' hn
      φ_D := W.ψ_D z hz z' hz' hn
      gauge := W.AD_g z hz z' hz' hn }
  ev _ _ := z0 CC
  ev_le z hz t := (W.z0_le t).trans (W.ψ_norm z hz t).ge
  ev_const₃ _ _ c := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.C c : MvPowerSeries (Fin 1) CC) = c
    simp
  ev_res := W.ψ_res
  ph z _ := (W.Φ z).wi (W.AP z)
  ex z _ := { j := W.j z, j_norm := W.j_norm z, j_algebraMap := W.j_algebraMap z, j_D := W.j_D z, gauge := W.AP_g z }
  G := S.G
  Op := S.Op
  Op_inter := S.Op_inter
  ac := S.ac
  ac_norm := S.ac_norm
  v := S.v
  v_near := S.v_near
  ac_near := S.ac_near
  sP z _ σ := W.sP z σ
  sD z _ σ := W.sD z σ
  sD_ev z hz σ t := by rw [W.sD_τ]; exact W.ψ_τ z hz σ t

variable (p CC μ0 m k r)
def OneVariableSubstitution : Prop := ∀ u : Fin (m + 1) → PowerSeries CC, (∀ i, PowerSeries.constantCoeff (u i) = 0) →
    (∃ h : PS m CC →+* PS m CC, (∀ f, h f = sb u f) ∧ (∀ c, h (MvPowerSeries.C c) = MvPowerSeries.C c) ∧
      (∀ i, h (MvPowerSeries.X i) = inV i (u i)) ∧
      ∀ i (g : PowerSeries CC), h (inV i g) = inV i (PowerSeries.subst (u i) g)) ∧
    (∀ S f, kill S (sb u f) = sb u (kill S f)) ∧
    ∀ ρ ρ' : Fin (m + 1) → ℝ, (∀ i, 0 < ρ i) → (∀ i, 0 < ρ' i) → (∀ i, BoundedOnClosedDisc (ρ' i) (u i) (ρ i)) →
      ∀ f, MvPowerSeries.IsRestricted ρ f → MvPowerSeries.IsRestricted ρ' (sb u f) ∧
        polyradiusGaussNorm ρ' (sb u f) ≤ polyradiusGaussNorm ρ f ∧
        ((∀ i, ‖PowerSeries.coeff 1 (u i)‖ * ρ' i = ρ i ∧
          ∀ n, 2 ≤ n → ‖PowerSeries.coeff n (u i)‖ * ρ' i ^ n < ρ i) → polyradiusGaussNorm ρ' (sb u f) = polyradiusGaussNorm ρ f)
def OneVariableSeriesInclusion : Prop := ∀ (i : Fin (m + 1)) (g : PowerSeries CC),
    (∀ I : Fin (m + 1) →₀ ℕ, MvPowerSeries.coeff I (inV i g : PS m CC) =
      if I = Finsupp.single i (I i) then PowerSeries.coeff (I i) g else 0) ∧
    (∀ S : Fin (m + 1) → Prop, (¬ S i → kill S (inV i g) = inV i g) ∧
      (S i → kill S (inV i g) = MvPowerSeries.C (PowerSeries.constantCoeff g))) ∧
    ∀ (ρ : Fin (m + 1) → ℝ) (K : ℝ), (∀ j, 0 < ρ j) →
      (BoundedOnClosedDisc (ρ i) g K ↔ MvPowerSeries.IsRestricted ρ (inV i g : PS m CC) ∧ polyradiusGaussNorm ρ (inV i g : PS m CC) ≤ K)
def ThirdAuxiliaryStatement : Prop := ∀ S : Con p CC μ0 m k r, Nonempty (Tw0 S)
def PointFamilySubfieldsExist : Prop := ∀ (S : Con p CC μ0 m k r) (W : Tw0 S), ∃ W1 : Tw1 S, W1.toTw0 = W
def TowerFieldIsUnionOfCurveFields : Prop := ∀ (S : Con p CC μ0 m k r) (W : Tw1 S), ∃ W2 : Tw2 S, W2.toTw1 = W
def PointFamilyModulesExist : Prop := ∀ (S : Con p CC μ0 m k r) (W : Tw2 S), S.Conn → S.Lat → ∃ W3 : GaussPointFamilyWithModules S, W3.toTw2 = W
def AuxiliaryStatement₂ : Prop := ∀ (S : Con p CC μ0 m k r) (W : GaussPointFamilyWithModules S), ‖(p : CC)‖ = (p : ℝ)⁻¹ → S.AlmostInvariantQuotientsLowLevel → W.fam.AlmostInvariantAlmostConstant₂
def FamilyBoundAndSplitting : Prop := ∀ (S : Con p CC μ0 m k r) (W : GaussPointFamilyWithModules S), S.Conn → (0 < μ0 → S.HasBoundedConnectionGrowth → W.fam.HasUniformDiscAtZero) ∧
    ∀ μ, W.fam.Splits μ → S.Splits μ

end
end AbsoluteGrothendieck.DifferentialModuleFamily
