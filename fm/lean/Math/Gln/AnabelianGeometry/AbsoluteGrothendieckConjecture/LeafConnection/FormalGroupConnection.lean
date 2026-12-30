import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section Series
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

def inV (i : Fin (m + 1)) (f : PowerSeries CC) : PS m CC :=
  PowerSeries.subst (MvPowerSeries.X i : PS m CC) f
def BoundedOnClosedDisc (ρ : ℝ) (f : PowerSeries CC) (K : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ‖PowerSeries.coeff n f‖ * ρ ^ n) atTop (𝓝 0) ∧ ∀ n, ‖PowerSeries.coeff n f‖ * ρ ^ n ≤ K
def IsIntegralNoConstantTerm (f : PowerSeries CC) : Prop := PowerSeries.constantCoeff f = 0 ∧ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1
def ConvergesOnOpenPolydisc₃ (f : PS m CC) : Prop := ∀ ρ : Fin (m + 1) → ℝ, (∀ i, 0 < ρ i ∧ ρ i < 1) → MvPowerSeries.IsRestricted ρ f
open Classical in
def sp (a : Fin m → ℕ∞) (f : PS m CC) : PS m CC :=
  fun I => if ∀ i : Fin m, a i = ⊤ → I i.succ = 0 then MvPowerSeries.coeff I f else 0
def sb (u : Fin (m + 1) → PowerSeries CC) (f : PS m CC) : PS m CC :=
  MvPowerSeries.subst (fun i => inV i (u i)) f
def IsBoundedFraction₂ (a : Fin m → ℕ∞) (ρ : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ f g : PS m CC, MvPowerSeries.IsRestricted ρ f ∧ MvPowerSeries.IsRestricted ρ g ∧ sp a f = f ∧ sp a g = g ∧
    g ≠ 0 ∧ x * ik g = ik f ∧ polyradiusGaussNorm ρ f ≤ K * polyradiusGaussNorm ρ g
end Series

structure Grp (p : ℕ) (CC : Type) [NontriviallyNormedField CC] (m : ℕ) where
  l : Fin (m + 1) → PowerSeries CC
  l_zero : ∀ i, PowerSeries.constantCoeff (l i) = 0
  l_one : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0
  l_conv : ∀ i (ρ : ℝ), 0 < ρ → ρ < 1 → ∃ K, BoundedOnClosedDisc ρ (l i) K
  pp : Fin (m + 1) → PowerSeries CC
  mulBySeriesIntegral : ∀ i, IsIntegralNoConstantTerm (pp i)
  mulBySeriesLog : ∀ i, PowerSeries.subst (pp i) (l i) = PowerSeries.C (p : CC) * l i
  ρ : Fin (m + 1) → ℕ → ℝ
  ρ_pos : ∀ i n, 0 < ρ i n
  ρ_lt : ∀ i n, ρ i n < 1
  ρ_norm : ∀ i n, ∃ t : CC, ‖t‖ = ρ i n
  ρ_mono : ∀ i, Monotone (ρ i)
  ρ_lim : ∀ i, Tendsto (ρ i) atTop (𝓝 1)
  mulBySeriesLe : ∀ i n, BoundedOnClosedDisc (ρ i (n + 1)) (pp i) (ρ i n)
  exists_pow_small₂ : ∀ i (η : ℝ), 0 < η → ∃ b : ℕ, ∀ n k, n + b ≤ k →
    BoundedOnClosedDisc (ρ i n) ((fun f => PowerSeries.subst (pp i) f)^[k] PowerSeries.X) η

namespace Grp
variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] {m : ℕ} (Q : Grp p CC m)
def rad (n : ℕ) (a : Fin m → ℕ∞) : Fin (m + 1) → ℝ := Fin.cons (Q.ρ 0 n) fun i => Q.ρ i.succ (n - (a i).toNat)
def nm (n : ℕ) (a : Fin m → ℕ∞) (f : PS m CC) : ℝ := polyradiusGaussNorm (Q.rad n a) f
def s : PS m CC := inV 0 (Q.l 0)
def P (f : PS m CC) : PS m CC := sb Q.pp f
end Grp

def FiniteEntriesLe {m : ℕ} (n : ℕ) (a : Fin m → ℕ∞) : Prop := ∀ i, a i = ⊤ ∨ a i ≤ n
def fin {m : ℕ} (a : Fin m → ℕ) : Fin m → ℕ∞ := fun i => a i

structure Con (p : ℕ) (CC : Type) [NontriviallyNormedField CC] (μ0 : ℝ) (m k r : ℕ) extends Grp p CC m where
  P_iso : ∀ n (a : Fin m → ℕ) f, (∀ i, a i ≤ n) → MvPowerSeries.IsRestricted (toGrp.rad n (fin a)) f →
    toGrp.nm (n + 1) (fin a) (toGrp.P f) = toGrp.nm n (fin a) f
  hh : Fin (m + 1) → PowerSeries CC
  auxSeriesZero : ∀ i, PowerSeries.constantCoeff (hh i) = 0
  auxSeriesLe : ∀ n a, FiniteEntriesLe n a → ∀ i, BoundedOnClosedDisc (toGrp.rad n a i) (hh i) (μ0 * toGrp.nm n a toGrp.s * toGrp.rad n a i)
  coeff_boundedOnClosedDisc : ∀ i (ρ : ℝ), 0 < ρ → ρ < 1 → ∃ K, BoundedOnClosedDisc ρ (hh i) K
  h0 : PowerSeries CC
  coeff_zero_eq₂ : hh 0 = toGrp.l 0 * h0
  h0_conv : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ K, BoundedOnClosedDisc ρ h0 K
  D : Derivation CC (LeafSeriesFractionField m CC) (LeafSeriesFractionField m CC)
  Derivation_embedding : ∀ f, ik toGrp.s * D (ik f) = ik (∑ i, inV i (hh i) * MvPowerSeries.pderiv (R := CC) i f)
  Dg : Subring (PS m CC)
  Subring_converges : ∀ f ∈ Dg, ConvergesOnOpenPolydisc₃ f
  Const_mem_subring : ∀ c, MvPowerSeries.C c ∈ Dg
  S_mem_subring : toGrp.s ∈ Dg
  Derivation_mem_subring₃ : ∀ f ∈ Dg, ∑ i, inV i (hh i) * MvPowerSeries.pderiv (R := CC) i f ∈ Dg
  q : PS m CC
  q_mem : q ∈ Dg
  q_dom : ∀ n a, FiniteEntriesLe n a → toGrp.nm n a (q - sp ⊤ q) < toGrp.nm n a (sp ⊤ q)
  N : ℕ
  e : Matrix (Fin k) (Fin k) (PS m CC)
  A : Matrix (Fin k) (Fin k) (PS m CC)
  e_mem : ∀ i j, e i j ∈ Dg
  A_mem : ∀ i j, A i j ∈ Dg
  e_idem : e * e = q ^ N • e
  e_tr : e.trace = (r : PS m CC) * q ^ N
  G : Type
  Op : Set G → Prop
  Op_inter : ∀ H H', Op H → Op H' → Op (H ∩ H')
  ac : G → CC ≃+* CC
  ac_norm : ∀ σ c, ‖ac σ c‖ = ‖c‖
  v : G → CC
  v_near : ∀ η : ℝ, 0 < η → ∃ H, Op H ∧ ∀ σ ∈ H, ‖v σ - 1‖ ≤ η
  ac_near : ∀ (x : CC) (η : ℝ), 0 < η → ∃ H, Op H ∧ ∀ σ ∈ H, ‖ac σ x / v σ - x‖ ≤ η
  u : G → Fin (m + 1) → PowerSeries CC
  u_int : ∀ σ i, IsIntegralNoConstantTerm (u σ i) ∧ ‖PowerSeries.coeff 1 (u σ i)‖ = 1
  τ : G → PS m CC ≃+* PS m CC
  τ_eq : ∀ σ f, τ σ f = sb (u σ) (MvPowerSeries.map (ac σ : CC →+* CC) f)
  action_mem_subring_iff : ∀ σ f, τ σ f ∈ Dg ↔ f ∈ Dg
  τK : G → LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC
  fieldAction_embedding : ∀ σ f, τK σ (ik f) = ik (τ σ f)
  τK_D : ∀ σ x, τK σ (D x) = ik (MvPowerSeries.C (v σ)) * D (τK σ x)
  J : G → Matrix (Fin k) (Fin k) (PS m CC)
  J' : G → Matrix (Fin k) (Fin k) (PS m CC)
  J_mem : ∀ σ i j, J σ i j ∈ Dg ∧ J' σ i j ∈ Dg
  J_e : ∀ σ, e * J σ * e.map (τ σ) = q ^ N • (J σ * e.map (τ σ))
  J_inv : ∀ σ, ∃ M : ℕ, J' σ * J σ * e.map (τ σ) = (q * τ σ q) ^ M • e.map (τ σ)

namespace Con
variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {m k r : ℕ} (S : Con p CC μ0 m k r)

def mK (a : Fin m → ℕ∞) (M : Matrix (Fin k) (Fin k) (PS m CC)) : Matrix (Fin k) (Fin k) (LeafSeriesFractionField m CC) :=
  M.map fun f => ik (sp a f) / ik (sp a S.q) ^ S.N
def na (a : Fin m → ℕ∞) (w : Fin k → LeafSeriesFractionField m CC) : Fin k → LeafSeriesFractionField m CC := (fun i => S.D (w i)) + (S.mK a S.A).mulVec w
def pol (a : Fin m → ℕ∞) (P : Polynomial CC) (w : Fin k → LeafSeriesFractionField m CC) : Fin k → LeafSeriesFractionField m CC :=
  P.sum fun j c => (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • (S.na a)^[j] w
def In (a : Fin m → ℕ∞) (w : Fin k → LeafSeriesFractionField m CC) : Prop := (S.mK a S.e).mulVec w = w
def g (σ : S.G) (w : Fin k → LeafSeriesFractionField m CC) : Fin k → LeafSeriesFractionField m CC := (S.mK 0 (S.J σ)).mulVec fun i => S.τK σ (w i)

def Conn : Prop := (∀ w, S.In 0 w → S.In 0 (S.na 0 w)) ∧
  ∀ σ w, S.In 0 w → S.g σ (S.na 0 w) = (ik (MvPowerSeries.C (S.v σ)) : LeafSeriesFractionField m CC) • S.na 0 (S.g σ w)
def HasBoundedConnectionGrowth : Prop := ∃ la : ℝ, 0 < la ∧ ∀ n, ∃ K : ℝ, ∀ (t : ℕ) (j i : Fin k),
  IsBoundedFraction₂ 0 (S.rad n 0) ((S.na 0)^[t] (fun l => S.mK 0 S.e l j) i) (K * la ^ t)
def Lat : Prop := ∀ n, ∃ (b : Fin r → Fin k → LeafSeriesFractionField m CC) (B : Matrix (Fin r) (Fin r) (PS m CC)),
  LinearIndependent (LeafSeriesFractionField m CC) b ∧ (∀ j, S.In ⊤ (b j) ∧ ∀ i, ∃ K, IsBoundedFraction₂ ⊤ (S.rad n ⊤) (b j i) K) ∧
  (∀ i j, MvPowerSeries.IsRestricted (S.rad n ⊤) (B i j) ∧ sp ⊤ (B i j) = B i j) ∧
  ∀ j, S.na ⊤ (b j) = ∑ i, (ik (B i j) : LeafSeriesFractionField m CC) • b i
def AlmostInvariantQuotientsLowLevel : Prop := ∀ H, S.Op H → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ e : ℕ, ∀ a : Fin m → ℕ, ∃ n1 : ℕ, (∀ i, a i ≤ n1) ∧
  ∀ (t : ℕ) (κ : CC) (x y : PS m CC), κ ≠ 0 → x ∈ S.Dg → y ∈ S.Dg → y ≠ 0 →
    S.nm (n1 + t) (fin a) x ≤ ‖κ‖ * S.nm (n1 + t) (fin a) y →
    (∀ σ ∈ H, S.nm (n1 + t) (fin a) (S.τ σ x * y - x * S.τ σ y) ≤ ε * ‖κ‖ * S.nm (n1 + t) (fin a) y ^ 2) →
    ∃ x0 y0 : PS m CC, ConvergesOnOpenPolydisc₃ x0 ∧ ConvergesOnOpenPolydisc₃ y0 ∧ y0 ≠ 0 ∧
      S.nm (n1 + t) (fin a) (x ^ p ^ e * S.P^[t] y0 - MvPowerSeries.C (κ ^ p ^ e) * y ^ p ^ e * S.P^[t] x0) ≤
        (p : ℝ)⁻¹ * (‖κ‖ * S.nm (n1 + t) (fin a) y) ^ p ^ e * S.nm n1 (fin a) y0
def Splits (μ : ℝ) : Prop := ∃ (Γ : Finset CC) (a0 : Fin m → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin m → ℕ∞), FiniteEntriesLe n a →
  (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → ∃ K0 : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (w : Fin k → LeafSeriesFractionField m CC) (K : ℝ),
    PLe Γ μ P B → S.In a w → (∀ i, IsBoundedFraction₂ a (S.rad n a) (w i) K) → ∀ i, IsBoundedFraction₂ a (S.rad n a) (S.pol a P w i) (K0 * B * K)
end Con

def ProductGroupConnectionSplitting (p : ℕ) [Fact p.Prime] : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] (μ0 μ : ℝ) (m k r : ℕ) (S : Con p CC μ0 m k r),
    ‖(p : CC)‖ = (p : ℝ)⁻¹ → 0 < μ0 → μ0 < μ → S.Conn → S.HasBoundedConnectionGrowth → S.Lat → S.AlmostInvariantQuotientsLowLevel → S.Splits μ

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent
