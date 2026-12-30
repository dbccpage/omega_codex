import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.AW (VI FD)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}
def fac (β : Fin n →₀ ℕ) : ℕ := ∏ i, (β i).factorial
abbrev lb (M : ℕ) : ℕ := Nat.log 2 (M + 2)
def Van {S : Type} [CommRing S] (L : ℕ) (F : PS n S) : Prop := ∀ β : Fin n →₀ ℕ, (∀ i, β i < L) → coeff β F = 0
def pat {S : Type} [CommRing S] (y : Fin n → S) : MvPolynomial (Fin n) S →ₐ[S] PS n S := MvPolynomial.aeval fun i => .C (y i) + .X i
def NodeJetVanishing : Prop := ∀ (n L : ℕ) (S : Type) [CommRing S] (F : PS n S), (Van L F ↔ F ∈ Ideal.span (Set.range fun i => .X i ^ L)) ∧
  ∀ y, ∃ P : MvPolynomial (Fin n) S, (∀ i, P.degreeOf i ≤ L) ∧ Van L (pat y P - F) ∧ ∀ β, coeff β (pat y P) = if ∀ i, β i < L then coeff β F else 0

def Hur (M N s : ℕ) (F : PS n ℂ) : Prop := ∀ β : Fin n →₀ ℕ, β.degree ≤ M → IsIntegral ℤ ((N ^ (β.degree + s) * fac β : ℕ) * coeff β F) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (fac β * coeff β F)‖ ≤ (s * N) ^ β.degree * N ^ s
def NodeJetsHurwitzStatement : Prop := ∀ n M N : ℕ, N ≠ 0 → Hur (n := n) M N 0 1 ∧ (∀ i, Hur (n := n) M N 1 (.X i)) ∧
  (∀ x : ℂ, IsIntegral ℤ (N * x) → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ N) → Hur (n := n) M N 1 (.C x)) ∧
  (∀ s s' (F F' : PS n ℂ), Hur M N s F → Hur M N s' F' → Hur M N (s + s') (F * F')) ∧
  (∀ s s' N' (F : PS n ℂ), Hur M N s F → s ≤ s' → N ∣ N' → N' ≠ 0 → Hur M N' s' F) ∧
  (∀ (J : Type) (A : Finset J) (a : J → ℤ) (F : J → PS n ℂ) s t, (∀ i ∈ A, Hur M N s (F i)) → ∑ i ∈ A, |a i| ≤ N ^ t → Hur M N (s + t) (∑ i ∈ A, a i • F i)) ∧
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] s (F : PS n K) (β : Fin n →₀ ℕ), Hur M N s (Cx.toC F) → β.degree ≤ M → ∃ x : 𝓞 K,
    (x : K) = (N ^ (M + s) * M.factorial : ℕ) * coeff β F ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ ((s + 1) * (M + 1) * N) ^ (2 * (M + s))
variable (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ)
structure NodeJetData (z : Φ.T) where
  y : Fin n → K
  y_eq : ∀ i, (y i : ℂ) = Φ.y z i
  s : RegK Φ K →+* PS n K
  s_eq : ∀ f, (s f).map (algebraMap K ℂ) = Φ.ser z (ext Φ f)
  J : (Mx g (PS n K))ˣ
  J_eq : ∀ a a', (J.1 a a').map (algebraMap K ℂ) = Φ.ser z fun τ => (Φ.per τ * (Φ.per z)⁻¹) a a'
  J_inv : J⁻¹.1 = -((StandardIntegerMatrix g).map (↑) * J.1ᵀ * (StandardIntegerMatrix g).map (↑))
  dR : ∀ δ (e : TensorCoordinates₂ g δ ℤ) (e' : TensorCoordinates₂ g δ K), (∀ t, (e' t : ℂ) = Φ.deRhamFormOfTensor e t z) → ∀ t,
    (slotwiseTensorAction (fun _ => J.1) (fun t => .C (e' t)) t).map (algebraMap K ℂ) = Φ.ser z (Φ.deRhamFormOfTensor e t)
  N : ℕ
  two : 2 ≤ N
  hur : ∀ M a a', Hur M (N ^ lb M) 1 ((J.1 a a').map (algebraMap K ℂ)) ∧ Hur M (N ^ lb M) 1 ((J⁻¹.1 a a').map (algebraMap K ℂ))
  sz : ∀ N' (X : Tow Φ K N') s f, X.HasIntegralSize s f → IsIntegral ℤ ((N : ℂ) ^ s * f.1 z) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (f.1 z)‖ ≤ N ^ s
  nice : ∀ N' (X : Tow Φ K N') t s f M, X.Nice t s f → Hur M (N ^ ((t + 1) * lb M)) (s + 1) (Φ.ser z (ext Φ f))
variable {Φ K}
def NodeJetData.f {z : Φ.T} (D : NodeJetData Φ K z) {δ : ℕ} (e' : TensorCoordinates₂ g δ K) : TensorCoordinates₂ g δ (PS n K) := slotwiseTensorAction (fun _ => D.J.1) fun t => .C (e' t)
def NodeJetsExist : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ z : Φ.T, Φ.fld z ≤ K → Nonempty (NodeJetData Φ K z)

section
variable {p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p])
def HasSlowGrowth (F : PS n ℂ_[p]) : Prop := ∃ C : ℕ, ∀ β : Fin n →₀ ℕ, ‖coeff β F‖ ≤ (β.degree + 2) ^ C
variable (Φ) in
def taylorSeriesAt₂ (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) (F : Fn n) : PS n ℂ_[p] := fun β => Φ.val io z x (ext Φ (dy Φ β fun τ => F τ)) / (∏ i, (β i).factorial : ℕ)
def IsFlatFrameDerivatives (u : (Fin n →₀ ℕ) → Mx g (RegK Φ K)) : Prop := ∀ β a a' (τ : Φ.T), (u β a a').1 τ = fac β * coeff β (Φ.ser τ fun y => (Φ.per y * (Φ.per τ)⁻¹) a a')
structure Dsc (z : Φ.T) (x : Fin n → ℂ_[p]) : Prop where
  slow_growth : ∀ δ (e : TensorCoordinates₂ g δ ℤ) t, HasSlowGrowth ((Φ.ser z (Φ.deRhamFormOfTensor e t)).map io) ∧ HasSlowGrowth (taylorSeriesAt₂ Φ io z x (Φ.deRhamFormOfTensor e t))
  cut : ∀ F : Fn n, AnalyticOnNhd ℂ F Φ.T → HasSlowGrowth ((Φ.ser z F).map io) → ∃ C : ℕ, ∀ (M r : ℕ) (P : MvPolynomial (Fin n) ℂ) (β : Fin n →₀ ℕ),
    (∀ γ, coeff γ (pat (Φ.y z) P) = if ∀ i, γ i < M then coeff γ (Φ.ser z F) else 0) → (∀ i, β i + C * (r + lb M) ≤ M) →
    ‖coeff β (pat x (P.map io) - taylorSeriesAt₂ Φ io z x F)‖ ≤ ((p : ℝ) ^ r)⁻¹
  fl : ∀ u, IsFlatFrameDerivatives (Φ := Φ) (K := K) u → ∃ J : (Mx g (PS n ℂ_[p]))ˣ, (∀ a a', HasSlowGrowth (J.1 a a') ∧ HasSlowGrowth (J⁻¹.1 a a') ∧ ∀ β, coeff β (J.1 a a') = Φ.val io z x (ext Φ (u β a a')) / fac β) ∧
    ∀ δ (e : TensorCoordinates₂ g δ ℤ), (fun t => taylorSeriesAt₂ Φ io z x (Φ.deRhamFormOfTensor e t)) = slotwiseTensorAction (fun _ => J.1) fun t => .C (Φ.val io z x (Φ.deRhamFormOfTensor e t))
end
def NodeMovesStatement : Prop := AllF fun {_ _ _} Φ K _ _ => (∃ u, IsFlatFrameDerivatives (Φ := Φ) (K := K) u) ∧ ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (z : Φ.T), Φ.Good io z →
  (∀ x, Φ.Near io z x → Dsc (K := K) io z x) ∧ ∀ y : Φ.T, Φ.Near io y (io ∘ Φ.y z) → Φ.val io y (io ∘ Φ.y z) Φ.a = io (Φ.a z) →
    Φ.Good io y ∧ ∀ f ∈ RegK Φ K, Φ.val io y (io ∘ Φ.y z) (ext Φ f) = io (f z)

section
variable {N : ℕ} (X : Tow Φ K N) (z : Φ.T)
def Dec : Set X.G := {s | ∃ τ : ℂ ≃ₐ[K] ℂ, ∀ f : X.S, τ (f.1 z) = (s.1 f).1 z}
def IsInvariantOnSheets {Γ : Type} (χ : X.G → Γ) : Prop := ∀ s ∈ Dec X z, ∀ σ, χ (s * σ) = χ σ
end
def InvariantSheetIdempotents : Prop := AllF fun {_ n _} Φ K _ _ => ∀ z : Φ.T, Φ.fld z ≤ K → ∃ m : ℕ, m ≠ 0 ∧ ∀ N (X : Tow Φ K N) (χ : X.G → Prop), IsInvariantOnSheets X z χ →
  (∀ f : X.S, ∃ F : PS n K, F.map (algebraMap K ℂ) = ∑ σ with χ σ, Φ.ser z (ext Φ (σ.1 f))) ∧ ∃ (s : ℕ) (f : X.S), ∀ σ : X.G, (σ.1 f).1 z = if χ σ then (m : ℂ) ^ s else 0
def DecompositionGroupKeepsClass : Prop := AllF fun {_ _ g} Φ K l _ => ∀ ν (X : Tow Φ K (l ^ ν)) (z : Φ.T), (∀ δ (e : TensorCoordinates₂ g δ ℤ), Φ.Class l K z e → ∀ s ∈ Dec X z,
    slotwiseTensorAction (fun _ => X.r s) (fun t => (e t : ZMod (l ^ ν))) = X.χ s ^ δ • fun t => (e t : ZMod (l ^ ν))) ∧
  ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (y : Φ.T) (γ : Mx g ℤ_[l]), Φ.Good io y → Φ.Near io y (io ∘ Φ.y z) →
    (∀ f ∈ RegK Φ K, Φ.val io y (io ∘ Φ.y z) (ext Φ f) = io (f z)) → Φ.Sends (Φ.val io y (io ∘ Φ.y z)) (fun F => io (F z)) γ →
    ∃ s : X.G, X.r s = γ.map (PadicInt.toZModPow ν) ∧ X.χ s = 1 ∧ ∀ f : X.S, Φ.val io y (io ∘ Φ.y z) (ext Φ f) = io ((s.1 f).1 z)

instance instFactPrimeValNatP (L : Type) [Field L] (v : Plc L) : Fact v.p.1.Prime := ⟨v.p.2⟩
structure Lcl (v : Plc K) where
  O : Subring K
  mem : ∀ x, x ∈ O ↔ ∃ a b : 𝓞 K, b ∉ v.I ∧ (b : K) * x = a
  ρ : O →+* v.k
  ρ_eq : ∀ (a : 𝓞 K) h, ρ ⟨a, h⟩ = v.ρ a
  s : O →+* WittVector v.p.1 v.k
  s_eq : ∀ x, (s x).coeff 0 = ρ x
  int : ∀ (x : O) w, ∃ a : ℤ, (v.p.1 : O) ^ w ∣ x - a
  io : ℂ →+* ℂ_[v.p.1]
  io_mem : ∀ x ∈ K, io x ∈ Set.range (algebraMap ℚ_[v.p.1] ℂ_[v.p.1])
  io_le : ∀ x : K, x ∈ O ↔ ‖io x‖ ≤ 1
def LocalNodeJetLemma : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : Plc K), Nat.card v.k = v.p.1 → Nonempty (Lcl v)
variable (Φ K) in
def RegularFunctionsOfLinearDegree (m : ℕ) : AddSubgroup (RegK Φ K) := .closure {f | ∃ P : MvPolynomial (Option (Fin n)) (𝓞 K), P.totalDegree ≤ cc Φ * m ∧ ∀ τ,
  (bd Φ ^ m * f.1) τ = P.eval₂ ((algebraMap K ℂ).comp (algebraMap _ K)) (·.elim (Φ.a τ) (Φ.y τ))}
def RegularFunctionsFromApproxGenerators : Prop := AllF fun {_ n _} Φ K _ _ => MumfordTateTateForms.AW.Fil (RegularFunctionsOfLinearDegree Φ K) ∧ ∃ (κ : 𝓞 K →+* RegK Φ K) (y : Fin n → RegK Φ K), (∀ x τ, (κ x).1 τ = ((x : K) : ℂ)) ∧
  (∀ i, (y i).1 = yy Φ i) ∧ (∀ x, κ x ∈ RegularFunctionsOfLinearDegree Φ K 0) ∧ ∀ f, (∃ m, f ∈ RegularFunctionsOfLinearDegree Φ K m) ∧ ∀ w, ∃ (s : ℕ) (u : Fin s → RegK Φ K) (F : MvPolynomial (Fin n ⊕ Fin s) (𝓞 K)),
    ∀ (Λ : Type) [CommRing Λ] (𝔪 : Ideal Λ) (χ : RegK Φ K →+* Λ) (o : Fin s → Λ), (∀ i, o i - χ (u i) ∈ 𝔪) → F.eval₂ (χ.comp κ) (Sum.elim (χ ∘ y) o) - χ f ∈ 𝔪 ^ w
def SeriesWithoutSmallValues : Prop := ∀ (p n : ℕ) [Fact p.Prime] (u : PS n ℂ_[p]) (ε : ℝ), 0 < ε → (∀ β, ‖coeff β u‖ ≤ 1) →
  (∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ < 1) → ε ≤ ‖∑' β : Fin n →₀ ℕ, coeff β u * ∏ i, x i ^ β i‖) → ∀ β, ‖coeff β u⁻¹‖ ≤ ε⁻¹
section
variable {v : Plc K} (L : Lcl v) {z : Φ.T} (D : NodeJetData Φ K z) {δ : ℕ}
abbrev Lcl.up : PS n L.O →+* PS n K := MvPowerSeries.map L.O.subtype
abbrev Lcl.dn : PS n L.O →+* PS n v.k := MvPowerSeries.map L.ρ
structure JetsIntegralAt where
  y : Fin n → L.O
  y_eq : ∀ i, (y i).1 = D.y i
  s : RegK Φ K →+* PS n L.O
  s_eq : ∀ f, L.up (s f) = D.s f
variable {L D} (E : JetsIntegralAt L D)
def JetsIntegralAt.te (P : MvPolynomial (Fin n) L.O) : WittVector v.p.1 (PS n v.k) :=
  P.eval₂ ((WittVector.map MvPowerSeries.C).comp L.s) fun i => .teichmuller _ (.C (L.ρ (E.y i)) + .X i)
def JetsIntegralAt.Cut (M : ℕ) (f : TensorCoordinates₂ g δ (PS n K)) (P : TensorCoordinates₂ g δ (MvPolynomial (Fin n) L.O)) : Prop := ∀ t, Van M (L.up (pat E.y (P t)) - f t)
abbrev TensorIndex₃ (g δ : ℕ) := Fin (2 * δ) → Fin (g + g)
def JetsIntegralAt.FlatSectionWittCoefficients (w : ℕ) (nb : (Fin n →₀ ℕ) → Matrix (TensorIndex₃ g δ) (TensorIndex₃ g δ) (WittVector v.p.1 (RegK Φ K))) : Prop := ∀ (e' : TensorCoordinates₂ g δ K) (M M' : ℕ) P (α : Fin n →₀ ℕ) t,
  E.Cut M (D.f e') P → M' + 2 * w ≤ M → α.degree < w → E.te (hd α (P t)) - ∑ t', WittVector.map (L.dn.comp E.s) (nb α t t') * E.te (P t') ∈
    VI _ _ w ⊔ Ideal.span (Set.range fun i => WittVector.teichmuller _ (.X i ^ M'))
def JetsIntegralAt.FlatSectionGhostComponents (w C : ℕ) (φ : ℕ → Mx g (RegK Φ K)) (d : ℕ → RegK Φ K) (f : TensorCoordinates₂ g δ (PS n K)) : Prop := ∀ r < w, (d r).1 z ≠ 0 ∧ (φ r).det.1 z ≠ 0 ∧
  ∃ h : TensorCoordinates₂ g δ (PS n K), slotwiseTensorAction (fun _ => (φ r).map D.s) h = ((v.p.1 : PS n K) ^ (r * δ) * D.s (d r) ^ (2 * δ)) • f ∧ ∀ (M M' : ℕ) P t (β : Fin n →₀ ℕ),
    E.Cut M f P → M ≤ v.p.1 → M' + C ≤ M → (∀ i, β i < v.p.1 ^ r * M') →
    ‖L.io (coeff β (h t - L.up (pat E.y (MvPolynomial.expand (v.p.1 ^ r) (P t)))) : K)‖ ≤ ((v.p.1 : ℝ) ^ w)⁻¹
def JetsIntegralAt.Wit (w C : ℕ) (φ : ℕ → Mx g (RegK Φ K)) (d : ℕ → RegK Φ K) (f : TensorCoordinates₂ g δ (PS n K)) : Prop := ∀ (M M' : ℕ) P, E.Cut M f P → M ≤ v.p.1 → M' + C ≤ M →
  ∃ B : TensorCoordinates₂ g δ (WittVector v.p.1 (PS n L.O)), (∀ t, WittVector.map L.dn (B t) - E.te (P t) ∈ VI _ _ w) ∧ ∀ r < w, ∀ t, Van (v.p.1 ^ r * M')
    (slotwiseTensorAction (fun _ => (φ r).map D.s) (fun t => L.up (WittVector.ghostComponent r (B t))) t - (v.p.1 : PS n K) ^ (r * δ) * D.s (d r) ^ (2 * δ) * f t)
end
def Far (P : Plc K → Prop) : Prop := ∀ᶠ q : ℕ in atTop, ∀ v : Plc K, v.p.1 = q → P v
def JetsIntegralStatement : Prop := AllF fun {_ _ g} Φ K _ _ => ∀ (z : Φ.T) (D : NodeJetData Φ K z) δ (e' : TensorCoordinates₂ g δ K), Far fun v : Plc K => ∀ L : Lcl v, Nonempty (JetsIntegralAt L D) ∧
  ∀ (E : JetsIntegralAt L D), ∀ M ≤ v.p.1, ∃ P, E.Cut M (D.f e') P ∧ ∀ t β, coeff β (L.up (pat E.y (P t))) = if ∀ i, β i < M then coeff β (D.f e' t) else 0
def FlatSectionWittStatement : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ δ w, ∃ C, Far fun v : Plc K => ∀ L : Lcl v, ∃ nb,
  (∀ α t t', FD v.p.1 w (RegularFunctionsOfLinearDegree Φ K) C (nb α t t')) ∧ ∀ (z : Φ.T) (D : NodeJetData Φ K z) (E : JetsIntegralAt L D), E.FlatSectionWittCoefficients (δ := δ) w nb
def GhostComponentsStatement : Prop := AllF fun {_ _ g} Φ K _ _ => ∀ δ w (J : Type) [Finite J] (z : J → Φ.T) (D : ∀ i, NodeJetData Φ K (z i)) (e : J → TensorCoordinates₂ g δ ℤ) (e' : J → TensorCoordinates₂ g δ K),
  (∀ i t, (e' i t : ℂ) = Φ.deRhamFormOfTensor (e i) t (z i)) → Φ.Frob K (z ·) e → ∃ C, Far fun v : Plc K => ∀ L : Lcl v, ∃ φ d,
    (∀ r < w, d r ∈ RegularFunctionsOfLinearDegree Φ K (C * v.p.1 ^ r) ∧ ∀ a a', φ r a a' ∈ RegularFunctionsOfLinearDegree Φ K (C * v.p.1 ^ r)) ∧ ∀ i (E : JetsIntegralAt L (D i)), E.FlatSectionGhostComponents w C φ d ((D i).f (e' i))
def WitnessStatement : Prop := AllF fun {_ n g} Φ K _ _ => ∀ (v : Plc K) (L : Lcl v) (z : Φ.T) (D : NodeJetData Φ K z) (E : JetsIntegralAt L D) δ w C φ d (f : TensorCoordinates₂ g δ (PS n K)),
  E.FlatSectionGhostComponents w C φ d f → E.Wit w C φ d f

variable [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
def tensorPowerEntry₂ {S : Type} [CommRing S] (t : Mx g S) (r r' : LetterRow g δ) : S := ∏ s, (r.1 s).elim ((r'.1 s).elim 1 fun _ => 0) fun a => (r'.1 s).elim 0 (t a)
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
def CoverDegreeSubgroup (j m : ℕ) : AddSubgroup (c.cov.S j) := .closure {f | ∃ P : MvPolynomial (Option c.V) (𝓞 K), P.totalDegree ≤ cc Φ * m ∧
  c.em j (bd Φ) ^ m * f = P.eval₂ ((c.cov.y j).comp (MvPolynomial.C.comp (algebraMap _ K))) (·.elim (c.em j fun τ => Φ.a τ) fun u => c.cov.y j (.X u))}
variable {c}
def SmD {ι κ : ExponentialSizeIndexSets c.b} (e : BoxSides c.b c.V) (t : Mat c.cov.S κ ι) : Prop := ∃ m : ℕ → ℕ, (∀ u, Lil c.b (m · + 1) (e.e · u)) ∧ ∀ᶠ j in c.UU, ∀ y x, t j y x ∈ c.CoverDegreeSubgroup j (m j)
def onL (j : ℕ) {S : Type} [CommRing S] (y : Lt) (t : LetterRow g δ → LetterRow g δ → S) : c.LevelAffineMap j S := .lin (1 + arr y y fun r r' => t r r' - if r = r' then 1 else 0)
variable (c)
structure Dcs : Prop where
  fil : ∀ j, MumfordTateTateForms.AW.Fil (c.CoverDegreeSubgroup j) ∧ (∀ u, c.cov.y j (.X u) ∈ c.CoverDegreeSubgroup j 1) ∧ (∀ m, ∀ f ∈ c.CoverDegreeSubgroup j m, f ∈ c.IntegralFunctionSubring j) ∧
    ∃ ε : RegK Φ K →+* c.cov.S j, Function.Injective ε ∧ ∀ f, ε f = c.em j f ∧ ∀ m, f ∈ RegularFunctionsOfLinearDegree Φ K m → ε f ∈ c.CoverDegreeSubgroup j m
  rep : ∀ (ι : ExponentialSizeIndexSets c.b) e (t : Mat c.cov.S ι ι), c.cov.Good e → SmD e t → (∀ᶠ j in c.UU, (t j).det ≠ 0) → ∃ θ, Rep e t θ
  exists_representsInCoordinates : ∀ v, c.WindowInRange v → ∀ (ι : ExponentialSizeIndexSets c.b) e (t t' : Mat c.cov.S ι ι), c.cov.Good e → SmD e t → SmD e t' → (∀ᶠ j in c.UU, t j * t' j = 1) → ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) e 1 t θ
  wit : ∀ v, c.WindowInRange v → ∀ a a₀ q (h h' : ChartAuxiliaryType v) (m : ℕ → ℕ), IsPowerMultipleOfSide v a a₀ q → Lil c.b (m · + 1) (c.κ · ^ c.E) → (∀ᶠ j in c.UU, h j * h' j = 1 ∧ ∀ x ∈ [h j, h' j], ∀ r,
    (∀ r', FD _ (2 * k) (c.CoverDegreeSubgroup j) (m j) (x.a r r')) ∧ ∀ s, FD _ (2 * k) (c.CoverDegreeSubgroup j) (m j) (x.b r s)) → ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ
  ch : ∀ v, c.WindowInRange v → ∀ a a₀ q (y : Lt) (C : ℕ) (φ : ∀ j, ℕ → Mx g (c.cov.S j)) (u : ∀ j, ℕ → c.cov.S j), IsPowerMultipleOfSide v a a₀ q →
    (∀ᶠ j in c.UU, ∀ r < 2 * k, u j r ≠ 0 ∧ (φ j r).det ≠ 0 ∧ u j r ∈ c.CoverDegreeSubgroup j (C * pw v r j) ∧ ∀ s s', φ j r s s' ∈ c.CoverDegreeSubgroup j (C * pw v r j)) → ∃ T, IsGhostChartMultiple v a y T ∧
      ∀ᶠ j in c.UU, ∃ i : ℕ → ℕ, T j * affM v j (fun r => onL j y fun s s' => if s = s' then u j r else 0) =
        (∏ r ∈ Finset.range (2 * k), u j r ^ i r) • (gamM v j _ * affM v j fun r => onL j y (tensorPowerEntry₂ (φ j r)))
variable {c} {z : Φ.T} {w : ℕ → Ax → PS n K}
def InvariantSheetMapsLow (c : Cx A Φ K l k δ Ax) : Prop := ∀ z ∈ c.Z, ∀ (o : BoxSides c.b (Fin n)) (ι : ExponentialSizeIndexSets c.b) (τ : ∀ j, (c.X j).G → Matrix (ι.ι j) (ι.ι j) (PS n K)) (m s : ℕ → ℕ) (N : ℕ) (H : ℕ → ℝ),
  N ≠ 0 → Ord o m → Le' (c := c) 3 (fun j => m j + s j + c.τ j ^ 2) H → (∀ᶠ j in c.UU, s j ≤ c.Q j ^ c.lam ∧ IsInvariantOnSheets (c.X j) z (τ j) ∧ ∀ σ, IsUnit (τ j σ) ∧ ∀ y x, Hur (n * m j) (N ^ c.τ j) (s j) (toC (τ j σ y x))) →
  ∃ (t : Mat (fun _ => K) (ι.mul (c.Gx.mul o.ix)) (ι.mul (c.Gx.mul o.ix))) (P Q : Mat (fun _ => 𝓞 K) (ι.mul (c.Gx.mul o.ix)) (ι.mul (c.Gx.mul o.ix))), ∀ᶠ j in c.UU,
    IsUnit (t j) ∧ IsUnit (up (P j)) ∧ up (P j) * t j = up (Q j) ∧ HasEntriesOfHouseLe (H j) (P j) ∧ HasEntriesOfHouseLe (H j) (Q j) ∧
    S₁ ι z o j * (t j).map (algebraMap K ℂ) = shM o (fun j σ => (τ j (c.eG j σ)).map toC) j * S₁ ι z o j
structure JetsOnAllBranches.Brn (D : JetsOnAllBranches c z w) : Prop where
  hur : ∃ N ≠ 0, ∃ s, ∀ j M y x, Hur M (N ^ lb M) s (toC (D.s j y x)) ∧ Hur M (N ^ lb M) s (toC (D.s' j x y))
  idm : ∃ m : ℕ, m ≠ 0 ∧ ∀ j (χ : (c.X j).G → Prop), IsInvariantOnSheets (c.X j) z χ → ∃ E : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K),
    c.SheetFrameMatrix z j * E.map toC = diagonal (fun σ => if χ (c.eG j σ) then 1 else 0) * c.SheetFrameMatrix z j ∧
    ∀ M, ∃ (s : ℕ) (f : (c.X j).S), ∀ y x, Van M ((D.M j (c.em j f) - m ^ s • (D.s' j * E * D.s j)) y x)
structure IntegralJetForm (𝒥 : JetsOnAllBranches c z w) (j : ℕ) {v : Plc K} (L : Lcl v) where
  Λ : (c.X j).S →+* Matrix (c.β.ι j) (c.β.ι j) (PS n L.O)
  ω : c.β.ι j → PS n L.O
  E : Matrix (c.β.ι j) (c.β.ι j) (PS n L.O)
  E' : Matrix (c.β.ι j) (c.β.ι j) (PS n L.O)
  eq : IsUnit (E.map L.up) ∧ E.map L.up *ᵥ 𝒥.u j = L.up ∘ ω ∧ ∀ f, (Λ f).map L.up * E.map L.up = E.map L.up * 𝒥.M j (c.em j f)
  inv : (E' * E).map L.up = 𝒥.M j (c.cov.h j)
  pow : ∀ (r : ℕ) (F : PS n v.k →+* PS n v.k), (∀ x, F x = x ^ v.p.1 ^ r) → ∃ i : Matrix (c.β.ι j) (c.β.ι j) (PS n v.k), IsUnit i ∧
    i *ᵥ (F ∘ L.dn ∘ ω) = L.dn ∘ ω ∧ ∀ f, i * ((Λ f).map L.dn).map F = (Λ f).map L.dn ^ v.p.1 ^ r * i
end Cx
def InvariantSheetMapsStatement : Prop := All fun c => c.InvariantSheetMapsLow
def NodeBranchesStatement : Prop := All fun c => ∀ z ∈ c.Z, ∀ w (D : Cx.JetsOnAllBranches c z w), D.Brn
def JetsAtNodesStatement : Prop := All fun {_ _ _ _ K _ _ _ _ _ _ _ _} c => ∀ z ∈ c.Z, Far fun v : Plc K => ∀ (L : Lcl v) w (𝒥 : Cx.JetsOnAllBranches c z w) j, Nonempty (Cx.IntegralJetForm 𝒥 j L)
def CoverDegreeLemma : Prop := All fun c => c.Dcs
def NodeJetsMainStatement : Prop := NodeJetVanishing ∧ NodeJetsHurwitzStatement ∧ NodeJetsExist ∧ NodeMovesStatement ∧ InvariantSheetIdempotents ∧ DecompositionGroupKeepsClass ∧ LocalNodeJetLemma ∧ JetsIntegralStatement ∧ FlatSectionWittStatement ∧ GhostComponentsStatement ∧ WitnessStatement ∧ CoverDegreeLemma ∧ InvariantSheetMapsStatement ∧ NodeBranchesStatement ∧ JetsAtNodesStatement

end TranscendenceDegreeOne.E
