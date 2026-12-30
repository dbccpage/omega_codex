import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ScaleDataExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.AS (hd)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime]
abbrev Uz (δ : ℕ) : Lt := ⟨2 * δ, δ, 0⟩
def tn {S : Type} [Zero S] (t : TensorCoordinates₂ g δ S) (α : (Uz δ).σ g δ) : S := if h : ∀ s : Fin (2 * δ), (α.1.1 s.castSucc).isSome then t fun s => (α.1.1 s.castSucc).get (h s) else 0
namespace Cx
variable {c : Cx A Φ K l k δ Ax} (e : BoxSides c.b c.V)
abbrev X₁ := c.S.X (c.SideAuxiliaryType (one c.b) e)
def par {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) : X₁ e := cn c.S e (c.K.pt (one c.b) Y)
def Bas (j : ℕ) : Finset Name := (Finset.univ.image fun x => nm (l ^ c.ν j) (c.nl j (.inl x))) ∪ Finset.univ.image fun s => nm (c.μ () j) (c.nc j s)
def unt : X₁ e → X₁ e := c.S.gr (ι := c.SideAuxiliaryType (one c.b) e) (fun _ x => equivFin _ x.1.1.1) fun j x => (c.π j (c.eF j x.1.1.1))⁻¹
def sho (i j : ℕ) : NameSampleSpace → ℤ := iv (coord (c.μ' j) (c.nl j (.inr (Fin.ofNat _ i))))
def trs (i : ℕ) {j : ℕ} (σ : (c.X j).G) (v : (Uz δ).σ g δ → c.Zn j) : c.AffineMapsAtLevel j :=
  ⟨1, (θ j ((c.eG j).symm σ)).a * ∑ α, single ((Uz δ).at _ α) (false, Fin.ofNat _ i) (v α)⟩
variable (π : c.Pt p)
def Pt.xs (j : ℕ) (i : Fin n) : MvPowerSeries (Fin n) ℂ_[p] := .C (π.φ j ((c.X j).y i)) + .X i
structure Pres (W : Set Ax) (f : (Uz δ).σ g δ → MvPowerSeries (Fin n) ℂ_[p]) where
  F : ℕ → (Uz δ).σ g δ → PolynomialsIn c.V
  d : ℕ → 𝓞 K
  a : ℕ → Ax → MvPolynomial (Fin n) (𝓞 K)
  w : ℕ → Ax → MvPowerSeries (Fin n) ℂ_[p]
  ok : ∀ᶠ j in c.UU, d j ≠ 0 ∧ (∀ u, π.io (d j) • w j u = (a j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j) ∧
      (a j u).totalDegree ^ 2 ≤ c.Q j ∧ (∀ β, (p : ℂ_[p]) ^ c.τ j ^ 2 * MvPowerSeries.coeff β (w j u) ∈ PadicFieldIntegerSubring (π.o.k j)) ∧
      ∀ x ∈ insert (d j) (Set.range (a j u).coeff), ∀ s : K →+* ℂ, ‖s x‖ ≤ Real.exp √(c.Q j)) ∧ ∀ α, Low (c.κ j ^ 5) (F j α) ∧
    (∀ u ∉ W, (F j α).degreeOf (Sum.inr u) = 0) ∧ ∀ (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < 2 * k → β.degree ≤ π.r j →
      ‖MvPowerSeries.coeff β (MvPolynomial.aeval (σ := c.V) (Sum.elim (π.xs j) (w j)) (hd (Finsupp.sumElim γ γ') (F j α))) -
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) (f α) else 0‖ ≤ ((p : ℝ) ^ (c.τ j * π.r j))⁻¹
structure Tie (N : c.PartialDegreeName c.V ((Uz δ).σ g δ)) (y : c.K.S.X (c.O e)) (H : ℕ → ℕ) (W : Set Ax) (lam : ∀ j, (Uz δ).σ g δ → c.Zn j)
    (f : (Uz δ).σ g δ → MvPowerSeries (Fin n) ℂ_[p]) (η : ℝ) where
  u : X₁ e
  n₁ : ℕ → ℕ
  dvd : ∀ᶠ j in c.UU, n₁ j * c.μ' j ∣ l ^ c.ν j
  mem : u ∈ Pt.Lw e H _ ∧ Spl c.S e u
  ren : ∀ r, c.KeepsNames N.I r → c.KeepsNames (Bas (c := c)) r → c.S.ren r (unt e u) = unt e u
  wrap : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u
  pos : (∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), c.Fr N.I Y → (∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) → 0 ≤ ip u (par e Y)) ∧
    ∀ (σ : Type) [Fintype σ] (N' : c.PartialDegreeName c.V σ) d y', c.DisjointNames N'.I N.I → c.DisjointNames N'.I (Base (c := c)) → HullContext.DepthCondition k d → IsG (dp false d) N'.G e y' → 0 ≤ ip u (wid c.S e y') ∧
      ∀ t : NameMap₂ c.V _ σ, (∀ x, d x = 2 * k) → c.toRc.Lo N.K (t.ap N'.G) → c.S.ren (N.add (t.ap N'.G)) (u ⊞₂ wid c.S e y') = u ⊞₂ wid c.S e y'
  sq : ∀ {Γ : ℕ → Type} (t : ∀ j, _ → Γ j) lo z, lo = par e (fun j ω α => letterCount₂ (c := c) n₁ (Uz δ) j α ω) →
    z = par e (fun j ω => t j fun α => letterCount₂ (c := c) (n₁ * c.μ') (Uz δ) j α ω) → nrm z ^ 2 ≤ ip ((u ⊞₂ lo) ⊞₂ (wid c.S e y ⊞₂ lo)) z
  pr : Pres π W f
  long : ∀ (Λ : π.Loc) (i₀ : Fin n) (i : ℕ), Λ.SidesAgreeExceptOrderOne e (· = i₀) → (∀ j, Function.Surjective (Λ.sh j)) → (∀ᶠ j in c.UU, ∀ u ∈ W, Λ.w j u = pr.w j u) →
    dist (π.w.S.op (ι := Λ.I (c.Fx.mul (one c.b))) (κ := Λ.I (c.Fx.mul (one c.b))) (fun j => mx _ fun x =>
      ((((c.eF j).symm (c.eF j x.1.1.1 * PeriodBoundGradedLattices.unitOrOne₂ (trs i (Λ.sh j x.2.1) (n₁ j • lam j))), x.1.1.2), x.1.2), x.2))
      (π.w.S.gr (ι := Λ.I (c.Fx.mul (one c.b))) (fun _ x => equivFin _ x.2) (fun j x => N.add (fun j' ω α => (n₁ j' * sho (c := c) i j' ω) •
        MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((x.2.2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (pr.F j' α)) j) (Λ.bar u))) (Λ.bar u) ≤ η
end Cx
open Cx
abbrev Sed := ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}, Raw K₀ n g → ℕ → IntermediateField ℚ ℂ → (Fin n → ℂ) → ∀ {δ : ℕ}, TensorCoordinates₂ g δ ℤ → Prop
def Ties (S : Sed) (a : ℕ) : Prop := ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → ∀ ε > (0 : ℝ), ∃ C : ℝ,
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p δ : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ), S Φ l K z e → Φ.Point io K z x →
  ∃ (Z : Set Φ.T) (p' : ℕ) (_ : Fact p'.Prime) (P : Set (Fin n → ℂ_[p])) (P' : Set (Fin n → ℂ_[p'])), (Z.Finite ∧ Z.Nonempty ∧ ∀ z ∈ Z, Φ.fld z ≤ K) ∧
  P.Finite ∧ P'.Finite ∧ ∀ k, ∃ E₀ lam₀ : ℕ, ∀ B, ∃ m, ∀ (A : Arith) (dg : Degree A) 𝒮 𝒮₁, ∀ᶠ C' : ℕ in atTop, ∀ (Ax : Type) [Fintype Ax] [DecidableEq Ax]
    (c : Cx A Φ K l k δ Ax) (W : Fin m ↪ Ax) (π : c.Pt p) (s : BoxSides c.b c.V) (N : c.PartialDegreeName c.V _) y, c.g.dg = dg → c.𝒮 = 𝒮 → c.𝒮₁ = 𝒮₁ → c.C = C' → 2 * c.h ≤ C' →
    c.B = B → lam₀ ≤ c.lam → c.Z = Z → c.Deg → c.DisjointNames N.I (Base (c := c)) → IsG (dw k false) N.G s y → (∀ t : K, π.io t = io t) →
    (∃ C₁, ∀ᶠ j in c.UU, (∀ f, π.φ j f = Φ.val io z x (ext Φ f)) ∧ π.r j ^ 6 ≤ c.Q j ∧ c.Q₀ j ^ 3 ≤ π.r j ∧ c.κ j ^ E₀ ≤ N.K j ∧ N.K j ^ E₀ ≤ c.κ j ^ c.E ∧
      (∀ u, s.e j u = Sum.elim (fun _ => c.Q₀ j) (fun _ => c.sc 1 j) u) ∧ (c.μ () j ∣ l ^ c.ν j ∧ c.μ () j ≤ c.Q j ^ (2 * c.lam) * c.τ j) ∧
      (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ C₁) ^ (2 * k) ∧
      (∀ φ : (c.X j).S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ ((c.X j).y i)) ∈ P → (c.fr j).Tame _ φ) ∧
      ∀ φ : (c.X j).S →+* ℂ_[p'], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ ((c.X j).y i)) ∈ P' → (c.fr j).Tame _ φ) →
    Nonempty (E.Cx.Tie s π N y (c.Q₀ ^ 2 * c.τ ^ 4) (Set.range W) (fun _ => tn fun t => (e t : _))
      (tn fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)) √(C * (δ + 1) ^ a + ε * k))
def Bound (S : Sed) (a : ℕ) : Prop := ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → ∃ C : ℕ,
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p δ : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))) (ρ : ℕ) (γ : Fin ρ → Mx g ℤ_[l]), MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → z ∈ Φ.T → Φ.fld z ≤ K → (∀ t, Φ.deRhamFormOfTensor e t z ∈ K) →
    S Φ l K z e → Φ.PointDegOne io K z x → (∀ t, γ t ∈ Φ.Gal io K z x) → LinearIndependent ℤ_[l] (fun t => act (γ t) e) →
    (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
    ρ ≤ C * (δ + 1) ^ a * Module.finrank (Φ.Kx io K z x) U
def FinStmt : Prop := ∀ (S : Sed) (a : ℕ), Ties S a → Bound S a

end TranscendenceDegreeOne.E
