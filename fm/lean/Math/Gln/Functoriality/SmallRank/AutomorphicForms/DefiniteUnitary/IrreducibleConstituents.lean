import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.LR
open _root_.TameTaylorWilesSystems hiding Aut
export _root_.TameTaylorWilesSystems (Pl Iso)
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
structure Aut {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) (Δ : Subgroup Γ) (E : Cf l) {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Γ → Matrix ι ι (OE E)) : Type 1 where
  X : Type
  V : X → Submodule (Ql l) (Γ → ι → Ql l)
  r : X → Rep a (Ol l)
  rep : RepOn U τ
  inv : ∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g
  small : Small (OE E) Δ U
  stab : ∀ x w, Gd F T w → ∀ h, ∀ f ∈ V x, D.tr w _ _ h f ∈ V x
  span : ∀ Q b χ, Adm F T Q b χ → D.S Δ (fun g => (τ g).map (↑)) Q b χ ≤
    ⨆ x, V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  cont : ∀ x, IsRep (Gal L) (r x)
  pol : ∀ x, PolarisedDeformation.Pol F L (eps l) (gen (r x))
  inert : ∀ x P, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → ¬ loc F P ≤ Gal L → Unram L P (r x)
  sph : ∀ x w P, Gd F T w → Ov w P → V x ⊓ Iso (D.tr w _ _) (Kx w a) 1 ≠ ⊥ → Unram L P (r x) ∧
    ∀ ϖ φ, Unif ϖ → IsFrob L P φ → ∀ f ∈ V x ⊓ Iso (D.tr w _ _) (Kx w a) 1,
      hkR (D.tr w _ _) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = (gen (r x) φ⁻¹).val.trace • f
  ps : ∀ x w P ϖ (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → Ql l) (u : ℕ → Ql l),
    Irr (Gal L) (red (r x)) → Gd F T w → Ov w P → Unif ϖ → Monotone b → (∀ j, IsTameChar w (χ j)) →
    (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
    V x ⊓ Iso (D.tr w _ _) (Par w b) (chB w b χ) ≠ ⊥ →
    ∀ f ∈ V x ⊓ Iso (D.tr w _ _) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩), f ≠ 0 →
    (∀ j ≤ a, u j ≠ 0 ∧ hkR (D.tr w _ _) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) →
    PSg w P (r x) ϖ (fun i => χ ⟨b i, hb i⟩)
      fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i
def Aut.OccursAtLevel {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    {D : Fac F L T a Γ U} {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → Ql l) (x : 𝒜.X) : Prop :=
  𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ≠ ⊥

namespace T
def TaylorWilesSystemExists : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  PolarisedDeformation.Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb S M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
def Cong : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U)
  (ι : Type) [Fintype ι] [DecidableEq ι] (τ τ' : Γ → Matrix ι ι (OE E)) (𝒜 : Aut D Δ E τ)
  (𝒜' : Aut D Δ E τ') Q b (χ χ' : ∀ w : Pl L, Fin a → Fv w → Ql l), PolarisedDeformation.CM F L →
  FiniteDimensional ℚ_[l] E → (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) →
  (∀ u ∈ U, ∀ i j, τ u i j - τ' u i j ∈ maximalIdeal (OE E)) → Adm F T Q b χ → Adm F T Q b χ' →
  (∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - χ' w j y‖ < 1) →
  ∀ x, 𝒜.OccursAtLevel Q b χ x → ∃ x', 𝒜'.OccursAtLevel Q b χ' x' ∧ HasSameResidualTraces L (red (𝒜.r x)) (𝒜'.r x')
def InterpolationModPower : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E))
  (𝒜 : Aut D Δ E τ) (w : Pl L) (P : Ideal Zb) (b : Pl L → Fin a → ℕ) (K c : ℕ) (x : 𝒜.X)
  (σ : Rep a (Ol l)), PolarisedDeformation.CM F L → FiniteDimensional ℚ_[l] E →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) → Over E (Gal L) ρb →
  Irr (Gal L) ρb → Adm F T {w} b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) → Ov w P →
  Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ K] → a ≤ l ^ c → 𝒜.OccursAtLevel {w} b 1 x → σ ∈ Lifts (Gal L) ρb →
  AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x)) → ∀ g ∈ Ine P ⊓ Gal L,
    tyI (fun j : Fin a => (Finset.univ.filter fun i => b w i = j).card) (fun _ => 1) (σ g).val ≤
      Ideal.span {(l : Ol l) ^ (K - c)}
end T
end
end AutomorphyLifting.LR
