import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
abbrev Pl (L : Fld) : Type := HeightOneSpectrum (𝓞 L)
def Ov {L : Fld} (w : Pl L) (P : Ideal Zb) : Prop := P.IsMaximal ∧ P.under (𝓞 L) = w.asIdeal
def Gd (F : Fld) {L : Fld} (T : Finset (Ideal Zb)) (w : Pl L) : Prop :=
  ∀ P, Ov w P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P ∧ loc F P ≤ Gal L
def Apart (F : Fld) {L : Fld} (w w' : Pl L) : Prop := ∀ P P', Ov w P → Ov w' P' → ¬ Same F P P'
def rc {L : Fld} [NumberField L] (w : Pl L) (P : Ideal Zb) (g : G) : Fv w :=
  if h : Ov w P then WeilDeligneTheory.subgroupExtendByZero₃ (fun y : (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2).W =>
    ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) y : (Fv w)ˣ) : Fv w)) g else 0
def PSg {L : Fld} [NumberField L] (w : Pl L) (P : Ideal Zb) (r : Rep a (Ol l)) (ϖ : (Fv w)ˣ)
    (χ : Fin a → Fv w → Ql l) (c : Fin a → Ql l) : Prop := ∃ X : GL (Fin a) (Ql l),
  (∀ g ∈ Ine P ⊓ Gal L, (cj X (gen r) g).val = Matrix.diagonal fun i => χ i (rc w P g)) ∧
  ∀ g ∈ loc L P, rc w P g = ϖ → (cj X (gen r) g).val.BlockTriangular id ∧
    (∀ i, (cj X (gen r) g).val i i = c i) ∧
    ∀ i j, (∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) → (cj X (gen r) g).val i j = 0
def HasSameResidualTraces (L : Fld) (ρb : Rep a (kl l)) (r : Rep a (Ol l)) : Prop :=
  ∀ g ∈ Gal L, (red r g).val.trace = (ρb g).val.trace

structure Fac (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (a : ℕ) (Γ : Type) [Group Γ]
    (U : Subgroup Γ) where
  i : ∀ w : Pl L, Gv w a →* Γ
  p : ∀ w : Pl L, Γ →* Gv w a
  pi : ∀ w, Gd F T w → ∀ h, p w (i w h) = h
  po : ∀ w w', Gd F T w → Gd F T w' → Apart F w w' → ∀ h, p w' (i w h) = 1
  cm : ∀ w, Gd F T w → ∀ g h, p w g = 1 → Commute g (i w h)
  pU : ∀ w, Gd F T w → ∀ u ∈ U, p w u ∈ Kx w a
  iU : ∀ w, Gd F T w → ∀ h ∈ Kx w a, i w h ∈ U

section
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
def Fac.tr (w : Pl L) (A ι : Type) [CommRing A] : Representation A (Gv w a) (Γ → ι → A) where
  toFun h := { toFun := fun f x => f (x * D.i w h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]
def Fac.lev (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) : Subgroup Γ :=
  U ⊓ ⨅ w ∈ Q, (Par w (b w)).comap (D.p w)
def Fac.S (Δ : Subgroup Γ) (τ : Γ → Matrix ι ι A) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → A) : Submodule A (Γ → ι → A) :=
  AlgebraicForms₃ Δ (D.lev Q b) fun g => (∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)) • τ g
def Adm (F : Fld) (T : Finset (Ideal Zb)) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → A) : Prop :=
  (∀ w ∈ Q, Gd F T w ∧ Monotone (b w) ∧ (∀ i, b w i < a) ∧ ∀ j, IsTameChar w (χ w j)) ∧
    ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart F w w'
end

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
    Gd F T w → Ov w P → Unif ϖ → Monotone b → (∀ j, IsTameChar w (χ j)) →
    (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
    V x ⊓ Iso (D.tr w _ _) (Par w b) (chB w b χ) ≠ ⊥ →
    ∀ f ∈ V x ⊓ Iso (D.tr w _ _) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩), f ≠ 0 →
    (∀ j ≤ a, u j ≠ 0 ∧ hkR (D.tr w _ _) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) →
    PSg w P (r x) ϖ (fun i => χ ⟨b i, hb i⟩)
      fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i
def Aut.OccursAtLevel₂ {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    {D : Fac F L T a Γ U} {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → Ql l) (x : 𝒜.X) : Prop :=
  𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ≠ ⊥

namespace T
def IwahoriUOperatorsCommute : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ)
  (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)
  (χ : Fin a → Fv v → A) (ϖ : (Fv v)ˣ) (n n' : Fin a → ℤ), (∀ j, IsTameChar v (χ j)) → Unif ϖ →
  Antitone n → Antitone n' → ∀ m ∈ Iso ρ (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ),
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ n') m ∈ Iso ρ (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) ∧
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ n)
      (hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ n') m) =
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ (n + n')) m
def TaylorWilesSystemsExist : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  PolarisedDeformation.Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel₂ Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb S M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
def Cong : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U)
  (ι : Type) [Fintype ι] [DecidableEq ι] (τ τ' : Γ → Matrix ι ι (OE E)) (𝒜 : Aut D Δ E τ)
  (𝒜' : Aut D Δ E τ') Q b (χ χ' : ∀ w : Pl L, Fin a → Fv w → Ql l), PolarisedDeformation.CM F L →
  FiniteDimensional ℚ_[l] E → (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) →
  (∀ u ∈ U, ∀ i j, τ u i j - τ' u i j ∈ maximalIdeal (OE E)) → Adm F T Q b χ → Adm F T Q b χ' →
  (∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - χ' w j y‖ < 1) →
  ∀ x, 𝒜.OccursAtLevel₂ Q b χ x → ∃ x', 𝒜'.OccursAtLevel₂ Q b χ' x' ∧ HasSameResidualTraces L (red (𝒜.r x)) (𝒜'.r x')
def InterpolationModPower : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E))
  (𝒜 : Aut D Δ E τ) (w : Pl L) (P : Ideal Zb) (b : Pl L → Fin a → ℕ) (K c : ℕ) (x : 𝒜.X)
  (σ : Rep a (Ol l)), PolarisedDeformation.CM F L → FiniteDimensional ℚ_[l] E →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) → Over E (Gal L) ρb →
  Irr (Gal L) ρb → Adm F T {w} b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) → Ov w P →
  Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ K] → a ≤ l ^ c → 𝒜.OccursAtLevel₂ {w} b 1 x → σ ∈ Lifts (Gal L) ρb →
  AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x)) → ∀ g ∈ Ine P ⊓ Gal L,
    tyI (fun j : Fin a => (Finset.univ.filter fun i => b w i = j).card) (fun _ => 1) (σ g).val ≤
      Ideal.span {(l : Ol l) ^ (K - c)}
end T
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def Lift : Prop := ∀ (l a : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep a (kl l)) (r : Rep a (Ol l)),
  0 < a → IsHom H ρb → Irr H ρb → IsRep H r → (∀ g ∈ H, (red r g).val.trace = (ρb g).val.trace) →
  ∃ X : GL (Fin a) (Ol l), cj X r ∈ Lifts H ρb

def SplitDense : Prop := ∀ (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (B : Finset ℕ) (Z : Set G),
  PolarisedDeformation.CM F L → IsClosed Z →
  (∀ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w → Ov w P → (∀ p ∈ B, p.Prime → (p : Zb) ∉ P) →
    IsFrob L P φ → φ⁻¹ ∈ Z) → (Gal L : Set G) ⊆ Z

def JointTri : Prop := ∀ (l n : ℕ) [Fact l.Prime] (J : Type) (T : J → Matrix (Fin n) (Fin n) (Ol l)),
  (∀ i j, Commute (T i) (T j)) → ∃ X : GL (Fin n) (Ol l), ∀ j, (X.val * T j * X⁻¹.val).BlockTriangular id

def HkS : Prop := ∀ (a : ℕ) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (Γ : Type) [Group Γ]
  (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Type) [CommRing A]
  (τ : Γ → Matrix ι ι A) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → A)
  (w : Pl L) (V : Subgroup (Gv w a)) (ψ : Gv w a → A) (g : Gv w a), TameTaylorWilesSystems.T.FinIdx → RepOn U τ →
  (∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g) → Adm F T Q b χ → Gd F T w →
  (∀ w' ∈ Q, w' ≠ w → Apart F w w') →
  (w ∈ Q → V = Par w (b w) ∧ ψ = chB w (b w) (χ w)) → (w ∉ Q → V = Kx w a ∧ ψ = 1) →
  (∀ u ∈ V, g⁻¹ * u * g ∈ V → ψ (g⁻¹ * u * g) = ψ u) →
  ∀ f ∈ D.S Δ τ Q b χ, hkR (D.tr w A ι) V V ψ g f ∈ D.S Δ τ Q b χ

def HkC : Prop := ∀ (a : ℕ) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (Γ : Type) [Group Γ]
  (U : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) (A A' : Type) [CommRing A] [CommRing A']
  (w w' : Pl L) (V : Subgroup (Gv w a)) (V' : Subgroup (Gv w' a)) (ψ : Gv w a → A) (ψ' : Gv w' a → A)
  (g : Gv w a) (g' : Gv w' a) (φ : A →+* A'), TameTaylorWilesSystems.T.FinIdx → Gd F T w → Gd F T w' → Apart F w w' →
  (V = Kx w a ∨ ∃ b, V = Par w b) →
  (∀ f, hkR (D.tr w A ι) V V ψ g (hkR (D.tr w' A ι) V' V' ψ' g' f) =
    hkR (D.tr w' A ι) V' V' ψ' g' (hkR (D.tr w A ι) V V ψ g f)) ∧
  ∀ f, pf φ (hkR (D.tr w A ι) V V ψ g f) = hkR (D.tr w A' ι) V V (fun h => φ (ψ h)) g (pf φ f)

def GroupRingCompleteLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (q N : ℕ), FiniteDimensional ℚ_[l] E →
  ∃ _ : IsLocalRing (PolarisedDeformation.DiamondGroupRing E q N), IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing E q N) ∧
    ∀ x : PolarisedDeformation.DiamondGroupRing E q N, x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing E q N) ↔ ‖(PolarisedDeformation.aug E q N x : Ql l)‖ < 1

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅

theorem uComm (hF : T.FinIdx) : T.IwahoriUOperatorsCommute := by
  intro K _ _ v a A M _ _ _ ρ χ ϖ n n' hχ hϖ hn hn' m hm
  have hI := hF K v a (fun i => i.val) (fun i => i.val) 1
  have hψ : ChI (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) :=
    ⟨(hI.2.2 A a χ hχ).1, (hI.2.2 A a χ hχ).2.1⟩
  have ht : ∀ t : Fin a → ℤ, ChT (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ t) :=
    fun t => (hI.2.2 A a χ hχ).2.2 ϖ t
  have hψN : ∀ g ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)), chB v (fun i => i.val) χ g = 1 :=
    fun g hg => blockChar_eq_one_of_unitriangular hχ hg.1
  obtain ⟨X1, hX1, hN1⟩ := reps_N hF hϖ hn
  obtain ⟨X2, hX2, hN2⟩ := reps_N hF hϖ hn'
  refine ⟨heckeOp_mem_isotypic ρ hψ (ht n') hX2 hm, ?_⟩
  rw [dia_add_eq_mul]
  refine heckeOp_heckeOp_eq_heckeOp_mul ρ hψ (Nn_le hF) hψN (ht n) (ht n') (by rw [← dia_add_eq_mul]; exact ht _)
    (fun g hg => conj_mem_unitriangular_of_antitone hϖ hn hg) (fun g hg => conj_mem_unitriangular_of_antitone hϖ hn' hg) (fun g hg h => ?_) hX1 hX2 hN1 hN2 hm
  rw [← dia_add_eq_mul] at h ⊢
  exact conj_Nn hF ϖ _ hg h

end TameTaylorWilesSystems
end
section

open scoped Matrix
open AutomorphyLiftingStatement Matrix

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

section eig
variable {K V J : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem common_eig [Nontrivial V] (T : J → Module.End K V) (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ j, ∃ c : K, T j v = c • v := by
  classical
  let S : Set (Submodule K V) := {W | W ≠ ⊥ ∧ ∀ j, ∀ w ∈ W, T j w ∈ W}
  obtain ⟨W, ⟨hW0, hWi⟩, hmin⟩ := (measure fun W : Submodule K V => Module.finrank K W).wf.has_min S
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have key : ∀ j, ∃ c : K, ∀ w ∈ W, T j w = c • w := fun j => by
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ((T j).restrict (hWi j))
    obtain ⟨x, hx⟩ := hc'.exists_hasEigenvector
    let E : Submodule K V :=
      { carrier := {w | w ∈ W ∧ T j w = c • w}
        add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, by simp [ha.2, hb.2, smul_add]⟩
        zero_mem' := ⟨W.zero_mem, by simp⟩
        smul_mem' := fun r a ha => ⟨W.smul_mem r ha.1, by simp [ha.2, smul_comm r c]⟩ }
    have hxE : (x : V) ∈ E := ⟨x.2, by
      have := Module.End.mem_eigenspace_iff.1 hx.1
      simpa using congrArg Subtype.val this⟩
    have hE : E ∈ S := ⟨fun h => hx.2 (Subtype.ext (by
        have : (x : V) ∈ (⊥ : Submodule K V) := h ▸ hxE
        simpa using this)), fun i w hw => ⟨hWi i w hw.1, by
        rw [← Module.End.mul_apply, (hc j i).eq, Module.End.mul_apply, hw.2, map_smul]⟩⟩
    have heq : E = W := Submodule.eq_of_le_of_finrank_le (fun w hw => hw.1) (not_lt.1 (hmin E hE))
    exact ⟨c, fun w hw => (heq ▸ hw : w ∈ E).2⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  exact ⟨v, hv0, fun j => (key j).imp fun c h => h v hv⟩
end eig

section mat
variable {R : Type} [CommRing R] {J : Type}

def bd {n : ℕ} (Z : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => Z a b) j) i

@[simp] lemma bd_00 {n} (Z : Matrix (Fin n) (Fin n) R) : bd Z 0 0 = 1 := rfl
@[simp] lemma bd_0s {n} (Z : Matrix (Fin n) (Fin n) R) (b : Fin n) : bd Z 0 b.succ = 0 := rfl
@[simp] lemma bd_s0 {n} (Z : Matrix (Fin n) (Fin n) R) (a : Fin n) : bd Z a.succ 0 = 0 := rfl
@[simp] lemma bordered_succ_succ {n} (Z : Matrix (Fin n) (Fin n) R) (a b : Fin n) : bd Z a.succ b.succ = Z a b := rfl

lemma bd_mul {n} (Z Z' : Matrix (Fin n) (Fin n) R) : bd Z * bd Z' = bd (Z * Z') := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma bd_one {n} : bd (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;> simp [Matrix.one_apply] <;>
    exact fun h => absurd h.symm (Fin.succ_ne_zero _)

lemma conj_s0 {n} (Z Z' : Matrix (Fin n) (Fin n) R) {M : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (hM : ∀ a : Fin n, M a.succ 0 = 0) (a : Fin n) : (bd Z * M * bd Z') a.succ 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hM]

lemma bordered_mul_mul_succ_succ {n} (Z Z' : Matrix (Fin n) (Fin n) R) {M : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (hM : ∀ a : Fin n, M a.succ 0 = 0) (a b : Fin n) :
    (bd Z * M * bd Z') a.succ b.succ = (Z * M.submatrix Fin.succ Fin.succ * Z') a b := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hM, Finset.sum_mul]

lemma sub_mul' {n} {M : Matrix (Fin (n+1)) (Fin (n+1)) R} (N : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hM : ∀ a : Fin n, M a.succ 0 = 0) :
    (M * N).submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ * N.submatrix Fin.succ Fin.succ := by
  ext a b; simp [Matrix.mul_apply, Fin.sum_univ_succ, hM]

theorem ext_basis {n : ℕ} (u : Fin (n+1) → R) (i0 : Fin (n+1)) (hu : u i0 = 1) :
    ∃ Y : GL (Fin (n+1)) R, Y.val *ᵥ Pi.single 0 1 = u := by
  classical
  let e : Fin (n+1) → R := Pi.single i0 1
  let N : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.vecMulVec (u - e) e
  have hN : N * N = 0 := by
    ext p q
    simp [N, e, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, hu]
  let σ := Equiv.swap (0 : Fin (n+1)) i0
  let P : Matrix (Fin (n+1)) (Fin (n+1)) R := (1 : Matrix _ _ R).submatrix σ id
  have hP : P * P = 1 := by
    ext p q
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ p) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [σ]
  have h1 : (1 + N) * (1 - N) = 1 := by simp [add_mul, mul_sub, hN]
  have h2 : (1 - N) * (1 + N) = 1 := by simp [sub_mul, mul_add, hN]
  refine ⟨⟨(1 + N) * P, P * (1 - N), ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - N), h2, Matrix.one_mul, hP]
  · show ((1 + N) * P) *ᵥ Pi.single 0 1 = u
    have hPe : P *ᵥ Pi.single 0 1 = e := by
      ext k; rw [Matrix.mulVec_single_one]
      simp [P, e, σ, Matrix.one_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]
    have hNe : N *ᵥ e = u - e := by
      ext k; simp [N, e, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
    rw [← Matrix.mulVec_mulVec, hPe, Matrix.add_mulVec, Matrix.one_mulVec, hNe, add_sub_cancel]

theorem tri (eig : ∀ (n : ℕ) (T : J → Matrix (Fin (n+1)) (Fin (n+1)) R), (∀ i j, Commute (T i) (T j)) →
      ∃ (u : Fin (n+1) → R) (i0 : Fin (n+1)), u i0 = 1 ∧ ∀ j, ∃ c : R, T j *ᵥ u = c • u) :
    ∀ (n : ℕ) (T : J → Matrix (Fin n) (Fin n) R), (∀ i j, Commute (T i) (T j)) →
      ∃ X : GL (Fin n) R, ∀ j, (X.val * T j * X⁻¹.val).BlockTriangular id := by
  intro n
  induction n with
  | zero => exact fun T _ => ⟨1, fun j i => i.elim0⟩
  | succ n ih =>
    intro T hT
    obtain ⟨u, i0, hu, hc⟩ := eig n T hT
    obtain ⟨Y, hY⟩ := ext_basis u i0 hu
    let A : J → Matrix (Fin (n+1)) (Fin (n+1)) R := fun j => Y⁻¹.val * T j * Y.val
    have hYi : Y⁻¹.val *ᵥ u = Pi.single 0 1 := by
      rw [← hY, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have hA : ∀ j (a : Fin n), A j a.succ 0 = 0 := fun j a => by
      obtain ⟨c, hcj⟩ := hc j
      have e : A j *ᵥ Pi.single 0 1 = c • Pi.single 0 1 := by
        simp only [A]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hY, hcj, Matrix.mulVec_smul, hYi]
      have := congrFun e a.succ
      rw [Matrix.mulVec_single_one] at this
      simpa [Pi.single_apply, Fin.succ_ne_zero] using this
    have hAc : ∀ i j, A i * A j = A j * A i := fun i j => by
      simp only [A, Matrix.mul_assoc, Units.mul_inv_cancel_left]
      rw [← Matrix.mul_assoc (T i), (hT i j).eq, Matrix.mul_assoc]
    let S : J → Matrix (Fin n) (Fin n) R := fun j => (A j).submatrix Fin.succ Fin.succ
    have hS : ∀ i j, Commute (S i) (S j) := fun i j => by
      show S i * S j = S j * S i
      simp only [S]
      rw [← sub_mul' _ (hA i), ← sub_mul' _ (hA j), hAc i j]
    obtain ⟨Z, hZ⟩ := ih S hS
    let W : GL (Fin (n+1)) R := ⟨bd Z.val, bd Z⁻¹.val, by rw [bd_mul, Z.mul_inv, bd_one],
      by rw [bd_mul, Z.inv_mul, bd_one]⟩
    refine ⟨W * Y⁻¹, fun j p q hpq => ?_⟩
    have e : (W * Y⁻¹).val * T j * (W * Y⁻¹)⁻¹.val = bd Z.val * A j * bd Z⁻¹.val := by
      simp only [A, _root_.mul_inv_rev, Units.val_mul, W]
      simp only [Matrix.mul_assoc]; rfl
    rw [e]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨a, rfl⟩
    · exact absurd hpq (Fin.not_lt_zero _)
    rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨b, rfl⟩
    · exact conj_s0 _ _ (hA j) a
    · rw [bordered_mul_mul_succ_succ _ _ (hA j)]
      exact hZ j (show b < a from Fin.succ_lt_succ_iff.1 hpq)

end mat

theorem exists_common_integral_eigenvector (l : ℕ) [Fact l.Prime] {J : Type} (n : ℕ) (T : J → Matrix (Fin (n+1)) (Fin (n+1)) (Ol l))
    (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ (u : Fin (n+1) → Ol l) (i0 : Fin (n+1)), u i0 = 1 ∧ ∀ j, ∃ c : Ol l, T j *ᵥ u = c • u := by
  classical
  let φ : Ol l →+* Ql l := algebraMap _ _
  let vv : Valuation (Ql l) NNReal := Valued.v
  obtain ⟨v, hv0, hv⟩ := common_eig (K := Ql l) (V := Fin (n+1) → Ql l)
    (fun j => Matrix.toLin' ((T j).map φ)) (fun i j => by
      show _ * _ = _ * _
      simp only [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.map_mul, (hT i j).eq])
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => vv (v i)
  have h0 : v i0 ≠ 0 := by
    intro h
    apply hv0; ext k
    have := hi0 k; rw [h, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this (by simp))
  have hp : 0 < vv (v i0) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 h0
  let w : Fin (n+1) → Ql l := fun k => (v i0)⁻¹ * v k
  have hw : ∀ k, w k ∈ Ol l := fun k => by
    rw [Valuation.mem_valuationSubring_iff]
    show vv ((v i0)⁻¹ * v k) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ hp, mul_one]
    exact hi0 k
  let u : Fin (n+1) → Ol l := fun k => ⟨w k, hw k⟩
  have hu : u i0 = 1 := Subtype.ext (inv_mul_cancel₀ h0)
  refine ⟨u, i0, hu, fun j => ?_⟩
  obtain ⟨c, hc⟩ := hv j
  have hc' : (T j).map φ *ᵥ v = c • v := by simpa [Matrix.toLin'_apply] using hc
  have key : ∀ k, φ ((T j *ᵥ u) k) = c * w k := fun k => by
    rw [RingHom.map_mulVec]
    have : (φ ∘ u) = (v i0)⁻¹ • v := funext fun k => rfl
    rw [this, Matrix.mulVec_smul, hc']
    simp only [Pi.smul_apply, smul_eq_mul, w]; ring
  refine ⟨(T j *ᵥ u) i0, funext fun k => Subtype.ext ?_⟩
  have e1 := key k
  have e2 := key i0
  show φ ((T j *ᵥ u) k) = φ ((T j *ᵥ u) i0) * φ (u k)
  rw [e1, e2]
  show c * w k = c * w i0 * w k
  rw [show w i0 = 1 from inv_mul_cancel₀ h0, mul_one]

theorem jointTri : TameTaylorWilesSystems.TaylorWilesLevels.JointTri := fun l n _ J T hT => tri (exists_common_integral_eigenvector l) n T hT

end
end TameTaylorWilesSystems.CommonEigenvectors
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

section
variable {m : ℕ} {A : Type} [Field A] [IsAlgClosed A] {H : Subgroup G} {r r' : Rep m A}

def lin (hr : IsHom H r) : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A :=
  MonoidAlgebra.lift A _ H ⟨⟨fun g => (r g).val, by simp [hr.one]⟩, fun a b => by simp [hr _ a.2 _ b.2]⟩

lemma lin_of (hr : IsHom H r) (g : H) : lin hr (MonoidAlgebra.of A H g) = (r g).val := by simp [lin]

theorem irr_of_tr (hm : 0 < m) (hr : IsHom H r) (hr' : IsHom H r') (h' : Irr H r')
    (e : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) : Irr H r := by
  classical
  let f := lin hr
  let f' := lin hr'
  have sj' : Function.Surjective f' := fun X => by
    have : Submodule.span A ((fun g => (r' g).val) '' H) ≤ LinearMap.range f'.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, lin_of hr' ⟨g, hg⟩⟩)
    exact this (burnside hm hr' h' ▸ Submodule.mem_top)
  have tr : ∀ a, (f' a).trace = (f a).trace := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [lin_of, lin_of, e g g.2]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker f'.toLinearMap := fun a ha => by
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
    ext i j
    obtain ⟨b, hb⟩ := sj' (Matrix.single j i 1)
    have := tr (a * b)
    rw [map_mul, map_mul, ha, hb] at this
    simpa [Matrix.trace_mul_single] using this
  let g : LinearMap.range f.toLinearMap →ₗ[A] Matrix (Fin m) (Fin m) A :=
    (LinearMap.ker f.toLinearMap).liftQ f'.toLinearMap hker ∘ₗ
      f.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hg : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]; rintro M -
    obtain ⟨x, rfl⟩ := sj' M
    refine ⟨⟨f.toLinearMap x, LinearMap.mem_range_self _ x⟩, ?_⟩
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hfr : Module.finrank A (LinearMap.range f.toLinearMap) = Module.finrank A (Matrix (Fin m) (Fin m) A) :=
    le_antisymm (Submodule.finrank_le _) (by
      rw [← finrank_top A (Matrix (Fin m) (Fin m) A), ← hg]; exact LinearMap.finrank_range_le g)
  have sj : Function.Surjective f := fun M => by
    have := Submodule.eq_top_of_finrank_eq hfr
    obtain ⟨x, hx⟩ := (this ▸ Submodule.mem_top : M ∈ LinearMap.range f.toLinearMap)
    exact ⟨x, hx⟩
  intro V hV
  have inv : ∀ x, ∀ v ∈ V, f x *ᵥ v ∈ V := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => intro v hv; rw [lin_of]; exact hV g g.2 v hv
    | add a b ha hb => intro v hv; rw [map_add, Matrix.add_mulVec]; exact V.add_mem (ha v hv) (hb v hv)
    | smul c a ha => intro v hv; rw [map_smul, Matrix.smul_mulVec]; exact V.smul_mem c (ha v hv)
  by_cases h0 : V = ⊥
  · exact .inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  rw [eq_top_iff]; intro w _
  obtain ⟨x, hx⟩ := sj (Matrix.vecMulVec w (Pi.single k (v k)⁻¹))
  have := inv x v hv
  rwa [hx, Matrix.vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hk, MulOpposite.op_one, one_smul] at this
end

theorem lift : TameTaylorWilesSystems.TaylorWilesLevels.Lift := fun l a _ H ρb r ha hρ hirr hr e => by
  classical
  have hi : Irr H (red r) := irr_of_tr ha hr.1.red hρ hirr e
  obtain ⟨Xb, hX⟩ := brauer_nesbitt ha hr.1.red hρ hi hirr e
  obtain ⟨Xm, hXm⟩ : ∃ Xm : Matrix (Fin a) (Fin a) (Ol l), Xm.map (IsLocalRing.residue (Ol l)) = Xb.val :=
    ⟨fun i j => (IsLocalRing.residue_surjective (Xb.val i j)).choose,
      Matrix.ext fun i j => (IsLocalRing.residue_surjective (Xb.val i j)).choose_spec⟩
  have hdet : IsUnit Xm.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hXm]
    exact (Xb.isUnit.map Matrix.detMonoidHom).ne_zero
  let X : GL (Fin a) (Ol l) := ((Matrix.isUnit_iff_isUnit_det Xm).2 hdet).unit
  have hXb : Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X = Xb := Units.ext hXm
  refine ⟨X, ⟨fun g hg g' hg' => ?_, ?_⟩, fun g hg => ?_⟩
  · simp only [LocalLiftingRing.cj, hr.1 g hg g' hg']; group
  · have hc := hr.2
    have : (fun g => ((gen (LocalLiftingRing.cj X r) g).val : Matrix (Fin a) (Fin a) (Ql l))) = fun g =>
        (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X).val * (gen r g).val *
          (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X⁻¹).val := by
      funext g; simp [gen, LocalLiftingRing.cj]
    rw [this]
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hc
  · simp only [AutomorphyLiftingStatement.red, LocalLiftingRing.cj, map_mul, map_inv, hXb]
    exact (hX g hg).symm

end
end TameTaylorWilesSystems.CommonEigenvectors
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

theorem finsum_comm {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M] (S : κ → Module.End R M)
    (B : Module.End R M) (h : ∀ c, S c * B = B * S c) : (∑ᶠ c, S c) * B = B * ∑ᶠ c, S c := by
  by_cases hs : (Function.support S).Finite
  · rw [finsum_eq_sum _ hs, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => h c
  · rw [finsum_of_infinite_support hs]; simp

section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)

theorem doubleCoset_hecke_comm_of_comm (U V : Subgroup (Gv v a)) (ψ : Gv v a → A) (g : Gv v a) (B : Module.End A M)
    (h : ∀ x, ρ x * B = B * ρ x) : hkR ρ U V ψ g * B = B * hkR ρ U V ψ g :=
  finsum_comm _ B fun c => by rw [smul_mul_assoc, h, mul_smul_comm]

theorem mem_Iso {U : Subgroup (Gv v a)} {ψ : Gv v a → A} {m : M} :
    m ∈ Iso ρ U ψ ↔ ∀ u ∈ U, ρ u m = ψ u • m := by
  simp [Iso, Submodule.mem_iInf, sub_eq_zero]

theorem mem_cap {U V : Subgroup (Gv v a)} {g : Gv v a} {x : U} :
    x ∈ cap U V g ↔ g⁻¹ * x * g ∈ V := by
  simp only [cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩

def ChI (I : Subgroup (Gv v a)) (ψ : Gv v a → A) : Prop :=
  ψ 1 = 1 ∧ ∀ x ∈ I, ∀ y ∈ I, ψ (x * y) = ψ x * ψ y

variable {I : Subgroup (Gv v a)} {ψ : Gv v a → A}

theorem psi_inv (hψ : ChI I ψ) {x} (hx : x ∈ I) : ψ x⁻¹ * ψ x = 1 := by
  rw [← hψ.2 _ (I.inv_mem hx) _ hx, inv_mul_cancel, hψ.1]

theorem term_eq (hψ : ChI I ψ) {t} (ht : ∀ u ∈ I, t⁻¹ * u * t ∈ I → ψ (t⁻¹ * u * t) = ψ u)
    {m} (hm : m ∈ Iso ρ I ψ) (y z : I) (h : y⁻¹ * z ∈ cap I I t) :
    ψ (z : Gv v a)⁻¹ • ρ (z * t) m = ψ (y : Gv v a)⁻¹ • ρ (y * t) m := by
  set k : I := y⁻¹ * z with hkdef
  have hz : z = y * k := by simp [k]
  have hk := (mem_cap).1 h
  have e1 : ρ (z * t) m = ψ (t⁻¹ * k * t) • ρ (y * t) m := by
    have : ((z : I) : Gv v a) * t = (y * t) * (t⁻¹ * k * t) := by rw [hz]; simp [mul_assoc]
    rw [this, map_mul, Module.End.mul_apply, (mem_Iso ρ).1 hm _ hk, map_smul]
  rw [e1, ht _ k.2 hk, smul_smul]
  congr 1
  rw [hz]; simp only [Subgroup.coe_mul, mul_inv_rev]
  rw [hψ.2 _ (I.inv_mem k.2) _ (I.inv_mem y.2)]
  linear_combination (ψ (y : Gv v a)⁻¹) * psi_inv hψ k.2

theorem doubleCoset_hecke_mem_isotypic [Finite (I ⧸ cap I I t)] (hψ : ChI I ψ) (ht : ∀ u ∈ I, t⁻¹ * u * t ∈ I → ψ (t⁻¹ * u * t) = ψ u)
    {m} (hm : m ∈ Iso ρ I ψ) : hkR ρ I I ψ t m ∈ Iso ρ I ψ := by
  have := Fintype.ofFinite (I ⧸ cap I I t)
  let F : I → M := fun y => ψ (y : Gv v a)⁻¹ • ρ (y * t) m
  have hF : ∀ y z : I, (QuotientGroup.mk y : I ⧸ cap I I t) = QuotientGroup.mk z → F z = F y :=
    fun y z e => term_eq ρ hψ ht hm y z (QuotientGroup.eq.1 e)
  have hS : hkR ρ I I ψ t m = ∑ c : I ⧸ cap I I t, F c.out := by
    rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by simp [F]
  rw [mem_Iso]; intro u hu
  rw [hS, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : I)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : I) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e1]
  have e3 : ρ u (ρ (c.out * t) m) = ρ (u * c.out * t) m := by
    rw [mul_assoc u, map_mul ρ u, Module.End.mul_apply]
  simp only [F, map_smul, smul_smul, Subgroup.coe_mul, mul_inv_rev, e3]
  congr 1
  rw [hψ.2 _ (I.inv_mem c.out.2) _ (I.inv_mem hu)]
  linear_combination (-ψ ((c.out : I) : Gv v a)⁻¹) * psi_inv hψ hu
end

section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U)

theorem tr_comm {w w' : Pl L} (A ι : Type) [CommRing A] (hw : Gd F T w) (hw' : Gd F T w')
    (hap : Apart F w w') (h : Gv w a) (h' : Gv w' a) : D.tr w A ι h * D.tr w' A ι h' = D.tr w' A ι h' * D.tr w A ι h := by
  have c := D.cm w' hw' (D.i w h) h' (D.po w w' hw hw' hap h)
  ext f x i
  simp only [Module.End.mul_apply, Fac.tr, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_assoc, mul_assoc, c.eq]
end

theorem hkC : TameTaylorWilesSystems.TaylorWilesLevels.HkC := by
  intro a F L _ T Γ _ U D ι A A' _ _ w w' V V' ψ ψ' g g' φ hF hw hw' hap hV
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have := doubleCoset_hecke_comm_of_comm (D.tr w A ι) V V ψ g (hkR (D.tr w' A ι) V' V' ψ' g') fun x =>
      (doubleCoset_hecke_comm_of_comm (D.tr w' A ι) V' V' ψ' g' (D.tr w A ι x) fun y => (tr_comm D A ι hw hw' hap x y).symm).symm
    exact LinearMap.congr_fun this f
  · have hfin : Finite (V ⧸ cap V V g) := by
      rcases hV with rfl | ⟨b, rfl⟩
      · exact (hF L w a _ _ g).1
      · exact (hF L w a b b g).1
    have := Fintype.ofFinite (V ⧸ cap V V g)
    simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
    ext x i
    simp [pf, Finset.sum_apply, Fac.tr, map_sum, map_mul]
end
end TameTaylorWilesSystems.CommonEigenvectors
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

theorem parahoric_le_maximalCompact₂ {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    (b : Fin a → ℕ) : Par v b ≤ Kx v a :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, fun _ _ h => absurd h (lt_irrefl 0)⟩

theorem hkS : TameTaylorWilesSystems.TaylorWilesLevels.HkS := by
  intro a F L _ T Γ _ U Δ D ι _ _ A _ τ Q b χ w V ψ g hF hτ hinv hAdm hw hap hQ hnQ hψg f hf
  have memLev : ∀ x, x ∈ D.lev Q b ↔ x ∈ U ∧ ∀ w' ∈ Q, D.p w' x ∈ Par w' (b w') := fun x => by
    simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]
  have memS : ∀ f' : Γ → ι → A, f' ∈ D.S Δ τ Q b χ ↔ (∀ δ ∈ Δ, ∀ x, f' (δ * x) = f' x) ∧
      ∀ u ∈ D.lev Q b, ∀ x, ((∏ w ∈ Q, chB w (b w) (χ w) (D.p w u⁻¹)) • τ u) *ᵥ f' (x * u) = f' x :=
    fun _ => Iff.rfl
  have chB1 : ∀ w' ∈ Q, chB w' (b w') (χ w') 1 = 1 := fun w' h =>
    ((hF L w' a (b w') (b w') 1).2.2 A a (χ w') (hAdm.1 w' h).2.2.2).1
  obtain ⟨b0, hV⟩ : ∃ b0, V = Par w b0 := by
    by_cases hq : w ∈ Q
    · exact ⟨b w, (hQ hq).1⟩
    · exact ⟨_, (hnQ hq).1⟩
  have hVK : V ≤ Kx w a := hV ▸ parahoric_le_maximalCompact₂ b0
  have hfin : Finite (V ⧸ cap V V g) := hV ▸ (hF L w a b0 b0 g).1
  have hψ : ChI V ψ := by
    by_cases hq : w ∈ Q
    · obtain ⟨e1, e2⟩ := hQ hq
      subst e1 e2
      have := (hF L w a (b w) (b w) 1).2.2 A a (χ w) (hAdm.1 w hq).2.2.2
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨-, e2⟩ := hnQ hq
      subst e2
      exact ⟨rfl, fun _ _ _ _ => by simp⟩
  have iLev : ∀ v ∈ V, D.i w v ∈ D.lev Q b := fun v hv => by
    refine (memLev _).2 ⟨D.iU w hw v (hVK hv), fun w' h => ?_⟩
    by_cases e : w' = w
    · subst e; rw [D.pi w' hw]; exact (hQ h).1 ▸ hv
    · rw [D.po w w' hw (hAdm.1 w' h).1 (hap w' h e)]; exact one_mem _
  have cI : ∀ v ∈ V, (∏ w' ∈ Q, chB w' (b w') (χ w') (D.p w' (D.i w v)⁻¹)) = ψ v⁻¹ := fun v hv => by
    by_cases hq : w ∈ Q
    · rw [Finset.prod_eq_single_of_mem w hq fun w' h1 h2 => by
        rw [map_inv, D.po w w' hw (hAdm.1 w' h1).1 (hap w' h1 h2), inv_one, chB1 w' h1]]
      rw [map_inv, D.pi w hw, (hQ hq).2]
    · rw [(hnQ hq).2, Finset.prod_eq_one fun w' h1 => by
        rw [map_inv, D.po w w' hw (hAdm.1 w' h1).1 (hap w' h1 (fun e => hq (e ▸ h1))), inv_one, chB1 w' h1]]
      rfl
  have tI : ∀ v, τ (D.i w v) = 1 := fun v => by
    have := hinv w hw 1 v; rw [one_mul] at this; rw [this, hτ.1]
  have hfI : ∀ f' ∈ D.S Δ τ Q b χ, f' ∈ Iso (D.tr w A ι) V ψ := fun f' hf' => by
    rw [mem_Iso]; intro v hv
    funext x
    have e := ((memS f').1 hf').2 _ (iLev v hv) x
    rw [cI v hv, tI, Matrix.smul_mulVec, Matrix.one_mulVec] at e
    show f' (x * D.i w v) = ψ v • f' x
    rw [← e, smul_smul, mul_comm, psi_inv hψ hv, one_smul]
  have hFI := doubleCoset_hecke_mem_isotypic (D.tr w A ι) (t := g) hψ hψg (hfI f hf)
  set Fh := hkR (D.tr w A ι) V V ψ g f with hFh
  refine (memS Fh).2 ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · let Lδ : Module.End A (Γ → ι → A) :=
      { toFun := fun f' y => f' (δ * y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc := doubleCoset_hecke_comm_of_comm (D.tr w A ι) V V ψ g Lδ fun h => by
      ext f' y i; simp [Lδ, Fac.tr, mul_assoc]
    have e1 : Lδ f = f := funext fun y => ((memS f).1 hf).1 δ hδ y
    have := LinearMap.congr_fun hc f
    simp only [Module.End.mul_apply, e1] at this
    exact congrFun this.symm x
  · obtain ⟨huU, huQ⟩ := (memLev u).1 hu
    set k := D.p w u with hk
    have hkV : k ∈ V := by
      by_cases hq : w ∈ Q
      · exact (hQ hq).1 ▸ huQ w hq
      · exact (hnQ hq).1 ▸ D.pU w hw u huU
    set u' := u * (D.i w k)⁻¹ with hu'
    have pu' : D.p w u' = 1 := by rw [hu', map_mul, map_inv, D.pi w hw, ← hk, mul_inv_cancel]
    have hu'L : u' ∈ D.lev Q b := (D.lev Q b).mul_mem hu ((D.lev Q b).inv_mem (iLev k hkV))
    have huu : u = u' * D.i w k := by rw [hu', inv_mul_cancel_right]
    let c' : A := ∏ w ∈ Q, chB w (b w) (χ w) (D.p w u'⁻¹)
    let R : Module.End A (Γ → ι → A) :=
      { toFun := fun f' y => (c' • τ u') *ᵥ f' (y * u'),
        map_add' := fun _ _ => by funext y; simp [Matrix.mulVec_add],
        map_smul' := fun _ _ => by funext y; simp [Matrix.mulVec_smul] }
    have hR := doubleCoset_hecke_comm_of_comm (D.tr w A ι) V V ψ g R fun h => by
      have cm := D.cm w hw u' h pu'
      ext f' y i
      simp only [Module.End.mul_apply, R, Fac.tr, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      rw [mul_assoc, mul_assoc, cm.eq]
    have eR : R f = f := funext fun y => ((memS f).1 hf).2 u' hu'L y
    have eRF : R Fh = Fh := by
      have := LinearMap.congr_fun hR f
      simp only [Module.End.mul_apply, eR] at this
      exact this.symm
    have cu : (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u⁻¹)) = ψ k⁻¹ * c' := by
      have oth : ∀ w' ∈ Q, w' ≠ w → D.p w' u⁻¹ = D.p w' u'⁻¹ := fun w' hw'Q hne => by
        rw [huu, mul_inv_rev, map_mul, map_inv (D.p w') (D.i w k),
          D.po w w' hw (hAdm.1 w' hw'Q).1 (hap w' hw'Q hne) k, inv_one, one_mul]
      by_cases hq : w ∈ Q
      · simp only [c']
        rw [← Finset.mul_prod_erase Q _ hq, ← Finset.mul_prod_erase Q (fun w => chB w (b w) (χ w) (D.p w u'⁻¹)) hq]
        have e1 : D.p w u⁻¹ = k⁻¹ := by rw [map_inv, hk]
        have e2 : D.p w u'⁻¹ = 1 := by rw [map_inv, pu', inv_one]
        rw [e1, e2, chB1 w hq, (hQ hq).2, one_mul]
        congr 1
        exact Finset.prod_congr rfl fun w' h => by
          rw [oth w' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)]
      · rw [(hnQ hq).2, Pi.one_apply, one_mul]
        exact Finset.prod_congr rfl fun w' h => by rw [oth w' h (fun e => hq (e ▸ h))]
    have tu : τ u = τ u' := by rw [huu, hinv w hw]
    have Fk : Fh (x * u) = ψ k • Fh (x * u') := by
      have := (mem_Iso _).1 hFI k hkV
      rw [huu, ← mul_assoc]
      exact congrFun this (x * u')
    rw [cu, tu, Fk, Matrix.mulVec_smul, mul_smul, Matrix.smul_mulVec, smul_smul, mul_comm (ψ k),
      psi_inv hψ hkV, one_smul]
    exact congrFun eRF x
end
end TameTaylorWilesSystems.CommonEigenvectors
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.ParahoricCharacters
noncomputable section

def ev {l : ℕ} [Fact l.Prime] (E : Cf l) (K : ℕ) (ζ : Ql l) (x : PolarisedDeformation.DiamondGroupRing E 1 K) : Ql l :=
  x.coeff.sum fun m r => (r : Ql l) * ζ ^ (m 0).val

def GroupRingInterpolation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K c : ℕ) (x : PolarisedDeformation.DiamondGroupRing E 1 K), c ≤ K →
  (∀ ζ : Ql l, ζ ^ (l ^ K) = 1 → ζ ^ (l ^ c) ≠ 1 → ev E K ζ x = 0) →
  ∃ y : OE E, PolarisedDeformation.aug E 1 K x = (l : OE E) ^ (K - c) * y

def IwahoriBlockCharacter : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ)
  (b : Fin a → ℕ) (hb : ∀ i, b i < a) (A : Type) [CommRing A] (χ : Fin a → Fv v → A), Monotone b →
  (∀ j, IsTameChar v (χ j)) → ∀ g ∈ IwahoriSubgroup₃ v a, chB v b χ g = chB v (fun i => i.val) (fun i => χ ⟨b i, hb i⟩) g

def GroupRingEvalHom : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : ℕ) (ζ : Ql l), ζ ^ (l ^ K) = 1 →
  ev E K ζ 1 = 1 ∧ ∀ x y : PolarisedDeformation.DiamondGroupRing E 1 K, ev E K ζ (x + y) = ev E K ζ x + ev E K ζ y ∧
    ev E K ζ (x * y) = ev E K ζ x * ev E K ζ y

def GroupRingSeparated : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : ℕ) (x : PolarisedDeformation.DiamondGroupRing E 1 K),
  (∀ ζ : Ql l, ζ ^ (l ^ K) = 1 → ev E K ζ x = 0) → x = 0

def InertialTypeInFamily : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) (K c d : ℕ) (ρb : Rep a (kl l))
  (t : G → Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) (Pt : Type) [Finite Pt] (ζ : Pt → Ql l)
  (r : Pt → Rep a (Ol l)) (P : Pt → Submodule (Ql l) (Fin d → Ql l)) (p₀ : Pt) (σ : Rep a (Ol l))
  (g₀ : G) (n : Fin a → ℕ) (e : Fin a → ZMod (l ^ K)),
  FiniteDimensional ℚ_[l] E → 0 < a → c < K → a ≤ l ^ c → Over E (Gal L) ρb → Irr (Gal L) ρb →
  (∀ p, ζ p ^ (l ^ K) = 1) → (∀ z : Ql l, z ^ (l ^ K) = 1 → ⨆ (p : Pt) (_ : ζ p = z), P p = ⊤) →
  (∀ p, P p ≠ ⊥) → (∀ p, IsRep (Gal L) (r p)) →
  (∀ p, ∀ g ∈ Gal L, (red (r p) g).val.trace = (ρb g).val.trace) →
  (∀ p, ∀ g ∈ Gal L, ∀ v ∈ P p, (t g).map (ev E K (ζ p)) *ᵥ v = (gen (r p) g).val.trace • v) →
  (∀ p, ζ p ^ (l ^ c) ≠ 1 → tyI n (fun j => ζ p ^ (e j).val) (gen (r p) g₀).val = ⊥) →
  ζ p₀ = 1 → σ ∈ Lifts (Gal L) ρb → AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (r p₀)) → g₀ ∈ Gal L →
  tyI n (fun _ => (1 : Ol l)) (σ g₀).val ≤ Ideal.span {(l : Ol l) ^ (K - c)}

end
end TameTaylorWilesSystems.ParahoricCharacters
end
section

open scoped Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace TameTaylorWilesSystems.ParahoricCharacters
noncomputable section

theorem poly_int {F : Type} [Field F] {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (hn : n = d * e)
    {ζ₀ : F} (hζ : IsPrimitiveRoot ζ₀ n) (P : F[X]) (hP : P.natDegree < n)
    (h0 : ∀ ζ : F, ζ ^ n = 1 → ζ ^ d ≠ 1 → P.eval ζ = 0) :
    P.eval 1 = (e : F) * ∑ i ∈ Finset.range d, P.coeff i := by
  have hnp : 0 < n := hn ▸ Nat.mul_pos hd he
  have hdvd : (X ^ n - 1 : F[X]) ∣ (X ^ d - 1) * P := by
    rw [X_pow_sub_one_eq_prod hnp hζ]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => pairwise_coprime_X_sub_C (s := fun x : F => x) (fun _ _ h => h) hab) fun ζ hz => ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_mul]
    have hz' : ζ ^ n = 1 := by simpa [Polynomial.mem_nthRootsFinset hnp] using hz
    by_cases h : ζ ^ d = 1
    · simp [h]
    · simp [h0 ζ hz' h]
  obtain ⟨S, hS⟩ := hdvd
  have hX : (X ^ d - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hd 1
  have hXn : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hnp 1
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hfac : (X ^ n - 1 : F[X]) = (X ^ d - 1) * ∑ i ∈ Finset.range (e' + 1), (X ^ d) ^ i := by
    rw [mul_geom_sum, ← pow_mul, ← hn]
  have hPS : P = (∑ i ∈ Finset.range (e' + 1), (X ^ d) ^ i) * S := by
    apply mul_left_cancel₀ hX
    rw [hS, hfac, mul_assoc]
  have hSd : S.natDegree < d := by
    by_cases hS0 : S = 0
    · simpa [hS0] using hd
    have hP0 : P ≠ 0 := fun e0 => by
      rw [e0, mul_zero] at hS
      exact (mul_ne_zero hXn hS0) hS.symm
    have := congrArg natDegree hS
    rw [natDegree_mul hX hP0, natDegree_mul hXn hS0] at this
    have h1 : (X ^ d - 1 : F[X]).natDegree = d := by
      simpa using natDegree_X_pow_sub_C (n := d) (r := (1 : F))
    have h2 : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : F))
    omega
  have hco : ∀ i < d, P.coeff i = S.coeff i := fun i hi => by
    rw [hPS, geom_sum_succ, add_mul, one_mul, mul_assoc, coeff_add, coeff_X_pow_mul', if_neg (by omega),
      zero_add]
  have hS1 : S.eval 1 = ∑ i ∈ Finset.range d, S.coeff i := by
    rw [eval_eq_sum_range' hSd]; simp
  rw [Finset.sum_congr rfl fun i hi => hco i (Finset.mem_range.1 hi), ← hS1]
  conv_lhs => rw [hPS]
  simp [eval_mul, eval_finsetSum]

theorem gRint : GroupRingInterpolation := by
  intro l _ E K c x hc h
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have : NeZero (l ^ K) := ⟨(pow_pos hl K).ne'⟩
  let P₀ : (OE E)[X] := x.coeff.sum fun m r => C r * X ^ (m 0).val
  let ι : OE E →+* Ql l := (OE E).subtype
  let P : (Ql l)[X] := P₀.map ι
  have hev : ∀ ζ : Ql l, P.eval ζ = ev E K ζ x := fun ζ => by
    simp [P, P₀, ev, Finsupp.sum, Polynomial.map_sum, eval_finsetSum, ι]
  have hdeg : P.natDegree < l ^ K := by
    refine lt_of_le_of_lt (natDegree_map_le) ?_
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := l ^ K - 1) _ _ fun m _ => ?_) ?_
    · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := ZMod.val_lt (m 0)
      omega
    · have := pow_pos hl K
      omega
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ K)
  have key := poly_int (d := l ^ c) (e := l ^ (K - c)) (pow_pos hl c) (pow_pos hl _)
    (by rw [← pow_add]; congr 1; omega) hζ₀ P hdeg fun ζ h1 h2 => by rw [hev, h ζ h1 h2]
  refine ⟨∑ i ∈ Finset.range (l ^ c), P₀.coeff i, Subtype.ext ?_⟩
  have haug : ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l) = P.eval 1 := by
    rw [hev]
    simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_apply, ev, Finsupp.sum]
  rw [haug, key]
  simp [P, ι]

end
end TameTaylorWilesSystems.ParahoricCharacters
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
variable {l : ℕ} [Fact l.Prime]

abbrev io (E : Cf l) : OE E →+* Ql l := (OE E).subtype

lemma adjoin_eig {E : Cf l} {D : ℕ} {J : Type} (T : J → Matrix (Fin D) (Fin D) (OE E))
    (v : Fin D → Ql l) (μ : J → Ql l) (hv : ∀ j, (T j).map (io E) *ᵥ v = μ j • v) :
    ∀ x ∈ Algebra.adjoin (OE E) (Set.range T), ∃ c : Ql l, x.map (io E) *ᵥ v = c • v := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain ⟨j, rfl⟩ := h; exact ⟨μ j, hv j⟩
  | algebraMap o =>
    refine ⟨(o : Ql l), ?_⟩
    ext i
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec, hc, hd, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c * d, by rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hc, smul_smul,
      mul_comm]⟩

lemma mem_smul_top_pi {R : Type} [CommRing R] {n : ℕ} (I : Ideal R) (x : Fin n → R)
    (h : x ∈ I • (⊤ : Submodule R (Fin n → R))) (i : Fin n) : x i ∈ I := by
  refine Submodule.smul_induction_on (p := fun x : Fin n → R => x i ∈ I) h ?_ ?_
  · intro r hr m _; simpa using I.mul_mem_right (m i) hr
  · intro x y hx hy; simpa using I.add_mem hx hy

lemma norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have h1 : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, norm_algebraMap']; exact Padic.norm_p_lt_one

lemma pow_small {r : ℝ} (hr : r < 1) {x : ℝ} (hx : ∀ N : ℕ, x ≤ r ^ N) (h0 : 0 ≤ r) : x ≤ 0 := by
  by_contra h; push Not at h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h hr
  exact absurd (hx N) (not_le.2 hN)

theorem eig_idem (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (OE E)] {D : ℕ} {J : Type}
    (T : J → Matrix (Fin D) (Fin D) (OE E)) (a : J → OE E) (e : Matrix (Fin D) (Fin D) (OE E))
    (he : e ∈ Algebra.adjoin (OE E) (Set.range T)) (hee : e * e = e)
    (hL : ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((T j).map φ)) (fun j => φ (a j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)))
    (v : Fin D → Ql l) (hv0 : v ≠ 0) (μ : J → Ql l) (hv : ∀ j, (T j).map (io E) *ᵥ v = μ j • v) :
    ((∀ j, ‖μ j - a j‖ < 1) → e.map (io E) *ᵥ v = v) ∧
      ((∃ j, ¬ ‖μ j - a j‖ < 1) → e.map (io E) *ᵥ v = 0) := by
  obtain ⟨c, hc⟩ := adjoin_eig T v μ hv e he
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have c01 : c = 0 ∨ c = 1 := by
    have h2 : e.map (io E) *ᵥ (e.map (io E) *ᵥ v) = e.map (io E) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hee]
    rw [hc, Matrix.mulVec_smul, hc, smul_smul] at h2
    have := congr_fun h2 i0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : c * c = c := mul_right_cancel₀ hi0 this
    rcases mul_eq_zero.1 (show c * (c - 1) = 0 by rw [mul_sub, this]; ring) with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  set E' : Cf l := E ⊔ IntermediateField.adjoin ℚ_[l] (Set.range v) with hE'
  have fd' : FiniteDimensional ℚ_[l] E' := by
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range v)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨-, ⟨ϖ, hϖ, hϖd⟩, noeth, -, inst', comp', hm'⟩ := oEx l E' fd'
  obtain ⟨_, _, _, _, _i, _, hm⟩ := oEx l E fd
  let _ := inst'
  have hle : OE E ≤ OE E' := fun x hx => ⟨(le_sup_left : E ≤ E') hx.1, hx.2⟩
  set ι : OE E →+* OE E' := Subring.inclusion hle
  have hloc : IsLocalHom ι := ⟨fun o hu => by
    by_contra h
    have h1 : o ∈ maximalIdeal (OE E) := (mem_maximalIdeal _).2 h
    have h2 : ι o ∈ maximalIdeal (OE E') := (hm' _).2 ((hm o).1 h1)
    exact (mem_maximalIdeal _).1 h2 hu⟩
  have hL' := hL (OE E') ι ⟨noeth, comp'⟩ hloc
  have keyv : ∀ (M : Matrix (Fin D) (Fin D) (OE E)) (x : Fin D → OE E'),
      (fun i => ((M.map ι *ᵥ x) i : Ql l)) = M.map (io E) *ᵥ (fun i => (x i : Ql l)) := by
    intro M x; ext i
    exact (RingHom.map_mulVec (io E') (M.map ι) x i).trans (by rw [Matrix.map_map]; rfl)
  have normpow : ∀ (N : ℕ) (x : OE E'), x ∈ maximalIdeal (OE E') ^ N → ‖(x : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ N := by
    intro N x hx
    have hle : maximalIdeal (OE E') ≤ Ideal.span {ϖ} := fun o ho =>
      Ideal.mem_span_singleton.2 (hϖd o ((hm' o).1 ho))
    have := Ideal.pow_right_mono hle N hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨y, rfl⟩ := this
    rw [Subring.coe_mul, norm_mul, Subring.coe_pow, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (mem_coefficientRing_iff.1 y.2).2
  obtain ⟨m, hm1⟩ : ∃ m : ℕ, ∀ i, ‖(l : Ql l) ^ m * v i‖ ≤ 1 := by
    set B : ℝ := 1 + ∑ i, ‖v i‖
    have hB : 0 < B := by positivity
    obtain ⟨m, hmB⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB) (norm_l_lt (l := l))
    refine ⟨m, fun i => ?_⟩
    rw [norm_mul, norm_pow]
    have : ‖v i‖ ≤ B := by
      have := Finset.single_le_sum (f := fun i => ‖v i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [B] at this ⊢; linarith
    calc ‖(l : Ql l)‖ ^ m * ‖v i‖ ≤ B⁻¹ * B :=
          mul_le_mul hmB.le this (norm_nonneg _) (inv_nonneg.2 hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have memE' : ∀ i, (l : Ql l) ^ m * v i ∈ E' := fun i =>
    E'.mul_mem (pow_mem (E'.natCast_mem l) m)
      ((le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  set u : Fin D → OE E' := fun i => ⟨(l : Ql l) ^ m * v i, mem_coefficientRing_iff.2 ⟨memE' i, hm1 i⟩⟩ with hu_def
  have hu : (fun i => (u i : Ql l)) = (l : Ql l) ^ m • v := by ext i; simp [u]
  have hl0 : ((l : Ql l) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hu0 : (u i0 : Ql l) ≠ 0 := by simp [u, hi0, hl0]
  have stepv : ∀ j (x : Fin D → OE E') (s : Ql l), (fun i => (x i : Ql l)) = s • v →
      (fun i => (((Matrix.toLin' ((T j).map ι) - ι (a j) • 1) x) i : Ql l)) = ((μ j - a j) * s) • v := by
    intro j x s hx
    have h1 := keyv (T j) x
    ext i
    have h2 := congr_fun h1 i
    simp only [LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply, Module.End.one_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    push_cast
    rw [h2, hx, Matrix.mulVec_smul, hv j, show ((ι (a j) : OE E') : Ql l) = (a j : Ql l) from rfl,
      show (x i : Ql l) = (s • v) i from congr_fun hx i]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have powv : ∀ j n, (fun i => ((((Matrix.toLin' ((T j).map ι) - ι (a j) • 1) ^ n) u) i : Ql l)) =
      ((μ j - a j) ^ n * (l : Ql l) ^ m) • v := by
    intro j n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, stepv j _ _ ih]; congr 1; ring
  have eu : ∀ y, Matrix.toLin' (e.map ι) y = u → e.map ι *ᵥ u = u := by
    intro y hy
    rw [Matrix.toLin'_apply] at hy
    rw [← hy, Matrix.mulVec_mulVec, ← Matrix.map_mul, hee]
  constructor
  · intro hall
    have hν : ∀ j, ∃ ν : OE E', (ν : Ql l) = μ j - a j ∧ ν ∈ maximalIdeal (OE E') := by
      intro j
      have h1 := congr_fun (keyv (T j) u) i0
      rw [hu, Matrix.mulVec_smul, hv j] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have hmem : μ j ∈ E' := by
        have : μ j = (((T j).map ι *ᵥ u) i0 : Ql l) / (u i0 : Ql l) := by
          rw [h1, eq_div_iff hu0]; simp [u]; ring
        rw [this]; exact E'.div_mem (((T j).map ι *ᵥ u) i0).2.1 (u i0).2.1
      have hmem' : μ j - a j ∈ OE E' :=
        mem_coefficientRing_iff.2 ⟨E'.sub_mem hmem ((le_sup_left : E ≤ E') (a j).2.1), (hall j).le⟩
      exact ⟨⟨_, hmem'⟩, rfl, (hm' _).2 (hall j)⟩
    have hloc' : u ∈ Loc (maximalIdeal (OE E')) (fun j => Matrix.toLin' ((T j).map ι))
        (fun j => ι (a j)) ⊤ := by
      refine ⟨Submodule.mem_top, fun j N => ⟨N, ?_⟩⟩
      obtain ⟨ν, hν1, hν2⟩ := hν j
      have : ((Matrix.toLin' ((T j).map ι) - ι (a j) • 1) ^ N) u = ν ^ N • u := by
        ext i
        have := congr_fun (powv j N) i
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this, Subring.coe_mul, Subring.coe_pow, hν1]; simp [u]; ring
      rw [this]; exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hν2 N) Submodule.mem_top
    rw [hL'] at hloc'
    obtain ⟨y, hy⟩ := hloc'
    have h3 := keyv e u
    rw [eu y hy, hu, Matrix.mulVec_smul] at h3
    exact (smul_right_injective _ hl0 h3).symm
  · rintro ⟨j, hj⟩
    rcases c01 with rfl | rfl
    · simpa using hc
    exfalso
    have he1 : e.map ι *ᵥ u = u := by
      ext i
      have := congr_fun (keyv e u) i
      rw [this, hu, Matrix.mulVec_smul, hc, one_smul]
      simp [u]
    have hloc' : u ∈ Loc (maximalIdeal (OE E')) (fun j => Matrix.toLin' ((T j).map ι))
        (fun j => ι (a j)) ⊤ := by
      rw [hL']; exact ⟨u, by rw [Matrix.toLin'_apply, he1]⟩
    have hb : ‖(u i0 : Ql l)‖ ≤ 0 := by
      refine pow_small (r := ‖(ϖ : Ql l)‖) hϖ (fun N => ?_) (norm_nonneg _)
      obtain ⟨n, hn⟩ := hloc'.2 j N
      have h1 := normpow N _ (mem_smul_top_pi _ _ hn i0)
      have h2 := congr_fun (powv j n) i0
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h2, norm_mul, norm_mul, norm_pow] at h1
      have h4 : (1 : ℝ) ≤ ‖μ j - a j‖ ^ n := one_le_pow₀ (not_lt.1 hj)
      calc ‖(u i0 : Ql l)‖ = ‖(l : Ql l) ^ m‖ * ‖v i0‖ := by simp [u]
        _ ≤ ‖μ j - a j‖ ^ n * (‖(l : Ql l) ^ m‖ * ‖v i0‖) :=
          le_mul_of_one_le_left (by positivity) h4
        _ ≤ _ := by rw [← mul_assoc]; exact h1
    exact hu0 (norm_le_zero_iff.1 hb)
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

section coord
variable {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {D : ℕ}

abbrev cb (b : Fin D → X) : (Fin D → A) →ₗ[A] X := Fintype.linearCombination A b

lemma basisCombination_apply (b : Fin D → X) (x : Fin D → A) : cb b x = ∑ i, x i • b i := by
  simp [Fintype.linearCombination_apply]

lemma range_basisCombination (b : Fin D → X) : LinearMap.range (cb (A := A) b) = Submodule.span A (Set.range b) :=
  Fintype.range_linearCombination A b

open Classical in
def mat (b : Fin D → X) (O : X →ₗ[A] X) : Matrix (Fin D) (Fin D) A := fun i k =>
  if h : ∃ y : Fin D → A, cb b y = O (b k) then h.choose i else 0

lemma mat_spec (b : Fin D → X) (O : X →ₗ[A] X) (hO : ∀ k, O (b k) ∈ Submodule.span A (Set.range b))
    (x : Fin D → A) : cb b (mat b O *ᵥ x) = O (cb b x) := by
  have hk : ∀ k, ∃ y : Fin D → A, cb b y = O (b k) := fun k => by
    have := hO k; rw [← range_basisCombination] at this; exact this
  have col : ∀ k, cb b (fun i => mat b O i k) = O (b k) := fun k => by
    simp only [mat, dif_pos (hk k)]; exact (hk k).choose_spec
  have hx : x = ∑ k, x k • Pi.single k (1 : A) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have e1 : cb b (Pi.single k (1 : A)) = b k := by simp [basisCombination_apply, Pi.single_apply]
  rw [Matrix.mulVec_single_one, e1, ← col k]
  rfl

lemma mat_uniq (b : Fin D → X) (hb : LinearIndependent A b) (O : X →ₗ[A] X) (M : Matrix (Fin D) (Fin D) A)
    (hM : ∀ x, cb b (M *ᵥ x) = O (cb b x)) (hO : ∀ k, O (b k) ∈ Submodule.span A (Set.range b)) :
    mat b O = M := by
  have inj : Function.Injective (cb (A := A) b) := by
    rw [injective_iff_map_eq_zero]; intro g hg
    exact funext (Fintype.linearIndependent_iff.1 hb g (by rwa [basisCombination_apply] at hg))
  ext i k
  have := congr_fun (inj ((mat_spec b O hO (Pi.single k 1)).trans (hM (Pi.single k 1)).symm)) i
  simpa [Matrix.mulVec_single_one] using this

lemma cb_injective_of_linearIndependent (b : Fin D → X) (hb : LinearIndependent A b) : Function.Injective (cb (A := A) b) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  exact funext (Fintype.linearIndependent_iff.1 hb g (by rwa [basisCombination_apply] at hg))

lemma mat_pow (b : Fin D → X) (O : X →ₗ[A] X) (c : A) (hO : ∀ k, O (b k) ∈ Submodule.span A (Set.range b))
    (n : ℕ) (x : Fin D → A) :
    cb b (((Matrix.toLin' (mat b O) - c • 1) ^ n) x) = ((O - c • 1) ^ n) (cb b x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1
    simp [Matrix.toLin'_apply, mat_spec b O hO]

lemma basisCombination_mem_localization_iff (𝔪 : Ideal A) (b : Fin D → X) (hb : LinearIndependent A b) {J : Type} (O : J → X →ₗ[A] X)
    (a : J → A) (hO : ∀ j k, O j (b k) ∈ Submodule.span A (Set.range b)) (x : Fin D → A) :
    cb b x ∈ Loc 𝔪 O a (Submodule.span A (Set.range b)) ↔
      x ∈ Loc 𝔪 (fun j => Matrix.toLin' (mat b (O j))) a ⊤ := by
  have key : ∀ (N : ℕ) (y : Fin D → A), cb b y ∈ 𝔪 ^ N • Submodule.span A (Set.range b) ↔
      y ∈ 𝔪 ^ N • (⊤ : Submodule A (Fin D → A)) := by
    intro N y
    rw [← range_basisCombination, LinearMap.range_eq_map, ← Submodule.map_smul'']
    constructor
    · rintro ⟨z, hz, e⟩; rwa [← cb_injective_of_linearIndependent b hb e]
    · intro h; exact ⟨y, h, rfl⟩
  constructor
  · rintro ⟨-, h⟩
    refine ⟨Submodule.mem_top, fun j N => ?_⟩
    obtain ⟨n, hn⟩ := h j N
    exact ⟨n, (key N _).1 (by rw [mat_pow b (O j) (a j) (hO j)]; exact hn)⟩
  · rintro ⟨-, h⟩
    refine ⟨by rw [← range_basisCombination]; exact ⟨x, rfl⟩, fun j N => ?_⟩
    obtain ⟨n, hn⟩ := h j N
    exact ⟨n, by rw [← mat_pow b (O j) (a j) (hO j)]; exact (key N _).2 hn⟩

end coord

section bc
variable {A A' X X' : Type} [CommRing A] [CommRing A'] [AddCommGroup X] [Module A X] [AddCommGroup X']
  [Module A' X'] {D : ℕ}

lemma semilinear_map_cb (φ : A →+* A') (p : X →+ X') (hp : ∀ (c : A) x, p (c • x) = φ c • p x) (b : Fin D → X)
    (x : Fin D → A) : p (cb b x) = cb (fun k => p (b k)) (fun i => φ (x i)) := by
  simp [basisCombination_apply, map_sum, hp]

lemma mat_map (φ : A →+* A') (p : X →+ X') (hp : ∀ (c : A) x, p (c • x) = φ c • p x) (b : Fin D → X)
    (hb' : LinearIndependent A' fun k => p (b k)) (O : X →ₗ[A] X) (O' : X' →ₗ[A'] X')
    (hO : ∀ k, O (b k) ∈ Submodule.span A (Set.range b)) (hc : ∀ k, O' (p (b k)) = p (O (b k))) :
    mat (fun k => p (b k)) O' = (mat b O).map φ := by
  have col : ∀ k, O' (p (b k)) = cb (fun k => p (b k)) (fun i => φ (mat b O i k)) := fun k => by
    rw [hc, ← semilinear_map_cb φ p hp]
    congr 1
    have := mat_spec b O hO (Pi.single k 1)
    rw [Matrix.mulVec_single_one, show cb b (Pi.single k (1 : A)) = b k by simp [basisCombination_apply, Pi.single_apply]]
      at this
    exact this.symm
  have hO' : ∀ k, O' (p (b k)) ∈ Submodule.span A' (Set.range fun k => p (b k)) := fun k => by
    rw [col, ← range_basisCombination]; exact ⟨_, rfl⟩
  refine mat_uniq _ hb' O' _ (fun x => ?_) hO'
  have hx : x = ∑ k, x k • Pi.single k (1 : A') := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have e1 : cb (fun k => p (b k)) (Pi.single k (1 : A')) = p (b k) := by simp [basisCombination_apply, Pi.single_apply]
  rw [Matrix.mulVec_single_one, e1, col]
  rfl

end bc
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
variable {l : ℕ} [Fact l.Prime]

section build
variable {E : Cf l} {M V : Type} [AddCommGroup M] [Module (OE E) M] [AddCommGroup V] [Module (Ql l) V]
  [Module (OE E) V] [IsScalarTower (OE E) (Ql l) V]

abbrev jQ (j : M →ₗ[OE E] V) : Ql l ⊗[OE E] M →ₗ[Ql l] V := j.liftBaseChange (Ql l)

lemma jQ_baseChange_comm (j : M →ₗ[OE E] V) (t : Module.End (OE E) M) (TV : Module.End (Ql l) V)
    (h : ∀ m, j (t m) = TV (j m)) (w : Ql l ⊗[OE E] M) : jQ j (t.baseChange (Ql l) w) = TV (jQ j w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c m => simp [LinearMap.liftBaseChange_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma iSup_comap_eq_top {X : Type} (j : M →ₗ[OE E] V) (hinj : Function.Injective (jQ j))
    (P : X → Submodule (Ql l) V) (hP : ∀ x, P x ≤ LinearMap.range (jQ j))
    (htop : LinearMap.range (jQ j) ≤ ⨆ x, P x) : ⨆ x, (P x).comap (jQ j) = ⊤ := by
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_iSup, Submodule.map_top]
  refine le_antisymm (iSup_le fun x => LinearMap.map_le_range) ?_
  refine htop.trans (iSup_mono fun x => ?_)
  rw [Submodule.map_comap_eq]; exact le_inf (hP x) le_rfl

lemma comap_ne_bot (j : M →ₗ[OE E] V) (P : Submodule (Ql l) V) (hP : P ≤ LinearMap.range (jQ j))
    (hne : P ≠ ⊥) : P.comap (jQ j) ≠ ⊥ := by
  intro h
  apply hne
  rw [eq_bot_iff]; intro v hv
  obtain ⟨w, rfl⟩ := hP hv
  have : w ∈ P.comap (jQ j) := hv
  rw [h] at this; simp [(Submodule.mem_bot _).1 this]

theorem exists_extension_hecke_operators (hM : PolarisedDeformation.D.HeckeOperatorsExtend) (fd : FiniteDimensional ℚ_[l] E) (L : Fld) {a : ℕ}
    [Module.Finite (OE E) M] [Module.Free (OE E) M] {X : Type} [Finite X] (r : X → Rep a (Ol l))
    (j : M →ₗ[OE E] V) (hinj : Function.Injective (jQ j)) (P : X → Submodule (Ql l) V)
    (hP : ∀ x, P x ≤ LinearMap.range (jQ j)) (htop : LinearMap.range (jQ j) ≤ ⨆ x, P x)
    (t₀ : G → Module.End (OE E) M) (TV : G → Module.End (Ql l) V) (Dn : Set G) (hDn : Dn ⊆ Gal L)
    (hcl : (Gal L : Set G) ⊆ closure Dn) (hrep : ∀ x, IsRep (Gal L) (r x))
    (hc : ∀ g ∈ Dn, ∀ m, j (t₀ g m) = TV g (j m))
    (hact : ∀ g ∈ Dn, ∀ x, ∀ v ∈ P x, TV g v = (gen (r x) g).val.trace • v) :
    ∃ t : G → Module.End (OE E) M, (∀ g ∈ Dn, t g = t₀ g) ∧
      (∀ g ∈ Gal L, ∀ x, ∀ w ∈ (P x).comap (jQ j),
        (t g).baseChange (Ql l) w = (gen (r x) g).val.trace • w) ∧
      ∀ g ∈ Gal L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal L → ∀ m, ∃ m',
        t g' m - t g m = ((l : OE E) ^ n) • m' := by
  have act : ∀ g ∈ Dn, ∀ x, ∀ w ∈ (P x).comap (jQ j),
      (t₀ g).baseChange (Ql l) w = (gen (r x) g).val.trace • w := by
    intro g hg x w hw
    apply hinj
    rw [jQ_baseChange_comm j (t₀ g) (TV g) (hc g hg), map_smul]
    exact hact g hg x _ hw
  obtain ⟨t, h1, h2, h3⟩ := hM l a E L M X r (fun x => (P x).comap (jQ j)) t₀ Dn fd hDn hcl hrep
    (iSup_comap_eq_top j hinj P hP htop) act
  exact ⟨t, h1, h2, h3⟩

end build

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma sum_single {A : Type} [CommRing A] {D : ℕ} (x : Fin D → A) : x = ∑ i, x i • Pi.single i (1 : A) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem free_idem {A : Type} [CommRing A] [IsLocalRing A] {D : ℕ} (e : Matrix (Fin D) (Fin D) A)
    (he : e * e = e) : ∃ (d : ℕ) (C : Matrix (Fin D) (Fin d) A) (R : Matrix (Fin d) (Fin D) A),
      R * C = 1 ∧ C * R = e := by
  set P := LinearMap.range (Matrix.toLin' e)
  have mem : ∀ x, Matrix.toLin' e x ∈ P := fun x => ⟨x, rfl⟩
  have fix : ∀ y ∈ P, Matrix.toLin' e y = y := by
    rintro _ ⟨x, rfl⟩
    show Matrix.toLin' e (Matrix.toLin' e x) = _
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, he]
  let s : (Fin D → A) →ₗ[A] P := (Matrix.toLin' e).rangeRestrict
  have hs : s ∘ₗ P.subtype = LinearMap.id := by
    ext ⟨y, hy⟩ : 1
    exact Subtype.ext (fix y hy)
  have : Module.Projective A P := Module.Projective.of_split P.subtype s hs
  have : Module.Free A P := Module.free_of_flat_of_isLocalRing
  let β := Module.finBasis A P
  set d := Module.finrank A P
  refine ⟨d, Matrix.of fun i k => (β k : Fin D → A) i, Matrix.of fun k i => β.repr (s (Pi.single i 1)) k,
    ?_, ?_⟩
  ·
    ext k k'
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have : ∑ i, β.repr (s (Pi.single i 1)) k * (β k' : Fin D → A) i = β.repr (s (β k')) k := by
      have hx := sum_single (β k' : Fin D → A)
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]
    have : s (β k') = β k' := Subtype.ext (fix _ (β k').2)
    rw [this, β.repr_self, Finsupp.single_apply, Matrix.one_apply]
    rcases eq_or_ne k k' with rfl | h
    · simp
    · rw [if_neg h.symm, if_neg h]
  ·
    ext i i'
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 : (s (Pi.single i' 1) : Fin D → A) = ∑ k, β.repr (s (Pi.single i' 1)) k • (β k : Fin D → A) := by
      conv_lhs => rw [← β.sum_repr (s (Pi.single i' 1))]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    have h2 := congr_fun h1 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [show ∑ k, (β k : Fin D → A) i * β.repr (s (Pi.single i' 1)) k =
      ∑ k, β.repr (s (Pi.single i' 1)) k * (β k : Fin D → A) i from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
      ← h2]
    simp [s, Matrix.toLin'_apply, Matrix.mulVec_single_one]

lemma mat_mul {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {D : ℕ} (b : Fin D → X)
    (hb : LinearIndependent A b) (O O' : X →ₗ[A] X) (hO : ∀ k, O (b k) ∈ Submodule.span A (Set.range b))
    (hO' : ∀ k, O' (b k) ∈ Submodule.span A (Set.range b)) : mat b (O * O') = mat b O * mat b O' := by
  have hS : ∀ f ∈ Submodule.span A (Set.range b), O f ∈ Submodule.span A (Set.range b) := by
    intro f hf
    rw [← range_basisCombination] at hf ⊢; obtain ⟨x, rfl⟩ := hf; rw [← mat_spec b O hO x]; exact ⟨_, rfl⟩
  refine mat_uniq b hb _ _ (fun x => ?_) (fun k => hS _ (hO' k))
  rw [← Matrix.mulVec_mulVec, mat_spec b O hO, mat_spec b O' hO']; rfl

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix

namespace TameTaylorWilesSystems.NilpotentOfEigenvalues
noncomputable section
variable {K V I : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

theorem ds (A : I → Module.End K V) (Gd : I → K → Prop) (Kp : Module.End K V → Prop) (h1 : Kp 1)
    (hmul : ∀ P P', Kp P → Kp P' → Kp (P * P')) (n : ℕ) :
    ∀ (W : Submodule K V), FiniteDimensional K W → Module.finrank K W ≤ n →
    (∀ i, ∀ f ∈ W, A i f ∈ W) → (∀ i j, ∀ f ∈ W, A i (A j f) = A j (A i f)) →
    (∀ i c, (∃ f ∈ W, f ≠ 0 ∧ A i f = c • f) → Gd i c ∨ Kp (A i - c • 1)) →
    (∃ f ∈ W, f ≠ 0 ∧ ∀ i, ∃ c, Gd i c ∧ A i f = c • f) ∨ ∃ P, Kp P ∧ ∀ f ∈ W, P f = 0 := by
  induction n with
  | zero =>
    intro W hfd hn _ _ _
    right
    refine ⟨1, h1, fun f hf => ?_⟩
    have : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hn)
    subst this
    simpa using hf
  | succ n ih =>
    intro W hfd hn hst hcm hG
    by_cases hW : W = ⊥
    · right
      refine ⟨1, h1, fun f hf => ?_⟩
      subst hW
      simpa using hf
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    let fo : I → Module.End K W := fun i => (A i).restrict (hst i)
    have hc : ∀ i j, Commute (fo i) (fo j) := fun i j =>
      LinearMap.ext fun v => Subtype.ext (hcm i j v v.2)
    obtain ⟨v, hv0, hv⟩ := CommonEigenvectors.common_eig fo hc
    choose c hc' using hv
    have hvA : ∀ i, A i (v : V) = c i • (v : V) := fun i => congrArg Subtype.val (hc' i)
    have hv0' : (v : V) ≠ 0 := fun h => hv0 (Subtype.ext h)
    by_cases hall : ∀ i, Gd i (c i)
    · exact Or.inl ⟨v, v.2, hv0', fun i => ⟨c i, hall i, hvA i⟩⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hK : Kp (A i - c i • 1) := (hG i (c i) ⟨v, v.2, hv0', hvA i⟩).resolve_left hi
    set B : Module.End K V := A i - c i • 1 with hB
    have hBf : ∀ f, B f = A i f - c i • f := fun f => by simp [hB]
    have hle : W.map B ≤ W := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hBf]; exact W.sub_mem (hst i f hf) (W.smul_mem _ hf)
    have hdim : Module.finrank K (W.map B) ≤ n := by
      have h := LinearMap.finrank_range_add_finrank_ker (B.domRestrict W)
      have hr : LinearMap.range (B.domRestrict W) = W.map B := by
        rw [LinearMap.range_domRestrict]
      rw [hr] at h
      have hk : 0 < Module.finrank K (LinearMap.ker (B.domRestrict W)) := by
        rw [Module.finrank_pos_iff]
        refine ⟨⟨⟨v, ?_⟩, 0, fun e => hv0 (congrArg Subtype.val e)⟩⟩
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, hBf, hvA, sub_self]
      omega
    haveI : FiniteDimensional K (W.map B) := Submodule.finiteDimensional_of_le hle
    have hst1 : ∀ j, ∀ f ∈ W.map B, A j f ∈ W.map B := by
      rintro j _ ⟨f, hf, rfl⟩
      refine ⟨A j f, hst j f hf, ?_⟩
      simp only [hBf, map_sub, map_smul]
      rw [hcm i j f hf]
    rcases ih (W.map B) inferInstance hdim hst1 (fun i j f hf => hcm i j f (hle hf))
      (fun i c ⟨f, hf, h0, he⟩ => hG i c ⟨f, hle hf, h0, he⟩) with ⟨f, hf, h0, he⟩ | ⟨P, hP, hz⟩
    · exact Or.inl ⟨f, hle hf, h0, he⟩
    · exact Or.inr ⟨P * B, hmul _ _ hP hK, fun f hf => hz _ ⟨f, hf, rfl⟩⟩

theorem nil_of_eig (B : I → Module.End K V) (N : Module.End K V) (W : Submodule K V)
    [FiniteDimensional K W] (hB : ∀ i j, ∀ f ∈ W, B i (B j f) = B j (B i f))
    (hN : ∀ i, ∀ f ∈ W, N (B i f) = B i (N f)) (hW : ∀ i, ∀ f ∈ W, B i f ∈ W)
    (hNW : ∀ f ∈ W, N f ∈ W)
    (h : ∀ v ∈ W, v ≠ 0 → (∀ i, ∃ c : K, B i v = c • v) → N v = 0) :
    ∃ M : ℕ, ∀ m ∈ W, (N ^ M) m = 0 := by
  let N' : Module.End K W := N.restrict hNW
  let B' : I → Module.End K W := fun i => (B i).restrict (hW i)
  have hcN : ∀ i, Commute (B' i) N' := fun i =>
    LinearMap.ext fun v => Subtype.ext (hN i v v.2).symm
  have hcB : ∀ i j, Commute (B' i) (B' j) := fun i j =>
    LinearMap.ext fun v => Subtype.ext (hB i j v v.2)
  have hz : ∀ μ : K, μ ≠ 0 → N'.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    set Gμ := N'.maxGenEigenspace μ with hGdef
    have : Nontrivial Gμ := Submodule.nontrivial_iff_ne_bot.2 hne
    have hst : ∀ i, ∀ f ∈ Gμ, B' i f ∈ Gμ := fun i =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (hcN i).symm μ
    let fo : I → Module.End K Gμ := fun i => (B' i).restrict (hst i)
    have hc : ∀ i j, Commute (fo i) (fo j) := fun i j =>
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (hcB i j).eq v.1)
    obtain ⟨v, hv0, hv⟩ := CommonEigenvectors.common_eig fo hc
    have h0 : N ((v : W) : V) = 0 := h _ (v : W).2 (fun e => hv0 (Subtype.ext (Subtype.ext e)))
      fun i => (hv i).imp fun c e => congrArg (fun y : Gμ => ((y : W) : V)) e
    have h1 : (v : W) ∈ N'.maxGenEigenspace 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      ext
      simpa [N'] using h0
    have hd := N'.disjoint_genEigenspace hμ ⊤ ⊤
    have : (v : W) = 0 := Submodule.disjoint_def.1 hd _ v.2 h1
    exact hv0 (Subtype.ext this)
  have htop : N'.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top N']
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hz μ hμ]; exact bot_le
  refine ⟨Module.End.maxGenEigenspaceIndex N' 0, fun m hm => ?_⟩
  have hm' : (⟨m, hm⟩ : W) ∈ N'.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  rw [Module.End.maxGenEigenspace_eq, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul,
    sub_zero, show N' = N.restrict hNW from rfl, Module.End.pow_restrict] at hm'
  simpa using congrArg Subtype.val hm'
end
end TameTaylorWilesSystems.NilpotentOfEigenvalues
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem dim_count {K X : Type} [Field K] [AddCommGroup X] [Module K X] (A B : Submodule K X)
    (f Tr : Module.End K X) [FiniteDimensional K B] (hAB : A ≤ B) (hf : ∀ y ∈ B, f y ∈ B)
    (hTr : ∀ y ∈ B, Tr y ∈ A) (h1 : ∀ m ∈ A, ∀ y ∈ B, m = f y → m = 0)
    (h2 : ∀ y ∈ B, f y = 0 → ∃ y' ∈ B, Tr y - y = f y')
    (h3 : ∀ y ∈ B, f (f y) = 0 → f y = 0) :
    Module.finrank K A = Module.finrank K ↥(B ⊓ LinearMap.ker f : Submodule K X) := by
  have : FiniteDimensional K A := Submodule.finiteDimensional_of_le hAB
  have : FiniteDimensional K ↥(B ⊓ LinearMap.ker f : Submodule K X) :=
    Submodule.finiteDimensional_of_le inf_le_left
  apply le_antisymm
  · let fB : Module.End K B := f.restrict hf
    let A' : Submodule K B := A.comap B.subtype
    have eA : Module.finrank K A' = Module.finrank K A := by
      refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
        (LinearMap.codRestrict A (B.subtype.domRestrict A') fun y => y.2) ⟨?_, ?_⟩)
      · intro y y' e
        have e' := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext e')
      · intro m
        exact ⟨⟨⟨m, hAB m.2⟩, m.2⟩, rfl⟩
    have eN : Module.finrank K (LinearMap.ker fB) =
        Module.finrank K ↥(B ⊓ LinearMap.ker f : Submodule K X) := by
      refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
        (LinearMap.codRestrict (B ⊓ LinearMap.ker f) (B.subtype.domRestrict (LinearMap.ker fB))
          fun y => ⟨y.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 y.2)⟩) ⟨?_, ?_⟩)
      · intro y y' e
        have e' := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext e')
      · intro m
        exact ⟨⟨⟨m, m.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext m.2.2)⟩, rfl⟩
    have dis : Disjoint A' (LinearMap.range fB) := by
      rw [Submodule.disjoint_def]
      rintro y hy ⟨z, rfl⟩
      exact Subtype.ext (h1 _ hy _ z.2 rfl)
    have c1 := Submodule.finrank_add_finrank_le_of_disjoint dis
    have c2 := LinearMap.finrank_range_add_finrank_ker fB
    omega
  · let g : ↥(B ⊓ LinearMap.ker f : Submodule K X) →ₗ[K] A :=
      LinearMap.codRestrict A (Tr.domRestrict _) fun y => hTr _ y.2.1
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy, hy'⟩ e
    have e0 : Tr y = 0 := congrArg Subtype.val e
    obtain ⟨y', hB, e1⟩ := h2 y hy hy'
    rw [e0, zero_sub] at e1
    have e2 : f (f y') = 0 := by rw [← e1, map_neg, LinearMap.mem_ker.1 hy', neg_zero]
    have e3 := h3 y' hB e2
    rw [e3, neg_eq_zero] at e1
    exact Subtype.ext e1

theorem doubleCoset_hecke_mem_of_stable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)
    (S : Submodule A M) (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S) (U V : Subgroup (Gv v a)) (ψ : Gv v a → A)
    (g : Gv v a) [Finite (U ⧸ cap U V g)] {m : M} (hm : m ∈ S) : hkR ρ U V ψ g m ∈ S := by
  have := Fintype.ofFinite (U ⧸ cap U V g)
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact S.sum_mem fun c _ => S.smul_mem _ (hS _ _ hm)

section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
  {τ : Γ → Matrix ι ι A} (Δ : Subgroup Γ)

theorem algebraicForms_eq_inf_invariants {w : Pl L} (hw : Gd F T w) (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g)
    {H : Subgroup Γ} {P : Subgroup (Gv w a)} (hi : ∀ v ∈ P, D.i w v ∈ H) (hp : ∀ u ∈ H, D.p w u ∈ P) :
    AlgebraicForms₃ Δ H τ = AlgebraicForms₃ Δ (H ⊓ (D.p w).ker) τ ⊓ Iso (D.tr w A ι) P 1 := by
  have tI : ∀ v, τ (D.i w v) = 1 := fun v => by
    have := hinv 1 v; rw [one_mul] at this; rw [this, h1]
  ext f
  rw [Submodule.mem_inf]
  constructor
  · intro hf
    refine ⟨⟨hf.1, fun u hu => hf.2 u hu.1⟩, (mem_Iso _).2 fun v hv => funext fun x => ?_⟩
    have e := hf.2 _ (hi v hv) x
    rw [tI, Matrix.one_mulVec] at e
    simpa [Fac.tr] using e
  · rintro ⟨hf, hI⟩
    refine ⟨hf.1, fun u hu x => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, k = D.p w u := ⟨_, rfl⟩
    have hkP : k ∈ P := hk ▸ hp u hu
    obtain ⟨u', hu'⟩ : ∃ u', u' = u * (D.i w k)⁻¹ := ⟨_, rfl⟩
    have pu' : D.p w u' = 1 := by rw [hu', map_mul, map_inv, D.pi w hw, ← hk, mul_inv_cancel]
    have hu'H : u' ∈ H ⊓ (D.p w).ker :=
      ⟨hu' ▸ H.mul_mem hu (H.inv_mem (hi k hkP)), pu'⟩
    have huu : u = u' * D.i w k := by rw [hu', inv_mul_cancel_right]
    have e2 : f (x * u' * D.i w k) = f (x * u') := by
      have := congrFun ((mem_Iso _).1 hI k hkP) (x * u')
      simpa [Fac.tr] using this
    rw [huu, hinv, ← mul_assoc, e2]
    exact hf.2 u' hu'H x

omit [DecidableEq ι] in
theorem translate_mem_algebraicForms {w : Pl L} (hw : Gd F T w) {H : Subgroup Γ} (hH : H ≤ (D.p w).ker) (h : Gv w a)
    {f : Γ → ι → A} (hf : f ∈ AlgebraicForms₃ Δ H τ) : D.tr w A ι h f ∈ AlgebraicForms₃ Δ H τ := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · show f (δ * x * D.i w h) = f (x * D.i w h)
    rw [mul_assoc, hf.1 δ hδ]
  · show τ u *ᵥ f (x * u * D.i w h) = f (x * D.i w h)
    rw [mul_assoc, (D.cm w hw u h (hH hu)).eq, ← mul_assoc]
    exact hf.2 u hu _

theorem hkR_mem_Fm_of_good_place {w : Pl L} (hw : Gd F T w) (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g)
    {H : Subgroup Γ} {P : Subgroup (Gv w a)} (hi : ∀ v ∈ P, D.i w v ∈ H) (hp : ∀ u ∈ H, D.p w u ∈ P)
    (g : Gv w a) [Finite (P ⧸ cap P P g)] {f : Γ → ι → A} (hf : f ∈ AlgebraicForms₃ Δ H τ) :
    hkR (D.tr w A ι) P P 1 g f ∈ AlgebraicForms₃ Δ H τ := by
  rw [algebraicForms_eq_inf_invariants D Δ hw h1 hinv hi hp] at hf ⊢
  exact ⟨doubleCoset_hecke_mem_of_stable _ _ (fun h _ hm => translate_mem_algebraicForms D Δ hw inf_le_right h hm) _ _ _ _ hf.1,
    doubleCoset_hecke_mem_isotypic _ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hf.2⟩

theorem mem_lev (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (x : Γ) :
    x ∈ D.lev Q b ↔ x ∈ U ∧ ∀ w' ∈ Q, D.p w' x ∈ Par w' (b w') := by
  simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem hkR_preserves_level_and_commute_tr (hF : TameTaylorWilesSystems.T.FinIdx) (h1 : τ 1 = 1) (hinv : ∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g)
    (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (w w' : Pl L) (V : Subgroup (Gv w' a)) (g : Gv w' a)
    (hw : Gd F T w) (hw' : Gd F T w') (hQ : ∀ w'' ∈ Q, Gd F T w'') (hww : Apart F w' w)
    (hap : ∀ w'' ∈ Q, w'' ≠ w' → Apart F w' w'') (hin : w' ∈ Q → V = Par w' (b w'))
    (hout : w' ∉ Q → V = Kx w' a) :
    (∀ f ∈ AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ,
      hkR (D.tr w' A ι) V V 1 g f ∈ AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ) ∧
    ∀ h, Commute (hkR (D.tr w' A ι) V V 1 g) (D.tr w A ι h) := by
  obtain ⟨b0, hV⟩ : ∃ b0, V = Par w' b0 := by
    by_cases hq : w' ∈ Q
    · exact ⟨_, hin hq⟩
    · exact ⟨_, hout hq⟩
  have hVK : V ≤ Kx w' a := hV ▸ parahoric_le_maximalCompact₂ b0
  have hfin : Finite (V ⧸ cap V V g) := hV ▸ (hF L w' a b0 b0 g).1
  refine ⟨fun f hf => hkR_mem_Fm_of_good_place D Δ hw' h1 (hinv w' hw') (fun v hv => ?_) (fun u hu => ?_) g hf, fun h => ?_⟩
  · refine ⟨(mem_lev D Q b _).2 ⟨D.iU w' hw' v (hVK hv), fun w'' h => ?_⟩, D.po w' w hw' hw hww v⟩
    by_cases e : w'' = w'
    · subst e; rw [D.pi w'' hw']; exact hin h ▸ hv
    · rw [D.po w' w'' hw' (hQ w'' h) (hap w'' h e)]; exact one_mem _
  · obtain ⟨huU, huQ⟩ := (mem_lev D Q b u).1 hu.1
    by_cases hq : w' ∈ Q
    · exact hin hq ▸ huQ w' hq
    · exact hout hq ▸ D.pU w' hw' u huU
  · exact doubleCoset_hecke_comm_of_comm _ V V 1 g (D.tr w A ι h) fun x => tr_comm D A ι hw' hw hww x h
end
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
