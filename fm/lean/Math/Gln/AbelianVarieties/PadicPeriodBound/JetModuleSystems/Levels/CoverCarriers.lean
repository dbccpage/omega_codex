import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.AmbientsPlaces

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW (VI)
def zm {w : ℕ} (𝒮 : U.PrimeJetSystems A w) (q : Nat.Primes) (t a b : ℝ) {σ : Type} [Fintype σ] (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) : (A.res q).M.F :=
  if h : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), U.Hat t E V then U.zs 𝒮 q t a b d h.choose else 0
def Hull {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] (Γ : Set (X → X)) (y : X) : Set X :=
  ⋂₀ {s | IsClosed s ∧ y ∈ s ∧ (∀ g ∈ Γ, Set.MapsTo g s s) ∧ ∀ u ∈ s, ∀ u' ∈ s, (2⁻¹ : ℝ≥0) • (u ⊞₂ u') ∈ s}
namespace Cx
variable (c : Cx A T x)
def IsContextWindow (v : Win c.F) : Prop := ∀ᶠ j in c.UU, (v j).p ∈ pr4 (c.Q j)
abbrev pw {c : Cx A T x} (v : Win c.F) (i j : ℕ) : ℕ := (v j).p.1 ^ i

structure Pl.Cov {c : Cx A T x} (p : c.Pl) : Prop where
  ok : ∀ M a, Wide a → (∀ a', Fit a a' → LaurentMatrixAdmissible a' (p.Θ M)) ∧ ∀ s, Iso (p.sd (M := M) a s)
  law_of_wide_level : ∀ M a h, Wide a → p.sd (M := M) a (fun j _ => h j) = p.kk a h
  sd_mul : ∀ M a s s', Wide a → p.sd (M := M) a (s' * s) = p.sd a s ∘ p.sd a s'
  sd_comm_tm : ∀ M M' a s (t : LaurentMatrixFamily c.V p.K M' M), Wide a → LaurentMatrixAdmissible a t → p.sd a s ∘ p.tm a t = p.tm a t ∘ p.sd a s
  modular_of_st : ∀ M a Γ (y : p.X M a), Wide a → (∀ j, Γ j 1) → p.St a Γ y → IsModularAtLevel p.S a y
  st_grp : ∀ M a (Γ : ∀ j, Subgroup (c.FirstLevelIndexType j)) (y : p.X M a), Wide a → p.St a (fun _ h => h = 1) y →
    (∀ h : ∀ j, Γ j, p.kk a (fun j => h j) y = y) → p.St a (fun j h => h ∈ Γ j) y
  raise_matrixAction_law : ∀ M M' a Γ (t : LaurentMatrixFamily c.V p.K M' M) (y : p.X M a), Wide a → (∀ a', Fit a a' → LaurentMatrixAdmissible a' t ∧ up p.S a a' (p.tm a t y) = p.tm a' t (up p.S a a' y)) →
    (p.St a Γ (p.tm a t y) ↔ p.St a Γ y)
  st_ind : ∀ M a (y : p.S.X (amb M a)), Wide a → IsModularAtLevel p.S a y → p.St a (fun _ h => h = 1) (p.ind a y)
  compat_of_wide_levels : ∀ (M : ExponentialSizeIndexSets c.b) (a : MonomialBoxLevel c.b c.V) (s : ∀ j, (Fin n → c.Zn j) → c.FirstLevelIndexType j), Wide a →
    LaurentMatrixAdmissible a (fun j => ∑ u, (p.tr j (c.b₁ j) u ⊗ₖ mx _ (· * s j u)) ⊗ₖ 1 : LaurentMatrixFamily c.V p.K (c.CombinedAmbientData.mul M) (c.CombinedAmbientData.mul M))
  st_sd : ∀ M a (Γ : ∀ j, c.FirstLevelIndexType j → Prop) (s : ∀ j, (Fin n → c.Zn j) → c.FirstLevelIndexType j) (y : p.X M a), Wide a → p.St a Γ y → (∀ᶠ j in c.UU, ∀ u, Γ j (s j u)) → p.sd a s y = y
  sd_ex : ∀ M a s y, Wide a → p.sd a s (p.ex a M y) = p.ex a M (p.sd a s y)
structure Frob (v : Win c.F) : Prop where
  cov : (c.pl v).Cov
  sd : ∀ M a s (y : c.K.X M a), Wide a → c.red v (c.K.sd a s y) = (c.pl v).sd a s (c.red v y)
  st : ∀ M a (Γ : ∀ j, c.FirstLevelIndexType j → Prop) (y : c.K.X M a), Wide a → (∀ j, Γ j 1) → c.K.St a Γ y → (c.pl v).St a Γ (c.red v y)
  iso : ∀ M a a' i, Wide a → Wide a' → Times (pw v i) a a' → Iso ((c.pl v).Φ (M := M) a (pw v i) a') ∧
    (∀ s y, (c.pl v).Φ (M := M) a (pw v i) a' ((c.pl v).sd a s y) = (c.pl v).sd a' s ((c.pl v).Φ a (pw v i) a' y)) ∧
    (∀ M' (t : LaurentMatrixFamily c.V _ M' M) y, LaurentMatrixAdmissible a t → LaurentMatrixAdmissible a' (fun j => (t j).map (· ^ pw v i j) : LaurentMatrixFamily c.V _ M' M) ∧ (c.pl v).Φ a (pw v i) a' ((c.pl v).tm a t y) =
      (c.pl v).tm a' (fun j => (t j).map (· ^ pw v i j)) ((c.pl v).Φ a (pw v i) a' y)) ∧
    (∀ y, IsModularAtLevel _ a y → (c.pl v).Φ (M := M) a (pw v i) a' ((c.pl v).ind a y) = (c.pl v).ind a' (levelFrobenius _ a a' y)) ∧
    (∀ (Γ : ∀ j, c.FirstLevelIndexType j → Prop) y, (∀ j, Γ j 1) → (c.pl v).St a Γ y → (c.pl v).St a' Γ ((c.pl v).Φ (M := M) a (pw v i) a' y)) ∧
    (∀ a'' i', Wide a'' → Times (pw v i') a' a'' → ∀ y, (c.pl v).Φ a' (pw v i') a'' ((c.pl v).Φ (M := M) a (pw v i) a' y) = (c.pl v).Φ a (pw v (i + i')) a'' y) ∧
    ∀ e e', Fit a e → Wide e → Wide e' → Times (pw v i) e e' → ∀ y, up _ a' e' ((c.pl v).Φ (M := M) a (pw v i) a' y) = (c.pl v).Φ e (pw v i) e' (up _ a e y)
  ex : ∀ (M : ExponentialSizeIndexSets c.b) (a a' : MonomialBoxLevel c.b c.V) i, Wide a → Wide a' → Times (pw v i) a a' → ∀ y, (c.pl v).Φ a (pw v i) a' ((c.pl v).ex a M y) = (c.pl v).ex a' M ((c.pl v).Φ a (pw v i) a' y)
  compat_of_wide_levels : ∀ (M : ExponentialSizeIndexSets c.b) (a a' : MonomialBoxLevel c.b c.V) i, Wide a → Wide a' → Times (pw v i) a a' →
    LaurentMatrixAdmissible (k := (c.pl v).K) (ι := c.CombinedAmbientData.mul M) (κ := c.CombinedAmbientData.mul M) a' (fun j => ((∑ u, (c.pl v).tr j (c.b₁ j · ^ pw v i j) u) ⊗ₖ 1) ⊗ₖ 1 : LaurentMatrixFamily c.V (c.pl v).K (c.CombinedAmbientData.mul M) (c.CombinedAmbientData.mul M))
structure Mov (a : MonomialBoxLevel c.b c.V) where
  I : Type
  g : I → ∀ (p : c.Pl) M, p.X M a → p.X M a
  iso : ∀ i M, Iso (g i c.K M) ∧ ∀ H, (∀ᶠ j in c.UU, a.s j none ≤ H j) → Set.MapsTo (g i c.K M) (c.HeightIndexedElementSet H _) (c.HeightIndexedElementSet H _)
  fix : ∀ M y, c.K.St a (fun _ h => h = 1) y ↔ ∀ i, g i c.K M y = y
  comm : ∀ i p M, (∀ h, g i p M ∘ p.kk a h = p.kk a h ∘ g i p M) ∧ (∀ r, g i p M ∘ p.S.ren r = p.S.ren r ∘ g i p M) ∧ g i p M ∘ p.ex a M = p.ex a M ∘ g i p _ ∧
    ∀ M' (t : Mat p.K M' M), IsQuasiIsomorphism₂ t → g i p M' ∘ p.tm a (fun j => (t j).map (cst _ _)) = p.tm a (fun j => (t j).map (cst _ _)) ∘ g i p M
  red : ∀ i, (∃ C, ∀ᶠ j in c.UU, a.s j none ≤ C * c.D j) → ∀ᶠ v in c.most, ∀ M, (∀ y, c.red v (g i c.K M y) = g i (c.pl v) M (c.red v y)) ∧
    ∀ r a', Wide a' → Times (pw v r) a a' → ∀ y z, (c.pl v).St a' (fun _ h => h = 1) z →
      dist ((c.pl v).Φ a (pw v r) a' (g i _ M y)) z = dist ((c.pl v).Φ a (pw v r) a' y) z
def Cov : Prop := c.K.Cov ∧ (∀ᶠ v in c.most, c.Frob v) ∧ (∀ a, Wide a → Nonempty (c.Mov a)) ∧
  ∀ M a s H, Wide a → (∀ᶠ j in c.UU, a.s j none ≤ H j) → Set.MapsTo (c.K.sd (M := M) a s) (c.HeightIndexedElementSet H _) (c.HeightIndexedElementSet H _)

section
variable {c} (v : Win c.F) {σ : Type} [Fintype σ]
abbrev CoverAuxiliaryType := c.ModulusAmbientIndex fun j => (v j).p.1
abbrev Wt (j : ℕ) (R : Type) := WittVector (v j).p.1 R
def affM (j : ℕ) {R : Type} [CommRing R] (g : ℕ → BlockAffineMaps n (c.J j) R) : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.aff (2 * k) (fun r => big (g r)) fun r e => (g r).b e.1 e.2)
def tauM (j : ℕ) {R : Type} [CommRing R] (h : BlockAffineMaps n (c.J j) (Wt v j R)) : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) (big h) fun e => h.b e.1 e.2)
def gamM (j : ℕ) (R : Type) [CommRing R] : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R := matP _ _ (MumfordTateTateForms.AW.gam (v j).p.1 (2 * k) _ R)
def form (j : ℕ) (u : c.SecondLevelIndexType j → ℤ) (e : Le n (c.J j) → ℤ) (ω : NameSampleSpace) : ℤ := ∑ y, e y.1 * u y * c.ξ j y.2 ω
abbrev Fm (c : Cx A T x) (σ : Type) := ∀ j, σ → Le n (c.J j) → ℤ
def Hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) (y : c.K.S.X (CoverAuxiliaryType v)) : Prop := y ∈ c.HeightIndexedElementSet (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _ ∧ ∀ᶠ P in c.mostP,
  (c.pl P).S.op (ι := CoverAuxiliaryType v) (κ := CoverAuxiliaryType v) (fun j s e => ∏ y, ((s.1 y : ℕ) : (P j).k) ^ (e.1 y : ℕ)) (c.red P y) = (c.pl P).S.par (ι := CoverAuxiliaryType v) fun j s =>
    zm c.𝒮₁ (P j).p (c.lg j) (c.Q j ^ (2 * k - 1 - r) * c.a₀ j) (c.Q j ^ (2 * k - 1 - r) * c.sc 4 j) (fun _ => 1) fun α =>
      form j (fun y => if h : r < 2 * k then (s.1 (y, ⟨r, h⟩) : ℕ) else 0) (e j α) + f j α
def hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := @epsilon _ ⟨0⟩ (Hon v r e f)
def run (i d : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := boxSum (fun r => hon v (i + r) e f) d
def node (j : ℕ) (e : (CoverAuxiliaryType v).ι j) : c.SecondLevelIndexType j → ℤ := MumfordTateTateForms.AW.node (v j).p.1 (2 * k) (fun _ d => d) fun y => e.1 y / pw v (2 * k - 1 - y.2) j
def jet (j : ℕ) (R : Type) [CommRing R] : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R := fun e' e =>
  (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) 1 (fun y => (node v j e' y : Wt v j R)) (.monomial e.mo 1)).coeff
    (Finsupp.equivFunOnFinite.symm fun y => e'.1 y % pw v (2 * k - 1 - y.2) j)
def zq (j : ℕ) (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) := zm c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) d V
def nz (d : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : (c.pl v).S.X (CoverAuxiliaryType v) :=
  inv _ ((c.pl v).S.op (κ := CoverAuxiliaryType v) fun j => jet v j _) ((c.pl v).S.par (ι := CoverAuxiliaryType v) fun j s => zq v j d fun α => form j (node v j s) (e j α) + f j α)
variable (c)
def sg (ρ : ∀ j, σ → Le n (c.J j)) : c.Fm σ := fun j α => Pi.single (ρ j α) 1
def row (r : ℕ) : c.Fm (Fin n) := c.sg fun _ a => (some a, ix _ r)
def neg (i j : ℕ) (a : Fin n) (ω : NameSampleSpace) : ℤ := -(c.Z j (some a, ix _ i) ω).val
def Adm (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := ∃ I : ℕ, ∀ᶠ j in c.UU, ∃ 𝓘 : Finset Name, (∀ α, DependsOn (f j α) (𝓘 : Set Name)) ∧
  ∀ s : Co (c.J j), I ≤ s.2 → nm (c.μ s.1 j) (c.nl j (.inr (.inl s))) ∉ 𝓘
def FormFamilyCondition (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := c.Adm f ∧ ∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧
  ∀ α, (∀ y, |e j α y| ≤ c.Q j ^ (4 * k + 2)) ∧ ∀ ω, |f j α ω| ≤ c.Q j ^ (7 * (4 * k + 2))
end
structure CommutativeCoefficients (R : ℕ → Type) [∀ j, CommRing (R j)] where
  ν : ExponentialSizeIndexSets c.b
  𝔞 : ℕ → Type
  [ring : ∀ j, CommRing (𝔞 j)]
  r : ∀ j, 𝔞 j →+* Matrix (ν.ι j) (ν.ι j) (R j)
attribute [instance] CommutativeCoefficients.ring
variable {c}
abbrev CommutativeCoefficients.on {R : ℕ → Type} [∀ j, CommRing (R j)] (o : c.CommutativeCoefficients R) {M : ExponentialSizeIndexSets c.b} (t : Mat o.𝔞 M M) : Mat R (M.mul o.ν) (M.mul o.ν) := fun j => thr (o.r j) (t j)
abbrev CommutativeCoefficients.am {p : c.Pl} (o : c.CommutativeCoefficients p.L) {M : ExponentialSizeIndexSets c.b} (t : Mat o.𝔞 M M) := o.on (M := c.CombinedAmbientData.mul M) fun j => (1 : Matrix (c.CombinedAmbientData.ι j) (c.CombinedAmbientData.ι j) (o.𝔞 j)) ⊗ₖ t j
def CommutativeCoefficients.Fix {p : c.Pl} (o : c.CommutativeCoefficients p.L) {M : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (t : Mat o.𝔞 M M) (y : p.X M a) : Prop :=
  LaurentMatrixAdmissible a (o.am t) → mv p.S a (o.am t) (wid p.S a o.ν y) = wid p.S a o.ν y
def CommutativeCoefficients.Nil (v : Win c.F) (o : c.CommutativeCoefficients (c.pl v).L) (a : MonomialBoxLevel c.b c.V) (N : ∀ j, Ideal (Wt v j (o.𝔞 j))) : Prop := (∀ j, N j = ⊥) ∨
  ∃ (C : ℕ) (ε : ∀ j, Fin C → o.𝔞 j), ∀ᶠ j in c.UU, N j = Ideal.span (Set.range fun i => WittVector.teichmuller _ (ε j i)) ∧
    (∀ y q, o.r j y q ∈ Lat _ _ _ 0) ∧ ∀ i q, o.r j (ε j i ^ (C * pw v (2 * k - 1) j)) q ∈ Lat _ _ _ (a.s j none)
def Alw (v : Win c.F) {σ 𝔞 : Type} [CommRing 𝔞] {j : ℕ} (N : Ideal (Wt v j 𝔞)) (d : σ → ℕ) (ρ : σ → Le n (c.J j)) (f : σ → NameSampleSpace → ℤ)
    (h : BlockAffineMaps n (c.J j) (Wt v j 𝔞)) : Prop := (∀ α, h.a (ρ α) = Pi.single (ρ α) 1 ∧ h.b (ρ α) = 0) ∨ ∃ α y s u u',
  h = ⟨1 + single (ρ α) y u, single (ρ α) s u'⟩ ∧ u' ∈ VI _ _ (d α) ⊔ N ∧ (u ∈ VI _ _ (d α) ⊔ N ∨ ∃ α', y = ρ α' ∧ f α' = 0 ∧ u ∈ VI _ _ (d α - d α') ⊔ N)
structure RegK (v : Win c.F) (σ : Type) [Fintype σ] (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  ex : Hon v r e f (hon v r e f)
  ren : ∀ g : ℕ → Ren, (∀ j s, c.ξ j s ∘ (g j).1 = c.ξ j s) → c.Adm (fun j α => f j α ∘ (g j).1.symm) →
    c.K.S.ren g (hon v r e f) = hon v r e fun j α => f j α ∘ (g j).1.symm
  aff : ∀ (o : c.CommutativeCoefficients c.K.K) (g : ∀ j, ℕ → BlockAffineMaps n (c.J j) (o.𝔞 j)) (g₀ : ∀ j, BlockAffineMaps n (c.J j) ℤ) e' f', c.FormFamilyCondition e' f' → IsQuasiIsomorphism₂ (o.on (M := CoverAuxiliaryType v) fun j => affM v j (g j)) →
    (∀ᶠ j in c.UU, ∀ α, e' j α = e j α ᵥ* (g₀ j).a ∧ (∀ ω, f' j α ω = f j α ω + ∑ s, (e j α ᵥ* (g₀ j).b) s * c.ξ j s ω) ∧
      ∀ y, ((fun y => (e j α y : o.𝔞 j)) ᵥ* (fromCols (g j r).a (g j r).b - (fromCols (g₀ j).a (g₀ j).b).map (↑))) y ^ (c.Q j ^ (2 * k - 1 - r) * c.D₁ j) = 0) →
    c.K.S.op (o.on (M := CoverAuxiliaryType v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e' f')
  span : ∀ (o : c.CommutativeCoefficients c.K.K) (g : ∀ j, ℕ → BlockAffineMaps n (c.J j) (o.𝔞 j)), f = 0 → IsQuasiIsomorphism₂ (o.on (M := CoverAuxiliaryType v) fun j => affM v j (g j)) → (∀ᶠ j in c.UU, ∀ α,
    (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).b = 0 ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).a ∈ Submodule.span (o.𝔞 j) (Set.range fun α y => (e j α y : o.𝔞 j))) →
    c.K.S.op (o.on (M := CoverAuxiliaryType v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e f)
  spl : ∀ (o : c.CommutativeCoefficients c.K.K) (g : ∀ j, ℕ → BlockAffineMaps n (c.J j) (o.𝔞 j)) (d : ∀ j, (c.SecondLevelIndexType j → ℤ) → ℕ) y, IsQuasiIsomorphism₂ (o.on (M := CoverAuxiliaryType v) fun j => affM v j (g j)) →
    y = c.K.S.op (o.on (M := CoverAuxiliaryType v) fun j => jet v j _ * gamM v j _ * affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) → c.K.S.gr (ι := (CoverAuxiliaryType v).mul o.ν) (fun j z => d j (node v j z.1)) 1 y = y
structure RegQ (v : Win c.F) (σ : Type) [Fintype σ] (ρ : ∀ j, σ → Le n (c.J j)) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  qi : IsQuasiIsomorphism₂ (ι := CoverAuxiliaryType v) (κ := CoverAuxiliaryType v) fun j => jet v j (v j).k
  hat : (CoverAuxiliaryType v).Lil fun j => Set.ncard {s | ¬∃ E : σ → NameSampleSpace → ZMod (pw v (2 * k) j), U.Hat (c.lg j) E fun α => form j (node v j s) (c.sg ρ j α) + f j α}
  ghost : ∀ i d, i + d ≤ 2 * k → c.FormFamilyCondition (c.sg ρ) f → c.red v (c.K.S.op (κ := CoverAuxiliaryType v) (fun j => gamM v j _) (run v i d (c.sg ρ) f)) = nz v (fun _ => d) (c.sg ρ) f
  int : ∀ (d : σ → ℕ) (g : ∀ j, BlockAffineMaps n (c.J j) ℤ), (∀ α, d α ≤ 2 * k) → (∀ᶠ j in c.UU, ¬((v j).p.1 : ℤ) ∣ (g j).a.det) → c.Adm (fun j α ω => ∑ s, (g j).b (ρ j α) s * c.ξ j s ω) →
    (c.pl v).S.op (fun j => tauM v j (Aff.map (Int.castRingHom _) (g j))) (nz v d (c.sg ρ) f) =
      nz v d (fun j α => (g j).a (ρ j α)) fun j α ω => f j α ω + ∑ s, (g j).b (ρ j α) s * c.ξ j s ω
  ws : ∀ (d : σ → ℕ) (o : c.CommutativeCoefficients (c.pl v).K) (C : ℕ) (ε : ∀ j, Fin C → o.𝔞 j) (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j (o.𝔞 j))), (∀ α, d α ≤ 2 * k) → IsQuasiIsomorphism₂ (o.on (M := CoverAuxiliaryType v) fun j => tauM v j (h j)) →
    (∀ᶠ j in c.UU, (∀ i, ε j i ^ (C * pw v (2 * k - 1) j) = 0) ∧ Alw v (Ideal.span (Set.range fun i => WittVector.teichmuller _ (ε j i))) d (ρ j) (f j) (h j)) →
    (c.pl v).S.op (o.on (M := CoverAuxiliaryType v) fun j => tauM v j (h j)) ((c.pl v).S.cp 1 (nz v d (c.sg ρ) f)) = (c.pl v).S.cp 1 (nz v d (c.sg ρ) f)
  wl : ∀ (d : σ → ℕ) a (o : c.CommutativeCoefficients (c.pl v).L) N (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j (o.𝔞 j))), (∀ α, d α ≤ 2 * k) → o.Nil v a N → (∀ᶠ j in c.UU, Alw v (N j) d (ρ j) (f j) (h j)) →
    o.Fix (M := CoverAuxiliaryType v) a (fun j => tauM v j (h j)) ((c.pl v).cn a (nz v d (c.sg ρ) f))
variable (c)
def Reg : Prop := (∀ v, c.IsContextWindow v → ∀ (σ : Type) [Fintype σ], ∀ r < 2 * k, ∀ e f, c.FormFamilyCondition e f → RegK v σ r e f) ∧
  ∀ᶠ v in c.most, ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → Le n (c.J j)) f, (∀ᶠ j in c.UU, Function.Injective (ρ j)) → c.Adm f → RegQ v σ ρ f
end Cx

end JetModuleSystems.S
