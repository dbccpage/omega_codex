import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section geo
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
def IsMod (V : Subgroup G) (t : G) (c : NNReal) : Prop := ∃ μ : Measure V, μ.IsHaarMeasure ∧
  ∀ s : Set G, MeasurableSet s → μ {x | t⁻¹ * x.1 * t ∈ s} = c * μ {x | x.1 ∈ s}
def compactInductionSubmodule₂ (P : Subgroup G) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (E : Representation ℂ P Y)
    (O : Set G) : Set (G → Y) := {f | FSmooth f ∧ (∀ (p : P) g, f (p.1 * g) = E p (f g)) ∧
  (∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → g ∈ (P : Set G) * C) ∧ ∀ g, f g ≠ 0 → g ∈ O}
end geo
def InGeo : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G],
  (∀ s ∈ nhds (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ (J : Set G) ⊆ s) →
  ∀ (P Q V : Subgroup G) (w t : G) (O : Set G) (ht : w * t * w⁻¹ ∈ P) (cV cw : NNReal),
  IsClosed (P : Set G) → IsClosed (Q : Set G) → IsClosed (V : Set G) → V ≤ Q →
  (∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V) →
  (∀ C, IsCompact C → C ⊆ V → ∃ J : Subgroup G, J ≤ V ∧ IsCompact (J : Set G) ∧ C ⊆ (J : Set G)) →
  IsClosed (((Q ⊓ P.comap (MulAut.conj w).toMonoidHom : Subgroup G) : Set G) * (V : Set G)) →
  t ∈ Q → (∀ q ∈ Q, q⁻¹ * t⁻¹ * q * t ∈ V) →
  IsOpen O → (∀ p ∈ P, ∀ q ∈ Q, ∀ g ∈ O, p * g * q ∈ O) → w ∉ O →
  IsOpen (O ∪ (P : Set G) * {w} * (Q : Set G)) →
  IsMod V t cV → IsMod (V ⊓ P.comap (MulAut.conj w).toMonoidHom) t cw →
  ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (E : Representation ℂ P Y), Smooth E →
  ∀ (N : ℕ) (a : Fin N → Module.End ℂ Y), (∀ j p, a j * E p = E p * a j) →
  (∀ y, ∑ j : Fin N, a j ((E ⟨_, ht⟩ ^ (j : ℕ)) y) ∈
    Submodule.span ℂ {x | ∃ (p : P) (y' : Y), w⁻¹ * p.1 * w ∈ V ∧ x = E p y' - y'}) →
  ∀ f ∈ compactInductionSubmodule₂ P E (O ∪ (P : Set G) * {w} * (Q : Set G)),
    ∑ j : Fin N, ((((cV / cw : NNReal) : ℝ) : ℂ) ^ (j : ℕ))⁻¹ • (fun g => a j (f (g * t ^ (j : ℕ)))) ∈
      Submodule.span ℂ (compactInductionSubmodule₂ P E O) ⊔ Submodule.span ℂ {x | ∃ y ∈ V,
        ∃ h ∈ compactInductionSubmodule₂ P E (O ∪ (P : Set G) * {w} * (Q : Set G)), x = rt y h - h}
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : Pl F)
def wtL {A : Type} [Neg A] (lam : Fin n → A) : Fin n ⊕ Fin n → A := Sum.elim lam fun i => -lam i
def parabolicSp (lam : Fin n → ℤ) : Subgroup (Sp n (Fv F v)) :=
  Subgroup.closure {g | ∀ a b, wtL lam a < wtL lam b → g.val a b = 0}
def leviSp (lam : Fin n → ℤ) : Subgroup (Sp n (Fv F v)) :=
  Subgroup.closure {g | ∀ a b, wtL lam a ≠ wtL lam b → g.val a b = 0}
abbrev localUnipotentRadicalSp (lam : Fin n → ℤ) : Subgroup (Sp n (Fv F v)) := unipotentRadicalSp (wtL lam) (Fv F v)
def IsSignedPermutation (w : Sp n (Fv F v)) : Prop := ∃ π : Equiv.Perm (Fin n ⊕ Fin n), ∀ a,
  (w.val a (π a) = 1 ∨ w.val a (π a) = -1) ∧ ∀ b, b ≠ π a → w.val a b = 0
def LeviBruhatDecomposition (n : ℕ) : Prop := ∀ ν lam lam' : Fin n → ℤ, ∃ (N : ℕ) (w : Fin N → leviSp v ν),
  let Z := fun j => (((parabolicSp v lam).subgroupOf (leviSp v ν) : Subgroup _) : Set (leviSp v ν)) * {w j} *
    (((parabolicSp v lam').subgroupOf (leviSp v ν) : Subgroup _) : Set (leviSp v ν))
  (∀ j, IsSignedPermutation v (w j).1) ∧ (∀ i j, i ≠ j → w i ∉ Z j) ∧ (∀ g, ∃ j, g ∈ Z j) ∧
  ∀ j : ℕ, IsOpen (⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, Z i)
def AnnBd {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V)
    (U : Subgroup H) (t : H) (B : ℝ) : Prop := ∃ p : Polynomial ℂ, p.Monic ∧
  (∀ x, p.eval x = 0 → x ≠ 0 ∧ ‖x‖ ≤ B) ∧
  ∀ y, Polynomial.aeval (π t) p y ∈ Submodule.span ℂ {x | ∃ u ∈ U, ∃ y', x = π u y' - y'}
def CasselmanCriterionGL : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (μ : ι → ℤ)
  (t : GL ι (Fv F v)) (c : NNReal), t.val = diagonal (fun a => (unif v ^ μ a).val) →
  IsMod (unipotentRadicalGL μ (Fv F v)) t c → AnnBd δ.π (unipotentRadicalGL μ (Fv F v)) t (Real.sqrt c)
def blkAb (lam : Fin n → ℤ) (c : ℤ) (g : Sp n (Fv F v)) : ℝ :=
  ‖(g.val.submatrix (fun a : {a // wtL lam a = c} => a.1) fun a : {a // wtL lam a = c} => a.1).det‖
structure LeviSquareIntegrable (lam : Fin n → ℤ) where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ (leviSp v lam) V
  smooth : Smooth π
  irr : Irred π
  ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  ip_pos : ∀ x, x ≠ 0 → 0 < (ip x x).re
  ip_symm : ∀ x y, ip y x = starRingEnd ℂ (ip x y)
  ip_inv : ∀ g x y, ip (π g x) (π g y) = ip x y
  sq : ∀ x y, ∫⁻ g in {g : leviSp v lam | ∀ c, blkAb v lam c g.1 = 1}, ‖ip x (π g y)‖ₑ ^ 2
    ∂normalizedHaar _ {g : leviSp v lam | g.1 ∈ Kv n v} < ⊤
attribute [instance] LeviSquareIntegrable.addCommGroup₂ LeviSquareIntegrable.mod
def CasselmanCriterionLevi (n : ℕ) : Prop := ∀ (lam μ : Fin n → ℤ) (τ : LeviSquareIntegrable v lam) (t : leviSp v lam) (c : NNReal),
  t.1 = mS (tμ n v μ) → IsMod ((localUnipotentRadicalSp v μ).subgroupOf (leviSp v lam)) t c →
  AnnBd τ.π ((localUnipotentRadicalSp v μ).subgroupOf (leviSp v lam)) t (Real.sqrt c)
def NormalizedParabolicInduction {lam : Fin n → ℤ} (τ : LeviSquareIntegrable v lam) (r : ℤ → ℝ) : Set (Sp n (Fv F v) → τ.V) :=
  {f | FSmooth f ∧ ∀ (l : leviSp v lam), ∀ u ∈ localUnipotentRadicalSp v lam, ∀ g, f (l.1 * u * g) =
    ((∏ c ∈ (Finset.univ.image lam).filter (0 < ·), blkAb v lam c l.1 ^ (r c +
      ((Finset.univ.filter fun a => lam a < c).card : ℝ) +
      (((Finset.univ.filter fun a => lam a = c).card : ℝ) + 1) / 2) : ℝ) : ℂ) • τ.π l (f g)}
def SubInd (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (θ : ℝ) : Prop :=
  ∃ (lam : Fin n → ℤ) (τ : LeviSquareIntegrable v lam) (r : ℤ → ℝ) (A : Submodule ℂ (Sp n (Fv F v) → τ.V))
    (T : (Sp n (Fv F v) → τ.V) →ₗ[ℂ] (Sp n (Fv F v) → ℂ)), Antitone lam ∧ (∀ a, 0 ≤ lam a) ∧
    (∀ c, |r c| ≤ θ) ∧ (A : Set _) ⊆ NormalizedParabolicInduction v τ r ∧ IsRightInvariantSpace A ∧ A.map T = 𝒲 ∧
    ∀ g, ∀ f ∈ A, T (rt g f) = rt g (T f)
def GindikinKarpelevichConvergence (n : ℕ) : Prop := ∀ l₁ l₂ : Fin n → ℤ, Function.Injective (wtL l₁) →
  Function.Injective (wtL l₂) → ∃ X : ℝ, ∀ (y : Fin n → ℝ) (φ : Sp n (Fv F v) → ℝ),
  (∀ a b, wtL l₁ b < wtL l₁ a → wtL l₂ a < wtL l₂ b → X ≤ wtL y a - wtL y b) →
  (∀ u ∈ localUnipotentRadicalSp v l₁, ∀ μ, ∀ k ∈ Kv n v, φ (u * mS (tμ n v μ) * k) = qv v ^ (-∑ i, (μ i : ℝ) * y i)) →
  ∀ ν : Measure (localUnipotentRadicalSp v l₂ ⊓ localUnipotentRadicalSp v (-l₁) : Subgroup _), ν.IsHaarMeasure →
    ∫⁻ u, ENNReal.ofReal (φ u.1) ∂ν < ⊤
def InvariantIntegralParabolic (n : ℕ) : Prop := ∀ (lam : Fin n → ℤ) (φ : Sp n (Fv F v) → ℂ), IsLocallyConstant φ →
  (∀ p ∈ parabolicSp v lam, ∀ c, IsMod (localUnipotentRadicalSp v lam) p c → ∀ g, φ (p * g) = ((c : ℝ) : ℂ) * φ g) → ∀ g,
  ∫ k : Kv n v, φ (k.1 * g) ∂normalizedHaar (Kv n v) Set.univ = ∫ k : Kv n v, φ k.1 ∂normalizedHaar (Kv n v) Set.univ
def PrimitiveLocalInputs (n : ℕ) : Prop := InGeo ∧ LeviBruhatDecomposition v n ∧ CasselmanCriterionGL v ∧ CasselmanCriterionLevi v n ∧ GindikinKarpelevichConvergence v n ∧ InvariantIntegralParabolic v n
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n)
def GenericExponentBound : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∃ θ < (1 / 2 : ℝ), SubInd v.1 (𝒲 v) θ
def InputsLoc5 : Prop := InHowe n ∧ InSchurBd n ∧ InSchurDual n ∧ GenericExponentBound ψ m σ0 ∧ CasselmanShalikaSp ψ m σ0 ℒ ∧
  ∀ v : Pf F S0, IwasawaDecompositionMeasure n v.1 ∧ PrimitiveLocalInputs v.1 n ∧ ∀ 𝔣 : Fam n v.1, InJac 𝔣 (ψ.loc v) ∧ InAdm 𝔣 ∧
    KirillovModelInduced 𝔣 (ψ.loc v) ∧ CasselmanShalikaGL 𝔣 (ψ.loc v) ∧ SunFourierJacobiUniqueness (M v) 𝔣
end SymplecticTransfer
