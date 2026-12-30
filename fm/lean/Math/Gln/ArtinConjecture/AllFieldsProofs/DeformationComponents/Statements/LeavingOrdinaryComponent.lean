import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.ArtinConjecture.AllFieldsProofs.InvariantLine.InvariantLine
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExtensionBasis.Basic
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CocycleCompactness.ConvergentSubsequence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeHodgeTateWeights.CharacterWeights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AlmostInvariants.DeRhamLattice
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugatePeriodRatio.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BlockRepresentation.UnramifiedPeriods
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BlockRepresentation.BlockMatrices
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualExponential.Kernel
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualExponential.QuadraticFieldWeights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPole.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformFiltrationBound.Basic
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NontrivialInertiaCharacter.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RankTwoTwist.TwistingCharacter
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RankTwoExtensions.LatticeBasis
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.Main

set_option autoImplicit false

open PadicHodge Filter Topology Polynomial
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def K0 : ArtinSoluble.L.PField p := IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

variable (p) in
abbrev H0 : Subgroup (Γ p) := (K0 p).fixingSubgroup

structure IsUnr (u : Γ p → (Qp p)ˣ) (z : Qp p) : Prop where
  rep : IsRepL (H0 p) (dgL fun _ : Fin 1 => u)
  inert : ∀ g ∈ H0 p, Deg g 0 0 → u g = 1
  frob : ∀ g ∈ H0 p, Deg g 0 2 → (u g : Qp p) = z
  val : ∀ g ∈ H0 p, (u g : Qp p) ∈ K0 p

open Classical in
structure IsChi (χ : Γ p → (Qp p)ˣ) : Prop where
  crys : Crys (H0 p) (dgL fun _ : Fin 1 => χ)
  ht : ∀ γ : Γ p, HasHT (H0 p) (dgL fun _ : Fin 1 => χ) γ {if γ ∈ H0 p then -1 else 0}
  root : EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (dgL fun _ : Fin 1 => χ) 2 (Matrix.scalar (Fin 1) (p : Qp p)⁻¹)
  val : ∀ g ∈ H0 p, (χ g : Qp p) ∈ K0 p

def kOf {M : ℕ} (h : Fin (M + 2) → ℤ) : ℤ := h 0 - h (Fin.last (M + 1))

def psi {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (w : ℕ)
    (j : Fin (M + 2)) (g : Γ p) : (Qp p)ˣ :=
  epsL g ^ h j * u j g * (if j = Fin.last (M + 1) then χ g ^ w else 1)

open Classical in
def htn {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (γ : Γ p) (i : Fin N) : ℤ :=
  -h i - (if i.val = 0 ∧ γ ∈ H0 p then (w : ℤ) else 0)

def wAt (w : ℕ → ℕ) (φ : ℕ → ℕ) : Option ℕ → ℕ
  | none => 0
  | some n => w (φ n)

structure Setup (M : ℕ) (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ)
    (w : ℕ → ℕ) : Prop where
  odd : p ≠ 2
  gap : ∀ i j : Fin (M + 2), i < j → h j + 2 ≤ h i
  chi : IsChi χ
  unr : ∀ j : Fin (M + 2), IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))
  int : ∀ n, (p ^ 2 - 1) ∣ w n
  big : ∀ n, 2 * kOf h < w n
  lim : ∀ m : ℕ, ∀ᶠ n in atTop, p ^ m ∣ w n

theorem Setup.comp {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Setup M h χ u (w ∘ φ) :=
  ⟨S.odd, S.gap, S.chi, S.unr, fun n => S.int (φ n), fun n => S.big (φ n),
    fun m => hφ.tendsto_atTop.eventually (S.lim m)⟩

structure NonordinaryFamilyConclusion {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ)
    (wf : Option ℕ → ℕ) (V : Option ℕ → LRep p (M + 2)) : Prop where
  crys : ∀ n, Crys (H0 p) (V n)
  ht : ∀ n γ, HasHT (H0 p) (V n) γ (Finset.univ.val.map (htn h (wf n) γ))
  coef : ∀ n, ∀ g ∈ H0 p, ∀ i j, (V n g).val i j ∈ K0 p
  roots : ∀ n, ∃ (r : Fin (M + 2) → Qp p) (A : Matrix (Fin (M + 2)) (Fin (M + 2)) (Qp p)),
    (∀ j, EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (dgL fun _ : Fin 1 => psi h χ u (wf n) j) 2 (Matrix.scalar (Fin 1) (r j))) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (V n) 2 A ∧ A.charpoly = ∏ j, (X - C (r j))
  sum : ∀ n, ∀ g ∈ H0 p, ∀ i j : Fin (M + 2), ((0 < i.val ∧ i.val < M + 1) ∨ (0 < j.val ∧ j.val < M + 1)) →
    (V n g).val i j = if i = j then (psi h χ u (wf n) i g : Qp p) else 0
  pole : ∀ n, ∃ x : Fin (M + 2) → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
    (∀ g ∈ H0 p, (((psi h χ u (wf n) (Fin.last (M + 1)) g)⁻¹ : (Qp p)ˣ) : Qp p) •
      ((V n g).val.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
    (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h)) ∧ ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h + 1)
  tri : ∀ g ∈ H0 p, ∀ i j : Fin (M + 2), (j < i → (V none g).val i j = 0) ∧
    (V none g).val i i = (psi h χ u 0 i g : Qp p)
  lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ∀ i j, ‖(V (some n) g).val i j - (V none g).val i j‖ < ε


def mu (χ : Γ p → (Qp p)ˣ) (s₁ : Γ p) (g : Γ p) : (Qp p)ˣ := χ g * (χ (s₁⁻¹ * g * s₁))⁻¹

def eta {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p)
    (w : ℕ) (g : Γ p) : (Qp p)ˣ :=
  mu χ s₁ g ^ (2 * kOf h) * psi h χ u w (Fin.last (M + 1)) g * (psi h χ u w 0 g)⁻¹

def MemBaseTensorBdR (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K0 p ∧ y = a ⊗ₜ b}

def SmR (κ : ℤ) (j : ℕ) (y : BdR p) : Prop :=
  ∃ (a : Ainf p) (d : BdR p), d ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p κ ∧ y = (p : BdR p) ^ j * ArtinSoluble.P.DeRhamPeriods₂.ai a + d

theorem tau {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) :
    ∃ τ τ' : ArtinSoluble.P.BdRScalarExtension p, τ ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p ∧ τ' ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p ∧ τ * τ' = 1 ∧ MemBaseTensorBdR τ ∧ MemBaseTensorBdR τ' ∧
      (∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.ga g τ = ((mu χ s₁ g : (Qp p)ˣ) : Qp p) • τ) ∧
      (∃ Ω : ℂ_[p], Ω ≠ 0 ∧ ArtinSoluble.P.DeRhamPeriods₂.HasLeadingTerm₂ 1 (ArtinSoluble.P.DeRhamPeriods₂.cp 1 τ) Ω) ∧
      ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ ArtinSoluble.P.DeRhamPeriods₂.HasLeadingTerm₂ (-1) (ArtinSoluble.P.DeRhamPeriods₂.cp s₁ τ) Ω := by
  exact ArtinAllFieldsProofs.ConjugateCharacterPeriod.main hχ.crys hχ.root
    (fun γ h => by
      have := hχ.ht γ
      rw [if_pos (show γ ∈ H0 p from h)] at this
      exact this)
    (fun γ h => by
      have := hχ.ht γ
      rw [if_neg (show γ ∉ H0 p from h)] at this
      exact this) hχ.val hs₁

section Lemma1
variable (E : ArtinSoluble.L.PField p)

def tE (n : ℤ) : E ⊗[ℤ_[p]] BdR p := 1 ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.tt p n

def TensorBdRFiltration (κ : ℤ) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (x : BdR p), x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p κ ∧ y = e ⊗ₜ x}

def BdRSeminormUnitBall (κ : ℤ) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (a : Ainf p), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧ y = e ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.ai a} ⊔ TensorBdRFiltration E κ

def BmaxUnitBall : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (z : AmaxWithCoefficients p ℤ_[p]), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧
    y = e ⊗ₜ W.dD p (Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) z))}

def BeE : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (b : BdR p), b ∈ ArtinSoluble.P.DeRhamPeriods₂.be p ∧ y = e ⊗ₜ b}

end Lemma1

theorem exists_uniform_bound_period_rings (N m β : ℕ) (hm : 1 ≤ m) : ∃ c : ℕ, ∀ (E : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] E]
    (P P' η : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p)) (j : ℕ),
    (∀ i l, P i l ∈ TensorBdRFiltration E 0 ∧ P' i l ∈ TensorBdRFiltration E 0 ∧ η i l ∈ TensorBdRFiltration E 0) →
    P' * P = tE E m • (1 : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p)) →
    (∀ i l, (p : E ⊗[ℤ_[p]] BdR p) ^ β * P i l ∈ BdRSeminormUnitBall E (3 * m) ∧
      (p : E ⊗[ℤ_[p]] BdR p) ^ β * P' i l ∈ BdRSeminormUnitBall E (3 * m)) →
    c < j → (∀ i l, ∃ y ∈ BdRSeminormUnitBall E (3 * m), η i l = (p : E ⊗[ℤ_[p]] BdR p) ^ j * y) →
    ∃ X : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p),
      (∀ i l, ∃ y ∈ BmaxUnitBall E, X i l = (p : E ⊗[ℤ_[p]] BdR p) ^ (j - c) * y) ∧
      (∀ i l, (1 + tE E (-(m : ℤ)) • X) i l ∈ BeE E) ∧
      (∃ A' : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p), (∀ i l, A' i l ∈ BeE E) ∧ (1 + tE E (-(m : ℤ)) • X) * A' = 1) ∧
      (∀ i l, (tE E (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tE E (-(m : ℤ)) • X))) i l ∈ TensorBdRFiltration E 0) ∧
      ∃ Q' : Matrix (Fin N) (Fin N) (E ⊗[ℤ_[p]] BdR p), (∀ i l, Q' i l ∈ TensorBdRFiltration E 0) ∧
        tE E (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tE E (-(m : ℤ)) • X)) * Q' = 1 := by
  exact ArtinAllFieldsProofs.BoundedSuccessiveApproximation.main N m β hm

structure St1 {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ g₀ : Γ p)
    (w : ℕ → ℕ) (b : ℕ → ArtinSoluble.P.BdRScalarExtension p) (c : Option ℕ → Γ p → Qp p) (Ω : ℕ → ℂ_[p]) : Prop where
  pole : ∀ n, ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ (w n)) 1 (-(kOf h + w n)) (b n) (c (some n)) (Ω n)
  k0 : ∀ n, MemBaseTensorBdR (b n)
  coef : ∀ n, ∀ g ∈ H0 p, c n g ∈ K0 p
  zero : ∀ n, c n g₀ = 0
  le : ∀ n, ∀ g ∈ H0 p, ‖c n g‖ ≤ 1
  one : ∀ n, ∃ g ∈ H0 p, ‖c n g‖ = 1
  z1 : c none ∈ ArtinSoluble.P.Z1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0))
  nb : c none ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0))
  lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ‖c (some n) g - c none g‖ < ε

theorem St1.comp {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {s₁ g₀ : Γ p}
    {w : ℕ → ℕ} {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p} {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : St1 h χ u s₁ g₀ (w ∘ φ) (b ∘ φ) (fun o => c (o.map φ)) (Ω ∘ φ) where
  pole n := T.pole (φ n)
  k0 n := T.k0 (φ n)
  coef o := by cases o <;> exact T.coef _
  zero o := by cases o <;> exact T.zero _
  le o := by cases o <;> exact T.le _
  one o := by cases o <;> exact T.one _
  z1 := T.z1
  nb := T.nb
  lim ε hε := hφ.tendsto_atTop.eventually (T.lim ε hε)

theorem eta_lim {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) (s₁ : Γ p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ‖(eta h χ u s₁ (w n) g : Qp p) - eta h χ u s₁ 0 g‖ < ε := by
  intro ε hε
  have G := fun wt => ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.eta (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep S.chi.crys.1 S.chi.val)
    (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).val)
    (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep (S.unr 0).rep (S.unr 0).val) s₁ (2 * kOf h) (h (Fin.last (M + 1))) (h 0) wt
  have ne : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := by simp [Fin.ext_iff]
  have ef : ∀ wt g, (eta h χ u s₁ wt g : Qp p) = (eta h χ u s₁ 0 g : Qp p) * (χ g : Qp p) ^ wt := fun wt g => by
    simp only [eta, psi, if_neg ne, ↓reduceIte, pow_zero, mul_one, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have G0 : ArtinAllFieldsProofs.CoefficientFieldUniformity.Good (eta h χ u s₁ 0) := by
    convert G 0 using 1
    funext g
    simp only [eta, mu, psi, if_neg ne, ↓reduceIte]
  refine (ArtinAllFieldsProofs.CoefficientFieldUniformity.uniform (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep S.chi.crys.1 S.chi.val) G0 S.int S.lim hε).mono
    fun n hn g hg => ?_
  rw [ef]
  exact hn g hg

theorem pole_E {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} (hwt : wt = 0 ∨ 2 * kOf h < wt) :
    ∃ (b : ArtinSoluble.P.BdRScalarExtension p) (c : Γ p → Qp p) (Ω : ℂ_[p]),
      ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ wt) 1 (-(kOf h + wt)) b c Ω ∧ MemBaseTensorBdR b ∧ (∀ g ∈ H0 p, c g ∈ K0 p) ∧
        c ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ wt)) := by
  classical
  have hl : (0 : Fin (M + 2)) < Fin.last (M + 1) := Fin.last_pos
  have gap := S.gap _ _ hl
  have hk : 0 < kOf h := by simp only [kOf]; omega
  have hroots : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K0 p := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have pos : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt)
  have : FiniteDimensional ℚ_[p] (K0 p) := by
    have : Finite {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1} :=
      (Polynomial.nthRoots (p ^ 2 - 1) (1 : PadicAlgCl p)).toFinset.finite_toSet.subset
        (fun x hx => by simpa [Polynomial.mem_nthRoots pos] using hx) |>.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have stab : ∀ g ∈ H0 p, s₁⁻¹ * g * s₁ ∈ H0 p := fun g hg => by
    have hm : ∀ x ∈ K0 p, s₁ x ∈ K0 p := by
      have : (K0 p).map s₁.toAlgHom ≤ K0 p := by
        rw [K0, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact IntermediateField.subset_adjoin _ _ (show s₁ x ^ (p ^ 2 - 1) = 1 by rw [← map_pow, hx, map_one])
      exact fun x hx => this ⟨x, hx, rfl⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg _ (hm x hx)]
    exact s₁.symm_apply_apply x
  have he : eta h χ u s₁ wt = (χ * (fun g => χ (s₁⁻¹ * g * s₁))⁻¹) ^ (2 * kOf h) *
      (epsL ^ h (Fin.last (M + 1)) * u (Fin.last (M + 1)) * χ ^ (wt : ℤ)) * (epsL ^ h 0 * u 0)⁻¹ := funext fun g => by
    simp [eta, mu, psi, hl.ne, zpow_natCast]
  have ea : kOf h + wt = 2 * kOf h + h (Fin.last (M + 1)) + wt - h 0 := by simp only [kOf]; omega
  obtain ⟨b, c, Ω, P, hb, hc, nb⟩ := ArtinAllFieldsProofs.CharacterPoleDescent.pole_class (K0 p) rfl s₁ stab χ (u (Fin.last (M + 1))) (u 0)
    S.chi.crys S.chi.val (by simpa using S.chi.ht 1) (by simpa [hs₁] using S.chi.ht s₁) S.chi.root
    (S.unr _).rep (S.unr _).inert (S.unr _).val (S.unr 0).rep (S.unr 0).inert (S.unr 0).val
    (2 * kOf h) (h (Fin.last (M + 1))) (h 0) wt (by omega) (by simp only [kOf] at hwt hk; omega)
  rw [← he] at P nb
  exact ⟨b, c, Ω, ea ▸ P, Submodule.span_mono (fun _ hz => by obtain ⟨a, ha, y, e⟩ := hz; exact ⟨a, y, ha, e⟩) hb, hc, nb⟩

theorem normalize {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} {g₀ : Γ p} (hg₀ : g₀ ∈ H0 p)
    (e : eta h χ u s₁ wt g₀ ≠ 1) {b : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {Ω : ℂ_[p]}
    (P : ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ wt) 1 (-(kOf h + wt)) b c Ω) (k0 : MemBaseTensorBdR b) (hc : ∀ g ∈ H0 p, c g ∈ K0 p)
    (nb : c ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ wt))) :
    ∃ (b' : ArtinSoluble.P.BdRScalarExtension p) (c' : Γ p → Qp p) (Ω' : ℂ_[p]),
      ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ wt) 1 (-(kOf h + wt)) b' c' Ω' ∧ MemBaseTensorBdR b' ∧ (∀ g ∈ H0 p, c' g ∈ K0 p) ∧
        c' g₀ = 0 ∧ (∀ g ∈ H0 p, ‖c' g‖ ≤ 1) ∧ ∃ g ∈ H0 p, ‖c' g‖ = 1 := by
  have ne : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := by simp [Fin.ext_iff]
  have G : ArtinAllFieldsProofs.CoefficientFieldUniformity.Good (eta h χ u s₁ wt) := by
    convert ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.eta (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep S.chi.crys.1 S.chi.val)
      (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).val)
      (ArtinAllFieldsProofs.CoefficientFieldUniformity.Good.of_rep (S.unr 0).rep (S.unr 0).val) s₁ (2 * kOf h) (h (Fin.last (M + 1))) (h 0) wt using 1
    funext g
    simp only [eta, mu, psi, if_neg ne, ↓reduceIte]
  exact ArtinAllFieldsProofs.CoefficientFieldUniformity.normalize G hg₀ e P k0 hc nb

theorem compact {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {g₀ : Γ p} (hg₀ : g₀ ∈ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p}
    {c : ℕ → Γ p → Qp p} {Ω : ℕ → ℂ_[p]}
    (P : ∀ n, ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ (w n)) 1 (-(kOf h + w n)) (b n) (c n) (Ω n))
    (hc : ∀ n, ∀ g ∈ H0 p, c n g ∈ K0 p) (z : ∀ n, c n g₀ = 0) (le : ∀ n, ∀ g ∈ H0 p, ‖c n g‖ ≤ 1)
    (one : ∀ n, ∃ g ∈ H0 p, ‖c n g‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ cinf : Γ p → Qp p, cinf ∈ ArtinSoluble.P.Z1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0)) ∧
      (∀ g ∈ H0 p, cinf g ∈ K0 p) ∧ cinf g₀ = 0 ∧ (∀ g ∈ H0 p, ‖cinf g‖ ≤ 1) ∧ (∃ g ∈ H0 p, ‖cinf g‖ = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ‖c (φ n) g - cinf g‖ < ε := by
  classical
  have fin : FiniteDimensional ℚ_[p] (K0 p) := by
    have hd : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt)
    have : Finite {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1} :=
      Set.Finite.to_subtype <| (Polynomial.nthRoots (p ^ 2 - 1) (1 : PadicAlgCl p)).toFinset.finite_toSet.subset
        fun x hx => by simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hd)] using hx
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have o : IsOpen (H0 p : Set (Γ p)) := IntermediateField.fixingSubgroup_isOpen (K0 p)
  have stab : ∀ (s : Γ p), ∀ x ∈ K0 p, s x ∈ K0 p := fun s x hx => by
    have hle : (K0 p).map (s : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) ≤ K0 p := by
      rw [K0, IntermediateField.adjoin_map]
      refine IntermediateField.adjoin.mono _ _ _ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (map_pow _ y _).symm.trans ((congrArg _ hy).trans (map_one _))
    exact hle ⟨x, hx, rfl⟩
  have norml : ∀ g ∈ H0 p, s₁⁻¹ * g * s₁ ∈ H0 p := fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2
    fun x hx => by
      have e := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg (s₁ x) (stab s₁ x hx)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have cχ := ArtinAllFieldsProofs.CocycleUniformLimit.char_of_rep S.chi.crys.1
  have cu : ∀ j, ArtinSoluble.P.IsChar (H0 p) (u j) := fun j => ArtinAllFieldsProofs.CocycleUniformLimit.char_of_rep (S.unr j).rep
  have cm : ArtinSoluble.P.IsChar (H0 p) (mu χ s₁) :=
    ArtinSoluble.P.DeRhamPeriods₂.char_mul cχ (ArtinSoluble.P.DeRhamPeriods₂.char_inv (ArtinAllFieldsProofs.CocycleUniformLimit.char_conj cχ s₁ norml))
  have cpsi : ∀ (wt : ℕ) j, ArtinSoluble.P.IsChar (H0 p) (psi h χ u wt j) := fun wt j => by
    have ce := ArtinSoluble.P.DeRhamPeriods₂.char_mul (ArtinSoluble.P.DeRhamPeriods₂.char_zpow (ArtinSoluble.P.PadicPeriodWeights.isChar_eps (H := H0 p)) (h j)) (cu j)
    by_cases hj : j = Fin.last (M + 1)
    · convert ArtinSoluble.P.DeRhamPeriods₂.char_mul ce (ArtinSoluble.P.DeRhamPeriods₂.char_zpow cχ (wt : ℤ)) using 1
      funext g
      simp [psi, hj]
    · convert ce using 1
      funext g
      simp [psi, hj]
  have ce : ∀ wt : ℕ, ArtinSoluble.P.IsChar (H0 p) (eta h χ u s₁ wt) := fun wt =>
    ArtinSoluble.P.DeRhamPeriods₂.char_mul (ArtinSoluble.P.DeRhamPeriods₂.char_mul (ArtinSoluble.P.DeRhamPeriods₂.char_zpow cm _) (cpsi wt _)) (ArtinSoluble.P.DeRhamPeriods₂.char_inv (cpsi wt _))
  have vpsi : ∀ (wt : ℕ) j, ∀ g ∈ H0 p, (psi h χ u wt j g : Qp p) ∈ K0 p := fun wt j g hg => by
    have he : (epsL g : Qp p) ∈ K0 p := (K0 p).algebraMap_mem (chi g : ℚ_[p])
    simp only [psi, Units.val_mul, Units.val_zpow_eq_zpow_val]
    refine mul_mem (mul_mem (zpow_mem he _) ((S.unr j).val g hg)) ?_
    split_ifs
    · rw [Units.val_pow_eq_pow_val]; exact pow_mem (S.chi.val g hg) _
    · exact one_mem _
  have ve : ∀ (wt : ℕ), ∀ g ∈ H0 p, (eta h χ u s₁ wt g : Qp p) ∈ K0 p := fun wt g hg => by
    simp only [eta, mu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    exact mul_mem (mul_mem (zpow_mem (mul_mem (S.chi.val g hg) (inv_mem (S.chi.val _ (norml g hg)))) _) (vpsi _ _ g hg))
      (inv_mem (vpsi _ _ g hg))
  obtain ⟨φ, hφ, cinf, hz, hK, hle, hlim⟩ := ArtinAllFieldsProofs.CocycleUniformLimit.exists_limit o (K0 p) (fun n => ce (w n)) (ce 0)
    (fun n => ve (w n)) (eta_lim S s₁) (fun n => (P n).ex.z1 o (ce (w n))) hc le
  refine ⟨φ, hφ, cinf, hz, hK, ?_, hle, ?_, hlim⟩
  · refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (hlim ε hε).exists
    simpa [z (φ n)] using (hn g₀ hg₀).le
  · obtain ⟨n, hn⟩ := (hlim 1 one_pos).exists
    obtain ⟨g, hg, e⟩ := one (φ n)
    refine ⟨g, hg, le_antisymm (hle g hg) (not_lt.1 fun hlt => ?_)⟩
    have h2 := (IsUltrametricDist.norm_add_le_max (c (φ n) g - cinf g) (cinf g)).trans_lt (max_lt (hn g hg) hlt)
    rw [sub_add_cancel, e] at h2
    exact lt_irrefl _ h2

theorem not_cob {η : Γ p → (Qp p)ˣ} {c : Γ p → Qp p} {g₀ : Γ p} (hg₀ : g₀ ∈ H0 p) (e : η g₀ ≠ 1) (z : c g₀ = 0)
    (ne : ∃ g ∈ H0 p, ‖c g‖ = 1) : c ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar η) := by
  rintro ⟨a, ha⟩
  obtain ⟨g, hg, hn⟩ := ne
  have h0 := ha g₀ hg₀
  have h1 := ha g hg
  simp only [ArtinSoluble.P.ofChar, ArtinSoluble.P.twist, LinearMap.smul_apply, Pi.one_apply, Module.End.one_apply, smul_eq_mul] at h0 h1
  have e' : (η g₀ : Qp p) - 1 ≠ 0 := sub_ne_zero.2 fun h2 => e (Units.val_eq_one.1 h2)
  have a0 : a = 0 := by
    have : ((η g₀ : Qp p) - 1) * a = 0 := by rw [sub_mul, one_mul, ← h0, z]
    exact (mul_eq_zero.1 this).resolve_left e'
  rw [a0, mul_zero, sub_zero] at h1
  rw [h1, norm_zero] at hn
  exact zero_ne_one hn

theorem step1 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {g₀ : Γ p} (hg₀ : g₀ ∈ H0 p) (e₀ : eta h χ u s₁ 0 g₀ ≠ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b : ℕ → ArtinSoluble.P.BdRScalarExtension p) (c : Option ℕ → Γ p → Qp p) (Ω : ℕ → ℂ_[p]),
      St1 h χ u s₁ g₀ (w ∘ φ) b c Ω := by
  choose b0 c0 Ω0 P0 K0' C0 N0 using fun n => pole_E S hs₁ (wt := w n) (Or.inr (S.big n))
  have e₁ : (eta h χ u s₁ 0 g₀ : Qp p) ≠ 1 := fun h1 => e₀ (Units.val_eq_one.1 h1)
  have hpos : 0 < ‖(eta h χ u s₁ 0 g₀ : Qp p) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 e₁)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (eta_lim S s₁ _ hpos)
  have ne : ∀ n, eta h χ u s₁ (w (n + N₁)) g₀ ≠ 1 := fun n h1 => by
    have := hN₁ (n + N₁) (Nat.le_add_left _ _) g₀ hg₀
    rw [h1, Units.val_one, norm_sub_rev] at this
    exact lt_irrefl _ this
  choose b1 c1 Ω1 P1 K1 C1 Z1' L1 O1 using fun n =>
    normalize S hs₁ hg₀ (ne n) (P0 (n + N₁)) (K0' (n + N₁)) (C0 (n + N₁)) (N0 (n + N₁))
  have m₀ : StrictMono (· + N₁) := fun a b hab => Nat.add_lt_add_right hab N₁
  obtain ⟨φ, hφ, cinf, hz, hK, hz0, hle, hone, hlim⟩ := compact (S.comp m₀) hs₁ hg₀ P1 C1 Z1' L1 O1
  refine ⟨(· + N₁) ∘ φ, m₀.comp hφ, b1 ∘ φ, fun o => o.elim cinf fun n => c1 (φ n), Ω1 ∘ φ, ?_⟩
  exact
    { pole := fun n => P1 (φ n)
      k0 := fun n => K1 (φ n)
      coef := fun o => by cases o with
        | none => exact hK
        | some n => exact C1 (φ n)
      zero := fun o => by cases o with
        | none => exact hz0
        | some n => exact Z1' (φ n)
      le := fun o => by cases o with
        | none => exact hle
        | some n => exact L1 (φ n)
      one := fun o => by cases o with
        | none => exact hone
        | some n => exact O1 (φ n)
      z1 := hz
      nb := not_cob hg₀ e₀ hz0 hone
      lim := hlim }

structure InvariantVectorConvergence {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p)
    (w : ℕ → ℕ) (c : Option ℕ → Γ p → Qp p) (Y : Option ℕ → BdR p) : Prop where
  plus : ∀ n, Y n ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0
  inv0 : ∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ 0 g : Qp p) * σD (s₁ * g * s₁⁻¹) (Y none) - Y none -
    ArtinSoluble.P.DeRhamPeriods₂.al (c none g) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h)
  inv : ∀ n, ∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ (w n) g : Qp p) * σD (s₁ * g * s₁⁻¹) (Y (some n)) -
    Y (some n) - ArtinSoluble.P.DeRhamPeriods₂.al (c (some n) g) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h)
  lim : ∀ m : ℕ, ∀ᶠ n in atTop, SmR (4 * kOf h) m (Y (some n) - Y none)

def InvM {M : ℕ} (h : Fin (M + 2) → ℤ) (s₁ : Γ p) (η : Γ p → (Qp p)ˣ) (z : BdR p) : Prop :=
  z ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0 ∧ ∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.al (η g : Qp p) * σD (s₁ * g * s₁⁻¹) z - z ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h)

theorem m_line {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} (hwt : wt = 0 ∨ 2 * kOf h < wt) :
    ∃ z₀ : BdR p, InvM h s₁ (eta h χ u s₁ wt) z₀ ∧ z₀ ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h) ∧
      z₀ ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h + 1) ∧
      ∀ z, InvM h s₁ (eta h χ u s₁ wt) z → ∃ a : Qp p, z - ArtinSoluble.P.DeRhamPeriods₂.al a * z₀ ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h) := by
  have ho : IsOpen (H0 p : Set (Γ p)) := LocalCharacterWeight.Line.isOpen_fix
  have hH : ∀ g, g ∈ H0 p ↔ ArtinSoluble.P.Over 2 g 0 := fun g => LocalCharacterWeight.Line.mem_fix_iff
  have hn := (LocalCharacterWeight.Line.quad hH).1
  have hk : 2 ≤ kOf h := by have := S.gap 0 (Fin.last (M + 1)) Fin.last_pos; unfold kOf; omega
  have val {x : Qp p} (hx : x ∈ K0 p) : ∀ t ∈ H0 p, t x = x :=
    fun t ht => (IntermediateField.mem_fixingSubgroup_iff _ _).1 ht x hx
  obtain ⟨hc, hw, fix⟩ := LocalCharacterWeight.Line.eta_facts hH ho S.chi.crys.1 (fun γ i hi => by
      by_cases hγ : γ ∈ H0 p
      · simpa [hγ, hi.1 hγ] using S.chi.ht γ
      · simpa [hγ, hi.2 hγ] using S.chi.ht γ)
    (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).inert (S.unr 0).rep (S.unr 0).inert hs₁
    (2 * kOf h) (h (Fin.last (M + 1))) (h 0) wt
    (fun t ht g hg => val (S.chi.val g hg) t ht) (fun t ht g hg => val ((S.unr _).val g hg) t ht)
    (fun t ht g hg => val ((S.unr _).val g hg) t ht) (η := eta h χ u s₁ wt)
    (fun g => by simp [eta, mu, psi, (Fin.last_pos (n := M)).ne])
  rw [show -(2 * kOf h) + h (Fin.last (M + 1)) - h 0 = -(3 * kOf h) by unfold kOf; ring, Int.cast_neg] at hw
  obtain ⟨z, Ω, ne, l, inv⟩ :=
    LocalCharacterWeight.Line.exists_invariant ho hc (fun g hg k hk => fix _ (hn s₁ g hg) k hk) hw
  refine ⟨z, ⟨ArtinSoluble.P.DeRhamPeriods₂.fil_le l.mem (by omega), fun g hg => ?_⟩, l.mem,
    fun hm => ne (l.unique (ArtinSoluble.P.DeRhamPeriods₂.fil_succ.1 hm)), fun y hy => ?_⟩
  · have := inv g hg
    rw [ArtinSoluble.P.DeRhamPeriods₂.twistedCoboundary_apply] at this
    exact this.symm ▸ zero_mem _
  · exact ArtinSoluble.P.DeRhamPeriods₂.InvMod.ratio ho hc ((ClassFieldsTheory.LA.ev_open ho).mono fun g hg => by rw [inv g hg]; exact zero_mem _) l ne
      (by omega) ((ClassFieldsTheory.LA.ev_open ho).mono fun g hg => hy.2 g hg)

theorem invariantVectorConvergence_comp {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω)
    (lines : ∀ wt : ℕ, (wt = 0 ∨ 2 * kOf h < wt) → ∃ z₀ : BdR p, InvM h s₁ (eta h χ u s₁ wt) z₀ ∧
      z₀ ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h) ∧ z₀ ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h + 1) ∧
      ∀ z, InvM h s₁ (eta h χ u s₁ wt) z → ∃ a : Qp p, z - ArtinSoluble.P.DeRhamPeriods₂.al a * z₀ ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y : Option ℕ → BdR p, InvariantVectorConvergence h χ u s₁ (w ∘ φ) (fun o => c (o.map φ)) Y := by
  classical
  have fdK : FiniteDimensional ℚ_[p] (K0 p) := by
    unfold K0
    have hn : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by norm_num) (Fact.out : p.Prime).one_lt)
    have hfin : {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}.Finite :=
      (Polynomial.nthRoots (p ^ 2 - 1) (1 : PadicAlgCl p)).toFinset.finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_nthRoots hn] using hx
    have := hfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have fixK : ∀ g ∈ H0 p, ∀ a ∈ K0 p, g a = a := fun g hg a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a ha
  have stab : ∀ (s : Γ p), ∀ a ∈ K0 p, s a ∈ K0 p := fun s a ha => by
    have hle : (K0 p).map (s : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) ≤ K0 p := by
      unfold K0
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin.mono _ _ _ ?_
      rintro _ ⟨x, hx, rfl⟩
      show (s x) ^ (p ^ 2 - 1) = 1
      rw [← map_pow, (show x ^ (p ^ 2 - 1) = 1 from hx), map_one]
    exact hle ⟨a, ha, rfl⟩
  have hcj : ∀ (s : Γ p), ∀ g ∈ H0 p, s⁻¹ * g * s ∈ H0 p := fun s g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => by
      show s⁻¹ (g (s a)) = a
      rw [fixK g hg _ (stab s a ha)]
      exact s.symm_apply_apply a
  have hcj' : ∀ g ∈ H0 p, s₁ * g * s₁⁻¹ ∈ H0 p := fun g hg => by simpa using hcj s₁⁻¹ g hg
  have gχ : ArtinAllFieldsProofs.BdRAlmostInvariants.Good (K0 p) χ := .of_isRepL S.chi.crys.1 S.chi.val
  have gpsi : ∀ wt j, ArtinAllFieldsProofs.BdRAlmostInvariants.Good (K0 p) (psi h χ u wt j) := fun wt j =>
    ((ArtinAllFieldsProofs.BdRAlmostInvariants.good_eps (K := K0 p)).zpow (h j)).times (.of_isRepL (S.unr j).rep (S.unr j).val) |>.times
      (if hj : j = Fin.last (M + 1) then by simpa only [if_pos hj] using gχ.pow wt
        else by simpa only [if_neg hj] using ArtinAllFieldsProofs.BdRAlmostInvariants.good_one (K := K0 p))
  have geta : ∀ wt, ArtinAllFieldsProofs.BdRAlmostInvariants.Good (K0 p) (eta h χ u s₁ wt) := fun wt =>
    (((gχ.times (gχ.conj s₁ (hcj s₁)).inv).zpow (2 * kOf h)).times (gpsi wt _)).times (gpsi wt 0).inv
  have hk : 0 < kOf h := by
    have hlt : (0 : Fin (M + 2)) < Fin.last (M + 1) := Fin.last_pos
    have := S.gap _ _ hlt
    unfold kOf
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, (κ : ℤ) = 4 * kOf h := ⟨(4 * kOf h).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hY : ∀ n, ∃ y : BdRPlus p, W.dD p y = ArtinSoluble.P.DeRhamPeriods₂.cp s₁ (b n) := fun n =>
    ArtinAllFieldsProofs.BdRAlmostInvariants.exists_bdRPlus_eq_of_mem_fil_zero ((T.pole n).only s₁ (by simpa using hs₁))
  choose y hy using hY
  choose zr hzr1 hzr2 hzr3 hzr4 using fun n => lines (w n) (Or.inr (S.big n))
  obtain ⟨z0, hz01, hz02, hz03, hz04⟩ := lines 0 (Or.inl rfl)
  choose z hz using fun n => ArtinAllFieldsProofs.BdRAlmostInvariants.exists_bdRPlus_eq_of_mem_fil_zero (hzr1 n).1
  obtain ⟨x0, hx0⟩ := ArtinAllFieldsProofs.BdRAlmostInvariants.exists_bdRPlus_eq_of_mem_fil_zero hz01.1
  let f : ℕ → Γ p → Qp p := fun wt g => (eta h χ u s₁ wt (s₁⁻¹ * g * s₁) : Qp p)
  have hconj : ∀ g : Γ p, s₁ * (s₁⁻¹ * g * s₁) * s₁⁻¹ = g := fun g => by group
  have monoidHom_eq_of_eq_conj : ∀ g : Γ p, s₁⁻¹ * (s₁ * g * s₁⁻¹) * s₁ = g := fun g => by group
  have D : ArtinAllFieldsProofs.BdRAlmostInvariants.Dat (H0 p) (K0 p) (f 0) :=
    { hopen := (K0 p).fixingSubgroup_isOpen
      fix := fixK
      mem := fun g hg => (geta 0).mem _ (hcj s₁ g hg)
      le := fun g hg => (geta 0).norm_le (hcj s₁ g hg)
      cont := ((geta 0).conj s₁ (hcj s₁)).cont }
  have key : ∀ (wt : ℕ) (C : Γ p → Qp p) (x : BdRPlus p),
      ArtinAllFieldsProofs.BdRAlmostInvariants.Inv (H0 p) κ (f wt) (fun g => PadicHodge.G.fD p (C (s₁⁻¹ * g * s₁))) x ↔
      ∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ wt g : Qp p) * σD (s₁ * g * s₁⁻¹) (W.dD p x) - W.dD p x -
        ArtinSoluble.P.DeRhamPeriods₂.al (C g) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h) := fun wt C x => by
    have e : ∀ (a c : Qp p) (g : Γ p), ArtinSoluble.P.DeRhamPeriods₂.al a * σD g (W.dD p x) - W.dD p x - ArtinSoluble.P.DeRhamPeriods₂.al c =
        W.dD p (PadicHodge.G.fD p a * σDp g x - x - PadicHodge.G.fD p c) := fun a c g => by
      simp only [map_sub, map_mul, W.sD_d, ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al]
    constructor
    · intro H g hg
      have := H _ (hcj' g hg)
      simp only [f, monoidHom_eq_of_eq_conj] at this
      rw [e, ← hκ]
      exact ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_iff_xB_pow_dvd.2 this
    · intro H g hg
      have := H _ (hcj s₁ g hg)
      rw [hconj, e, ← hκ] at this
      exact ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_iff_xB_pow_dvd.1 this
  have key0 : ∀ (wt : ℕ) (x : BdRPlus p), ArtinAllFieldsProofs.BdRAlmostInvariants.Inv (H0 p) κ (f wt) 0 x ↔
      InvM h s₁ (eta h χ u s₁ wt) (W.dD p x) := fun wt x => by
    have := key wt 0 x
    simp only [Pi.zero_apply, map_zero, sub_zero] at this
    exact ⟨fun H => ⟨ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_zero x, this.1 H⟩, fun H => this.2 H.2⟩
  have notK : ∀ z' : BdR p, z' ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h + 1) → z' ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h) :=
    fun z' hz' hmem => hz' (ArtinSoluble.P.DeRhamPeriods₂.fil_le hmem (by omega))
  have uniq : ∀ x, ArtinAllFieldsProofs.BdRAlmostInvariants.Inv (H0 p) κ (f 0) 0 x → ∃ a ∈ K0 p, PadicHodge.G.xiBdRPlus p ^ κ ∣ x - PadicHodge.G.fD p a * x0 := by
    intro x hx
    have hi := (key0 0 x).1 hx
    obtain ⟨a, ha⟩ := hz04 _ hi
    refine ⟨a, ArtinAllFieldsProofs.BdRAlmostInvariants.mem_of_fixed fun g hg => ?_, ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_iff_xB_pow_dvd.1 ?_⟩
    · by_contra hne
      refine notK _ hz03 ((ArtinSoluble.P.DeRhamPeriods₂.fil_smul_iff (sub_ne_zero.2 hne)).1 ?_)
      have hg' := hcj s₁ g hg
      have h1 := hi.2 _ hg'
      have h2 := hz01.2 _ hg'
      rw [hconj] at h1 h2
      have h3 := ArtinSoluble.P.DeRhamPeriods₂.fil_smul (eta h χ u s₁ 0 (s₁⁻¹ * g * s₁) : Qp p) (ArtinSoluble.P.DeRhamPeriods₂.fil_σ g ha)
      rw [map_sub, map_mul, ArtinSoluble.P.DeRhamPeriods₂.galois_al] at h3
      refine ArtinSoluble.P.DeRhamPeriods₂.mem_of_eq (sub_mem (sub_mem (sub_mem h1 h3) (ArtinSoluble.P.DeRhamPeriods₂.fil_smul (g a) h2)) (neg_mem ha)) ?_
      rw [map_sub]; ring
    · rw [hκ, map_sub, map_mul, ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al, hx0]
      exact ha
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ H0 p, ‖f (w n) g - f 0 g‖ < ε := fun ε hε =>
    (eta_lim S s₁ ε hε).mono fun n hn g hg => hn _ (hcj s₁ g hg)
  have hy' : ∀ n, ArtinAllFieldsProofs.BdRAlmostInvariants.Inv (H0 p) κ (f (w n)) (fun g => PadicHodge.G.fD p (c (some n) (s₁⁻¹ * g * s₁))) (y n) :=
    fun n => (key (w n) (c (some n)) (y n)).2 fun g hg => by
      rw [hy n, ← ArtinAllFieldsProofs.BdRAlmostInvariants.component_mul_eq_galois_component (T.k0 n) (fixK _ (hcj' g hg)) s₁,
        show s₁ * g * s₁⁻¹ * s₁ = s₁ * g by group, (T.pole n).ex.eq g hg s₁, sub_self]
      exact zero_mem _
  obtain ⟨φ, hφ, Y, L, hYi, hLi, hYL⟩ := ArtinAllFieldsProofs.BdRAlmostInvariants.lim_line D κ (fun n => f (w n))
    (fun n g => c (some n) (s₁⁻¹ * g * s₁)) (fun g => c none (s₁⁻¹ * g * s₁)) y z
    (fun n g hg => (geta (w n)).mem _ (hcj s₁ g hg)) (fun n g hg => T.coef _ _ (hcj s₁ g hg))
    (fun g hg => T.coef _ _ (hcj s₁ g hg)) (fun n g hg => T.le _ _ (hcj s₁ g hg)) hlim
    (fun ε hε => (T.lim ε hε).mono fun n hn g hg => hn _ (hcj s₁ g hg)) hy'
    (fun n => (key0 (w n) (z n)).2 (by rw [hz n]; exact hzr1 n))
    (fun n hd => notK _ (hzr3 n) (by rw [← hz n, ← hκ]; exact ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_iff_xB_pow_dvd.2 hd))
    x0 uniq
  refine ⟨φ, hφ, fun o => W.dD p (o.elim L Y), fun o => ArtinAllFieldsProofs.BdRAlmostInvariants.dD_mem_Fil_zero _, (key 0 (c none) L).1 hLi,
    fun n => (key (w (φ n)) (c (some (φ n))) (Y n)).1 (hYi n), fun m => (hYL m).mono fun n hn => ?_⟩
  rw [← hκ]
  show SmR (κ : ℤ) m (W.dD p (Y n) - W.dD p L)
  rw [← map_sub]
  exact ArtinAllFieldsProofs.BdRAlmostInvariants.exists_ainf_add_fil_of_small hn

theorem step2 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y : Option ℕ → BdR p, InvariantVectorConvergence h χ u s₁ (w ∘ φ) (fun o => c (o.map φ)) Y :=
  invariantVectorConvergence_comp S hs₁ T fun _ hwt => m_line S hs₁ hwt

theorem kill {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y) :
    ArtinSoluble.P.KerExpStar (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0)) (ArtinSoluble.P.idem p 2 1) (c none) := by
  have ho : IsOpen (H0 p : Set (Γ p)) := LocalCharacterWeight.Line.isOpen_fix
  have hH : ∀ g, g ∈ H0 p ↔ ArtinSoluble.P.Over 2 g 0 := fun g => LocalCharacterWeight.Line.mem_fix_iff
  have hn := (LocalCharacterWeight.Line.quad hH).1
  have hk : 2 ≤ kOf h := by have := S.gap 0 (Fin.last (M + 1)) Fin.last_pos; unfold kOf; omega
  have val {x : Qp p} (hx : x ∈ K0 p) : ∀ t ∈ H0 p, t x = x :=
    fun t ht => (IntermediateField.mem_fixingSubgroup_iff _ _).1 ht x hx
  obtain ⟨hc, hw, fix⟩ := LocalCharacterWeight.Line.eta_facts hH ho S.chi.crys.1 (fun γ i hi => by
      by_cases hγ : γ ∈ H0 p
      · simpa [hγ, hi.1 hγ] using S.chi.ht γ
      · simpa [hγ, hi.2 hγ] using S.chi.ht γ)
    (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).inert (S.unr 0).rep (S.unr 0).inert hs₁
    (2 * kOf h) (h (Fin.last (M + 1))) (h 0) 0
    (fun t ht g hg => val (S.chi.val g hg) t ht) (fun t ht g hg => val ((S.unr _).val g hg) t ht)
    (fun t ht g hg => val ((S.unr _).val g hg) t ht) (η := eta h χ u s₁ 0)
    (fun g => by simp [eta, mu, psi, (Fin.last_pos (n := M)).ne])
  rw [show -(2 * kOf h) + h (Fin.last (M + 1)) - h 0 = -(3 * kOf h) by unfold kOf; ring, Int.cast_neg] at hw
  obtain ⟨y, hy, e⟩ := LocalCharacterWeight.Line.exact_cob ho hc (fun g hg k hk => fix _ (hn s₁ g hg) k hk) T.z1
    (fun g hg k hk => val (T.coef none k hk) _ (hn s₁ g hg)) hw (m := 4 * kOf h) (by omega) (by omega) (T₂.plus none)
    T₂.inv0
  exact LocalCharacterWeight.Line.ker_of_cob hH fix (fun t ht g hg => val (T.coef none g hg) t ht) hs₁ hy e

theorem exp_line {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {c : Γ p → Qp p}
    (hz : c ∈ ArtinSoluble.P.Z1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0))) (hK : ∀ g ∈ H0 p, c g ∈ K0 p)
    (nb : c ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0)))
    (hk : ArtinSoluble.P.KerExpStar (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0)) (ArtinSoluble.P.idem p 2 1) c) :
    ∃ (binf : ArtinSoluble.P.BdRScalarExtension p) (Ωinf : ℂ_[p]), ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ 0) 1 (-kOf h) binf c Ωinf ∧ MemBaseTensorBdR binf := by
  obtain ⟨hE, idx, ov⟩ := ArtinAllFieldsProofs.CharacterEulerCharacteristic.quad_facts (K := K0 p) rfl
  have kpos : 2 ≤ kOf h := by
    have := S.gap 0 (Fin.last (M + 1)) (by simp [Fin.lt_def])
    unfold kOf; omega
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, kOf h = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨hη, -, w1, w0⟩ := ArtinAllFieldsProofs.CharacterEulerCharacteristic.eta_facts hE.1 idx hs₁ S.chi.crys.1
    (by simpa using S.chi.ht 1) (fun t ht => by simpa [ht] using S.chi.ht t)
    (S.unr 0).rep (S.unr 0).inert (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).inert
    (η := eta h χ u s₁ 0) (a := h 0) (b := h (Fin.last (M + 1))) fun g => by
      simp [eta, psi, mu, kOf]
  have val : ∀ g ∈ H0 p, (eta h χ u s₁ 0 g : Qp p) ∈ K0 p := by
    intro g hg
    have hc : s₁⁻¹ * g * s₁ ∈ H0 p := (Subgroup.normal_of_index_eq_two idx).conj_mem' g hg s₁
    have eps : (epsL g : Qp p) ∈ K0 p := by
      change algebraMap ℤ_[p] (Qp p) _ ∈ K0 p
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
      exact (K0 p).algebraMap_mem _
    have pv : ∀ j, (psi h χ u 0 j g : Qp p) ∈ K0 p := fun j => by
      simpa [psi] using (K0 p).mul_mem (zpow_mem eps (h j)) ((S.unr j).val g hg)
    simpa [eta, mu] using (K0 p).mul_mem ((K0 p).mul_mem
      (zpow_mem ((K0 p).mul_mem (S.chi.val g hg) ((K0 p).inv_mem (S.chi.val _ hc))) (2 * kOf h))
      (pv (Fin.last (M + 1)))) ((K0 p).inv_mem (pv 0))
  obtain ⟨τ, τ', hτ, -, hττ, -, -, hga, l0, l1⟩ := tau S.chi hs₁
  obtain ⟨b₀, c₀, Ω₀, P, kb, hK₀, nb₀⟩ := pole_E S hs₁ (wt := 0) (Or.inl rfl)
  simp only [Nat.cast_zero, add_zero] at P
  exact ArtinAllFieldsProofs.CharacterEulerCharacteristic.exp_line S.odd hE idx ov hη val (k := k) (by omega)
    (fun t ht => by rw [w0 t ht, ← hk']; rfl) (fun t ht => by rw [w1 t ht, ← hk']; rfl) hs₁
    hτ hττ hga l0 l1 P kb hK₀ nb₀ hz hK nb hk

theorem cong {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y)
    {binf : ArtinSoluble.P.BdRScalarExtension p} {Ωinf : ℂ_[p]} (P : ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ 0) 1 (-kOf h) binf (c none) Ωinf)
    (k0 : MemBaseTensorBdR binf) : ArtinSoluble.P.DeRhamPeriods₂.cp s₁ binf - Y none ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h) := by
  obtain ⟨hE, idx, -⟩ := ArtinAllFieldsProofs.CharacterEulerCharacteristic.quad_facts (K := K0 p) rfl
  obtain ⟨z₀, -, h3, -, line⟩ := m_line S hs₁ (wt := 0) (Or.inl rfl)
  have inv : InvM h s₁ (eta h χ u s₁ 0) (ArtinSoluble.P.DeRhamPeriods₂.cp s₁ binf - Y none) := by
    refine ⟨sub_mem (P.only s₁ (by simpa using hs₁)) (T₂.plus none), fun g hg => ?_⟩
    have hc : s₁ * g * s₁⁻¹ ∈ H0 p := (Subgroup.normal_of_index_eq_two idx).conj_mem g hg s₁
    have e := P.ex.eq g hg s₁
    rw [show s₁ * g = s₁ * g * s₁⁻¹ * s₁ by rw [inv_mul_cancel_right],
      ArtinAllFieldsProofs.CharacterEulerCharacteristic.cp_mul_of_fixing_coefficients hc s₁ k0] at e
    refine ArtinSoluble.P.DeRhamPeriods₂.mem_of_eq (neg_mem (T₂.inv0 g hg)) ?_
    rw [map_sub]
    linear_combination e
  obtain ⟨a, ha⟩ := line _ inv
  have kpos : 2 ≤ kOf h := by
    have := S.gap 0 (Fin.last (M + 1)) (by simp [Fin.lt_def])
    unfold kOf; omega
  simpa using add_mem (ArtinSoluble.P.DeRhamPeriods₂.fil_le ha (by omega : 3 * kOf h ≤ 4 * kOf h)) (ArtinSoluble.P.DeRhamPeriods₂.fil_smul a h3)

theorem step3 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y) :
    ∃ (binf : ArtinSoluble.P.BdRScalarExtension p) (Ωinf : ℂ_[p]), ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ 0) 1 (-kOf h) binf (c none) Ωinf ∧
      MemBaseTensorBdR binf ∧ ArtinSoluble.P.DeRhamPeriods₂.cp s₁ binf - Y none ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h) := by
  obtain ⟨binf, Ωinf, P, k0⟩ := exp_line S hs₁ T.z1 (T.coef none) T.nb (kill S hs₁ T T₂)
  exact ⟨binf, Ωinf, P, k0, cong S hs₁ T T₂ P k0⟩

open Classical in
structure RankTwoExtensionFamily {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p)
    (wf : Option ℕ → ℕ) (R : Option ℕ → LRep p 2) : Prop where
  crys : ∀ n, Crys (H0 p) (R n)
  ht : ∀ n γ, HasHT (H0 p) (R n) γ
    (if γ ∈ H0 p then ({-(kOf h + wf n), 0} : Multiset ℤ) else ({2 * kOf h, kOf h} : Multiset ℤ))
  coef : ∀ n, ∀ g ∈ H0 p, ∀ i j, (R n g).val i j ∈ K0 p
  roots : ∀ n, ∃ (r : Qp p) (A : Matrix (Fin 2) (Fin 2) (Qp p)),
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (dgL fun _ : Fin 1 => eta h χ u s₁ (wf n)) 2 (Matrix.scalar (Fin 1) r) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (R n) 2 A ∧ A.charpoly = (X - C r) * (X - C 1)
  pole : ∀ n, ∃ x : Fin 2 → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
    (∀ g ∈ H0 p, ((mu χ s₁ g ^ kOf h * (eta h χ u s₁ (wf n) g)⁻¹ : (Qp p)ˣ) : Qp p) •
      ((R n g).val.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
    (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h)) ∧ ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h + 1)
  tri : ∀ g ∈ H0 p, (R none g).val 1 0 = 0 ∧ (R none g).val 0 0 = ((mu χ s₁ g ^ kOf h : (Qp p)ˣ) : Qp p) ∧
    (R none g).val 1 1 = ((eta h χ u s₁ 0 g * (mu χ s₁ g ^ kOf h)⁻¹ : (Qp p)ˣ) : Qp p)
  lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ∀ i j, ‖(R (some n) g).val i j - (R none g).val i j‖ < ε

def ExtensionMatrixOfCocycle₂ (η : Γ p → (Qp p)ˣ) (c : Γ p → Qp p) (g : Γ p) : Matrix (Fin 2) (Fin 2) (Qp p) :=
  !![(η g : Qp p), c g; 0, 1]

def GLe (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)) : Prop :=
  (∀ i j, B i j ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧ ∃ B' : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧ B * B' = 1

def GLp (M : Matrix (Fin 2) (Fin 2) (BdR p)) : Prop :=
  (∀ i j, M i j ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0) ∧ ∃ M' : Matrix (Fin 2) (Fin 2) (BdR p), (∀ i j, M' i j ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0) ∧ M * M' = 1

def L1m (k : ℤ) (y : BdR p) : Matrix (Fin 2) (Fin 2) (BdR p) :=
  !![ArtinSoluble.P.DeRhamPeriods₂.tt p k, -(ArtinSoluble.P.DeRhamPeriods₂.tt p (-k) * y); 0, ArtinSoluble.P.DeRhamPeriods₂.tt p (-k)]

def IsLat (k : ℤ) (y : BdR p) (s₁ : Γ p) (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)) : Prop :=
  GLp (B.map (ArtinSoluble.P.DeRhamPeriods₂.cp 1)) ∧ ∃ U : Matrix (Fin 2) (Fin 2) (BdR p), GLp U ∧ B.map (ArtinSoluble.P.DeRhamPeriods₂.cp s₁) = L1m k y * U

def InBasis (W : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)) (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p))
    (R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)) : Prop :=
  ∀ g ∈ H0 p, (W g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ArtinSoluble.P.DeRhamPeriods₂.ga g) =
    B * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))

structure Cell {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p)
    (wt : ℕ) (b : ArtinSoluble.P.BdRScalarExtension p) (c : Γ p → Qp p) (y : BdR p) : Prop where
  pole : ∃ Ω : ℂ_[p], ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ wt) 1 (-(kOf h + wt)) b c Ω
  k0 : MemBaseTensorBdR b
  coef : ∀ g ∈ H0 p, c g ∈ K0 p
  le : ∀ g ∈ H0 p, ‖c g‖ ≤ 1
  plus : y ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0
  inv : ∀ g ∈ H0 p, ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ wt g : Qp p) * σD (s₁ * g * s₁⁻¹) y - y - ArtinSoluble.P.DeRhamPeriods₂.al (c g) ∈
    ArtinSoluble.P.DeRhamPeriods₂.Fil p (4 * kOf h)
  near : ArtinSoluble.P.DeRhamPeriods₂.cp s₁ b - y ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h)

theorem near_fin {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y) (n : ℕ) :
    ArtinSoluble.P.DeRhamPeriods₂.cp s₁ (b n) - Y (some n) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h) := by
  have hk : 0 ≤ kOf h := by
    have := S.gap 0 (Fin.last (M + 1)) (Fin.last_pos)
    unfold kOf
    omega
  have fil : ArtinSoluble.P.DeRhamPeriods₂.cp s₁ (b n) - Y (some n) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0 :=
    sub_mem ((T.pole n).only s₁ (by simpa using hs₁)) (T₂.plus (some n))
  have inv : InvM h s₁ (eta h χ u s₁ (w n)) (ArtinSoluble.P.DeRhamPeriods₂.cp s₁ (b n) - Y (some n)) := by
    refine ⟨fil, fun g hg => ?_⟩
    have e1 := (T.pole n).ex.eq g hg s₁
    have e2 := ArtinAllFieldsProofs.CoefficientFieldUniformity.cp_mul_of_inCoefficientSpan (ArtinAllFieldsProofs.CoefficientFieldUniformity.conj_mem_unramifiedQuadraticFixingSubgroup hg s₁) s₁ (T.k0 n)
    rw [inv_mul_cancel_right] at e2
    rw [e2] at e1
    refine ArtinSoluble.P.DeRhamPeriods₂.mem_of_eq (neg_mem (T₂.inv n g hg)) ?_
    rw [map_sub, ← e1]
    ring
  obtain ⟨z₀, _, h3, _, span⟩ := m_line S hs₁ (wt := w n) (Or.inr (S.big n))
  obtain ⟨a, ha⟩ := span _ inv
  refine ArtinSoluble.P.DeRhamPeriods₂.mem_of_eq (add_mem (ArtinAllFieldsProofs.CoefficientFieldUniformity.fil_mono (by omega) ha) (ArtinSoluble.P.DeRhamPeriods₂.fil_smul a h3)) ?_
  ring

theorem v_basis {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {binf : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {y : BdR p}
    (Ce : Cell h χ u s₁ 0 binf c y) (nb : c ∉ ArtinSoluble.P.B1 (H0 p) (ArtinSoluble.P.ofChar (eta h χ u s₁ 0))) :
    ∃ (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)) (R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)),
      GLe B ∧ (∀ i j, MemBaseTensorBdR (B i j)) ∧ IsLat (kOf h) y s₁ B ∧ InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ 0) c) B R ∧
      ∀ g ∈ H0 p, R g 1 0 = 0 ∧ R g 0 0 = ((mu χ s₁ g ^ kOf h : (Qp p)ˣ) : Qp p) ∧
        R g 1 1 = ((eta h χ u s₁ 0 g * (mu χ s₁ g ^ kOf h)⁻¹ : (Qp p)ˣ) : Qp p) := by
  obtain ⟨τ, τ', eτ, eτ', hττ, kτ, kτ', hga, ⟨Ω₀, h0, l₀⟩, Ω₁, h1, l₁⟩ := tau S.chi hs₁
  obtain ⟨Ω, P⟩ := Ce.pole
  obtain ⟨k, hk⟩ : ∃ k : ℕ, kOf h = k := ⟨(kOf h).toNat, (Int.toNat_of_nonneg (by have := S.gap 0 (Fin.last (M + 1)) (by simp [Fin.lt_def]); unfold kOf; omega)).symm⟩
  have q1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hroot : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K0 p := fun x hx => IntermediateField.subset_adjoin ℚ_[p] _ hx
  have hfix' : ∀ s ∈ (K0 p).fixingSubgroup, ∀ x : Qp p, x ^ p ^ 2 = x → s x = x := fun s hs x hx => by
    refine ((K0 p).mem_fixingSubgroup_iff s).1 hs x ?_
    by_cases x0 : x = 0
    · subst x0; exact (K0 p).zero_mem
    refine hroot x (mul_right_cancel₀ x0 ?_)
    rw [← pow_succ, Nat.sub_add_cancel q1, hx, one_mul]
  have hfix : ∀ s : Γ p, (∀ x : Qp p, x ^ p ^ 2 = x → s x = x) → s ∈ (K0 p).fixingSubgroup := fun s hs => by
    refine ((K0 p).mem_fixingSubgroup_iff s).2 fun x hx => ?_
    induction hx using IntermediateField.adjoin_induction with
    | mem x h => exact hs x (by rw [← Nat.sub_add_cancel q1, pow_succ, h, one_mul])
    | algebraMap a => exact s.commutes a
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  rw [hk]
  exact ArtinAllFieldsProofs.FilteredTensorBasis.exists_basis hroot hfix hfix' hs₁ eτ eτ' hττ kτ kτ' hga h0 l₀ h1 l₁ Ce.k0
    (by simpa [hk] using P) Ce.plus (by simpa [hk] using Ce.near)

theorem lat_move {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y)
    (cells : ∀ n, Cell h χ u s₁ (w n) (b n) (c (some n)) (Y (some n)))
    {Binf : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {Rinf : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} (hB : GLe Binf)
    (hK : ∀ i j, MemBaseTensorBdR (Binf i j)) (hL : IsLat (kOf h) (Y none) s₁ Binf) (hI : InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ 0) (c none)) Binf Rinf) :
    ∃ (n₀ : ℕ) (B : ℕ → Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)) (R : ℕ → Γ p → Matrix (Fin 2) (Fin 2) (Qp p)),
      (∀ n, n₀ ≤ n → GLe (B n) ∧ (∀ i j, MemBaseTensorBdR (B n i j)) ∧ IsLat (kOf h) (Y (some n)) s₁ (B n) ∧
        InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ (w n)) (c (some n))) (B n) (R n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ∀ i j, ‖R n g i j - Rinf g i j‖ < ε := by
  obtain ⟨⟨hee, hBinv⟩, hGL, hLat⟩ := And.intro hB hL
  classical
  have q : ArtinAllFieldsProofs.LatticeModification.Quad (K0 p) s₁ := ArtinAllFieldsProofs.LatticeModification.quad_roots (K0 p) rfl hs₁
  have hk : 0 ≤ kOf h := by
    have hlt : (0 : Fin (M + 2)) < Fin.last (M + 1) := Fin.last_pos
    have := S.gap 0 (Fin.last (M + 1)) hlt
    unfold kOf; omega
  have : FiniteDimensional ℚ_[p] (K0 p) := q.fd
  have hcl : IsClosed (H0 p : Set (Γ p)) := (K0 p).fixingSubgroup_isClosed
  have hε : ∀ g : Γ p, (epsL g : Qp p) ∈ K0 p := fun g => by
    have e : ∀ x : ℤ_[p], algebraMap ℤ_[p] (Qp p) x ∈ K0 p := fun x => by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
      exact IntermediateField.algebraMap_mem _ _
    exact e _
  have hε1 : ∀ g : Γ p, ‖(epsL g : Qp p)‖ = 1 := fun g => by
    have e : ∀ x : ℤ_[p]ˣ, ‖algebraMap ℤ_[p] (Qp p) x‖ = 1 := fun x => by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), norm_algebraMap']
      exact PadicInt.norm_units x
    exact e _
  have hcj : ∀ g ∈ H0 p, s₁⁻¹ * g * s₁ ∈ H0 p := fun g hg => by
    simpa only [inv_inv] using q.conj_mem_fixingSubgroup_of_quadratic s₁⁻¹ hg
  have hχK : ∀ g ∈ H0 p, (χ g : Qp p) ∈ K0 p := S.chi.val
  have hχ1 : ∀ g ∈ H0 p, ‖(χ g : Qp p)‖ = 1 := fun g hg => ArtinAllFieldsProofs.LatticeModification.norm_rep hcl S.chi.crys.1 hg
  have hu1 : ∀ j, ∀ g ∈ H0 p, ‖(u j g : Qp p)‖ = 1 := fun j g hg => ArtinAllFieldsProofs.LatticeModification.norm_rep hcl (S.unr j).rep hg
  have hηK : ∀ wt : ℕ, ∀ g ∈ H0 p, (eta h χ u s₁ wt g : Qp p) ∈ K0 p := fun wt g hg => by
    have hp : ∀ j, (psi h χ u wt j g : Qp p) ∈ K0 p := fun j => by
      simp only [psi, Units.val_mul, Units.val_zpow_eq_zpow_val]
      refine mul_mem (mul_mem (zpow_mem (hε g) _) ((S.unr j).val g hg)) ?_
      split_ifs
      · rw [Units.val_pow_eq_pow_val]; exact pow_mem (hχK g hg) _
      · exact one_mem _
    simp only [eta, mu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    exact mul_mem (mul_mem (zpow_mem (mul_mem (hχK g hg) (inv_mem (hχK _ (hcj g hg)))) _) (hp _)) (inv_mem (hp _))
  have hη1 : ∀ wt : ℕ, ∀ g ∈ H0 p, ‖(eta h χ u s₁ wt g : Qp p)‖ ≤ 1 := fun wt g hg => by
    have hp : ∀ j, ‖(psi h χ u wt j g : Qp p)‖ = 1 := fun j => by
      simp only [psi, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, hε1, hu1 j g hg, one_zpow, one_mul]
      split_ifs
      · rw [Units.val_pow_eq_pow_val, norm_pow, hχ1 g hg, one_pow]
      · exact norm_one
    refine le_of_eq ?_
    simp only [eta, mu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, norm_mul, norm_zpow,
      norm_inv, hp, hχ1 g hg, hχ1 _ (hcj g hg), inv_one, one_mul, one_zpow]
  obtain ⟨n₀, B, R, hfin, hlim⟩ := ArtinAllFieldsProofs.LatticeModification.move q (kOf h) hk
    (fun n => eta h χ u s₁ (w n)) (eta h χ u s₁ 0) (fun n => c (some n)) (c none) (fun n => Y (some n)) (Y none)
    (fun n => hηK (w n)) (fun n => (cells n).coef) (fun n => hη1 (w n)) (hη1 0)
    (fun n => (cells n).le) (T.le none) (eta_lim S s₁) T.lim (fun n => (cells n).inv) T₂.lim
    (fun m β hm => let ⟨a, ha⟩ := exists_uniform_bound_period_rings 2 m β hm; ⟨a, ha (K0 p)⟩)
    Binf hee hBinv (fun i j => ArtinAllFieldsProofs.LatticeModification.exists_J (hK i j)) hGL hLat Rinf hI
  refine ⟨n₀, B, R, fun n hn => ?_, hlim⟩
  obtain ⟨a1, a2, a3, a4⟩ := hfin n hn
  exact ⟨a1, fun i j => by obtain ⟨x, hx⟩ := a2 i j; rw [← hx]; exact ArtinAllFieldsProofs.LatticeModification.J_mem x, a3, a4⟩

theorem lat_crys {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} {b : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {y : BdR p}
    (Ce : Cell h χ u s₁ wt b c y) {B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    (hB : GLe B) (hK : ∀ i j, MemBaseTensorBdR (B i j)) (hI : InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c) B R) :
    ∃ ρ : LRep p 2, (∀ g ∈ H0 p, (ρ g).val = R g) ∧ Crys (H0 p) ρ ∧ (∀ g ∈ H0 p, ∀ i j, R g i j ∈ K0 p) ∧
      ∃ (r : Qp p) (A : Matrix (Fin 2) (Fin 2) (Qp p)),
        EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (dgL fun _ : Fin 1 => eta h χ u s₁ wt) 2 (Matrix.scalar (Fin 1) r) ∧
        EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) ρ 2 A ∧ A.charpoly = (X - C r) * (X - C 1) := by
  have ho : IsOpen (H0 p : Set (Γ p)) := S.chi.crys.1.1
  have hd : EichlerShimuraIwahori.ResidueFieldDegreeDivides (H0 p) 2 := ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.rd2
  have hcj : ∀ g ∈ H0 p, s₁⁻¹ * g * s₁ ∈ H0 p := fun g hg => ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.conj_mem s₁ hg
  have hχ : ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.IsCrystallineCharacterWithRoot (H0 p) χ (p : Qp p)⁻¹ := ⟨S.chi.crys, S.chi.root⟩
  have hu : ∀ j, ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.IsCrystallineCharacterWithRoot (H0 p) (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1)) := fun j =>
    ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.IsCrystallineCharacterWithRoot.unr (S.unr j).rep (S.unr j).inert (S.unr j).frob
  have he := ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.IsCrystallineCharacterWithRoot.eps (p := p) ho
  have hm := hχ.mul ((hχ.conj s₁ hcj).inv hd)
  obtain ⟨r₁, h₁⟩ := hm.zpow hd (2 * kOf h)
  obtain ⟨r₂, h₂⟩ := he.zpow hd (h (Fin.last (M + 1)))
  obtain ⟨r₃, h₃⟩ := hχ.zpow hd (wt : ℤ)
  obtain ⟨r₄, h₄⟩ := he.zpow hd (h 0)
  obtain ⟨r, hr⟩ : ∃ r, ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.IsCrystallineCharacterWithRoot (H0 p) (eta h χ u s₁ wt) r :=
    ⟨_, ((h₁.mul ((h₂.mul (hu (Fin.last (M + 1)))).mul h₃)).mul ((h₄.mul (hu 0)).inv hd)).congr fun g _ => by
      simp [eta, psi, mu, (Fin.last_pos' (n := M + 1)).ne, mul_assoc]⟩
  obtain ⟨Ω, hP⟩ := Ce.pole
  obtain ⟨hBe, B', hB', hBB⟩ := hB
  obtain ⟨ρ, hval, hcr, hfm⟩ := ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.exists_crystalline_rank_two_extension ho hr hP.ex hBe hB' hBB hI
  have hχv : ∀ g ∈ H0 p, (mu χ s₁ g : Qp p) ∈ K0 p := fun g hg => by
    rw [mu, Units.val_mul, Units.val_inv_eq_inv_val]
    exact mul_mem (S.chi.val g hg) (inv_mem (S.chi.val _ (hcj g hg)))
  have hpsi : ∀ j, ∀ g ∈ H0 p, (psi h χ u wt j g : Qp p) ∈ K0 p := fun j g hg => by
    rw [psi, Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val]
    refine mul_mem (mul_mem (zpow_mem (ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.eps_mem g) _) ((S.unr j).val g hg)) ?_
    split
    · rw [Units.val_pow_eq_pow_val]; exact pow_mem (S.chi.val g hg) _
    · exact one_mem _
  have hη : ∀ g ∈ H0 p, (eta h χ u s₁ wt g : Qp p) ∈ K0 p := fun g hg => by
    rw [eta, Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    exact mul_mem (mul_mem (zpow_mem (hχv g hg) _) (hpsi _ g hg)) (inv_mem (hpsi _ g hg))
  refine ⟨ρ, hval, hcr, ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.coef hBB hI hK hη Ce.coef, r, !![r, 0; 0, 1], hr.2, hfm, ?_⟩
  simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

open Classical in
theorem lat_ht {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} {b : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {y : BdR p}
    (Ce : Cell h χ u s₁ wt b c y) {B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    (hB : GLe B) (hK : ∀ i j, MemBaseTensorBdR (B i j)) (hL : IsLat (kOf h) y s₁ B) (hI : InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c) B R)
    {ρ : LRep p 2} (hρ : ∀ g ∈ H0 p, (ρ g).val = R g) (hc : Crys (H0 p) ρ) :
    ∀ γ, HasHT (H0 p) ρ γ
      (if γ ∈ H0 p then ({-(kOf h + wt), 0} : Multiset ℤ) else ({2 * kOf h, kOf h} : Multiset ℤ)) := by
  have ho : IsOpen (H0 p : Set (Γ p)) := hc.1.1
  obtain ⟨nor, two⟩ := ArtinAllFieldsProofs.LatticeHodgeTate.index_two (K := K0 p) rfl
  have hk : 2 ≤ kOf h := by
    have := S.gap 0 (Fin.last (M + 1)) (by simp [Fin.lt_def]); unfold kOf; omega
  obtain ⟨ce, w1, ws⟩ := ArtinAllFieldsProofs.LatticeHodgeTate.eta_data hs₁ (fun g hg => nor s₁ g hg) (two s₁ s₁ hs₁ hs₁).1 S.chi.crys.1 S.chi.ht
    (S.unr 0).rep (S.unr 0).inert (S.unr (Fin.last (M + 1))).rep (S.unr (Fin.last (M + 1))).inert
    (2 * kOf h) (h (Fin.last (M + 1))) (h 0) wt (η := eta h χ u s₁ wt) (fun g => by
      simp [eta, mu, psi, Fin.ext_iff])
  have W : ∀ s, ∀ᶠ g in 𝓝 1, (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c g).map ArtinSoluble.P.DeRhamPeriods₂.al *
      (B.map (ArtinSoluble.P.DeRhamPeriods₂.cp s)).map (σD (ArtinSoluble.P.DeRhamPeriods₂.cj s g)) = B.map (ArtinSoluble.P.DeRhamPeriods₂.cp s) * (ρ g).val.map ArtinSoluble.P.DeRhamPeriods₂.al := fun s => by
    filter_upwards [ClassFieldsTheory.LA.ev_open ho, ArtinSoluble.P.DeRhamPeriods₂.eventually_conj_nhds_one s
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ArtinSoluble.P.DeRhamPeriods₂.eventually_component_mul (B i j))] with g hg sm
    have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p) => A.map (ArtinSoluble.P.DeRhamPeriods₂.cp s)) (hI g hg)
    simp only [Matrix.map_mul, Matrix.map_map] at e
    rw [hρ g hg]
    convert e using 2 <;> ext i j <;>
      simp only [Matrix.map_apply, Function.comp_apply, ArtinSoluble.P.DeRhamPeriods₂.component_algebraMap, ArtinSoluble.P.DeRhamPeriods₂.component_galoisAction]
    have h2 := sm i j s
    rw [ArtinSoluble.P.DeRhamPeriods₂.cj, inv_mul_cancel_right] at h2
    exact h2.symm
  have at1 : HasHT (H0 p) ρ 1 {-(kOf h + wt), 0} := by
    obtain ⟨Ωp, P⟩ := Ce.pole
    obtain ⟨Ω, ne, per⟩ := ArtinAllFieldsProofs.LatticeHodgeTate.exists_per (s := 1) (n := -(kOf h + wt)) ho ce
      (by rw [w1]; simp [kOf]; ring)
    obtain ⟨β, spl⟩ := ArtinAllFieldsProofs.LatticeHodgeTate.exists_split ho ce (P.ex.z1 ho ce)
      (fun g hg k hk => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (Ce.coef k hk))
      (by rw [w1]; exact Int.cast_ne_zero.2 (by unfold kOf at hk ⊢; omega))
    obtain ⟨hU, U', hU', eU⟩ := hL.1
    refine ArtinAllFieldsProofs.LatticeHodgeTate.hasHodgeTateWeights_of_triangular ho hc.1 1 hU hU' eU
      (E := fun g => (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c g).map ArtinSoluble.P.DeRhamPeriods₂.al)
      (a := fun g => ArtinSoluble.P.toPadicComplex₂ (eta h χ u s₁ wt g : Qp p)) (c := fun g => ArtinSoluble.P.toPadicComplex₂ (c g)) (d := fun _ => 1)
      (W 1) (Filter.Eventually.of_forall fun g => ?_) ne per (spl.mono fun g e => ⟨by simpa using e, by simp⟩)
    have := ArtinAllFieldsProofs.LatticeHodgeTate.MatrixLeadingTerm.al (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c g)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [ExtensionMatrixOfCocycle₂]
  have at2 : HasHT (H0 p) ρ s₁ {2 * kOf h, kOf h} := by
    obtain ⟨Ω, ne, per⟩ := ArtinAllFieldsProofs.LatticeHodgeTate.exists_per (s := s₁) (n := 3 * kOf h) ho ce
      (by rw [ws]; simp [kOf]; ring)
    obtain ⟨U, ⟨hU, U', hU', eU⟩, eB⟩ := hL.2
    have e0 : ∀ g : Γ p, ArtinSoluble.P.toPadicComplex₂ (epsL g : Qp p) ≠ 0 := fun g => (_root_.map_ne_zero _).2 (Units.ne_zero _)
    refine ArtinAllFieldsProofs.LatticeHodgeTate.hasHodgeTateWeights_of_triangular ho hc.1 s₁ hU hU' eU
      (E := fun g => !![ArtinSoluble.P.DeRhamPeriods₂.al ((eta h χ u s₁ wt g : Qp p) * (epsL g : Qp p) ^ kOf h),
        -(ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h + -kOf h) * (ArtinSoluble.P.DeRhamPeriods₂.al ((epsL g : Qp p) ^ (-kOf h)) *
          (ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ wt g : Qp p) * σD (s₁ * g * s₁⁻¹) y - y - ArtinSoluble.P.DeRhamPeriods₂.al (c g))));
        0, ArtinSoluble.P.DeRhamPeriods₂.al ((epsL g : Qp p) ^ (-kOf h))])
      (a := fun g => ArtinSoluble.P.toPadicComplex₂ ((eta h χ u s₁ wt g : Qp p) * (epsL g : Qp p) ^ kOf h)) (c := fun _ => 0)
      (d := fun g => ArtinSoluble.P.toPadicComplex₂ ((epsL g : Qp p) ^ (-kOf h))) ?_ ?_ ne ?_ (β := 0)
      (Filter.Eventually.of_forall fun g => ⟨by simp, rfl⟩)
    · filter_upwards [W s₁] with g e
      have inv : !![ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h), ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h) * y; 0, ArtinSoluble.P.DeRhamPeriods₂.tt p (kOf h)] * L1m (kOf h) y = 1 := by
        have h1 := ArtinSoluble.P.DeRhamPeriods₂.tt_neg (p := p) (kOf h)
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [L1m, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (ArtinSoluble.P.DeRhamPeriods₂.tt p (kOf h)), h1] <;> ring
      rw [eB, Matrix.map_mul, ← mul_assoc] at e
      have l1 : (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c g).map ArtinSoluble.P.DeRhamPeriods₂.al * (L1m (kOf h) y).map (σD (ArtinSoluble.P.DeRhamPeriods₂.cj s₁ g)) =
          L1m (kOf h) y * !![ArtinSoluble.P.DeRhamPeriods₂.al ((eta h χ u s₁ wt g : Qp p) * (epsL g : Qp p) ^ kOf h),
            -(ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h + -kOf h) * (ArtinSoluble.P.DeRhamPeriods₂.al ((epsL g : Qp p) ^ (-kOf h)) *
              (ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ wt g : Qp p) * σD (s₁ * g * s₁⁻¹) y - y - ArtinSoluble.P.DeRhamPeriods₂.al (c g))));
            0, ArtinSoluble.P.DeRhamPeriods₂.al ((epsL g : Qp p) ^ (-kOf h))] := by
        have h1 := ArtinSoluble.P.DeRhamPeriods₂.tt_neg (p := p) (kOf h)
        ext i j; fin_cases i <;> fin_cases j
        · simp [ExtensionMatrixOfCocycle₂, L1m, Matrix.mul_apply, Fin.sum_univ_two, ArtinSoluble.P.DeRhamPeriods₂.σ_tt, ArtinSoluble.P.DeRhamPeriods₂.cyclotomic_conj₂, map_mul]; ring
        · simp [ExtensionMatrixOfCocycle₂, L1m, Matrix.mul_apply, Fin.sum_univ_two, ArtinSoluble.P.DeRhamPeriods₂.σ_tt, ArtinSoluble.P.DeRhamPeriods₂.cyclotomic_conj₂, ArtinSoluble.P.DeRhamPeriods₂.tt_add, map_mul]
          simp only [ArtinSoluble.P.DeRhamPeriods₂.cj]
          linear_combination (ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h) * ArtinSoluble.P.DeRhamPeriods₂.al ((epsL g : Qp p) ^ kOf h)⁻¹ *
            (ArtinSoluble.P.DeRhamPeriods₂.al (eta h χ u s₁ wt g : Qp p) * σD (s₁ * g * s₁⁻¹) y - y - ArtinSoluble.P.DeRhamPeriods₂.al (c g))) * h1
        · simp [ExtensionMatrixOfCocycle₂, L1m, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [ExtensionMatrixOfCocycle₂, L1m, Matrix.mul_apply, Fin.sum_univ_two, ArtinSoluble.P.DeRhamPeriods₂.σ_tt, ArtinSoluble.P.DeRhamPeriods₂.cyclotomic_conj₂]; ring
      rw [l1, mul_assoc, mul_assoc] at e
      simpa only [← mul_assoc, inv, one_mul] using
        congrArg (!![ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h), ArtinSoluble.P.DeRhamPeriods₂.tt p (-kOf h) * y; 0, ArtinSoluble.P.DeRhamPeriods₂.tt p (kOf h)] * ·) e
    · filter_upwards [ClassFieldsTheory.LA.ev_open ho] with g hg
      intro i j
      fin_cases i <;> fin_cases j
      · exact ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_al _
      · exact ArtinSoluble.P.DeRhamPeriods₂.fil_succ.1 (ArtinSoluble.P.DeRhamPeriods₂.fil_le (neg_mem (ArtinSoluble.P.DeRhamPeriods₂.fil_mul (ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_tt_one _).mem
          (ArtinSoluble.P.DeRhamPeriods₂.fil_smul _ (Ce.inv g hg)))) (by omega))
      · exact ArtinSoluble.P.DeRhamPeriods₂.hasLeadingTerm_zero
      · exact ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_al _
    · filter_upwards [per] with g e
      rw [map_mul, map_zpow₀, map_zpow₀] at *
      rw [show -(2 * kOf h) = -(3 * kOf h) + kOf h by ring, zpow_add₀ (e0 g)]
      linear_combination ArtinSoluble.P.toPadicComplex₂ (epsL g : Qp p) ^ kOf h * e
  intro γ
  split_ifs with hγ
  · simpa using ArtinAllFieldsProofs.LatticeHodgeTate.hasHodgeTateWeights_mul_right hγ at1
  · simpa using ArtinAllFieldsProofs.LatticeHodgeTate.hasHodgeTateWeights_mul_right (two s₁ γ hs₁ hγ).2 at2

theorem lat_pole {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {wt : ℕ} {b : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {y : BdR p}
    (Ce : Cell h χ u s₁ wt b c y) {B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    (hB : GLe B) (hL : IsLat (kOf h) y s₁ B) (hI : InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ wt) c) B R) :
    ∃ x : Fin 2 → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H0 p, ((mu χ s₁ g ^ kOf h * (eta h χ u s₁ wt g)⁻¹ : (Qp p)ˣ) : Qp p) •
        ((R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h)) ∧ ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h + 1) := by
  obtain ⟨τ, τ', hτ, hτ', h1, -, -, hg, ⟨Ω, hΩ, hl⟩, -⟩ := tau S.chi hs₁
  obtain ⟨hBe, B', hB', hBB⟩ := hB
  obtain ⟨⟨hB0, M', hM, hBM⟩, -⟩ := hL
  have hk : 0 ≤ kOf h := by
    have := S.gap 0 (Fin.last (M + 1)) Fin.last_pos'
    rw [kOf]; omega
  obtain ⟨hTT, hgT, hf, hf'⟩ := ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.period_pow hτ' h1 hg hΩ hl (kOf h) hk
  exact ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline.pole_col hBB hB' hI hB0 hM hBM (pow_mem hτ' _) hTT hgT hf hf'

theorem step4 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ g₀ : Γ p} (hs₁ : s₁ ∉ H0 p) {b : ℕ → ArtinSoluble.P.BdRScalarExtension p} {c : Option ℕ → Γ p → Qp p}
    {Ω : ℕ → ℂ_[p]} (T : St1 h χ u s₁ g₀ w b c Ω) {Y : Option ℕ → BdR p} (T₂ : InvariantVectorConvergence h χ u s₁ w c Y)
    {binf : ArtinSoluble.P.BdRScalarExtension p} {Ωinf : ℂ_[p]} (Pinf : ArtinSoluble.P.DeRhamPeriods₂.Pole (H0 p) (eta h χ u s₁ 0) 1 (-kOf h) binf (c none) Ωinf)
    (k0 : MemBaseTensorBdR binf) (e : ArtinSoluble.P.DeRhamPeriods₂.cp s₁ binf - Y none ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (3 * kOf h)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : Option ℕ → LRep p 2, RankTwoExtensionFamily h χ u s₁ (wAt w φ) R := by
  have cells : ∀ n, Cell h χ u s₁ (w n) (b n) (c (some n)) (Y (some n)) := fun n =>
    ⟨⟨Ω n, T.pole n⟩, T.k0 n, T.coef (some n), T.le (some n), T₂.plus (some n), T₂.inv n, near_fin S hs₁ T T₂ n⟩
  have cinf : Cell h χ u s₁ 0 binf (c none) (Y none) :=
    ⟨⟨Ωinf, by simpa using Pinf⟩, k0, T.coef none, T.le none, T₂.plus none, T₂.inv0, e⟩
  obtain ⟨Binf, Rinf, hB, hK, hL, hI, htri⟩ := v_basis S hs₁ cinf T.nb
  obtain ⟨n₀, B, R, hn, hlim⟩ := lat_move S hs₁ T T₂ cells hB hK hL hI
  have cell' : ∀ o : Option ℕ, Cell h χ u s₁ (wAt w (· + n₀) o) (o.elim binf fun n => b (n + n₀))
      (c (o.map (· + n₀))) (o.elim (Y none) fun n => Y (some (n + n₀))) := fun o => by
    cases o with
    | none => exact cinf
    | some n => exact cells (n + n₀)
  have bas : ∀ o : Option ℕ, GLe (o.elim Binf fun n => B (n + n₀)) ∧ (∀ i j, MemBaseTensorBdR ((o.elim Binf fun n => B (n + n₀)) i j)) ∧
      IsLat (kOf h) (o.elim (Y none) fun n => Y (some (n + n₀))) s₁ (o.elim Binf fun n => B (n + n₀)) ∧
      InBasis (ExtensionMatrixOfCocycle₂ (eta h χ u s₁ (wAt w (· + n₀) o)) (c (o.map (· + n₀)))) (o.elim Binf fun n => B (n + n₀))
        (o.elim Rinf fun n => R (n + n₀)) := fun o => by
    cases o with
    | none => exact ⟨hB, hK, hL, hI⟩
    | some n => exact hn (n + n₀) (Nat.le_add_left _ _)
  have rep := fun o => lat_crys S hs₁ (cell' o) (bas o).1 (bas o).2.1 (bas o).2.2.2
  choose ρ hρ hcr hco hro using rep
  refine ⟨(· + n₀), fun a b hab => Nat.add_lt_add_right hab n₀, ρ, ?_⟩
  exact
    { crys := hcr
      ht := fun o => lat_ht S hs₁ (cell' o) (bas o).1 (bas o).2.1 (bas o).2.2.1 (bas o).2.2.2 (hρ o) (hcr o)
      coef := fun o g hg i j => by rw [hρ o g hg]; exact hco o g hg i j
      roots := hro
      pole := fun o => by
        obtain ⟨x, hx, hinv, h1, h2⟩ := lat_pole S hs₁ (cell' o) (bas o).1 (bas o).2.2.1 (bas o).2.2.2
        exact ⟨x, hx, fun g hg => by rw [hρ o g hg]; exact hinv g hg, h1, h2⟩
      tri := fun g hg => by
        have := hρ none g hg
        simp only [Option.elim] at this
        rw [this]; exact htri g hg
      lim := fun ε hε => by
        filter_upwards [(Filter.tendsto_add_atTop_nat n₀).eventually (hlim ε hε)] with n hn' g hg i j
        have e1 := hρ (some n) g hg
        have e2 := hρ none g hg
        simp only [Option.elim] at e1 e2
        rw [e1, e2]
        exact hn' g hg i j }

def theta {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p) (g : Γ p) :
    (Qp p)ˣ :=
  psi h χ u 0 0 g * (mu χ s₁ g ^ kOf h)⁻¹

def endIdx {M : ℕ} (i : Fin (M + 2)) : Fin 2 := if i = 0 then 0 else 1

def Blk {M : ℕ} (h : Fin (M + 2) → ℤ) (χ : Γ p → (Qp p)ˣ) (u : Fin (M + 2) → Γ p → (Qp p)ˣ) (s₁ : Γ p)
    (R : LRep p 2) (V : LRep p (M + 2)) : Prop :=
  ∀ g ∈ H0 p, ∀ i j : Fin (M + 2), (V g).val i j =
    if (i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1)) then
      (theta h χ u s₁ g : Qp p) * (R g).val (endIdx i) (endIdx j)
    else if i = j then (psi h χ u 0 i g : Qp p) else 0

theorem twist_rep {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Option ℕ → LRep p 2}
    (hR : RankTwoExtensionFamily h χ u s₁ (wAt w φ) R) :
    ∃ V : Option ℕ → LRep p (M + 2), (∀ o, Blk h χ u s₁ (R o) (V o)) ∧ (∀ o, Crys (H0 p) (V o)) ∧
      ∀ o, ∀ g ∈ H0 p, ∀ i j, (V o g).val i j ∈ K0 p := by
  classical
  have hθ : ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂ (H0 p) (theta h χ u s₁) _ :=
    (ArtinAllFieldsProofs.RankTwoTwistBlock.twistingCharacter_crystalline_weight (χ := χ) (u := u 0) S.chi.crys S.chi.ht
      (ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.unr (S.unr 0).rep (S.unr 0).inert) hs₁ (h 0) (kOf h)).of_eq
      (fun g => by simp [theta, psi, mu]) (fun γ => rfl)
  have hd : ∀ i, ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂ (H0 p) (psi h χ u 0 i) fun _ => -h i := fun i =>
    (((ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.eps S.chi.crys.1.1).zpow (h i)).mul
      (ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.unr (S.unr i).rep (S.unr i).inert)).of_eq (fun g => by simp [psi]) (fun γ => by simp)
  refine ⟨fun o => ArtinAllFieldsProofs.RankTwoTwistBlock.V0 (theta h χ u s₁) (R o) (psi h χ u 0), fun o g _ i j => ?_, fun o => ?_,
    fun o g hg i j => ?_⟩
  · rw [ArtinAllFieldsProofs.RankTwoTwistBlock.twistedBlockRep_apply]
    rfl
  · exact (ArtinAllFieldsProofs.RankTwoTwistBlock.twist_block (b := fun i _ => -h i) (hR.crys o) hθ (fun i => hd _) fun g _ => rfl).1
  · have hψ : ∀ l, (psi h χ u 0 l g : Qp p) ∈ K0 p := fun l => by
      simp only [psi, pow_zero, ite_self, mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val]
      exact mul_mem (zpow_mem (ArtinAllFieldsProofs.RankTwoTwistBlock.localCyclotomicCharacter_mem_intermediateField g _) _) ((S.unr l).val g hg)
    have hθK : (theta h χ u s₁ g : Qp p) ∈ K0 p := by
      simp only [theta, mu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
      exact mul_mem (hψ 0) (inv_mem (zpow_mem (mul_mem (S.chi.val g hg)
        (inv_mem (S.chi.val _ (ArtinAllFieldsProofs.RankTwoTwistBlock.conj_mem s₁ hg)))) _))
    rw [ArtinAllFieldsProofs.RankTwoTwistBlock.twistedBlockRep_apply]
    by_cases hout : (i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1))
    · rw [if_pos hout]
      exact mul_mem hθK (hR.coef o g hg _ _)
    · rw [if_neg hout]
      by_cases hij : i = j
      · rw [if_pos hij]
        exact hψ i
      · rw [if_neg hij]
        exact zero_mem _

theorem twist_ht {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Option ℕ → LRep p 2}
    (hR : RankTwoExtensionFamily h χ u s₁ (wAt w φ) R) {V : Option ℕ → LRep p (M + 2)} (hB : ∀ o, Blk h χ u s₁ (R o) (V o))
    (hc : ∀ o, Crys (H0 p) (V o)) :
    ∀ o γ, HasHT (H0 p) (V o) γ (Finset.univ.val.map (htn h (wAt w φ o) γ)) := by
  classical
  intro o γ
  have hθ : ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂ (H0 p) (theta h χ u s₁) _ :=
    (ArtinAllFieldsProofs.RankTwoTwistBlock.twistingCharacter_crystalline_weight (χ := χ) (u := u 0) S.chi.crys S.chi.ht
      (ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.unr (S.unr 0).rep (S.unr 0).inert) hs₁ (h 0) (kOf h)).of_eq
      (fun g => by simp [theta, psi, mu]) (fun γ => rfl)
  have hd : ∀ i, ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂ (H0 p) (psi h χ u 0 i) fun _ => -h i := fun i =>
    (((ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.eps S.chi.crys.1.1).zpow (h i)).mul
      (ArtinAllFieldsProofs.RankTwoTwistBlock.IsCrystallineCharacterOfWeight₂.unr (S.unr i).rep (S.unr i).inert)).of_eq (fun g => by simp [psi]) (fun γ => by simp)
  have e : ∀ g ∈ H0 p, V o g = ArtinAllFieldsProofs.RankTwoTwistBlock.V0 (theta h χ u s₁) (R o) (psi h χ u 0) g := fun g hg =>
    Units.ext (Matrix.ext fun i j => (hB o g hg i j).trans (ArtinAllFieldsProofs.RankTwoTwistBlock.twistedBlockRep_apply _ _ _ g i j).symm)
  have key := (ArtinAllFieldsProofs.RankTwoTwistBlock.twist_block (b := fun i _ => -h i) (hR.crys o) hθ (fun i => hd _) e).2 γ _ (hR.ht o γ)
  convert key using 1
  rw [ArtinAllFieldsProofs.RankTwoTwistBlock.univ_ends]
  congr 1
  · by_cases hg : γ ∈ H0 p
    · have hg' : γ ∈ (ArtinAllFieldsProofs.RankTwoTwistBlock.R0 p).fixingSubgroup := hg
      simp [htn, hg, hg', kOf]
      congr 1
      all_goals first | ring1 | (congr 1; ring1)
    · have hg' : γ ∉ (ArtinAllFieldsProofs.RankTwoTwistBlock.R0 p).fixingSubgroup := hg
      simp [htn, hg, hg', kOf]
      rw [show 2 * (h 0 - h (Fin.last (M + 1))) + (-h 0 - (h 0 - h (Fin.last (M + 1)))) =
        -h (Fin.last (M + 1)) by ring]
      exact Multiset.pair_comm _ _
  · refine Multiset.map_congr rfl fun m _ => ?_
    simp [htn]

theorem twist_roots {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Option ℕ → LRep p 2}
    (hR : RankTwoExtensionFamily h χ u s₁ (wAt w φ) R) {V : Option ℕ → LRep p (M + 2)} (hB : ∀ o, Blk h χ u s₁ (R o) (V o))
    (hc : ∀ o, Crys (H0 p) (V o)) :
    ∀ o, ∃ (r : Fin (M + 2) → Qp p) (A : Matrix (Fin (M + 2)) (Fin (M + 2)) (Qp p)),
      (∀ j, EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (dgL fun _ : Fin 1 => psi h χ u (wAt w φ o) j) 2 (Matrix.scalar (Fin 1) (r j))) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (V o) 2 A ∧ A.charpoly = ∏ j, (X - C (r j)) := by
  have hH : H0 p = (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.UnramifiedQuadraticCyclotomicField p).fixingSubgroup := rfl
  obtain ⟨gF, hgF, hdF⟩ : ∃ g ∈ H0 p, Deg g 0 2 := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.exists_frob
  have rd : EichlerShimuraIwahori.ResidueFieldDegreeDivides (H0 p) 2 := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.residueDegree_unramifiedQuadraticCyclotomicField
  have hconj : ∀ g ∈ H0 p, s₁⁻¹ * g * s₁ ∈ H0 p := fun g hg => ArtinAllFieldsProofs.BlockFrobeniusNormalForm.conj_mem s₁ hg
  obtain ⟨we, he⟩ := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.per_eps (p := p) (H := H0 p) (f := 2)
  obtain ⟨wc, hχ⟩ := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.exists_period_of_frobeniusMatrix S.chi.root
  choose wu hu using fun j => ArtinAllFieldsProofs.BlockFrobeniusNormalForm.per_unr rd (S.unr j).rep (S.unr j).inert hgF hdF
  have hc0 : (p : Qp p)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨wm, hm⟩ : ∃ w, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.Per (H0 p) 2 (mu χ s₁) w 1 := by
    have := hχ.mul (hχ.conj s₁ hconj).inv
    rw [mul_inv_cancel₀ hc0] at this
    exact ⟨_, this⟩
  obtain ⟨wk, hk⟩ : ∃ w, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.Per (H0 p) 2 (fun g => mu χ s₁ g ^ kOf h) w 1 := by
    have := hm.zpow (kOf h)
    rw [one_zpow] at this
    exact ⟨_, this⟩
  have hp0 : ∀ j, ∃ w c, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.Per (H0 p) 2 (psi h χ u 0 j) w c := fun j =>
    ⟨_, _, ((he.zpow (h j)).mul (hu j)).congr fun g _ => by simp [psi]⟩
  choose wp cp hp using hp0
  obtain ⟨wt, hθ⟩ : ∃ w, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.Per (H0 p) 2 (theta h χ u s₁) w (cp 0) := by
    have := (hp 0).mul hk.inv
    rw [inv_one, mul_one] at this
    exact ⟨_, this⟩
  intro o
  obtain ⟨rη, A, hη, hA, hcp⟩ := hR.roots o
  obtain ⟨wη, hη⟩ := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.exists_period_of_frobeniusMatrix hη
  refine ⟨fun j => if j = Fin.last (M + 1) then cp 0 * rη else cp j, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.blk (cp 0 • A) cp, fun j => ?_, ?_, ?_⟩
  · by_cases hj : j = Fin.last (M + 1)
    · subst hj
      beta_reduce
      rw [if_pos rfl]
      refine ArtinAllFieldsProofs.BlockFrobeniusNormalForm.frobeniusMatrix_of_period (w := wt * wη * wk⁻¹) ?_
      have := (hθ.mul hη).mul hk.inv
      rw [inv_one, mul_one] at this
      refine this.congr fun g _ => ?_
      apply Units.ext
      have := (mu χ s₁ g).ne_zero
      have := (psi h χ u 0 0 g).ne_zero
      simp only [theta, eta, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
      rw [show psi h χ u (wAt w φ o) 0 g = psi h χ u 0 0 g from by simp [psi, Fin.ext_iff]]
      rw [zpow_mul' _ (2 : ℤ) (kOf h), zpow_ofNat]
      field_simp
    · beta_reduce
      rw [if_neg hj]
      exact ArtinAllFieldsProofs.BlockFrobeniusNormalForm.frobeniusMatrix_of_period ((hp j).congr fun g _ => by simp [psi, hj])
  · refine ArtinAllFieldsProofs.BlockFrobeniusNormalForm.frobeniusMatrix_block hθ (fun i => hp _) hA fun g hg => ?_
    refine ArtinAllFieldsProofs.BlockFrobeniusNormalForm.ext_blk fun i j => ?_
    rw [hB o g hg i j]
    simp only [endIdx, Matrix.smul_apply, smul_eq_mul]
  · have hl : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := by simp [Fin.ext_iff]
    have hne : ∀ i : Fin M, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M (Sum.inr i) ≠ Fin.last (M + 1) := fun i => by
      simp [ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv_inr, Fin.ext_iff]
      omega
    rw [ArtinAllFieldsProofs.BlockFrobeniusNormalForm.blk_charpoly, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.charpoly_smul_two A rη 1 (cp 0) hcp, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.prod_eqv]
    beta_reduce
    rw [if_neg hl, if_pos rfl, mul_one]
    simp only [if_neg (hne _)]
    ring

theorem twist_rest {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Option ℕ → LRep p 2}
    (hR : RankTwoExtensionFamily h χ u s₁ (wAt w φ) R) {V : Option ℕ → LRep p (M + 2)} (hB : ∀ o, Blk h χ u s₁ (R o) (V o)) :
    (∀ n, ∀ g ∈ H0 p, ∀ i j : Fin (M + 2), ((0 < i.val ∧ i.val < M + 1) ∨ (0 < j.val ∧ j.val < M + 1)) →
      (V n g).val i j = if i = j then (psi h χ u (wAt w φ n) i g : Qp p) else 0) ∧
    (∀ n, ∃ x : Fin (M + 2) → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H0 p, (((psi h χ u (wAt w φ n) (Fin.last (M + 1)) g)⁻¹ : (Qp p)ˣ) : Qp p) •
        ((V n g).val.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h)) ∧ ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-kOf h + 1)) ∧
    (∀ g ∈ H0 p, ∀ i j : Fin (M + 2), (j < i → (V none g).val i j = 0) ∧
      (V none g).val i i = (psi h χ u 0 i g : Qp p)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H0 p, ∀ i j, ‖(V (some n) g).val i j - (V none g).val i j‖ < ε := by
  have hl : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := by simp [Fin.ext_iff]
  have p0 : ∀ (n : Option ℕ) (i : Fin (M + 2)) (g : Γ p), i ≠ Fin.last (M + 1) →
      psi h χ u (wAt w φ n) i g = psi h χ u 0 i g := fun n i g hi => by simp [psi, hi]
  refine ⟨fun n g hg i j hij => ?_, fun n => ?_, fun g hg i j => ⟨fun hji => ?_, ?_⟩, fun ε hε => ?_⟩
  · have hne : ¬ ((i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1))) := by
      rintro ⟨a, b⟩
      rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp at hij
    rw [hB n g hg i j, if_neg hne]
    by_cases e : i = j
    · subst e
      rw [if_pos rfl, if_pos rfl, p0 n i g fun e => hne ⟨Or.inr e, Or.inr e⟩]
    · rw [if_neg e, if_neg e]
  · obtain ⟨x, hx, hinv, h1, ⟨i₀, h2⟩⟩ := hR.pole n
    let Y : Fin (M + 2) → ArtinSoluble.P.BdRScalarExtension p := Sum.elim x (0 : Fin M → ArtinSoluble.P.BdRScalarExtension p) ∘ (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm
    refine ⟨Y, fun i => ?_, fun g hg => ?_, fun i => ?_, ⟨ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M (Sum.inl i₀), ?_⟩⟩
    · simp only [Y, Function.comp_apply]
      cases (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm i with
      | inl a => exact hx a
      | inr a => exact zero_mem _
    · have e : (fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (Y i)) =
          Sum.elim (fun a => ArtinSoluble.P.DeRhamPeriods₂.ga g (x a)) (0 : Fin M → ArtinSoluble.P.BdRScalarExtension p) ∘ (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm := by
        funext i
        simp only [Y, Function.comp_apply]
        cases (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm i <;> simp
      have eV : (V n g).val = ArtinAllFieldsProofs.BlockFrobeniusNormalForm.blk ((theta h χ u s₁ g : Qp p) • (R n g).val)
          fun i => (psi h χ u 0 i g : Qp p) := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.ext_blk fun i j => by
        rw [hB n g hg i j]
        simp only [endIdx, Matrix.smul_apply, smul_eq_mul]
      rw [eV, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.blk_map _ _ _ (map_zero _), e, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.blk_mulVec,
        Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mulVec]
      funext i
      simp only [Y, Pi.smul_apply, Function.comp_apply]
      cases (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm i with
      | inr a => simp
      | inl a =>
        have := congrFun (hinv g hg) a
        simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [Algebra.smul_def] at this ⊢
        conv_rhs => rw [← this]
        rw [← mul_assoc, ← map_mul]
        congr 2
        simp only [theta, eta, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
        have := (mu χ s₁ g).ne_zero
        rw [zpow_mul' _ (2 : ℤ) (kOf h), zpow_ofNat, p0 n 0 g hl]
        field_simp
    · simp only [Y, Function.comp_apply]
      cases (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.eqv M).symm i with
      | inl a => exact h1 a
      | inr a => simp
    · simpa [Y] using h2
  · rw [hB none g hg i j]
    split_ifs with h3 h4
    · obtain ⟨a | a, b | b⟩ := h3 <;> subst a <;> subst b <;> simp [endIdx, hl.symm, (hR.tri g hg).1] at hji ⊢
    · exact absurd h4 hji.ne'
    · rfl
  · rw [hB none g hg i i]
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos (by simp)]
      simp only [endIdx, ↓reduceIte, (hR.tri g hg).2.1, ← Units.val_mul, theta, inv_mul_cancel_right]
    · by_cases h4 : i = Fin.last (M + 1)
      · subst h4
        rw [if_pos (by simp)]
        simp only [endIdx, h0, ↓reduceIte, (hR.tri g hg).2.2, ← Units.val_mul]
        congr 1
        apply Units.ext
        simp only [theta, eta, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
        have := (mu χ s₁ g).ne_zero
        have := (psi h χ u 0 0 g).ne_zero
        rw [zpow_mul' _ (2 : ℤ) (kOf h), zpow_ofNat]
        field_simp
      · rw [if_neg (by simp [h0, h4]), if_pos rfl]
  · have nθ : ∀ g ∈ H0 p, ‖((theta h χ u s₁ g : (Qp p)ˣ) : Qp p)‖ = 1 := fun g hg => by
      have a := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.norm_rep S.chi.crys.1 g hg
      have b := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.norm_rep S.chi.crys.1 _ (ArtinAllFieldsProofs.BlockFrobeniusNormalForm.conj_mem s₁ hg)
      have c := ArtinAllFieldsProofs.BlockFrobeniusNormalForm.norm_rep (S.unr 0).rep g hg
      simp [theta, mu, psi, hl, a, b, c, ArtinAllFieldsProofs.BlockFrobeniusNormalForm.norm_eps]
    filter_upwards [hR.lim ε hε] with n hn g hg i j
    rw [hB (some n) g hg i j, hB none g hg i j]
    split_ifs
    · rw [← mul_sub, norm_mul, nθ g hg, one_mul]
      exact hn g hg _ _
    · simpa using hε
    · simpa using hε

theorem twist {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Option ℕ → LRep p 2}
    (hR : RankTwoExtensionFamily h χ u s₁ (wAt w φ) R) : ∃ V : Option ℕ → LRep p (M + 2), NonordinaryFamilyConclusion h χ u (wAt w φ) V := by
  obtain ⟨V, hB, hc, hK⟩ := twist_rep S hs₁ hφ hR
  obtain ⟨hs, hp, ht, hl⟩ := twist_rest S hs₁ hφ hR hB
  exact ⟨V, hc, twist_ht S hs₁ hφ hR hB hc, hK, twist_roots S hs₁ hφ hR hB hc, hs, hp, ht, hl⟩

theorem exists_s1 : ∃ s : Γ p, s ∉ H0 p :=
  ArtinAllFieldsProofs.NontrivialInertiaCharacter.exists_notMem

theorem exists_g0 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) {s₁ : Γ p} (hs₁ : s₁ ∉ H0 p) : ∃ g₀ ∈ H0 p, eta h χ u s₁ 0 g₀ ≠ 1 := by
  have := ArtinAllFieldsProofs.NontrivialInertiaCharacter.adjoin_roots_normal (p := p) (p ^ 2 - 1)
  have p2 : 4 ≤ p ^ 2 := by have := (Fact.out : p.Prime).two_le; nlinarith
  have hk : h (Fin.last (M + 1)) - h 0 ≠ 0 := by
    have := S.gap 0 (Fin.last (M + 1)) (by simp [Fin.lt_def])
    omega
  refine ArtinAllFieldsProofs.NontrivialInertiaCharacter.exists_ne_one (ArtinAllFieldsProofs.NontrivialInertiaCharacter.adjoin_roots_open (p ^ 2 - 1) (by omega)) s₁ χ _
    (fun a ha b hb => Units.ext ?_) (2 * kOf h) _ hk (fun g hg hd => ?_)
  · simpa [dgL] using congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (S.chi.crys.1.2.1 a ha b hb)
  · simp only [eta, mu, psi, (S.unr _).inert g hg hd, pow_zero, ite_self, mul_one, zpow_sub, mul_assoc]

theorem lemma2 {M : ℕ} {h : Fin (M + 2) → ℤ} {χ : Γ p → (Qp p)ˣ} {u : Fin (M + 2) → Γ p → (Qp p)ˣ} {w : ℕ → ℕ}
    (S : Setup M h χ u w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Option ℕ → LRep p (M + 2), NonordinaryFamilyConclusion h χ u (wAt w φ) V := by
  obtain ⟨s₁, hs₁⟩ := exists_s1 (p := p)
  obtain ⟨g₀, hg₀, e₀⟩ := exists_g0 S hs₁
  obtain ⟨φ₁, m₁, b, c, Ω, T⟩ := step1 S hs₁ hg₀ e₀
  have S₁ := S.comp m₁
  obtain ⟨φ₂, m₂, Y, T₂⟩ := step2 S₁ hs₁ T
  have T' := T.comp m₂
  have S₂ := S₁.comp m₂
  obtain ⟨binf, Ωinf, Pinf, k0, e⟩ := step3 S₂ hs₁ T' T₂
  obtain ⟨φ₃, m₃, R, hR⟩ := step4 S₂ hs₁ T' T₂ Pinf k0 e
  obtain ⟨V, hV⟩ := twist S₂ hs₁ m₃ hR
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, m₁.comp (m₂.comp m₃), V, ?_⟩
  have hw : wAt w (φ₁ ∘ φ₂ ∘ φ₃) = wAt ((w ∘ φ₁) ∘ φ₂) φ₃ := funext fun n => by cases n <;> rfl
  rw [hw]
  exact hV

end ArtinAllFieldsProofs.CrystallinePath
