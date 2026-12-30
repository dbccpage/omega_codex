import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.AdmissibilityOpen
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusBasis.Basis
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DworkLimit.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodRingIdempotents.Idempotents
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.Perturbation.Bound
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodExistence.Periods
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineRepresentationAssembly.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnbrokenSlopes.Slopes
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CompanionCharpoly.CyclotomicTwist
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CompanionCharpoly.CompanionMatrix
set_option autoImplicit false
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ThetaMeasures.CrystallinePath
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def K0 : PField p := IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

def OverS0 (γ : PadicHodge.Γ p) : Prop := ∀ x ∈ K0 p, γ x = x

open Classical in
def wt {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (γ : PadicHodge.Γ p) (i : Fin N) : ℤ :=
  -h i - if i.val = 0 ∧ OverS0 γ then (w : ℤ) else 0

def IsCrysW {N : ℕ} (𝒦 : PField p) (m : PadicHodge.Γ p → Fin N → ℤ) (V : PadicHodge.LRep p N) : Prop :=
  PadicHodge.Crys 𝒦.fixingSubgroup V ∧ ∀ γ, PadicHodge.HasHT 𝒦.fixingSubgroup V γ (Finset.univ.val.map (m γ))

def ShiftedDoublePartialSum {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (i : ℕ) : ℤ := w + 2 * ∑ j : Fin N with j.val < i, h j

variable (p) in
def frobPoly {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) : (PadicAlgCl p)[X] :=
  X ^ N - ∑ i : Fin N, C (a i * (p : PadicAlgCl p) ^ (-ShiftedDoublePartialSum h w (i.val + 1))) * X ^ (N - (i.val + 1))

def UnbrokenW {N : ℕ} (𝒦 : PField p) (h : Fin N → ℤ) (w : ℕ) (V : PadicHodge.LRep p N) : Prop :=
  ∃ f A, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f ∧ EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f A ∧ ∀ s ≤ A.charpoly.roots, 0 < s.card →
    s.card < N → ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * (w + 2 * ∑ i : Fin N with i.val < s.card, h i))

def IsTotallyRamifiedCoefficientField₂ (E : PField p) : Prop :=
  FiniteDimensional ℚ_[p] E ∧ K0 p ≤ E ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1

def IsDistinguishedParameter {n : ℕ} (E : PField p) (a : Fin (n + 1) → PadicAlgCl p) : Prop :=
  (∀ i, a i ∈ E ∧ ‖a i‖ ≤ 1) ∧ (∀ i : Fin (n + 1), i.val < n → ‖a i‖ < 1) ∧ ‖a (Fin.last n)‖ = 1

def IsCompanionCrystallineRep {N : ℕ} (𝒦₁ E : PField p) (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) (V : PadicHodge.LRep p N) : Prop :=
  (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (V g).val i j ∈ E) ∧ IsCrysW 𝒦₁ (wt h w) V ∧
  (∃ A₀ : Matrix (Fin N) (Fin N) (PadicAlgCl p), (∀ i j, A₀ i j ∈ E) ∧ A₀.charpoly = frobPoly p h w a ∧
    ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup V f (A₀ ^ (f / 2))) ∧
  UnbrokenW 𝒦₁ h w V

def HasApprox (𝒦 : PField p) (κ m : ℕ) : Prop :=
  ∃ u ∈ 𝒦, ∃ r d, PadicHodge.aD p (PadicHodge.tm (PadicHodge.pb p)) - PadicHodge.G.fD p u = (p : PadicHodge.BdRPlus p) ^ m * PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d

variable (p) in
def Lemma3 : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), Odd p → 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∃ κ m₀ : ℕ, ∀ 𝒦₁ : PField p, FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ → HasApprox 𝒦₁ κ m₀ →
      ∀ (E : PField p) (a : Fin (n + 1) → PadicAlgCl p), IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a →
        ∃ V : PadicHodge.LRep p (n + 1), IsCompanionCrystallineRep 𝒦₁ E h w a V


def twE {N : ℕ} (V : PadicHodge.LRep p N) (k : ℤ) : PadicHodge.LRep p N := fun g =>
  Units.map (algebraMap (PadicAlgCl p) (Matrix (Fin N) (Fin N) (PadicAlgCl p))).toMonoidHom (PadicHodge.epsL g ^ k) * V g

variable (p) in
def frobPolyC {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (k : ℤ) (a : Fin N → PadicAlgCl p) : (PadicAlgCl p)[X] :=
  X ^ N - ∑ i : Fin N, C (a i * (p : PadicAlgCl p) ^ (2 * k * (i.val + 1) - ShiftedDoublePartialSum h w (i.val + 1))) * X ^ (N - (i.val + 1))

variable (p) in
def Lemma3Core : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), Odd p → 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∃ κ m₀ : ℕ, ∀ 𝒦₁ : PField p, FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ → HasApprox 𝒦₁ κ m₀ →
      ∀ (E : PField p) (a : Fin (n + 1) → PadicAlgCl p), IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a →
        ∃ V : PadicHodge.LRep p (n + 1), (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (V g).val i j ∈ E) ∧
          IsCrysW 𝒦₁ (fun γ i => wt h w γ i + (h 0 + w)) V ∧
          ∃ A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p), (∀ i j, A₀ i j ∈ E) ∧
            A₀.charpoly = frobPolyC p h w (h 0 + w) a ∧
            ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup V f (A₀ ^ (f / 2))

variable (p) in
def TwistStep : Prop :=
  ∀ (𝒦 : PField p) (N : ℕ) (V : PadicHodge.LRep p N) (m : PadicHodge.Γ p → Fin N → ℤ) (k : ℤ), FiniteDimensional ℚ_[p] 𝒦 →
    IsCrysW 𝒦 m V → IsCrysW 𝒦 (fun γ i => m γ i - k) (twE V k) ∧
      ∀ f A, EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f A →
        EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (twE V k) f ((p : PadicAlgCl p) ^ (-((f : ℤ) * k)) • A)

variable (p) in
def UnbrokenOfPoly : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ (𝒦₁ E : PField p) (a : Fin (n + 1) → PadicAlgCl p) (V : PadicHodge.LRep p (n + 1))
      (A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p)), FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ →
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E a → (∀ i j, A₀ i j ∈ E) → A₀.charpoly = frobPoly p h w a →
      (∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup V f (A₀ ^ (f / 2))) → UnbrokenW 𝒦₁ h w V

theorem twistStep : TwistStep p := by
  intro 𝒦 N V m k _ h
  have e : twE V k = PadicHodge.twL k V := rfl
  rw [e]
  exact ⟨⟨ArtinAllFieldsProofs.CompanionTwistCharpoly.twist_crys k h.1, fun γ => ArtinAllFieldsProofs.CompanionTwistCharpoly.twist_ht k (h.2 γ)⟩,
    fun f A hF => ArtinAllFieldsProofs.CompanionTwistCharpoly.frobeniusMatrix_cyclotomicTwist h.1.1.1 k hF⟩
theorem unbrokenOfPoly : UnbrokenOfPoly p := fun _ _ w _ hh 𝒦₁ _ _ V A₀ hfin _ _ ha _ hP hF =>
  ArtinAllFieldsProofs.FrobeniusSlopeUnbroken.unbroken w hh 𝒦₁ hfin (fun i => (ha.1 i).2) ha.2.1 V A₀ hP hF
theorem lemma3_of (h1 : Lemma3Core p) (h2 : TwistStep p) (h3 : UnbrokenOfPoly p) : Lemma3 p := by
  intro n h w hp hn hh
  obtain ⟨κ, m₀, H⟩ := h1 n h w hp hn hh
  refine ⟨κ, m₀, fun 𝒦₁ hfd hK0 hap E a hE ha => ?_⟩
  obtain ⟨V, hV, hcr, A₀, hA₀, hcp, hFm⟩ := H 𝒦₁ hfd hK0 hap E a hE ha
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨hcr', hFm'⟩ := h2 𝒦₁ _ V _ (h 0 + w) hfd hcr
  obtain ⟨c, hc⟩ : ∃ c : PadicAlgCl p, c = (p : PadicAlgCl p) ^ (-(2 * (h 0 + w))) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ zpow_ne_zero _ hp0
  obtain ⟨z, hz⟩ := ArtinAllFieldsProofs.FrobeniusIterateEval.exists_prim (p := p)
  have hpoly : (c • A₀).charpoly = frobPoly p h w a := by
    rw [ArtinAllFieldsProofs.FrobeniusIterateEval.charpoly_scale A₀ _ c hc0 hcp]
    unfold frobPoly
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [hc, ← zpow_natCast, ← zpow_mul, mul_left_comm, ← zpow_add₀ hp0]
    congr 2
    push_cast
    ring
  have hE' : ∀ i j, (c • A₀) i j ∈ E := fun i j =>
    mul_mem (hc ▸ zpow_mem (natCast_mem E p) _) (hA₀ i j)
  have hFm2 : ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f →
      EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup (twE V (h 0 + w)) f ((c • A₀) ^ (f / 2)) := by
    intro f hf
    obtain ⟨t, rfl⟩ := ArtinAllFieldsProofs.FrobeniusIterateEval.f_even hz (fun g hg =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z
        (hK0 (IntermediateField.subset_adjoin _ _ hz.pow_eq_one))) hf
    have := hFm' _ _ (hFm _ hf)
    rw [_root_.smul_pow, hc, ← zpow_natCast, ← zpow_mul]
    convert this using 3
    rw [show (t + t) / 2 = t by omega]
    push_cast
    ring
  refine ⟨twE V (h 0 + w), fun g hg i j => ?_, ?_, ⟨c • A₀, hE', hpoly, hFm2⟩,
    h3 n h w hn hh 𝒦₁ E a _ (c • A₀) hfd hK0 hE ha hE' hpoly hFm2⟩
  · have he : ((PadicHodge.epsL g ^ (h 0 + w) : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ E := by
      rw [Units.val_zpow_eq_zpow_val]
      refine zpow_mem ?_ _
      show algebraMap ℤ_[p] (PadicAlgCl p) _ ∈ E
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)]
      exact E.algebraMap_mem _
    have e : (twE V (h 0 + w) g).val = ((PadicHodge.epsL g ^ (h 0 + w) : (PadicAlgCl p)ˣ) : PadicAlgCl p) • (V g).val :=
      (Algebra.smul_def _ _).symm
    rw [e, Matrix.smul_apply, smul_eq_mul]
    exact mul_mem he (hV g hg i j)
  · simpa only [add_sub_cancel_right] using hcr'

section proof
variable {n : ℕ}

def weightGapFirstEmbedding (h : Fin (n + 1) → ℤ) (w : ℕ) (i : Fin (n + 1)) : ℕ :=
  (h 0 + w - h i - if i.val = 0 then (w : ℤ) else 0).toNat

def weightGapSecondEmbedding (h : Fin (n + 1) → ℤ) (w : ℕ) (i : Fin (n + 1)) : ℕ := (h 0 + w - h i).toNat

def mTop (h : Fin (n + 1) → ℤ) (w : ℕ) : ℕ := (h 0 + w - h (Fin.last n)).toNat

structure IsEmbeddingIdempotentPair (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) : Prop where
  idem : e₀ * e₀ = e₀
  sum : e₀ + e₁ = 1
  phi : (PadicHodge.mφ p (PadicHodge.OE E)).R e₀ = e₁
  s0 : ∀ (z : PadicHodge.OE E) (ζ : PadicHodge.Fl p), (z : PadicAlgCl p) ^ (p ^ 2 - 1) = 1 → ζ ^ (p ^ 2 - 1) = 1 →
    ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) →
    PadicHodge.aR p (PadicHodge.OE E) z * e₀ = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) * e₀

def CompanionMatrixFirstRow {T : Type} [CommRing T] {N : ℕ} (a : Fin N → T) : Matrix (Fin N) (Fin N) T :=
  Matrix.of fun i j => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0

def DiagonalPowerCombination {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) : Matrix (Fin N) (Fin N) T :=
  x₀ • Matrix.diagonal (fun i => y ^ l₀ i) + x₁ • Matrix.diagonal (fun i => y ^ l₁ i)

def MixedCompanionMatrix {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) T :=
  (x₀ • CompanionMatrixFirstRow a + x₁ • (1 : Matrix (Fin N) (Fin N) T)) * DiagonalPowerCombination x₀ x₁ y l₀ l₁

def MixedCompanionMatrixAinf (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) :=
  MixedCompanionMatrix e₀ e₁ (PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.xi p)) (fun i => PadicHodge.aR p (PadicHodge.OE E) (a i)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)

def IdempotentGluedFrobeniusMatrix (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :=
  MixedCompanionMatrix (PadicHodge.rB p _ e₁) (PadicHodge.rB p _ e₀) (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (fun i => PadicHodge.rB p _ (PadicHodge.aR p _ (a i))) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)

def frobeniusPowPolynomial (E : PField p) (k : ℕ) (q : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X]) : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] :=
  Polynomial.expand _ (p ^ k) (q.map ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ k : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))

def XnT (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E)
    (k : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] :=
  ((List.range k).map fun j => (MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)).map (frobeniusPowPolynomial E (j + 1))).prod *
    ((((List.range k).map fun j => (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a).map (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))).prod)⁻¹).map C

def uB (E : PField p) : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) := PadicHodge.rB p _ (PadicHodge.iR p _ (PadicHodge.tm (PadicHodge.pb p)))

def aO (E : PField p) (a : Fin (n + 1) → PadicAlgCl p) (ha : ∀ i, a i ∈ PadicHodge.OE E) : Fin (n + 1) → PadicHodge.OE E :=
  fun i => ⟨a i, ha i⟩

def ActOn (E : PField p) {N : ℕ} (H : Subgroup (PadicHodge.Γ p)) (m : ℕ) (ρ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p))
    (M : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) : Prop :=
  ∀ g ∈ H, ∃ (r : Matrix (Fin N) (Fin N) (PadicHodge.OE E)) (k : ℕ),
    (ρ g).val = ((p : PadicAlgCl p) ^ k)⁻¹ • r.map (fun x => (x : PadicAlgCl p)) ∧
    (PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.iR p (PadicHodge.OE E) (algebraMap ℤ_[p] (PadicHodge.Ainf p) (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p])))) ^ m •
        (M * r.map ((PadicHodge.rB p _).comp (PadicHodge.aR p _))) =
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • M.map (PadicHodge.mσ (PadicHodge.OE E) g).B
end proof

section nodes
variable (p)

def ExistsEmbeddingIdempotentPair : Prop := ∀ E : PField p, IsTotallyRamifiedCoefficientField₂ E → ∃ e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E), IsEmbeddingIdempotentPair E e₀ e₁

def NPeriods : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)), IsTotallyRamifiedCoefficientField₂ E →
      IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ →
      ∃ Z Y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)),
        Z.map (PadicHodge.mφ p (PadicHodge.OE E)).R = Z * MixedCompanionMatrixAinf E e₀ e₁ h w a ∧
        Z * Y = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.mu1 p) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)))

def NDwork : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∃ (c : ℕ → ℕ) (b : ℕ), (∀ M, ∃ k₀, ∀ k ≥ k₀, M ≤ c k) ∧
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)), IsTotallyRamifiedCoefficientField₂ E →
      IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ →
      ∃ Xm : GL (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)),
        (∀ k i j, PadicHodge.IsPowMultipleOfAmax p _ (c k) ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b *
          (Xm.val - (XnT E e₀ e₁ h w a k).map (Polynomial.eval (uB E))) i j)) ∧
        ((MixedCompanionMatrixAinf E e₀ e₁ h w a).map (PadicHodge.rB p _)).map (PadicHodge.mφ p _).B * Xm.val.map (PadicHodge.mφ p _).B =
          Xm.val * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a ∧
        (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b * Xm.val i j)) ∧
        (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b * Xm⁻¹.val i j))

def NFrobBasis : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ b₀ : ℕ, ∃ b : ℕ, ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))
      (Z Y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))) (Xm : GL (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))),
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ →
      Z.map (PadicHodge.mφ p (PadicHodge.OE E)).R = Z * MixedCompanionMatrixAinf E e₀ e₁ h w a →
      Z * Y = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.mu1 p) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))) →
      ((MixedCompanionMatrixAinf E e₀ e₁ h w a).map (PadicHodge.rB p _)).map (PadicHodge.mφ p _).B * Xm.val.map (PadicHodge.mφ p _).B =
        Xm.val * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a →
      (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b₀ * Xm.val i j)) →
      (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b₀ * Xm⁻¹.val i j)) →
      let P := (Z.map (PadicHodge.mφ p (PadicHodge.OE E)).R).map (PadicHodge.rB p _) * Xm.val
      P.map (PadicHodge.mφ p _).B = P * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a ∧
      (∃ P' : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)),
        P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) ∧
        (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b * P i j)) ∧
        (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b * P' i j))) ∧
      ∃ W : GL (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
        (P * Xm⁻¹.val).map (PadicHodge.iota p _) =
          W.val * DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)

def NPerturb : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ), 1 ≤ n → (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    ∀ (c : ℕ → ℕ) (b₀ C : ℕ), (∀ M, ∃ k₀, ∀ k ≥ k₀, M ≤ c k) → ∃ κ m₀ k : ℕ,
    ∀ (u' : PadicAlgCl p) (r : PadicHodge.Ainf p) (d : PadicHodge.BdRPlus p),
      PadicHodge.aD p (PadicHodge.tm (PadicHodge.pb p)) - PadicHodge.G.fD p u' = (p : PadicHodge.BdRPlus p) ^ m₀ * PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d →
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (Xm : GL (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
      (ι : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ → ⇑ι = PadicHodge.iota p _ →
      (∀ k i j, PadicHodge.IsPowMultipleOfAmax p _ (c k) ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b₀ *
        (Xm.val - (XnT E e₀ e₁ h w a k).map (Polynomial.eval (uB E))) i j)) →
      (∀ i j, PadicHodge.IsPowMultipleOfAmax p _ 0 ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b₀ * Xm⁻¹.val i j)) →
      ∀ i j, PadicHodge.IsSmallInDeRham p _ (3 * mTop h w) C
        ((Xm⁻¹.val.map ι * (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u'))) - 1) i j)

def NAction : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ) (k : ℕ) (𝒦₁ : PField p) (u' : PadicAlgCl p), 1 ≤ n →
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) → FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ → u' ∈ 𝒦₁ →
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))
      (P P' Xl : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) (Xm : GL (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
      (W W₁ : GL (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) (ι : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ → ⇑ι = PadicHodge.iota p _ →
      P.map (PadicHodge.mφ p _).B = P * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a →
      P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) →
      (P * Xm⁻¹.val).map (PadicHodge.iota p _) =
        W.val * DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) →
      Xl.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • Xl →
      P.map (PadicHodge.iota p _) * (Xm⁻¹.val.map (PadicHodge.iota p _) *
          (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))) *
          P'.map (PadicHodge.iota p _) * (PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl).map (PadicHodge.iota p _) =
        PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₁.val →
      ∃ ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p), PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ ∧
        (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) ∧
        ActOn E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * (PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl))

def ActionRepIsCrystalline : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ) (𝒦₁ : PField p), 1 ≤ n →
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) → FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ →
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))
      (P P' M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
      (X' : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) (W₂ : GL (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)))
      (ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)),
      IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → IsEmbeddingIdempotentPair E e₀ e₁ →
      P.map (PadicHodge.mφ p _).B = P * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a →
      P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) →
      M.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • M →
      (∀ g ∈ 𝒦₁.fixingSubgroup, X'.map (PadicHodge.gD _ g) = X') →
      DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) * X' * P'.map (PadicHodge.iota p _) *
                                M.map (PadicHodge.iota p _) = PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₂.val →
      PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ → (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) →
      ActOn E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * M) →
      IsCrysW 𝒦₁ (fun γ i => wt h w γ i + (h 0 + w)) ρ ∧
        ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup ρ f
          ((CompanionMatrixFirstRow (fun i => (a i : PadicAlgCl p)) * Matrix.diagonal (fun i => (p : PadicAlgCl p) ^ (weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i))) ^ (f / 2))

def NCharpoly : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicAlgCl p), 1 ≤ n →
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) →
    (CompanionMatrixFirstRow a * Matrix.diagonal (fun i => (p : PadicAlgCl p) ^ (weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i))).charpoly =
      frobPolyC p h w (h 0 + w) a
end nodes

theorem nIdem : ExistsEmbeddingIdempotentPair p := by
  intro E hE
  obtain ⟨e₀, e₁, h1, h2, h3, -, h4⟩ :=
    ArtinAllFieldsProofs.AinfIdempotents.exists_idem E fun x hx => hE.2.1 (IntermediateField.subset_adjoin _ _ hx)
  exact ⟨e₀, e₁, h1, h2, h3, h4⟩
theorem nPeriods : NPeriods p := by
  intro n h w hn hh E a e₀ e₁ hE ha he
  obtain ⟨hfd, hK, hres⟩ := hE
  have hanti : ∀ i : Fin (n + 1), h (Fin.last n) ≤ h i ∧ h i ≤ h 0 := fun i => by
    have hA : Antitone h := Fin.antitone_iff_succ_le.2 fun j => by
      have := hh j.castSucc j.succ (by simp)
      omega
    exact ⟨hA (Fin.le_last i), hA (Fin.zero_le i)⟩
  exact ArtinAllFieldsProofs.FrobeniusPeriodSolution.periods E hfd (fun z hz => hK (IntermediateField.subset_adjoin _ _ hz)) hres n (mTop h w) a
    ha.2.1 ha.2.2 e₀ e₁ he.idem he.sum he.phi he.s0 (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)
    (fun i => by
      obtain ⟨h1, h2⟩ := hanti i
      unfold weightGapFirstEmbedding mTop
      split_ifs <;> omega)
    (fun i => by
      obtain ⟨h1, h2⟩ := hanti i
      unfold weightGapSecondEmbedding mTop
      omega)
    (DiagonalPowerCombination e₀ e₁ (PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.xi p))) fun _ _ => rfl
theorem nDwork : NDwork p := by
  intro n h w _ _
  obtain ⟨b, hb⟩ := ArtinAllFieldsProofs.DworkFrobeniusLimit.exp_bound (∑ i, (weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i) + 1)
  refine ⟨fun k => k, b, fun M => ⟨M, fun k hk => hk⟩, fun E a e₀ e₁ hE hA he => ?_⟩
  have : FiniteDimensional ℚ_[p] E := hE.1
  have ha : ∃ a' : PadicHodge.OE E, a (Fin.last n) * a' = 1 := by
    have h1 : ‖(a (Fin.last n) : PadicAlgCl p)‖ = 1 := hA.2.2
    refine ⟨⟨(a (Fin.last n) : PadicAlgCl p)⁻¹, inv_mem (a (Fin.last n)).2.1, ?_⟩, Subtype.ext ?_⟩
    · exact le_of_eq (by rw [norm_inv, h1, inv_one])
    · exact mul_inv_cancel₀ fun h0 => by simp [h0] at h1
  obtain ⟨a', ha'⟩ := ha
  have g : ∀ i, weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i ≤ ∑ j, (weightGapFirstEmbedding h w j + weightGapSecondEmbedding h w j) :=
    fun i => Finset.single_le_sum (f := fun j => weightGapFirstEmbedding h w j + weightGapSecondEmbedding h w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨Xm, c1, c2, c3, c4⟩ := ArtinAllFieldsProofs.DworkFrobeniusLimit.dwork (PadicHodge.max (PadicHodge.OE E) (PadicHodge.integers_isCoefficientRing E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) _ b
    (fun i => (Nat.le_add_right _ _).trans (g i)) (fun i => (Nat.le_add_left _ _).trans (g i)) hb e₀ e₁ a a' ha'
    he.idem he.sum he.phi
  have sh : ∀ (m : ℕ) (x : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)), x ∈ PadicHodge.FB p _ ((m : ℤ) - b) → PadicHodge.IsPowMultipleOfAmax p _ m ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ b * x) :=
    fun m x hx => (PadicHodge.mem_FB_natCast_iff_SmB m _).1 <| by
      have := (PadicHodge.pU_zpow_mul_mem_FB_add_iff ((m : ℤ) - b) b x).2 hx
      simpa [PadicHodge.unit_p_val_bmaxPlus] using this
  exact ⟨Xm, fun k i j => sh k _ (c1 k i j), c2, fun i j => sh 0 _ (by simpa using c3 i j),
    fun i j => sh 0 _ (by simpa using c4 i j)⟩
theorem nFrobBasis : NFrobBasis p := by
  intro n h w _ _ b₀
  refine ⟨b₀, fun E a e₀ e₁ Z Y Xm hE ha he hZ hY hX b1 b2 => ?_⟩
  have : FiniteDimensional ℚ_[p] E := hE.1
  have hA := PadicHodge.integers_isCoefficientRing (p := p) E
  obtain ⟨h1, P', h2, h3, h4⟩ :=
    ArtinAllFieldsProofs.FrobeniusBasis.frob hA (mTop h w) b₀ Z Y (MixedCompanionMatrixAinf E e₀ e₁ h w a) Xm (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a) hZ hY hX b1 b2
  refine ⟨h1, ⟨P', h2, h3, h4⟩, ?_⟩
  obtain ⟨l1, l2⟩ := ArtinAllFieldsProofs.FrobeniusBasis.lattice hA (mTop h w) Z Y (MixedCompanionMatrixAinf E e₀ e₁ h w a) Xm hZ hY
  have hn : ‖((a (Fin.last n) : PadicHodge.OE E) : PadicAlgCl p)‖ = 1 := ha.2.2
  have hn0 : ((a (Fin.last n) : PadicHodge.OE E) : PadicAlgCl p) ≠ 0 := fun e => by simp [e] at hn
  have hu : IsUnit (a (Fin.last n)) := IsUnit.of_mul_eq_one
    (⟨((a (Fin.last n) : PadicHodge.OE E) : PadicAlgCl p)⁻¹, inv_mem (a (Fin.last n)).2.1, by simp [norm_inv, hn]⟩ : PadicHodge.OE E)
    (Subtype.ext (mul_inv_cancel₀ hn0))
  have hC : IsUnit (CompanionMatrixFirstRow (fun i => PadicHodge.aR p (PadicHodge.OE E) (a i))) :=
    ArtinAllFieldsProofs.FrobeniusBasis.isUnit_companion _ (hu.map _)
  have hN := (ArtinAllFieldsProofs.FrobeniusBasis.isUnit_idem he.idem he.sum hC).map (PadicHodge.coeffAinfToBdRPlus p (PadicHodge.OE E)).mapMatrix
  refine ⟨(l2.mul hN).unit, ?_⟩
  rw [IsUnit.unit_spec, l1, Matrix.mul_assoc]
  refine congrArg _ ?_
  unfold MixedCompanionMatrixAinf MixedCompanionMatrix
  rw [Matrix.map_mul]
  refine congrArg₂ (· * ·) rfl ?_
  ext i j
  by_cases e : i = j <;> simp [DiagonalPowerCombination, Matrix.diagonal, e, PadicHodge.xiD]
theorem nPerturb : NPerturb p := by
  intro n h w _ _ c b₀ Cp hc
  obtain ⟨k, hk⟩ := hc (3 * mTop h w + Cp + (b₀ + b₀))
  let M : ℕ := ∑ i, (weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i)
  refine ⟨3 * mTop h w, b₀ + 3 * mTop h w + k * M + Cp, k, ?_⟩
  intro u' r d hu E a e₀ e₁ Xm ι hE ha he hι h1 h2
  have : FiniteDimensional ℚ_[p] E := hE.1
  have hiota : PadicHodge.IsIota p (PadicHodge.OE E) ι := by
    have hh := PadicHodge.isIota_bmaxToDeRham (PadicHodge.integers_isCoefficientRing E)
    rwa [show PadicHodge.io (PadicHodge.integers_isCoefficientRing E) = ι from DFunLike.coe_injective ((PadicHodge.coe_bmaxToDeRham_eq_iota (PadicHodge.integers_isCoefficientRing E)).trans hι.symm)] at hh
  have hlast : IsUnit (a (Fin.last n)) := by
    have hn : ‖((a (Fin.last n)) : PadicAlgCl p)‖ = 1 := ha.2.2
    have h0 : ((a (Fin.last n)) : PadicAlgCl p) ≠ 0 := by intro e; simp [e] at hn
    exact IsUnit.of_mul_eq_one ⟨((a (Fin.last n)) : PadicAlgCl p)⁻¹, inv_mem (a (Fin.last n)).2.1,
      show ‖((a (Fin.last n)) : PadicAlgCl p)⁻¹‖ ≤ 1 by simp [hn]⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  let φR : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.AinfWithCoefficients p (PadicHodge.OE E) := (PadicHodge.mφ p (PadicHodge.OE E)).R
  let AR := MixedCompanionMatrix e₁ e₀ (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (fun i => PadicHodge.aR p (PadicHodge.OE E) (a i)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)
  have hAB : IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a = AR.map (PadicHodge.rB p _) := by
    refine Eq.symm ((ArtinAllFieldsProofs.PerturbationEstimate.map_form (PadicHodge.rB p _) e₁ e₀ _ _ _ _).trans ?_)
    simp only [map_natCast, IdempotentGluedFrobeniusMatrix, MixedCompanionMatrix, CompanionMatrixFirstRow, DiagonalPowerCombination]
  have hidem : e₁ * e₁ = e₁ := by linear_combination (e₁ - e₀) * he.sum + he.idem
  have hsum : e₁ + e₀ = 1 := by linear_combination he.sum
  have hM0 : ∀ i, weightGapFirstEmbedding h w i ≤ M := fun i =>
    le_trans (Nat.le_add_right _ (weightGapSecondEmbedding h w i))
      (Finset.single_le_sum (f := fun i => weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hM1 : ∀ i, weightGapSecondEmbedding h w i ≤ M := fun i =>
    le_trans (Nat.le_add_left _ (weightGapFirstEmbedding h w i))
      (Finset.single_le_sum (f := fun i => weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨Q0, hQ0⟩ := ArtinAllFieldsProofs.PerturbationEstimate.lat_inv hidem hsum (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) _
    (ArtinAllFieldsProofs.PerturbationEstimate.cm_unit (fun i => PadicHodge.aR p (PadicHodge.OE E) (a i)) (hlast.map _)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) M hM0 hM1
  have hQ0' : AR * Q0 = (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) ^ M • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) := hQ0
  let L2 := (List.range k).map fun j => AR.map (⇑(φR ^ j))
  obtain ⟨Q2, hQ2⟩ := ArtinAllFieldsProofs.PerturbationEstimate.prod_inv ((p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) ^ M) L2 (by
    intro X hX
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hX
    refine ⟨Q0.map (⇑(φR ^ j)), ?_⟩
    rw [← Matrix.map_mul, hQ0']
    ext i l; by_cases hil : i = l <;> simp [hil, -RingHom.coe_pow])
  have hpow : ∀ (j : ℕ) (x : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)),
      ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (PadicHodge.rB p _ x) =
        PadicHodge.rB p _ ((φR ^ j) x) := by
    intro j x
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, pow_succ, RingHom.coe_mul, RingHom.coe_mul, Function.comp_apply, Function.comp_apply,
        PadicHodge.Mor.morphism_map_toBmax, ih]
  let S := (PadicHodge.rB p (PadicHodge.OE E)).mapMatrix (m := Fin (n + 1))
  have hlist : ((List.range k).map fun j => (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a).map
      (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))).prod =
        L2.prod.map (PadicHodge.rB p _) := by
    show _ = S L2.prod
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    ext i l
    simp [S, hAB, hpow, -RingHom.coe_pow]
  have hinv : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (k * M) •
      (((List.range k).map fun j => (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a).map
        (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))).prod)⁻¹ = Q2.map (PadicHodge.rB p _) := by
    have hlen : ((p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) ^ M) ^ L2.length = (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) ^ (k * M) := by
      simp [L2, ← pow_mul, mul_comm]
    rw [hlen] at hQ2
    have := ArtinAllFieldsProofs.PerturbationEstimate.inv_bound (PadicHodge.rB p (PadicHodge.OE E)) _ (by
      rw [map_pow, map_natCast]; exact ArtinAllFieldsProofs.PerturbationEstimate.isUnit_prime_bmax.pow _) _ _ hQ2
    rw [map_pow, map_natCast] at this
    rw [hlist, this]
  let G := Polynomial.mapRingHom (PadicHodge.rB p (PadicHodge.OE E))
  let AP : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))[X] := fun j =>
    (MixedCompanionMatrix (C e₀) (C e₁) (C (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) - X) (fun i => C (PadicHodge.aR p (PadicHodge.OE E) (a i)))
      (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)).map (fun q => Polynomial.expand _ (p ^ (j + 1)) (q.map (φR ^ (j + 1))))
  have hfirst : ((List.range k).map fun j => (MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁))
      (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X) (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)).map
        (frobeniusPowPolynomial E (j + 1))).prod = (((List.range k).map AP).prod).map G := by
    show _ = G.mapMatrix (((List.range k).map AP).prod)
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have hform : MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁))
        (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X) (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) =
        (MixedCompanionMatrix (C e₀) (C e₁) (C (p : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) - X) (fun i => C (PadicHodge.aR p (PadicHodge.OE E) (a i)))
          (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)).map G := by
      refine Eq.symm ((ArtinAllFieldsProofs.PerturbationEstimate.map_form G _ _ _ _ _ _).trans ?_)
      simp [G, MixedCompanionMatrix, CompanionMatrixFirstRow, DiagonalPowerCombination]
    rw [hform]
    ext i l : 2
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, AP, frobeniusPowPolynomial, G,
      Polynomial.coe_mapRingHom, Polynomial.map_map, Polynomial.map_expand]
    rw [show ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ (j + 1) : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)).comp (PadicHodge.rB p _) =
      (PadicHodge.rB p _).comp (φR ^ (j + 1)) from RingHom.ext (hpow (j + 1))]
  refine ArtinAllFieldsProofs.PerturbationEstimate.perturb (B := k * M) (b₀ := b₀) (ck := c k) ι hiota Xm⁻¹.val Xm.val (Units.inv_mul Xm) _
    (((List.range k).map AP).prod * Q2.map C) ?_ (PadicHodge.iR p _ (PadicHodge.tm (PadicHodge.pb p))) _ ?_ (h1 k) h2
    (by have := hk k le_rfl; omega) le_rfl
  · intro i l
    show _ = G _
    have hX : C ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (k * M)) • XnT E e₀ e₁ h w a k =
        (((List.range k).map AP).prod * Q2.map C).map G := by
      rw [XnT, Matrix.map_mul, hfirst, ← Matrix.mul_smul]
      congr 1
      refine Matrix.ext fun i l => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, G, Polynomial.coe_mapRingHom, Polynomial.map_C,
        ← map_mul]
      exact congrArg C (congrFun (congrFun hinv i) l)
    simpa using congrFun (congrFun hX i) l
  · have hh := congrArg (PadicHodge.jD p (PadicHodge.OE E)) hu
    rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, PadicHodge.jD_aD_eq_rD_iR, PadicHodge.jD_aD_eq_rD_iR, PadicHodge.G.jD_xB_eq_xiD] at hh
    exact ⟨PadicHodge.iR p _ r, PadicHodge.jD p _ d, hh⟩
theorem nAction : NAction p := by
  intro n h w k 𝒦₁ u' hn hh hK hK0 hu E a e₀ e₁ P P' Xl Xm W W₁ ι hE hpar he hι h1 h2 h3 h4 h5
  exact ArtinAllFieldsProofs.PeriodGaloisAction.nActionH n h w k 𝒦₁ u' hn hh hK hK0 hu E a e₀ e₁ P P' Xl Xm W W₁ ι hE hpar
    ⟨he.idem, he.sum, he.phi, he.s0⟩ hι h1 h2 h3 h4 h5
theorem nCrys : ActionRepIsCrystalline p := by
  intro n h w 𝒦₁ hn hh hfin hK0 E a e₀ e₁ P P' M X' W₂ ρ hE ha he hP hPP hM hX' hR hρ hρE hAct
  have : FiniteDimensional ℚ_[p] E := hE.1
  have hH : IsOpen ((𝒦₁.fixingSubgroup : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := hρ.1
  have hA : ArtinAllFieldsProofs.CrystallineAdmissibility.ActOnU E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * M) := hAct
  have hrE : ∀ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 → z ∈ E := fun z hz =>
    hE.2.1 (IntermediateField.subset_adjoin _ _ hz)
  have hrK : ∀ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 → z ∈ 𝒦₁ := fun z hz =>
    hK0 (IntermediateField.subset_adjoin _ _ hz)
  let d : Fin (n + 1) → PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E) := fun l =>
    PadicHodge.coeffAinfToBdRPlus p _ e₀ * PadicHodge.xiD p _ ^ weightGapFirstEmbedding h w l + PadicHodge.coeffAinfToBdRPlus p _ e₁ * PadicHodge.xiD p _ ^ weightGapSecondEmbedding h w l
  have hlat : Matrix.diagonal d * X' * (P' * M).map (PadicHodge.iota p (PadicHodge.OE E)) =
      PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₂.val := by
    have hDl : DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p _) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) = Matrix.diagonal d :=
      ArtinAllFieldsProofs.CrystallineAdmissibility.idempotentPowerMatrix_eq_diagonal _ _ _ _ _
    rw [ArtinAllFieldsProofs.CrystallineAdmissibility.iota_mul, ← Matrix.mul_assoc, ← hR, hDl]
  have hZ : (W₂⁻¹.val * (Matrix.diagonal d * X')) * (P' * M).map (PadicHodge.iota p (PadicHodge.OE E)) =
      PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) := by
    rw [Matrix.mul_assoc, hlat, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨Y', c, hY⟩ := ArtinAllFieldsProofs.CrystallineAdmissibility.exists_periodMatrix_mul_eq_t_pow_smul_one E _ hH _ ρ hρ hρE (P' * M) hA _ _ hZ
  have hle : ∀ i : Fin (n + 1), h i ≤ h 0 := by
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hh ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      have := ih (by omega)
      omega
  refine ⟨⟨⟨hρ, ArtinAllFieldsProofs.CrystallineAdmissibility.adm_of_inv E _ _ ρ (P' * M) Y' c hA hY⟩, fun γ => ?_⟩, fun f hf => ?_⟩
  ·
    classical
    have hd : ∀ (τ : PadicHodge.Sg E) (l : Fin (n + 1)), PadicHodge.G.piD τ (d l) = PadicHodge.G.xiBdRPlus p ^
        (if PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₀) = 1 then weightGapFirstEmbedding h w l else weightGapSecondEmbedding h w l) := by
      intro τ l
      have h1 : PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₁) = 1 - PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₀) := by
        rw [eq_sub_iff_add_eq', ← map_add, ← map_add, he.sum, map_one, map_one]
      have h2 : PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₀) * PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₀) = PadicHodge.G.piD τ (PadicHodge.coeffAinfToBdRPlus p _ e₀) := by
        rw [← map_mul, ← map_mul, he.idem]
      simp only [d, map_add, map_mul, map_pow, PadicHodge.G.deRhamProj_xi, h1]
      rcases ArtinAllFieldsProofs.CrystallineAdmissibility.idem01 _ h2 with h3 | h3 <;> simp [h3]
    have key := ArtinAllFieldsProofs.CrystallineAdmissibility.ht_of_lat E _ hH _ ρ hρ hρE (P' * M) hA W₂ d X' hX' hlat _ hd γ
    have hS : OverS0 γ ↔ ∀ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 → γ z = z := by
      refine ⟨fun h1 z hz => h1 z (IntermediateField.subset_adjoin _ _ hz), fun h1 x hx => ?_⟩
      have : K0 p ≤ IntermediateField.fixedField (Subgroup.zpowers γ) :=
        IntermediateField.adjoin_le_iff.2 fun z hz => by
          rintro ⟨g, k, rfl⟩
          exact ArtinAllFieldsProofs.CrystallineAdmissibility.zpow_fix γ z (h1 z hz) k
      exact this hx ⟨γ, Subgroup.mem_zpowers γ⟩
    have e0 := ArtinAllFieldsProofs.CrystallineAdmissibility.embeddingComponent_idempotent E hrE e₀ e₁ he.idem he.sum he.phi he.s0 γ
    have hfun : (fun l => ((if PadicHodge.G.piD (((γ⁻¹ : PadicHodge.Γ p) : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp E.val)
        (PadicHodge.coeffAinfToBdRPlus p _ e₀) = 1 then weightGapFirstEmbedding h w l else weightGapSecondEmbedding h w l : ℕ) : ℤ)) = fun i => wt h w γ i + (h 0 + w) := by
      funext l
      rw [e0]
      by_cases hov : OverS0 γ
      · have h1 := hS.1 hov
        rw [if_pos h1, if_pos rfl, wt]
        have := hle l
        by_cases hl : l.val = 0
        · have : l = 0 := Fin.ext hl
          subst this
          simp [weightGapFirstEmbedding, hov]
        · simp only [weightGapFirstEmbedding, hl, false_and, if_false, sub_zero]
          rw [Int.toNat_of_nonneg (by omega)]
          ring
      · have h1 : ¬ ∀ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 → γ z = z := fun h1 => hov (hS.2 h1)
        rw [if_neg h1, if_neg zero_ne_one, wt]
        have := hle l
        simp [hov, weightGapSecondEmbedding]
        omega
    rw [hfun] at key
    exact key
  ·
    have hev := ArtinAllFieldsProofs.CrystallineAdmissibility.even_of_residueDegreeDvd_of_roots_of_unity_mem 𝒦₁ hrK f hf
    have hl0 : weightGapFirstEmbedding h w 0 = 0 := by simp [weightGapFirstEmbedding]
    exact ArtinAllFieldsProofs.CrystallineAdmissibility.frobeniusMatrix_of_period_relation E _ _ ρ hρ (P' * M) Y' c hA hY e₀ e₁ he.idem he.sum he.phi a (weightGapFirstEmbedding h w)
      (weightGapSecondEmbedding h w) hl0 hn (ArtinAllFieldsProofs.CrystallineAdmissibility.phi_Y E P P' M _ _ hP hPP hM) f hev
theorem nCharpoly : NCharpoly p := by
  intro n h w a _ hh
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hmono : Antitone h := by
    apply Fin.antitone_iff_succ_le.2
    intro i
    have := hh i.castSucc i.succ (by simp)
    omega
  have he : ∀ i : Fin (n + 1), ((weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i : ℕ) : ℤ) =
      2 * (h 0 + w) - 2 * h i - if i.val = 0 then (w : ℤ) else 0 := by
    intro i
    have h1 : h i ≤ h 0 := hmono (Fin.zero_le i)
    unfold weightGapFirstEmbedding weightGapSecondEmbedding
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp; omega
    · simp only [if_neg hi]
      omega
  have key : ∀ i : Fin (n + 1), (∏ j : Fin (n + 1) with j.val ≤ i.val, (p : PadicAlgCl p) ^ (weightGapFirstEmbedding h w j + weightGapSecondEmbedding h w j)) =
      (p : PadicAlgCl p) ^ (2 * (h 0 + w) * (i.val + 1) - ShiftedDoublePartialSum h w (i.val + 1)) := by
    intro i
    rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast]
    congr 1
    rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ => he j, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h0 : (∑ j : Fin (n + 1) with j.val ≤ i.val, if j.val = 0 then (w : ℤ) else 0) = w := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro j _ hj
        rw [if_neg (show ¬ j.val = 0 from fun e => hj (Fin.ext e))]
      · simp
    have hc : (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ i.val).card = i.val + 1 := by
      rw [show (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ i.val) = (Finset.Iic i : Finset (Fin (n + 1))) by
        ext j
        rw [Finset.mem_filter, Finset.mem_Iic]
        exact ⟨fun x => x.2, fun x => ⟨Finset.mem_univ _, x⟩⟩,
        Fin.card_Iic]
    have hs : (Finset.univ.filter fun j : Fin (n + 1) => j.val < i.val + 1) =
        Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ i.val := by ext j; simp
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, ← Finset.mul_sum, ShiftedDoublePartialSum, hs]
    push_cast
    ring
  rw [CompanionMatrixFirstRow, ArtinAllFieldsProofs.CompanionTwistCharpoly.comp_charpoly a _ (fun i => pow_ne_zero _ hp), frobPolyC]
  simp only [key]
theorem lemma3Core_of (h0 : Lemma1 p) (h1 : ExistsEmbeddingIdempotentPair p) (h2 : NPeriods p) (h3 : NDwork p) (h4 : NFrobBasis p)
    (h5 : NPerturb p) (h6 : NAction p) (h7 : ActionRepIsCrystalline p) (h8 : NCharpoly p) : Lemma3Core p := by
  intro n h w _ hn hh
  have hdec : ∀ (j : ℕ) (hj : j < n + 1), 0 < j → h ⟨j, hj⟩ + 2 ≤ h 0 := by
    intro j
    induction j with
    | zero => intro _ h'; omega
    | succ j ih =>
      intro hj _
      have := hh ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact this
      · have := ih (by omega) hj0; omega
  have hm : 1 ≤ mTop h w := by
    have := hdec n (by omega) (by omega)
    rw [mTop]
    show 1 ≤ (h 0 + (w : ℤ) - h (Fin.last n)).toNat
    have e : (Fin.last n) = ⟨n, by omega⟩ := rfl
    rw [e]
    omega
  obtain ⟨c, b₀, hc, hD⟩ := h3 n h w hn hh
  obtain ⟨b, hB⟩ := h4 n h w hn hh b₀
  obtain ⟨C₁, hL⟩ := h0 (n + 1) (mTop h w) hm (b + 3 * mTop h w)
  obtain ⟨κ, m₀, k, hP⟩ := h5 n h w hn hh c b₀ C₁ hc
  refine ⟨κ, m₀, fun 𝒦₁ hfd hK0 hap E a hE ha => ?_⟩
  obtain ⟨u', hu', r, d, hap⟩ := hap
  have := hE.1
  obtain ⟨ao, hao⟩ : ∃ ao : Fin (n + 1) → PadicHodge.OE E, ∀ i, (ao i : PadicAlgCl p) = a i :=
    ⟨fun i => ⟨a i, ha.1 i⟩, fun _ => rfl⟩
  obtain rfl : a = fun i => (ao i : PadicAlgCl p) := funext fun i => (hao i).symm
  have hCo := PadicHodge.integers_isCoefficientRing E
  have hR := PadicHodge.drs (p := p) (PadicHodge.OE E) hCo
  obtain ⟨ι, hI, hι⟩ := hR.iota
  obtain ⟨e₀, e₁, he⟩ := h1 E hE
  obtain ⟨Z, Y, hZ, hZY⟩ := h2 n h w hn hh E ao e₀ e₁ hE ha he
  obtain ⟨Xm, hX1, hX2, hX3, hX4⟩ := hD E ao e₀ e₁ hE ha he
  obtain ⟨hPphi, ⟨P', hP'P, hbP, hbP'⟩, W, hW⟩ := hB E ao e₀ e₁ Z Y Xm hE ha he hZ hZY hX2 hX3 hX4
  obtain ⟨P, hPdef⟩ : ∃ P, P = (Z.map (PadicHodge.mφ p (PadicHodge.OE E)).R).map (PadicHodge.rB p _) * Xm.val := ⟨_, rfl⟩
  rw [← hPdef] at hPphi hP'P hbP hW
  obtain ⟨X', hX'⟩ : ∃ X' : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
      X' = (XnT E e₀ e₁ h w ao k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u'))) := ⟨_, rfl⟩
  have hη : ∀ i j, PadicHodge.IsSmallInDeRham p _ (3 * mTop h w) C₁ ((Xm⁻¹.val.map ι * X' - 1) i j) :=
    hX' ▸ hP u' r d hap E ao e₀ e₁ Xm ι hE ha he hι hX1 hX4
  have hPP : P'.map ι * P.map ι =
      PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) := by
    rw [← Matrix.map_mul, hP'P, ← hι]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  obtain ⟨Xl, hXl, -, ⟨W₁, hW₁⟩, -⟩ := hL E hE.1 (P.map ι) (P'.map ι) (Xm⁻¹.val.map ι * X' - 1) hPP
    (fun i j => ArtinAllFieldsProofs.FrobeniusIterateEval.iota_bound ι hι hR _ _ _ (hbP i j))
    (fun i j => ArtinAllFieldsProofs.FrobeniusIterateEval.iota_bound ι hι hR _ _ _ (hbP' i j)) hη
  rw [add_sub_cancel, ← hι] at hW₁
  obtain ⟨ρ, hρ, hρE, hact⟩ := h6 n h w k 𝒦₁ u' hn hh hfd hK0 hu' E ao e₀ e₁ P P' Xl Xm W W₁ ι hE ha he hι
    hPphi hP'P hW hXl (by rw [← hι, ← hX']; exact hW₁)
  have hfix : ∀ g ∈ 𝒦₁.fixingSubgroup, X'.map (PadicHodge.gD _ g) = X' := by
    intro g hg
    have hgK := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg
    obtain ⟨z, hz⟩ := ArtinAllFieldsProofs.FrobeniusIterateEval.exists_prim (p := p)
    have hzK : z ∈ K0 p := IntermediateField.subset_adjoin _ _ hz.pow_eq_one
    have hzn : ‖z‖ ≤ 1 := by
      have hq := ArtinAllFieldsProofs.FrobeniusIterateEval.one_lt_sq (p := p)
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (show p ^ 2 - 1 ≠ 0 by omega)).1
        (by rw [← norm_pow, hz.pow_eq_one, norm_one])).le
    have f0 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀ :=
      ArtinAllFieldsProofs.FrobeniusIterateEval.idem_fixed E g ⟨z, hE.2.1 hzK, hzn⟩ hz (hgK z (hK0 hzK)) e₀ e₁ he.idem he.sum he.phi
        (fun ζ => he.s0 _ ζ hz.pow_eq_one)
    have f1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁ := by
      rw [← he.phi, PadicHodge.σR_φR, f0]
    have fa : ∀ i, (PadicHodge.mσ (PadicHodge.OE E) g).R (PadicHodge.aR p _ (ao i)) = PadicHodge.aR p _ (ao i) := fun i =>
      (PadicHodge.Mor.morphism_map_coeff _ _).trans rfl
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (PadicHodge.mσ (PadicHodge.OE E) g).B := ⟨_, rfl⟩
    have g0 : σ (PadicHodge.rB p _ e₀) = PadicHodge.rB p _ e₀ := by rw [hσ, PadicHodge.Mor.morphism_map_toBmax, f0]
    have g1 : σ (PadicHodge.rB p _ e₁) = PadicHodge.rB p _ e₁ := by rw [hσ, PadicHodge.Mor.morphism_map_toBmax, f1]
    have ga : ∀ i, σ (PadicHodge.rB p _ (PadicHodge.aR p _ (ao i))) = PadicHodge.rB p _ (PadicHodge.aR p _ (ao i)) := fun i => by
      rw [hσ, PadicHodge.Mor.morphism_map_toBmax, fa]
    have companionDiagonalMatrix_eq_add_smul : ∀ {T : Type} [CommRing T] (s : T →+* T) (x y v : T) (b : Fin (n + 1) → T) (l l' : Fin (n + 1) → ℕ),
        s x = x → s y = y → s v = v → (∀ i, s (b i) = b i) → (MixedCompanionMatrix x y v b l l').map s = MixedCompanionMatrix x y v b l l' := by
      intro T _ s x y v b l l' hx hy hv hb
      unfold MixedCompanionMatrix DiagonalPowerCombination
      rw [Matrix.map_mul]
      congr 1
      · ext i j
        simp only [CompanionMatrixFirstRow, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          smul_eq_mul, map_add, map_mul, hx, hy, apply_ite s, map_zero, map_one, hb]
      · ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul, map_add, map_mul, hx, hy, apply_ite s, map_zero, map_pow, hv]
    have hAB : (IdempotentGluedFrobeniusMatrix E e₀ e₁ h w ao).map σ = IdempotentGluedFrobeniusMatrix E e₀ e₁ h w ao :=
      companionDiagonalMatrix_eq_add_smul σ _ _ _ _ _ _ g1 g0 (map_natCast σ p) ga
    have hphi : ∀ (j : ℕ) (q : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X]), (frobeniusPowPolynomial E j q).map σ = frobeniusPowPolynomial E j (q.map σ) := by
      intro j q
      rw [frobeniusPowPolynomial, frobeniusPowPolynomial, Polynomial.map_expand, Polynomial.map_map, Polynomial.map_map]
      congr 2
      exact RingHom.ext fun y => hσ ▸ ArtinAllFieldsProofs.FrobeniusIterateEval.galois_frobenius_pow_comm g j y
    obtain ⟨F, hF⟩ : ∃ F, F = Polynomial.mapRingHom σ := ⟨_, rfl⟩
    have hT : (XnT E e₀ e₁ h w ao k).map F = XnT E e₀ e₁ h w ao k := by
      rw [XnT, Matrix.map_mul]
      congr 1
      · refine ArtinAllFieldsProofs.FrobeniusIterateEval.list_prod_fixed F _ k fun j => ?_
        rw [Matrix.map_map]
        ext1 i l
        rw [Matrix.map_apply, Matrix.map_apply, Function.comp_apply, hF, Polynomial.coe_mapRingHom, hphi]
        congr 1
        refine congrFun (congrFun (companionDiagonalMatrix_eq_add_smul (Polynomial.mapRingHom σ) _ _ _ _ _ _ ?_ ?_ ?_ ?_) i) l <;>
          simp [g0, g1, ga]
      · rw [Matrix.map_map]
        ext1 i l
        rw [Matrix.map_apply, Matrix.map_apply, Function.comp_apply, hF, Polynomial.coe_mapRingHom, Polynomial.map_C]
        congr 1
        refine congrFun (congrFun (ArtinAllFieldsProofs.FrobeniusIterateEval.inv_fixed σ _ (ArtinAllFieldsProofs.FrobeniusIterateEval.list_prod_fixed σ _ k fun j => ?_)) i) l
        ext1 a b
        rw [Matrix.map_apply, Matrix.map_apply, hσ, ArtinAllFieldsProofs.FrobeniusIterateEval.galois_frobenius_pow_comm, ← hσ]
        exact congrArg _ (congrFun (congrFun hAB a) b)
    rw [hX']
    ext1 i l
    rw [Matrix.map_apply, Matrix.map_apply]
    refine ArtinAllFieldsProofs.FrobeniusIterateEval.gD_eval_fixed_polynomial ι hι hR g u' (hgK u' hu') _ ?_
    have := congrFun (congrFun hT i) l
    rw [Matrix.map_apply, hF, Polynomial.coe_mapRingHom, hσ] at this
    exact this
  obtain ⟨M, hM⟩ : ∃ M, M = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl := ⟨_, rfl⟩
  have hMphi : M.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • M := by
    rw [hM, Matrix.map_add _ (map_add _), hXl, smul_add]
    congr 1
    have ht := (PadicHodge.max (p := p) (PadicHodge.OE E) hCo).t_phi
    ext i j
    by_cases hij : i = j <;> simp [hij, ht, mul_pow]
  rw [← hι, Matrix.map_mul] at hW
  have hW₂ : DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) * X' * P'.map ι * M.map ι =
      PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • (W⁻¹ * W₁).val := by
    rw [Units.val_mul, ← Matrix.mul_smul, ← hι, ← hW₁, hM, ← Matrix.mul_assoc (P.map ι), hW]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨hcr, hFm⟩ := h7 n h w 𝒦₁ hn hh hfd hK0 E ao e₀ e₁ P P' M X' (W⁻¹ * W₁) ρ hE ha he hPphi hP'P hMphi hfix
    (by rw [← hι]; rw [← hι] at hW₂; exact hW₂) hρ hρE (hM ▸ hact)
  refine ⟨ρ, hρE, hcr, _, fun i j => ?_, h8 n h w _ hn hh, hFm⟩
  rw [Matrix.mul_diagonal]
  refine mul_mem ?_ (pow_mem (natCast_mem E p) _)
  rw [CompanionMatrixFirstRow, Matrix.of_apply]
  split_ifs
  exacts [(ha.1 j).1, one_mem _, zero_mem _]

example : OverS0 (1 : PadicHodge.Γ p) := fun _ _ => rfl
theorem lemma3Core : Lemma3Core p :=
  lemma3Core_of lemma1 nIdem nPeriods nDwork nFrobBasis nPerturb nAction nCrys nCharpoly

theorem lemma3 : Lemma3 p := lemma3_of lemma3Core twistStep unbrokenOfPoly

end ThetaMeasures.CrystallinePath
