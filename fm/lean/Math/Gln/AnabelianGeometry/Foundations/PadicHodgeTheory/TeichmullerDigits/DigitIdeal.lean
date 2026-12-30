import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.WeightedDigitBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoD
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem initialDigitsBoundedBy_mono {i i' : ℕ} {la : ℝ} {x : D.A} (h : InitialDigitsBoundedBy D te i la x) (hi : i' ≤ i) :
    InitialDigitsBoundedBy D te i' la x := fun j hj => h j (hj.trans hi)

theorem initialDigitsBoundedBy_mul (hB : D.IsTeichmullerThetaPair te θ) : ∀ (i : ℕ) (la mu : ℝ) (x y : D.A),
    InitialDigitsBoundedBy D te i la x → InitialDigitsBoundedBy D te i mu y → InitialDigitsBoundedBy D te i (la * mu) (x * y) := by
  intro i
  induction i with
  | zero =>
    intro la mu x y hx hy j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [weightedDigitNorm_zero_mul]
    exact mul_le_mul (hx 0 le_rfl) (hy 0 le_rfl) (weightedDigitNorm_nonneg D te 0 y) ((weightedDigitNorm_nonneg D te 0 x).trans (hx 0 le_rfl))
  | succ i ih =>
    intro la mu x y hx hy
    have hla : 0 ≤ la := (weightedDigitNorm_nonneg D te 0 x).trans (hx 0 (Nat.zero_le _))
    have hmu : 0 ≤ mu := (weightedDigitNorm_nonneg D te 0 y).trans (hy 0 (Nat.zero_le _))
    have hw0 := norm_uniformiser_pos D
    have e : x * y = te (D.pr x) * y + IntegralUniformiser D * (FirstDigitRemainder D te x * y) := by
      conv_lhs => rw [eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB x]
      ring
    rw [e]
    apply initialDigitsBoundedBy_add D te hB
    · intro j _
      rw [weightedDigitNorm_teichmuller_mul D te hB, ← weightedDigitNorm_index_zero]
      exact mul_le_mul (hx 0 (Nat.zero_le _)) (hy j (by omega)) (weightedDigitNorm_nonneg D te j y) hla
    · have h2 := ih _ _ _ _ (initialDigitsBoundedBy_firstDigitRemainder D te hx) (initialDigitsBoundedBy_mono D te hy (Nat.le_succ i))
      intro j hj
      rcases j with _ | j
      · rw [weightedDigitNorm_zero_uniformiser_mul]; exact mul_nonneg hla hmu
      · rw [weightedDigitNorm_succ_uniformiser_mul D te hB]
        calc ‖(ϖ : ℂ_[l])‖ * WeightedDigitNorm D te j (FirstDigitRemainder D te x * y)
            ≤ ‖(ϖ : ℂ_[l])‖ * (la / ‖(ϖ : ℂ_[l])‖ * mu) := by gcongr; exact h2 j (by omega)
          _ = la * mu := by field_simp

theorem initialDigitsBoundedBy_neg (hB : D.IsTeichmullerThetaPair te θ) {i : ℕ} {la : ℝ} {x : D.A} (h : InitialDigitsBoundedBy D te i la x) :
    InitialDigitsBoundedBy D te i la (-x) := by
  have h1 : InitialDigitsBoundedBy D te i 1 (-1) := fun j _ => weightedDigitNorm_le_one D te j _
  have := initialDigitsBoundedBy_mul D te hB i 1 la (-1) x h1 h
  rwa [one_mul, neg_one_mul] at this

def SmallDigitIdeal (hB : D.IsTeichmullerThetaPair te θ) (N : ℕ) : Ideal D.A where
  carrier := {x | ∀ j, WeightedDigitNorm D te j x ≤ ‖(ϖ : ℂ_[l])‖ ^ N}
  add_mem' := by
    intro x y hx hy j
    exact initialDigitsBoundedBy_add D te hB j _ x y (fun j' _ => hx j') (fun j' _ => hy j') j le_rfl
  zero_mem' := by
    intro j
    rw [weightedDigitNorm_zero D te hB]; positivity
  smul_mem' := by
    intro c x hx j
    have := initialDigitsBoundedBy_mul D te hB j 1 _ c x (fun j' _ => weightedDigitNorm_le_one D te j' c) (fun j' _ => hx j') j le_rfl
    rw [one_mul] at this
    exact this

theorem mem_smallDigitIdeal_iff (hB : D.IsTeichmullerThetaPair te θ) (N : ℕ) (x : D.A) :
    x ∈ SmallDigitIdeal D te hB N ↔ ∀ j, WeightedDigitNorm D te j x ≤ ‖(ϖ : ℂ_[l])‖ ^ N := Iff.rfl
end P1LoD
end PadicSections.G.LocalCurveModels
