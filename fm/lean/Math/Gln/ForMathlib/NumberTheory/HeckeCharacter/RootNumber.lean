import Gln.ForMathlib.NumberTheory.HeckeCharacter.FinitePart
import Gln.ForMathlib.NumberTheory.HeckeCharacter.InfinityType
import Gln.ForMathlib.NumberTheory.NumberField.InverseDifferent

noncomputable section
namespace HeckeCharacter
open NumberField Complex AlgebraicNumberTheory
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)}

def IsGaussSumData (m : Ideal (𝓞 K)) (β : K) (c : Ideal (𝓞 K)) : Prop :=
  c ≠ ⊥ ∧ IsCoprime c m ∧ FractionalIdeal.spanSingleton (𝓞 K)⁰ β *
    ((m * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (c : FractionalIdeal (𝓞 K)⁰ K)

def heckeGaussSum (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (β : K) : ℂ :=
  ∑ᶠ x : 𝓞 K ⧸ m, finitePart m T.eval ψ x.out * traceChar β x.out

def heckeRootNumber (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (β : K) (c : Ideal (𝓞 K)) : ℂ :=
  (-I) ^ (∑ w : InfinitePlace K, T.degree w) * heckeGaussSum m T ψ β * ψ c / (T.eval β * (√(Ideal.absNorm m : ℝ) : ℝ))

theorem exists_isGaussSumData (m n : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hn : n ≠ ⊥) :
    ∃ β c, IsGaussSumData m β c ∧ IsCoprime c n := by
  set I := m * differentIdeal ℤ (𝓞 K) with hIdef
  have hI : I ≠ ⊥ := mul_ne_zero hm differentIdeal_ne_bot
  have hmn : m * n ≠ ⊥ := mul_ne_zero hm hn
  obtain ⟨a, J, ha, eA, -⟩ := exists_span_eq_mul_isCoprime hI hmn
  have hJ : J ≠ ⊥ := by rintro rfl; simp [ha] at eA
  obtain ⟨b, c, hb, eB, hc⟩ := exists_span_eq_mul_isCoprime hJ hmn
  have hc0 : c ≠ ⊥ := by rintro rfl; simp [hb] at eB
  refine ⟨(b : K) / (a : K), c, ⟨hc0, hc.of_mul_right_left, ?_⟩, hc.of_mul_right_right⟩
  have e : Ideal.span {b} * I = Ideal.span {a} * c := by rw [eA, eB]; ac_rfl
  have e' : (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K)) * (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * (c : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := congrArg (fun M : Ideal (𝓞 K) => (M : FractionalIdeal (𝓞 K)⁰ K)) e
    simpa [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] using h
  have hs : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((b : K) / a) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)⁻¹ * FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) := by
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, div_eq_inv_mul]
  rw [← hIdef, hs, mul_assoc, e', ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    inv_mul_cancel₀ (RingOfIntegers.coe_ne_zero_iff.2 ha), FractionalIdeal.spanSingleton_one, one_mul]

theorem IsGaussSumData.ne_zero {β : K} {c : Ideal (𝓞 K)} (h : IsGaussSumData m β c) : β ≠ 0 := by
  rintro rfl
  have := h.2.2
  rw [FractionalIdeal.spanSingleton_zero, zero_mul, eq_comm, FractionalIdeal.coeIdeal_eq_zero] at this
  exact h.1 this

theorem IsGaussSumData.spanSingleton_mul_eq {β : K} {c : Ideal (𝓞 K)} (h : IsGaussSumData m β c) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ β * (m : FractionalIdeal (𝓞 K)⁰ K) =
      (c : FractionalIdeal (𝓞 K)⁰ K) * inverseDifferent K := by
  rw [← h.2.2, FractionalIdeal.coeIdeal_mul]
  conv_lhs => rw [← mul_one (FractionalIdeal.spanSingleton (𝓞 K)⁰ β * _), ← inverseDifferent_mul_differentIdeal (K := K)]
  ring

theorem IsGaussSumData.mulMemInverseDifferent {β : K} {c : Ideal (𝓞 K)} (h : IsGaussSumData m β c) : MulMemInverseDifferent m β := by
  intro z hz
  have h1 : β * (z : K) ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ β * (m : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ β)
      (FractionalIdeal.mem_coeIdeal_of_mem _ hz)
  rw [IsGaussSumData.spanSingleton_mul_eq h] at h1
  rw [mul_comm]
  have h2 : (c : FractionalIdeal (𝓞 K)⁰ K) * inverseDifferent K ≤ 1 * inverseDifferent K :=
    mul_le_mul_left FractionalIdeal.coeIdeal_le_one _
  rw [one_mul] at h2
  exact h2 h1

theorem IsGaussSumData.mem_of_mul_mem_inverseDifferent {β : K} {c : Ideal (𝓞 K)} (h : IsGaussSumData m β c) (a : 𝓞 K) (ha : (a : K) * β ∈ inverseDifferent K) :
    a ∈ m := by
  have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((a : K) * β) ≤ inverseDifferent K :=
    FractionalIdeal.spanSingleton_le_iff_mem.2 ha
  have h2 := mul_le_mul_left h1
    ((m * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
  have e : inverseDifferent K * ((m * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      (m : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul, mul_left_comm, inverseDifferent_mul_differentIdeal, mul_one]
  rw [e, ← FractionalIdeal.spanSingleton_mul_spanSingleton, mul_assoc, h.2.2,
    ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_le_coeIdeal] at h2
  have h3 : Ideal.span {a} ≤ m := by
    calc Ideal.span {a} = Ideal.span {a} * (c ⊔ m) := by
          rw [Ideal.isCoprime_iff_sup_eq.1 h.2.1, Ideal.mul_top]
      _ ≤ m := by rw [Ideal.mul_sup]; exact sup_le h2 Ideal.mul_le_right
  exact (Ideal.span_singleton_le_iff_mem m).1 h3

theorem absNorm_mul_differentIdeal (m : Ideal (𝓞 K)) : Ideal.absNorm (m * differentIdeal ℤ (𝓞 K)) = level m := by
  rw [map_mul, absNorm_differentIdeal K, level, mul_comm]

end HeckeCharacter
