import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part47
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E] {Q : Type} {W : Q → ValuationSubring E} {s δ : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
def functionPolesBoundedBy (W : Q → ValuationSubring E) (s : Q → E) (f : E) (e : Q → ℤ) : Prop := ∀ q, f * s q ^ e q ∈ W q
def formPolesBoundedBy (W : Q → ValuationSubring E) (s δ : Q → E) (ω : E) (e : Q → ℤ) : Prop := ∀ q, ω / δ q * s q ^ e q ∈ W q
variable (hL : ∀ q, p2L (W q) (s q) (r q))
include hL
theorem functionPolesBoundedBy_mono {f : E} {e e' : Q → ℤ} (l : e ≤ e') (h : functionPolesBoundedBy W s f e) : functionPolesBoundedBy W s f e' := fun q => mul_zpow_mem_of_le (hL q) (h q) (l q)
theorem formPolesBoundedBy_mono {ω : E} {e e' : Q → ℤ} (l : e ≤ e') (h : formPolesBoundedBy W s δ ω e) : formPolesBoundedBy W s δ ω e' := fun q => mul_zpow_mem_of_le (hL q) (h q) (l q)
theorem functionPolesBoundedBy_mul {f f' : E} {e e' : Q → ℤ} (h : functionPolesBoundedBy W s f e) (h' : functionPolesBoundedBy W s f' e') : functionPolesBoundedBy W s (f * f') (e + e') := fun q => by
  rw [Pi.add_apply, zpow_add₀ (hL q).ne, mul_mul_mul_comm]; exact mul_mem (h q) (h' q)
theorem formPolesBoundedBy_mul {f ω : E} {e e' : Q → ℤ} (h : functionPolesBoundedBy W s f e) (h' : formPolesBoundedBy W s δ ω e') : formPolesBoundedBy W s δ (f * ω) (e + e') := fun q => by
  rw [Pi.add_apply, zpow_add₀ (hL q).ne, mul_div_assoc, mul_mul_mul_comm]; exact mul_mem (h q) (h' q)
theorem functionPolesBoundedBy_sub_smul {f f' : E} {e : Q → ℤ} (c : k) (h : functionPolesBoundedBy W s f e) (h' : functionPolesBoundedBy W s f' e) : functionPolesBoundedBy W s (f' - c • f) e := fun q => by
  rw [sub_mul, smul_mul_assoc]; exact sub_mem (h' q) ((hL q).sm c (h q))
theorem functionPolesBoundedBy_algebraMap (c : k) : functionPolesBoundedBy W s (algebraMap k E c) 0 := fun q => by simpa using (hL q).c c
theorem functionPolesBoundedBy_sub_single_of_notMem {f : E} {e : Q → ℤ} (y : Q) (h : functionPolesBoundedBy W s f e) (n : (f * s y ^ e y)⁻¹ ∉ W y) : functionPolesBoundedBy W s f (e - Pi.single y 1) := fun q => by
  by_cases c : q = y
  · subst c
    have := (hL q).u _ n
    rw [mul_inv, inv_inv] at this
    rwa [Pi.sub_apply, Pi.single_eq_same, zpow_sub_one₀ (hL q).ne, ← mul_assoc]
  · simpa [Pi.single_eq_of_ne c] using h q
theorem exists_functionPolesBoundedBy_sub_smul_sub_single {f f' : E} {e : Q → ℤ} (y : Q) (f0 : f ≠ 0) (h : functionPolesBoundedBy W s f e) (h' : functionPolesBoundedBy W s f' e) (u : (f * s y ^ e y)⁻¹ ∈ W y) : ∃ c : k, functionPolesBoundedBy W s (f' - c • f) (e - Pi.single y 1) := by
  obtain ⟨c, hc⟩ := (hL y).ev _ (mul_mem (h' y) u)
  refine ⟨c, fun q => ?_⟩
  by_cases o : q = y
  · subst o
    have a0 : f * s q ^ e q ≠ 0 := mul_ne_zero f0 (zpow_ne_zero _ (hL q).ne)
    have t := mul_mem (h q) hc
    rw [Pi.sub_apply, Pi.single_eq_same, zpow_sub_one₀ (hL q).ne]
    convert t using 1
    have i := mul_inv_cancel₀ a0
    generalize s q ^ e q = S at *
    rw [Algebra.smul_def]
    linear_combination (-(f' * S * (s q)⁻¹)) * i
  · simpa [Pi.single_eq_of_ne o] using functionPolesBoundedBy_sub_smul hL c h h' q
variable (RS : ∀ y, ∀ u ∈ K, (∀ z ≠ y, u / δ z ∈ W z) → r y (u / δ y) = 0)
include RS
theorem formPolesBoundedBy_zero_of_single {u : E} (uK : u ∈ K) {y : Q} (h : formPolesBoundedBy W s δ u (Pi.single y 1)) : formPolesBoundedBy W s δ u 0 := fun q => by
  by_cases c : q = y
  · subst c
    have a := h q
    rw [Pi.single_eq_same, zpow_one] at a
    have := (hL q).step a
    rw [RS q u uK fun z n => by simpa [Pi.single_eq_of_ne n] using h z, zero_smul, sub_zero] at this
    simpa using this
  · simpa [Pi.single_eq_of_ne c] using h q
variable (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c) (bp : ∀ q, ∃ m ∈ K, formPolesBoundedBy W s δ m 0 ∧ (W q).valuation (m / δ q) = 1)
include hc bp
theorem eq_const_of_functionPolesBoundedBy_single {f : E} (fK : f ∈ K) {y : Q} (h : functionPolesBoundedBy W s f (Pi.single y 1)) : ∃ c, f = algebraMap k E c := by
  obtain ⟨m, mK, mr, mu⟩ := bp y
  have t := formPolesBoundedBy_zero_of_single hL RS (mul_mem fK mK) (y := y) (by simpa using formPolesBoundedBy_mul hL h mr)
  refine hc f fK fun q => ?_
  by_cases c : q = y
  · subst c
    have u0 : m / δ q ≠ 0 := fun o => by simp [o] at mu
    have := mul_mem (t q) ((valuation_eq_one_iff_mem_and_inv_mem₇ u0).1 mu).2
    rwa [Pi.zero_apply, zpow_zero, mul_one, mul_div_assoc, mul_assoc, mul_inv_cancel₀ u0, mul_one] at this
  · simpa [Pi.single_eq_of_ne c] using h q
end ProPGrothendieck.CurveTowers.W
