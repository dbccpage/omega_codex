import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
theorem norm_ringHom_eq_one_of_isOfFinOrder (ι : ℂ_[p] →+* ℂ) {u : ℂ_[p]} (f : IsOfFinOrder u) : ‖ι u‖ = 1 := by
  obtain ⟨m, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  have : ‖ι u‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, e, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').1 this
theorem norm_padicComplex_eq_one_of_isOfFinOrder {u : ℂ_[p]} (f : IsOfFinOrder u) : ‖u‖ = 1 := by
  obtain ⟨m, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  have : ‖u‖ ^ m = 1 := by rw [← norm_pow, e, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').1 this
theorem saturated_of_pow_smul {B : Submodule ℤ_[p] (Fin h → ℤ_[p])} (s : IsPSaturated B) : ∀ (m : ℕ) {a : Fin h → ℤ_[p]}, (p : ℤ_[p]) ^ m • a ∈ B → a ∈ B
  | 0, a, k => by simpa using k
  | m + 1, a, k => saturated_of_pow_smul s m (s _ (by rwa [← mul_smul, ← pow_succ']))
theorem exists_not_mem_span_singleton_of_two_le (h2 : 2 ≤ h) (a : Fin h → ℤ_[p]) : ∃ s, s ∉ ℤ_[p] ∙ a := by
  by_contra al
  have all : ∀ s, s ∈ ℤ_[p] ∙ a := fun s => by_contra fun n => al ⟨s, n⟩
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 (all (Pi.single ⟨0, by omega⟩ 1))
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (all (Pi.single ⟨1, by omega⟩ 1))
  have a0 : x * a ⟨0, by omega⟩ = 1 := by simpa using congrFun hx ⟨0, by omega⟩
  have a1 : x * a ⟨1, by omega⟩ = 0 := (congrFun hx ⟨1, by omega⟩).trans (Pi.single_eq_of_ne (fun e => absurd (congrArg Fin.val e) (by norm_num)) _)
  have b1 : y * a ⟨1, by omega⟩ = 1 := by simpa using congrFun hy ⟨1, by omega⟩
  rcases mul_eq_zero.1 a1 with z | z
  · rw [z, zero_mul] at a0; exact zero_ne_one a0
  · rw [z, mul_zero] at b1; exact zero_ne_one b1
variable {lg : ℂ_[p] → ℂ_[p]} (L : MeasureValuedCocycles.IsPadicLogOnNormOne lg)
include L
theorem lg_one₃ : lg 1 = 0 := by
  have := L.1 1 1 norm_one norm_one
  rw [mul_one] at this
  simpa using this
theorem lg_pow_of_norm_eq_one {u : ℂ_[p]} (n1 : ‖u‖ = 1) : ∀ m : ℕ, lg (u ^ m) = m * lg u
  | 0 => by rw [pow_zero, lg_one₃ L]; simp
  | m + 1 => by rw [pow_succ, L.1 _ _ (by rw [norm_pow, n1, one_pow]) n1, lg_pow_of_norm_eq_one n1 m]; push_cast; ring
theorem lg_inv_of_norm_eq_one {u : ℂ_[p]} (n1 : ‖u‖ = 1) : lg u⁻¹ = -lg u := by
  have := L.1 u u⁻¹ n1 (by rw [norm_inv, n1, inv_one])
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)), lg_one₃ L] at this
  exact eq_neg_of_add_eq_zero_right this.symm
theorem lg_prod_of_norm_eq_one {I : Type} (s : Finset I) (u : I → ℂ_[p]) (n1 : ∀ i ∈ s, ‖u i‖ = 1) : lg (∏ i ∈ s, u i) = ∑ i ∈ s, lg (u i) ∧ ‖∏ i ∈ s, u i‖ = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lg_one₃ L
  | insert a s na ih =>
    obtain ⟨i1, i2⟩ := ih fun i m => n1 i (Finset.mem_insert_of_mem m)
    have na1 := n1 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert na, Finset.sum_insert na, L.1 _ _ na1 i2, i1, norm_mul, na1, i2, one_mul]
    exact ⟨rfl, rfl⟩
end ProPGrothendieck.CharacterVariety
