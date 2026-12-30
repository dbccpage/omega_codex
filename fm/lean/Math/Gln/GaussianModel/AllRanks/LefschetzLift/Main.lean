import Gln.GaussianModel.AllRanks.Complexes.LiftableClasses
import Gln.GaussianModel.AllRanks.LefschetzLift.ThickSheaf
import Gln.GaussianModel.AllRanks.Transport.Main

namespace Grand
open GaussianFoundations.Laurent Lift
open Chow (ch fibre)

theorem Lift.Liftable.nonneg {U R : Type} [AddCommGroup U] [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {𝒜 : ToricAlg U} {s : ℕ} {τ : Fin s → U} {ξ}
    (h : Liftable 𝒜 τ ξ) (S : 𝒜.Sheaf R) (zero : ∀ z, S.chi (z * ∏ i, fibre (τ i)) = 0) : 0 ≤ S.chi ξ := by
  obtain ⟨H, b, p, hH, -, real⟩ := h
  obtain ⟨γ, lim⟩ := exists_tendsto_aeval τ S.chi hH p
  replace lim := (lim 0 .zero).add_const (S.chi ξ)
  simp only [Chow.chernCharacter_zero, one_mul, mul_comm _ γ, zero, zero_add] at lim
  refine ge_of_tendsto lim ((Filter.eventually_gt_atTop 0).mono fun Λ pos => ?_)
  have := ENNReal.toReal_nonneg.trans_eq (((real Λ pos).nonempty fun _ : Unit => S).some.len ())
  rw [map_add, map_smul, smul_eq_mul, Fintype.card_fin] at this
  rw [div_add' _ _ _ (by positivity), mul_comm]; exact div_nonneg this (by positivity)

namespace Variety
variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) (V : Blocks)

theorem exists_sheaf {P} (p : IsPolytope P) : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : RamanujanBound.BigLength R) (S : (V.alg X.alg).Sheaf R),
    ∃ c > 0, ∀ z, S.chi z = c * V.chi X.numbers.num (ch (V.start 0 + P) * z) := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨N, e⟩ := exists_source m V
  obtain ⟨W, φ, -⟩ := exists_values m.K'
  exact ⟨W.R, _, inferInstance, _, N.sheaf ⟨W.V, φ, W.fin⟩ p, _, W.pos, by simp [e, Chow.chernCharacter_add (toric_start (V := V)) p.toric, mul_assoc]⟩

theorem chi_null {ζ} (h : ζ ∈ (V.alg X.alg).null) : V.chi X.numbers.num ζ = 0 := by
  obtain ⟨R, _, _, _, S, c, pos, e⟩ := X.exists_sheaf V .zero
  simpa [e, pos.ne', ← mul_assoc]
    using S.chi_null (Ideal.mul_mem_left _ (ch (-V.start 0)) h)

theorem lefschetz [RamanujanBound.IsHard (lin K)] : (V.alg X.alg).Lefschetz (V.chi X.numbers.num) := by
  intro s τ ϖ D D' φ q d d' sum null on
  let σ : Fin (s + 1) → _ := Fin.cons ϖ τ
  have rest : ∏ j ∈ {0}ᶜ, Sign.fibre (σ j) = ∏ j, Sign.fibre (τ j) := by simp [← Fin.image_succ_univ, Finset.prod_image (Fin.succ_injective _).injOn, σ]
  have all : ∏ j, fibre (σ j) = (∏ j, Sign.fibre (τ j)) * Sign.fibre ϖ := (Fin.prod_univ_succ _).trans (mul_comm ..)
  obtain ⟨ξ, e⟩ : ∃ ξ, (∏ j, Sign.fibre (τ j)) * (Chow.of D * q) = ξ := ⟨_, rfl⟩
  have lift := liftable _ σ 0 d d' sum (rest ▸ on)
  have lift' := liftable (V.alg X.alg) (q := -q) σ 0 d d' sum (by simpa [rest] using on)
  simp only [rest, mul_neg, e] at lift lift'
  rw [← mul_assoc, ← all] at null
  rw [← mul_assoc, e, mul_comm]
  by_cases! empty : ∀ z, V.chi X.numbers.num (z * ∏ i, fibre (σ i)) = 0
  · refine congr($(Chow.chernCharacter_ext (χ := V.chi X.numbers.num ∘ₗ .mulRight ℝ ξ) (χ' := 0) (toric_start (V := V)) fun P p => ?_) φ)
    obtain ⟨R, _, _, _, S, c, pos, k⟩ := X.exists_sheaf V p
    have zero (z : Chow _) : S.chi (z * ∏ i, fibre (σ i)) = 0 := by rw [k, ← mul_assoc, empty, mul_zero]
    simpa [k, pos.ne'] using (lift.nonneg S zero).antisymm' (by simpa using lift'.nonneg S zero)
  obtain ⟨z, ne⟩ := empty
  have level (i : Fin (s + 1)) : fibre (σ i) * ξ = 0 := by
    cases i using Fin.cases with
    | zero =>
      have := Chow.of_mul_congr (D := Sign.poles ϖ) (D' := fun G => G ϖ) (H := D) (sum ▸ d.1.add d'.1) (by fun_prop) fun G n =>
        max_eq_left (not_lt.1 fun l => n (le_antisymm ((le_add_of_nonneg_right (d'.2 G)).trans ((congrFun sum G).trans_le (max_le l.le le_rfl))) (d.2 G)))
      rw [← e, mul_left_comm, ← mul_assoc (fibre _), show fibre (σ 0) * _ = _ from this]; simp
    | succ i =>
      obtain ⟨t, k⟩ := Finset.dvd_prod_of_mem (Sign.fibre <| τ ·) (Finset.mem_univ i)
      simp [← e, k, ← mul_assoc, show fibre (σ i.succ) * Sign.fibre (τ i) = 0 from (sq _).symm.trans (Chow.of_posPart_sq _)]
  obtain ⟨a, γ, n, ⟨T⟩⟩ := lift.thick X V (by simp [← e]) level s.succ_ne_zero ne
  have := T.chi_eq_zero (ζ := ch (-V.start 0) * φ) (mul_left_comm (ch _) _ φ ▸ Ideal.mul_mem_left _ _ null)
  have k := X.chi_null V (Ideal.mul_mem_right γ _ (mul_comm _ φ ▸ null))
  simpa [n, mul_add, ← mul_assoc, k] using this

end Variety
end Grand
