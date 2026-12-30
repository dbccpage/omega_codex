import Gln.GaussianModel.AllRanks.Growth.LatticeShape
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.IntegralJets
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.Heights.Size

noncomputable section

namespace Grand.Growth
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Reduction RankTwoForms.Planes Filter Topology 𝔸 Matrix Far Finset Real Function NumberField
open Maass
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {α : Fin n → 𝓞 (Fld n)} {A R X : ℝ} {t : Fin n → ℤ}

theorem house_site_le (size : ∀ i, house (α i : Fld n) ≤ A * X ^ (frank n - 1)) (m : t ∈ cube n (R * X)) :
    house ((α ⬝ᵥ (t ·) : 𝓞 (Fld n)) : Fld n) ^ fdeg n ≤ (n * A * R) ^ fdeg n * X ^ n := by
  rw [show X ^ n = (X ^ frank n) ^ fdeg n by rw [← pow_mul, fieldRank_mul_finrank], ← mul_pow, dotProduct, RingOfIntegers.coe_eq_algebraMap, map_sum]
  refine pow_le_pow_left₀ (house_nonneg _) ((house_sum_le_sum_house ..).trans ((sum_le_sum (g := fun _ => A * X ^ (frank n - 1) * (R * X)) fun i _ => ?_).trans_eq ?_)) _
  · rw [map_mul, map_intCast]
    exact (house_mul_le ..).trans (mul_le_mul (size i) (by simpa using mem_cube.1 m i) (house_nonneg _) ((house_nonneg _).trans (size i)))
  · rw [sum_const, card_fin, nsmul_eq_mul, ← mul_pow_sub_one (fieldRank_pos n).ne' X]; ring

theorem site_eq_zero {p : ℕ} {ρ : 𝓞 (Fld n) →+* ZMod p} (size : ∀ i, house (α i : Fld n) ≤ A * X ^ (frank n - 1)) (m : t ∈ cube n (R * X))
    (big : (n * A * R) ^ fdeg n * X ^ n < p) (z : ρ (α ⬝ᵥ (t ·)) = 0) : α ⬝ᵥ (t ·) = 0 := by
  replace big := (house_site_le size m).trans_lt big
  generalize α ⬝ᵥ (t ·) = c at *
  refine (Algebra.norm_eq_zero_iff (R := ℤ)).1 (Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt (dvd_norm z) (Nat.cast_lt.1 (big.trans_le' ?_))))
  have := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ (c : Fld n))‖)
  rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, norm_prod] at this
  rw [Nat.cast_natAbs, Int.cast_abs, this]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => norm_embedding_le_house (c : Fld n) (AlgHom.toRingHom σ)).trans (by simp)

variable (n) in
def smallConst : ℝ := (Pencil.exists_small_over (Fld n)).choose

variable (n) in
theorem one_le_smallConst : 1 ≤ smallConst n := (Pencil.exists_small_over (Fld n)).choose_spec.1

theorem exists_small_model {s : Finset (Pos × Cond n)} {N K g} (box : ∀ x ∈ s, Boxed N K x.1 x.2.1) (ne : N ≠ 0) (sh : Shaped X g)
    (A0 : 0 ≤ A) (size : ∀ i, house (α i : Fld n) ≤ A * X ^ (frank n - 1)) (inj : ∀ t ∈ cube n (2 * (K * X)), α ⬝ᵥ (t ·) = 0 → t = 0) (ξ) (w : Pos) :
    ∃ u : L.Map Unit Unit, Bijective u ∧ (∀ l, (w, l) ∈ s → HasSize (u.image ((FarPoint.model W ⟨g, intDir (N • α)⟩).scale ξ w l))
      (smallConst n * exp ξ * (K * X ^ n * K) * (K ^ 2 + log (2 + (n * A * K) ^ fdeg n))) 0) ∧ ∀ (p : Nat.Primes) (θ : ℝ), 0 < θ → smallConst n * X ^ n < (p : ℕ) →
        ∀ Z Z', distAt (θ • W.splitting.div p) (u.image Z) (u.image Z') ≤ distAt (θ • W.splitting.div p) Z Z' := by
  have ⟨X0, r0, w0, _⟩ := And.intro sh.pos (And.intro (density_pos g) (And.intro w.2 (one_le_smallConst n)))
  have scale := (levels W).scale_width (l := exp ξ * (w * density g)) (by positivity)
  rw [FarPoint.model_scale]
  generalize (levels W).frame (exp ξ * (w * density g)) = F
  obtain ⟨u, bij, keeps, small⟩ := (Pencil.exists_small_over (Fld n)).choose_spec.2 F (embeddingInAlgebraicClosure₂ n) (one_le_pow₀ (n := n) sh.one_le)
  refine ⟨u, bij, fun l m => ?_, keeps⟩
  have box := box _ m
  have K0 := (inv_pos.2 w0).trans_le box.width
  choose! z cube eq using fun t (m : t ∈ vectors g l.1) => box.exists_int sh m
  rw [FarPoint.frame, ← F.model_max, F.model_congr (s' := fun t => embeddingInAlgebraicClosure₂ n (α ⬝ᵥ (z t ·) : 𝓞 (Fld n))) (fun t m => by
    nth_rw 1 [← eq t m]; simp [FarPoint.site, dotProduct, intDir]; congr! 1; field_simp) fun _ _ => rfl]
  refine (hasSize_zero.2 (small _ _ (fun t => α ⬝ᵥ (z t ·)) _ (fun t x t' y e => ?_) fun _ _ => le_max_right ..)).mono ?_ le_rfl
  · rw [← eq t x, ← eq t' y, sub_eq_zero.1 (inj (z t - z t') (mem_cube.2 fun i => ?_) (by simpa [dotProduct, mul_sub, sub_eq_zero] using e))]
    simpa using (abs_sub _ _).trans (by linarith [mem_cube.1 (cube t x) i, mem_cube.1 (cube t' y) i])
  have order (t) : max (l.1 (address g t) / (w * density g)) 0 ≤ K / (w * density g) := max_le (by gcongr; exact le_of_abs_le (box.abs_le _)) (by positivity)
  have two (x : ℝ) (h : 0 ≤ x) : 0 ≤ log (2 + x) := log_nonneg (by linarith)
  have := two ((n * A * K) ^ fdeg n) (by positivity)
  rw [scale, ← smallConst]
  calc _ ≤ smallConst n * (exp ξ * (w * density g)) * ∑ _ ∈ vectors g l.1, K / (w * density g) * (K ^ 2 + log (2 + (n * A * K) ^ fdeg n)) := by
        gcongr 2 with t m
        have := house_nonneg ((α ⬝ᵥ (z t ·) : 𝓞 (Fld n)) : Fld n)
        refine mul_le_mul (order t) (add_le_add ?_ (log_le_log (by positivity) ?_)) (add_nonneg (by positivity) (two _ (by positivity))) (by positivity)
        · calc _ ≤ X ^ n * (K / (K⁻¹ * X ^ n)) := by grw [order]; gcongr; exacts [inv_le_of_inv_le₀ w0 box.width, sh.le_density]
            _ = _ := by field_simp
        · exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).2 (house_site_le size (cube t m)))
    _ ≤ _ := by grw [sum_const, nsmul_eq_mul, box.card_le sh]; exact le_of_eq (by field_simp)

end Grand.Growth
