import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ProductsAndHeckeTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ReturnOfTranslates.TransportOnOddTorsion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ReturnOfTranslates.Rotations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionProperties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open ProP.Reduction.Fock (toReal toReal_apply)
open ProP.Motives.Subvarieties (intCast_mul)

variable {g : ℕ} {ι : ℂ ≃+* ℂ_[2]} {X Ω Ω' : Mat g ℂ} {X' : ℕ → Mat g ℂ} {Γ : ℕ → Mat (g + g) ℤ}

namespace Translates

theorem mulVec_smul_intCast (M : Mat (g + g) ℤ) (q : ℚ) (n : Fin (g + g) → ℤ) :
    M.map Int.cast *ᵥ q • (Int.cast ∘ n : _ → ℚ) = q • (Int.cast ∘ (M *ᵥ n) : _ → ℚ) := by
  rw [mulVec_smul, Forms.Siegel.Theta.intCast_comp_mulVec]

theorem hasDepth_third (n : Fin (g + g) → ℤ) : HasDepth 0 ((3⁻¹ : ℚ) • (Int.cast ∘ n)) := fun i => by
  simpa [inv_mul_eq_div] using norm_div_odd_le (n i) (N := 3) (by decide)

theorem theta_periodic {d : ℕ} (hd : d ≠ 0) (m n : Fin (g + g) → ℤ) :
    theta X (toReal ((d⁻¹ : ℚ) • (Int.cast ∘ (m + (2 * d ^ 2) • n)))) =
      theta X (toReal ((d⁻¹ : ℚ) • (Int.cast ∘ m))) := by
  have : toReal ((d⁻¹ : ℚ) • (Int.cast ∘ (m + (2 * d ^ 2) • n))) =
      toReal ((d⁻¹ : ℚ) • (Int.cast ∘ m)) + Int.cast ∘ fun i => 2 * d * n i := by
    ext i
    simp [toReal_apply]
    field_simp
  rw [this, ProP.Reduction.theta_add_intCast, Complex.exp_eq_one_iff.2, one_mul]
  refine ⟨∑ i, (m (Fin.castAdd g i) * n (Fin.natAdd g i) - m (Fin.natAdd g i) * n (Fin.castAdd g i) -
    2 * d ^ 2 * n (Fin.castAdd g i) * n (Fin.natAdd g i)), ?_⟩
  rw [ProP.Reduction.dotProduct_riemannForm_mulVec, Int.cast_sum, Int.cast_sum, ← Finset.sum_sub_distrib,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toReal_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  push_cast
  field_simp

theorem IsMarking.exists_eventually_eq (h : IsMarking X X' Γ) (x : Fin (g + g) → ℚ) :
    ∃ y, ∀ᶠ j in atTop, theta X (toReal ((Γ j).map Int.cast *ᵥ x)) = theta X (toReal y) := by
  obtain ⟨d, hd, n, rfl⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∃ n : Fin (g + g) → ℤ, x = (d⁻¹ : ℚ) • (Int.cast ∘ n) :=
    ⟨(replicateRow Unit x).den, den_ne_zero _, (replicateRow Unit x).num (), funext fun i =>
      by simpa [inv_mul_eq_div] using (num_div_den (replicateRow Unit x) () i).symm⟩
  obtain ⟨j₀, H⟩ := h.cauchy (2 * d ^ 2) (by positivity)
  refine ⟨(d⁻¹ : ℚ) • (Int.cast ∘ (Γ j₀ *ᵥ n)), eventually_atTop.2 ⟨j₀, fun j hj => ?_⟩⟩
  obtain ⟨K, e⟩ := H j hj
  rw [mulVec_smul_intCast, e, add_mulVec, smul_mulVec, theta_periodic hd]

theorem exists_torsionPoint_eq {N : ℕ} (hN : Odd N) (m : Fin (g + g) → ℤ) (β : Quarter g) :
    ∃ ζ x, ‖ι ζ‖ = 1 ∧ HasDepth 2 x ∧ ∀ X, torsionPoint X N m β = ζ * theta X (toReal x) := by
  refine ⟨_, fun i => 8 * m i / N + (β i : ℕ) / 4, ProP.Reduction.norm_map_exp_ratCast (ι : ℂ →+* ℂ_[2])
    ((fun i => (β i : ℕ) / 4) ⬝ᵥ riemannForm ℚ g *ᵥ fun i => 8 * m i / N), fun i => ?_, fun X => ?_⟩
  · have : (8 * m i / N + (β i : ℕ) / 4 : ℚ) = ((32 * m i + N * (β i : ℕ) : ℤ) / N) / (2 : ℕ) ^ 2 := by
      have := hN.pos
      push_cast
      field_simp
      ring
    dsimp only
    rw [this, Rat.cast_div, norm_div]
    grw [norm_div_odd_le _ hN]
    rw [Rat.cast_pow, Rat.cast_natCast, norm_pow, Padic.norm_p]
    norm_num
  · refine congrArg₂ _ ?_ (congrArg _ (funext fun i => ?_))
    · simp [ProP.Reduction.dotProduct_riemannForm_mulVec]
    · simp [toReal_apply]

theorem IsMarking.exists_isNear (recurrence : ThetaPoincareRecurrence₂ ι) (law : MumfordIsogenyFormula₂) (h : IsMarking X X' Γ)
    (hX : IsPeriodMatrix X) {U : Mat g ℚ} {c C : ℂ} (hU : IsOddOrthogonal U) (hΩ : IsPeriodMatrix Ω)
    (fix : rotate U Ω = Ω) (normal : IsNormalised ι fun x => c * theta Ω (toReal x))
    (bound : ∀ x, ‖ι (C * theta X (toReal x))‖ ≤ 1)
    (congr : ∀ x, HasDepth 0 x → ∀ᶠ j in atTop,
      ‖ι (C * theta X (toReal ((Γ j).map Int.cast *ᵥ x)) - c * theta Ω (toReal x))‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ N, Odd N → ∀ n, ∀ᶠ j in atTop,
      IsNear ι δ (torsionPoint X N (Γ j *ᵥ n)) (torsionPoint (rotate (U ^ m) (X' j)) N n) := by
  have hC : 0 < ‖ι C‖ := norm_pos_iff.2 fun e => by
    obtain ⟨n, hn⟩ := normal.exists_norm_eq 0
    obtain ⟨j, hj⟩ := (congr _ (hasDepth_third n)).exists
    rw [map_sub, map_mul ι C, e, zero_mul, zero_sub, norm_neg] at hj
    exact hj.ne (by rwa [zero_add] at hn)
  choose y hy using h.exists_eventually_eq
  choose κ _ hκ using fun j => exists_coord_eq_igusa_transformation law (h.symplectic j) (h.isPeriodMatrix j) hX (h.isHom j)
  have limit (x) : ∀ᶠ j in atTop, C * κ j * theta (X' j) (toReal x) = C * theta X (toReal (y x)) := by
    filter_upwards [hy x] with j hj
    have : toReal ((Γ j).map Int.cast *ᵥ x) = (Γ j).map Int.cast *ᵥ toReal x := by
      ext
      simp [toReal_apply, mulVec, dotProduct]
    rw [← hj, mul_assoc, this]
    exact congrArg _ (by simpa [coord, ← Pi.zero_def] using (hκ j (toReal x) 0).symm)
  obtain ⟨m, hm, H⟩ := recurrence g U Ω c X' _ _ hU hΩ fix normal ⟨h.isPeriodMatrix, limit⟩ (fun _ => bound _)
    (fun x hx => ((congr x hx).and (hy x)).exists.elim fun j hj => hj.2 ▸ hj.1) 2 _ (mul_pos hC hδ)
  refine ⟨m, hm, fun N hN n => Eventually.mono (eventually_all.2 fun β => ?_) fun j hj => ⟨κ j, hj⟩⟩
  obtain ⟨ζ, x, hζ, hx, e⟩ := exists_torsionPoint_eq (ι := ι) hN n β
  filter_upwards [H x hx, limit x] with j H limit
  rw [← limit, mul_assoc, mul_assoc, ← mul_sub, map_mul, norm_mul, mul_le_mul_iff_right₀ hC] at H
  rwa [torsionPoint_mulVec, hκ, ← torsionPoint, e, e, mul_left_comm, mul_left_comm (κ j), ← mul_sub, map_mul,
    norm_mul, hζ, one_mul, map_sub, norm_sub_rev, ← map_sub]

theorem prodMatrix_add_smul (γ K : Mat (g + g) ℤ) (N : ℕ) :
    prodMatrix (a := g) 1 (γ + N • K) = prodMatrix (a := g) 1 γ + N • prodMatrix (a := g) 0 K := by
  change _ = reindex _ _ (fromBlocks 1 0 0 γ + N • fromBlocks 0 0 0 K)
  simp only [prodMatrix, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]

theorem isOddSymplectic_prodMatrix {γ : Mat (g + g) ℤ} (h : IsOddSymplectic γ 1) :
    IsOddSymplectic (prodMatrix (a := g) 1 γ) 1 where
  odd := odd_one
  symplectic := by
    have : (prodMatrix (a := g) 1 γ)ᵀ = prodMatrix 1 γᵀ := by simp [prodMatrix, fromBlocks_transpose]
    simp [this, riemannForm_prod, prodMatrix_mul, h.symplectic]
  congr := by
    obtain ⟨K, rfl⟩ := h.congr
    exact ⟨_, by rw [prodMatrix_add_smul, one_smul, one_smul, prodMatrix_one]⟩

theorem prodMatrix_intCast (R : Type) [CommRing R] (γ : Mat (g + g) ℤ) :
    (prodMatrix (a := g) 1 γ).map (Int.cast : ℤ → R) = prodMatrix 1 (γ.map Int.cast) := by
  simpa using prodMatrix_map (a := g) 1 γ (Int.castRingHom R)

theorem mul_theta_prod (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω') (c c' : ℂ) (x) :
    c * c' * theta (prod Ω Ω') (toReal x) =
      c * theta Ω (toReal (x ∘ prodIndex g g ∘ .inl)) * (c' * theta Ω' (toReal (x ∘ prodIndex g g ∘ .inr))) := by
  rw [theta_prod hΩ hΩ']
  exact mul_mul_mul_comm ..

theorem norm_mul_le_one {a b : ℂ} (ha : ‖ι a‖ ≤ 1) (hb : ‖ι b‖ ≤ 1) : ‖ι (a * b)‖ ≤ 1 := by
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

theorem exists_norm_le (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω) (c : ℂ) (x y) : ∃ n : Fin (g + g) → ℤ,
    ‖ι (c * theta Ω (toReal y))‖ ≤ ‖ι (c * theta Ω (toReal (x + (3⁻¹ : ℚ) • (Int.cast ∘ n))))‖ :=
  (good x y).imp fun n h => by
    simp only [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem exists_isNormalised (bounded : ThetaIsBounded (ι : ℂ →+* ℂ_[2])) (hΩ : IsPeriodMatrix Ω)
    (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω) : ∃ c : ℂ, IsNormalised ι fun x => c * theta Ω (toReal x) := by
  obtain ⟨pos, le, n, e⟩ := bounded g Ω hΩ
  generalize (6⁻¹ : ℚ) • (Int.cast ∘ n : _ → ℚ) = y at e
  rw [← e] at pos le
  have bound (x) : ‖ι ((theta Ω (toReal y))⁻¹ * theta Ω (toReal x))‖ ≤ 1 := by
    rw [map_mul, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_le_one_of_le₀ (le x) pos.le
  refine ⟨_, bound, fun x => (exists_norm_le good _ x y).imp fun n h => (bound _).antisymm (Eq.trans_le ?_ h)⟩
  rw [map_mul, norm_mul, map_inv₀, norm_inv]
  exact (inv_mul_cancel₀ pos.ne').symm

theorem isNormalised_prod (hΩ : IsPeriodMatrix Ω) {c : ℂ} (h : IsNormalised ι fun x => c * theta Ω (toReal x)) :
    IsNormalised ι fun x => c * c * theta (prod Ω Ω) (toReal x) := by
  simp only [mul_theta_prod hΩ hΩ]
  refine ⟨fun x => norm_mul_le_one (h.norm_le _) (h.norm_le _), fun x => ?_⟩
  obtain ⟨n₁, h₁⟩ := h.exists_norm_eq (x ∘ prodIndex g g ∘ .inl)
  obtain ⟨n₂, h₂⟩ := h.exists_norm_eq (x ∘ prodIndex g g ∘ .inr)
  obtain ⟨n, rfl, rfl⟩ := exists_components n₁ n₂
  refine ⟨n, ?_⟩
  rw [map_mul, norm_mul]
  exact (congrArg₂ _ h₁ h₂).trans (one_mul _)

theorem norm_le_one_of_eventually (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω) (sp : ∀ j, IsOddSymplectic (Γ j) 1)
    (cauchy : ∀ N : ℕ, N ≠ 0 → ∃ j₀, ∀ j ≥ j₀, ∃ K, Γ j = Γ j₀ + N • K) {c : ℂ}
    (h : ∀ x, HasDepth 0 x → ∀ᶠ j in atTop, ‖ι (c * theta Ω (toReal ((Γ j).map Int.cast *ᵥ x)))‖ ≤ 1) (x) :
    ‖ι (c * theta Ω (toReal x))‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_norm_le good c 0 x
  obtain ⟨j₀, cauchy⟩ := cauchy (2 * 3 ^ 2) (by decide)
  obtain ⟨j, le, h⟩ := ((eventually_ge_atTop j₀).and (h _ (hasDepth_third (rosati (Γ j₀) *ᵥ n)))).exists
  obtain ⟨K, e⟩ := cauchy j le
  rw [mulVec_smul_intCast, e, add_mulVec, smul_mulVec, ← Nat.cast_three, theta_periodic three_ne_zero,
    mulVec_mulVec, mul_rosati_eq_one (sp j₀), one_mulVec] at h
  exact hn.trans (by rwa [zero_add])

end Translates

open Translates in
theorem translatesReturn (recurrence : ThetaPoincareRecurrence₂ ι) (markings : MarkingsExist ι) (law : MumfordIsogenyFormula₂)
    (exist : TransportsExist ι) (regular : TransportsAreRegular ι) (near : TransportsAreNear ι)
    (apart : Model.OddPointsAreApart ι) (bounded : ThetaIsBounded (ι : ℂ →+* ℂ_[2]))
    (conjugates : GoodReductionOfConjugate (ι : ℂ →+* ℂ_[2])) (products : ProductFacts ι) :
    TranslatesReturn ι := by
  intro g Ω Ω' τ hg hΩ good hΩ' hτ conjugate ε hε
  have good' := (conjugates g Ω Ω' τ hΩ hΩ' hτ.1 conjugate).1 good
  have hX := isPeriodMatrix_prod hΩ hΩ'
  obtain ⟨γ, b, sp, cauchy, tate, galois⟩ := markings g Ω Ω' τ hΩ hΩ' hτ conjugate
  choose X' hX' hom using fun j => exists_isHom (isOddSymplectic_prodMatrix (sp j)) hX
  have marking : IsMarking (prod Ω Ω') X' fun j => prodMatrix 1 (γ j) :=
    ⟨hX', hom, fun j => isOddSymplectic_prodMatrix (sp j), fun N hN => (cauchy N hN).imp fun j₀ h j hj =>
      (h j hj).elim fun K e => ⟨_, e ▸ prodMatrix_add_smul (γ j₀) K N⟩⟩
  obtain ⟨a, normal⟩ := exists_isNormalised bounded hΩ good
  replace galois (x) (hx : HasDepth 0 x) : ∀ᶠ j in atTop,
      τ a * b * theta Ω' (toReal ((γ j).map Int.cast *ᵥ x)) = τ (a * theta Ω (toReal x)) :=
    (galois x hx).mono fun j e => by rw [map_mul, e, mul_assoc]
  have bound := norm_le_one_of_eventually good' sp cauchy (c := τ a * b) fun x hx =>
    (galois x hx).mono fun j e => by rw [e, hτ.1]; exact normal.norm_le x
  obtain ⟨δ, hδ, transport⟩ := exists_transport law (labelsAreNearest exist regular near apart) (by omega) hX
    (products.good hΩ hΩ' good good') marking hε
  obtain ⟨m, hm, near⟩ := marking.exists_isNear recurrence law hX (C := a * (τ a * b)) isOddOrthogonal_plane
    (isPeriodMatrix_prod hΩ hΩ) (rotate_prod_self (by norm_num) Ω) (isNormalised_prod hΩ normal)
    (fun x => by rw [mul_theta_prod hΩ hΩ']; exact norm_mul_le_one (normal.norm_le _) (bound _))
    (fun x hx => (galois (x ∘ prodIndex g g ∘ .inr) fun _ => hx _).mono fun j e => by
      rw [mul_theta_prod hΩ hΩ', mul_theta_prod hΩ hΩ, prodMatrix_intCast]
      simp only [Function.comp_def, prodMatrix_mulVec, Sum.elim_inl, Sum.elim_inr, one_mulVec] at e ⊢
      rw [e, ← mul_sub, map_mul, norm_mul, map_sub]
      exact (mul_le_of_le_one_left (norm_nonneg _) (normal.norm_le _)).trans_lt (hτ.2 _ (normal.norm_le _))) hδ
  obtain ⟨c, s, hc, hs, norm, e⟩ := exists_plane_eq_pow (g := g) hm
  have orthogonal := pow_mul_pow_eq_one m (isOddOrthogonal_plane (g := g)).transpose_mul
  rw [← transpose_pow] at orthogonal
  obtain ⟨Y, y, ψ, homψ, hψ, labels⟩ := transport _ _ _ (by rw [norm]; positivity)
    (symplectic_iff.1 (rotation_symplectic c s)) (fun j => Translates.isPeriodMatrix_rotate orthogonal (hX' j))
    (fun j => isHom_rotation orthogonal e _) near
  refine ⟨Y, y, ψ, c, s, homψ, by omega, by omega, norm ▸ Odd.pow (by decide), symplectic_iff.2 hψ,
    fun l _ t odd ht => Matrix.ext fun i i' => PadicInt.ext_of_toZModPow.1 fun n => ?_⟩
  obtain ⟨j, labels, tate⟩ := ((labels l odd n).and (tate l t odd ht n)).exists
  refine congrFun₂ (?_ : Matrix.map _ (PadicInt.toZModPow n) = Matrix.map _ (PadicInt.toZModPow n)) i i'
  rw [intCast_mul, intCast_mul, prodMatrix_intCast] at labels
  simpa [Matrix.map_mul, prodMatrix_map, tate, Function.comp_def, mul_assoc] using labels

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
