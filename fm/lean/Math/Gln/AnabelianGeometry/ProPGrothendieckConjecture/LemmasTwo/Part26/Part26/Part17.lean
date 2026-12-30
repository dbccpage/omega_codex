import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
theorem part26_lemma11 {A : Type} [CommGroup A] {g : ℕ} (α β : Fin g → A) : rel α β = 1 := by
  have : (fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) = fun _ => (1 : A) := funext fun i => by rw [mul_right_comm (α i), mul_inv_cancel, one_mul, mul_inv_cancel]
  rw [rel, this, List.ofFn_const, List.prod_replicate, one_pow]
theorem part26_lemma10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {W : ValuationSubring F} (h : CurveTowers.G.IsSpecialFibrePoint₂ p v W) {x : F} (q : v x < 1) : W.valuation x < 1 :=
  valuation_lt_one_iff_eq_zero_or_inv_not_mem₄.2 (or_iff_not_imp_left.2 fun x0 m => by
    have := h.1 _ m
    rw [map_inv₀] at this
    exact absurd this (not_le.2 ((one_lt_inv₀ (v.pos x0)).2 q)))
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p)
theorem part26_lemma12 (c : Qb p) (d : X.P) (y : X.T.KK) : X.T.af d (c • y) = c • X.T.af d y := by
  rw [Algebra.smul_def, map_mul, X.T.lin.1, ← Algebra.smul_def]
theorem part26_lemma6 (n : ℕ) : X.v (n : X.T.KK) = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap (Qb p) X.T.KK), X.gd.2.1, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
theorem part26_lemma9 : X.v (p : X.T.KK) < 1 := by rw [part26_lemma6]; exact Padic.norm_p_lt_one
theorem part26_lemma8 : (p : X.T.KK) ≠ 0 := fun e => by
  have := part26_lemma6 X p
  rw [e, map_zero, Padic.norm_p] at this
  exact (inv_pos.2 (Nat.cast_pos.2 hp.1.pos)).ne this
theorem part26_lemma13 {l : ℕ} (h : ¬ p ∣ l) : X.v (l : X.T.KK) = 1 := by
  rw [part26_lemma6, Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]; exact h
theorem part26_lemma1 (d : X.P) (h : ∀ a, X.v (X.T.af d a) ≤ 1 ↔ X.v a ≤ 1) : d ∈ X.DecompositionSet₂ X.v :=
  fun a => abv_apply_eq_of_preserves_unit_ball (part26_lemma8 X) (part26_lemma9 X) (X.T.af d) (map_natCast _ p) h a
theorem part26_lemma7 {l : ℕ} (l0 : l ≠ 0) {y : X.T.KK} {c : Qb p} (c0 : c ≠ 0) (h : X.v (y ^ l) = ‖c‖) : ∃ c' : Qb p, c' ≠ 0 ∧ X.v (c' • y) = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero l0)
  have r0 : r ≠ 0 := fun e => c0 (by rw [← hr, e, zero_pow l0])
  refine ⟨r⁻¹, inv_ne_zero r0, (pow_eq_one_iff_of_nonneg (X.v.nonneg _) l0).1 ?_⟩
  rw [Algebra.smul_def, map_mul, X.gd.2.1, mul_pow, ← map_pow, h, ← hr, norm_inv, norm_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 r0))]
theorem part26_lemma2 (km : TowerLayersStatement) (H : Subgroup X.P) (U : OpenNormalSubgroup X.P) (χ : H →* Qb p) (hU : ∀ d : H, d.1 ∈ U → χ d = 1) : ∃ y : X.T.KK, y ≠ 0 ∧ ∀ d : H, X.T.af d.1 y = χ d • y := by
  obtain ⟨χ', e1, e2⟩ := exists_character_extension_sup_normal H U.toSubgroup χ hU
  obtain ⟨y, y0, hy⟩ := (km p X ⟨H ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen'⟩ _ rfl).2.2.2.2.2.2.2 χ'
    (isLocallyConstant_of_trivial_on_open_subgroup χ' (U.toSubgroup.subgroupOf _) (U.isOpen'.preimage continuous_subtype_val) fun n m => e2 n (Subgroup.mem_subgroupOf.1 m))
  exact ⟨y, y0, fun d => by rw [← e1 d]; exact hy ⟨d.1, _⟩⟩
theorem part26_lemma3 {l : ℕ} (hl : l.Prime) (ne : l ≠ p) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ l) {Y h : X.T.KK} (vY : X.v Y = 1) (q : X.v (Y ^ l - h ^ l) < 1) {d : X.P} (dD : d ∈ X.DecompositionSet₂ X.v) {ψ : Qb p} (ψl : ψ ^ l = 1)
    (dY : X.T.af d Y = ψ • Y) (dh : X.T.af d h = h) : ψ = 1 := by
  have na := X.gd.1
  have : NeZero l := ⟨hl.ne_zero⟩
  have vh : X.v (h ^ l) = 1 := by
    have := abv_eq_of_sub_lt na (x := Y ^ l) (y := h ^ l) (by rwa [map_pow, vY, one_pow])
    rw [this, map_pow, vY, one_pow]
  have h0 : h ≠ 0 := fun e => by
    rw [e, zero_pow hl.ne_zero, map_zero] at vh
    exact zero_ne_one vh
  have vh1 : X.v h = 1 := (pow_eq_one_iff_of_nonneg (X.v.nonneg _) hl.ne_zero).1 (by rw [← map_pow]; exact vh)
  have vu : X.v (Y / h) = 1 := by rw [map_div₀, vY, vh1, div_one]
  have hz := hζ.map_of_injective (algebraMap (Qb p) X.T.KK).injective
  have q' : X.v ((Y / h) ^ l - 1 ^ l) < 1 := by
    have : (Y / h) ^ l - 1 ^ l = (Y ^ l - h ^ l) / h ^ l := by rw [div_pow, one_pow, sub_div, div_self (pow_ne_zero _ h0)]
    rw [this, map_div₀, vh, div_one]; exact q
  rw [hz.pow_sub_pow_eq_prod_sub_mul _ _ hl.pos] at q'
  obtain ⟨ξ, mξ, hξ⟩ := exists_abv_lt_one_of_prod_lt_one X.v _ _ q'
  rw [mul_one] at hξ
  obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hl.pos 1).1 mξ)
  have dξ : X.T.af d (algebraMap (Qb p) X.T.KK ζ ^ i) = algebraMap (Qb p) X.T.KK ζ ^ i := by rw [map_pow, X.T.lin.1]
  have du : X.T.af d (Y / h) = ψ • (Y / h) := by rw [map_div₀, dY, dh, smul_div_assoc]
  have e1 : X.v (ψ • (Y / h) - algebraMap (Qb p) X.T.KK ζ ^ i) < 1 := by rw [← du, ← dξ, ← map_sub, dD]; exact hξ
  have e2 := abv_sub_lt_of_lt₂ na e1 hξ
  have e3 : ψ • (Y / h) - algebraMap (Qb p) X.T.KK ζ ^ i - (Y / h - algebraMap (Qb p) X.T.KK ζ ^ i) = (algebraMap (Qb p) X.T.KK ψ - 1) * (Y / h) := by rw [Algebra.smul_def]; ring
  rw [e3, map_mul, vu, mul_one] at e2
  have := root_of_unity_eq_one_of_abv_sub_one_lt_one na hl.ne_zero (part26_lemma13 X fun o => ne ((Nat.prime_dvd_prime_iff_eq hp.1 hl).1 o).symm) (by rw [← map_pow, ψl, map_one]) e2
  exact (algebraMap (Qb p) X.T.KK).injective (by rw [this, map_one])
theorem part26_lemma4 (df : DecompositionFieldImmediate) (km : TowerLayersStatement) (V : OpenSubgroup X.P) {y : X.T.KK} (y0 : y ≠ 0) (h : ∀ d ∈ V, d ∈ X.DecompositionSet₂ X.v → X.T.af d y = y) : ∃ g ∈ fx (Qb p) X.T.af V, X.v (y - g) < X.v y := by
  have kV := km p X V _ rfl
  have := kV.2.2.2.1
  obtain ⟨g, hg⟩ := df (fx (Qb p) X.T.af V) X.T.KK (absoluteValueValuationSubring X.v X.gd.1) y y0 fun σ k => by
    obtain ⟨d, dV, e⟩ := kV.2.2.2.2.1 σ
    rw [e]
    exact h d dV (part26_lemma1 X d fun a => by rw [← e]; exact k a)
  exact ⟨g.1, g.2, (absoluteValueValuationSubring_valuation_lt_iff X.gd.1 y0).1 hg⟩
theorem part26_lemma5 (df : DecompositionFieldImmediate) (km : TowerLayersStatement) (V : OpenSubgroup X.P) {W : ValuationSubring X.T.KK} (pW : CurveTowers.G.IsSpecialFibrePoint₂ p X.v W) {y : X.T.KK} (y0 : y ≠ 0)
    (h : ∀ d ∈ V, d ∈ X.DecompositionSet₂ X.v → (∀ a, X.T.af d a ∈ W ↔ a ∈ W) → X.T.af d y = y) : ∃ u ∈ fx (Qb p) X.T.af V, W.valuation y = W.valuation u := by
  have kV := km p X V _ rfl
  have := kV.2.2.2.1
  obtain ⟨u, hu⟩ := df (fx (Qb p) X.T.af V) X.T.KK W y y0 fun σ k => by
    obtain ⟨d, dV, e⟩ := kV.2.2.2.2.1 σ
    have k' : ∀ a, X.T.af d a ∈ W ↔ a ∈ W := fun a => by rw [← e]; exact k a
    rw [e]
    exact h d dV (part26_lemma1 X d (abv_apply_le_one_iff_of_preserves_point pW (part26_lemma8 X) (part26_lemma9 X) (X.T.af d) (map_natCast _ p) k')) k'
  exact ⟨u.1, u.2, (W.valuation.map_eq_of_sub_lt (by rwa [W.valuation.map_sub_swap])).symm⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z

