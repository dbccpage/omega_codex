import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

open scoped Classical in
theorem sum_characters_apply_eq_ite₂ {K G : Type} [Field K] [CommGroup G] [Fintype G] [HasEnoughRootsOfUnity K (Monoid.exponent G)] [Fintype (G →* Kˣ)] (g : G) :
    ∑ χ : G →* Kˣ, ((χ g : Kˣ) : K) = if g = 1 then (Fintype.card G : K) else 0 := by
  split_ifs with h
  · subst h
    have := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    simp [this]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K h
    have e : ∑ χ : G →* Kˣ, (((φ * χ) g : Kˣ) : K) = ∑ χ : G →* Kˣ, ((χ g : Kˣ) : K) :=
      Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun _ => rfl
    simp only [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at e
    have h1 : ((φ g : Kˣ) : K) - 1 ≠ 0 := sub_ne_zero.2 fun k => hφ (Units.ext k)
    exact (mul_eq_zero.1 (show (((φ g : Kˣ) : K) - 1) * _ = 0 by rw [sub_mul, e, one_mul, sub_self])).resolve_left h1

theorem exists_isotypic_decomposition_valuation_le {K F Γ G : Type} [Field K] [Field F] [Algebra K F] [Group Γ] [CommGroup G] [Fintype G] [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    [Fintype (G →* Kˣ)] (c0 : (Fintype.card G : K) ≠ 0) (af : Γ →* RingAut F) (lin : ∀ d c, af d (algebraMap K F c) = algebraMap K F c)
    (π : Γ →* G) (sj : Function.Surjective π) (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (vc : v (Fintype.card G : F) = 1)
    (a : F) (fa : ∀ d, π d = 1 → af d a = a) (iv : ∀ d, v (af d a) = v a) :
    ∃ e : (G →* Kˣ) → F, a = ∑ χ, e χ ∧ ∀ χ, (∀ d, af d (e χ) = ((χ (π d) : Kˣ) : K) • e χ) ∧ v (e χ) ≤ v a := by
  classical
  choose s hs using sj
  have sm : ∀ d (c : K) z, af d (c • z) = c • af d z := fun d c z => by rw [Algebra.smul_def, map_mul, lin, ← Algebra.smul_def]
  have wd : ∀ x y, π x = π y → af x a = af y a := fun x y h => by
    have h1 : af (y⁻¹ * x) a = a := fa _ (by rw [map_mul, map_inv, h, inv_mul_cancel])
    have h2 : af x a = af y (af (y⁻¹ * x) a) := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [h2, h1]
  let A : G → F := fun g => af (s g) a
  have vu : ∀ u : Kˣ, u ^ Fintype.card G = 1 → v (algebraMap K F u) = 1 := fun u h => by
    have h1 := congrArg (fun w : Kˣ => v (algebraMap K F w)) h
    simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] at h1
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) Fintype.card_ne_zero).1 h1
  refine ⟨fun χ => (Fintype.card G : K)⁻¹ • ∑ g, (((χ g)⁻¹ : Kˣ) : K) • A g, ?_, fun χ => ⟨fun d => ?_, ?_⟩⟩
  · beta_reduce
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← map_inv, sum_characters_apply_eq_ite₂]
    rw [Finset.sum_eq_single 1 (fun g _ h => by rw [if_neg (inv_ne_one.2 h), zero_smul]) (by simp), if_pos (inv_one : (1 : G)⁻¹ = 1), smul_smul, inv_mul_cancel₀ c0, one_smul]
    exact (fa _ (hs 1)).symm
  · beta_reduce
    have h1 : ∀ g, af d (A g) = A (π d * g) := fun g => by
      show af d (af (s g) a) = _
      rw [← RingAut.mul_apply, ← map_mul]
      exact wd _ _ (by rw [map_mul, hs, hs])
    have key : ∑ g, af d ((((χ g)⁻¹ : Kˣ) : K) • A g) = ∑ g, ((χ (π d) : Kˣ) : K) • ((((χ g)⁻¹ : Kˣ) : K) • A g) :=
      Fintype.sum_equiv (Equiv.mulLeft (π d)) (fun g => af d ((((χ g)⁻¹ : Kˣ) : K) • A g))
        (fun g => ((χ (π d) : Kˣ) : K) • ((((χ g)⁻¹ : Kˣ) : K) • A g)) fun g => by
        rw [sm, h1, smul_smul, Equiv.coe_mulLeft, map_mul, mul_inv, ← Units.val_mul, mul_inv_cancel_left]
    rw [sm, map_sum, key, ← Finset.smul_sum, smul_comm]
  · have h0 : v (algebraMap K F (Fintype.card G : K)⁻¹) = 1 := by rw [map_inv₀, map_natCast, map_inv₀, vc, inv_one]
    beta_reduce
    rw [Algebra.smul_def, map_mul, h0, one_mul]
    have sb : ∀ (s : Finset G) (f : G → F) (B : ℝ), 0 ≤ B → (∀ g, v (f g) ≤ B) → v (∑ g ∈ s, f g) ≤ B := by
      classical
      intro s f B B0 h
      induction s using Finset.induction_on with
      | empty => simpa using B0
      | insert g s hg ih => rw [Finset.sum_insert hg]; exact (hv _ _).trans (max_le (h g) ih)
    refine sb _ _ _ (v.nonneg a) fun g => ?_
    rw [Algebra.smul_def, map_mul, vu _ (by rw [inv_pow, ← map_pow, pow_card_eq_one, map_one, inv_one]), one_mul]
    exact (iv _).le
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
