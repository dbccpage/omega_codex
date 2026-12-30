import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.InducedIsomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem res_lifts (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) : ∃ R : Finset (x.v.adicCompletionIntegers x.F),
    R.card ≤ x.q ∧ ∀ y : x.v.adicCompletionIntegers x.F, ∃ r ∈ R,
      ∃ y' : x.v.adicCompletionIntegers x.F, (y : x.K) = r + ϖ * y' := by
  have hc := AutomorphyLiftingStatement.card_res x.v
  haveI : Finite (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F))
  choose lift hlift using IsLocalRing.residue_surjective (R := x.v.adicCompletionIntegers x.F)
  refine ⟨Finset.univ.image lift, ?_, fun y => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hc]; rfl
  · refine ⟨lift (IsLocalRing.residue _ y), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    obtain ⟨y', hy'⟩ := res_zero_div ϖ hϖ (y - lift (IsLocalRing.residue _ y))
      (by rw [map_sub, hlift, sub_self])
    refine ⟨y', ?_⟩
    rw [← hy']; push_cast; ring

theorem res_lifts_pow (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (e : ℕ) : ∃ R : Finset (x.v.adicCompletionIntegers x.F),
    R.card ≤ x.q ^ e ∧ ∀ y : x.v.adicCompletionIntegers x.F, ∃ r ∈ R,
      ∃ y' : x.v.adicCompletionIntegers x.F, (y : x.K) = r + (ϖ : x.K) ^ e * y' := by
  obtain ⟨R1, hR1c, hR1⟩ := res_lifts ϖ hϖ
  let p : x.v.adicCompletionIntegers x.F := ⟨ϖ, unif_mem ϖ hϖ⟩
  induction e with
  | zero => exact ⟨{0}, by simp, fun y => ⟨0, Finset.mem_singleton_self _, y, by simp⟩⟩
  | succ e ih =>
    obtain ⟨R, hRc, hR⟩ := ih
    refine ⟨(R ×ˢ R1).image (fun q => q.1 + p ^ e * q.2), ?_, fun y => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_succ]
      exact Nat.mul_le_mul hRc hR1c
    · obtain ⟨r, hr, y', hy'⟩ := hR y
      obtain ⟨t, ht, y'', hy''⟩ := hR1 y'
      refine ⟨r + p ^ e * t, Finset.mem_image.2 ⟨(r, t), Finset.mem_product.2 ⟨hr, ht⟩, rfl⟩, y'', ?_⟩
      rw [hy', hy'']; push_cast [p]; ring

theorem exists_coset_representatives_card_le (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (e : ℕ) : ∃ S : Finset (x.G n),
    S.card ≤ x.q ^ (e * (n * n)) ∧ (∀ s ∈ S, s ∈ IntegralPointsGL x n) ∧
      ∀ k ∈ IntegralPointsGL x n, ∃ s ∈ S, ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ e X (s⁻¹ * k) := by
  obtain ⟨R, hRc, hR⟩ := res_lifts_pow ϖ hϖ e
  choose rf hrR yf hyf using hR
  let pat : IntegralLocalMatrix x n → (Fin n → Fin n → R) := fun A i j => ⟨rf (A i j), hrR _⟩
  let good : (Fin n → Fin n → R) → x.G n → Prop := fun P k =>
    k ∈ IntegralPointsGL x n ∧ ∃ A : IntegralLocalMatrix x n, k.val = A.map (fun y => (y : x.K)) ∧ pat A = P
  let σP : (Fin n → Fin n → R) → x.G n := fun P => if h : ∃ k, good P k then h.choose else 1
  refine ⟨Finset.univ.image σP, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_mul,
      ← pow_mul]
    exact Nat.pow_le_pow_left hRc _
  · intro s hs
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hs
    simp only [σP]
    split_ifs with h
    · exact h.choose_spec.1
    · exact one_mem_maximalCompact
  · intro k hk
    obtain ⟨⟨A, hA⟩, -⟩ := (mem_maximalCompact_iff_integral_and_inv_integral k).1 hk
    have hex : ∃ k', good (pat A) k' := ⟨k, hk, A, hA, rfl⟩
    refine ⟨σP (pat A), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hσ : σP (pat A) = hex.choose := by simp only [σP, dif_pos hex]
    obtain ⟨hs, A₀, hA₀, hpat⟩ := hex.choose_spec
    rw [hσ]
    set s := hex.choose
    obtain ⟨-, ⟨B, hB⟩⟩ := (mem_maximalCompact_iff_integral_and_inv_integral s).1 hs
    have hr : ∀ i j, rf (A₀ i j) = rf (A i j) := fun i j =>
      congrArg Subtype.val (congrFun (congrFun hpat i) j)
    let D : IntegralLocalMatrix x n := Matrix.of fun i j => yf (A i j) - yf (A₀ i j)
    have hkD : k.val = s.val + (ϖ : x.K) ^ e • D.map (fun y => (y : x.K)) := by
      rw [hA, hA₀]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, D, Matrix.of_apply]
      rw [hyf (A i j), hyf (A₀ i j), hr]; push_cast; ring
    refine ⟨B * D, ?_⟩
    unfold InCongruenceSubgroup₂
    have hBA : (s⁻¹).val * s.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, hkD, Matrix.mul_add, hBA, Matrix.mul_smul, hB, map_coe, map_coe, map_coe, Matrix.map_mul]

theorem val_decomp (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (z : x.Kˣ) :
    ∃ (j : ℤ) (w : x.Kˣ), ‖(w : x.K)‖ = 1 ∧ z = ϖ ^ j * w := by
  have h0 : Valued.v (z : x.K) ≠ 0 := by simp
  set k := (Valued.v (z : x.K)).log
  have hk : Valued.v (z : x.K) = WithZero.exp k := (WithZero.exp_log h0).symm
  refine ⟨-k, ϖ ^ k * z, ?_, ?_⟩
  · have hv : Valued.v (((ϖ ^ k * z : x.Kˣ)) : x.K) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hk]
      unfold RamanujanSelberg.Unif at hϖ; rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have h1 : ‖(((ϖ ^ k * z : x.Kˣ)) : x.K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 hv.le
    have h2 : ‖((((ϖ ^ k * z)⁻¹ : x.Kˣ)) : x.K)‖ ≤ 1 := by
      apply Valued.toNormedField.norm_le_one_iff.2
      rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
    rw [Units.val_inv_eq_inv_val, norm_inv] at h2
    have hp : 0 < ‖(((ϖ ^ k * z : x.Kˣ)) : x.K)‖ := norm_pos_iff.2 (Units.ne_zero _)
    have := (inv_le_one₀ hp).1 h2
    exact le_antisymm h1 this
  · rw [← mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_mul]

end ArtinGaloisProofs.a5_e1f
