import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.ResiduePower
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


theorem deg_tower (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] (y z : (PadicAlgCl p)) (hz : z ∈ F⟮y⟯) :
    (minpoly ℚ_[p] z).natDegree ≤ Module.finrank ℚ_[p] F * (minpoly F y).natDegree := by
  have hy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional F F⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have : Module.Finite ℚ_[p] F⟮y⟯ := Module.Finite.trans F F⟮y⟯
  have : IsScalarTower ℚ_[p] F⟮y⟯ (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : minpoly ℚ_[p] z = minpoly ℚ_[p] (⟨z, hz⟩ : F⟮y⟯) :=
    minpoly.algebraMap_eq (algebraMap F⟮y⟯ (PadicAlgCl p)).injective ⟨z, hz⟩
  rw [h1, ← IntermediateField.adjoin.finrank hy, Module.finrank_mul_finrank ℚ_[p] F F⟮y⟯]
  exact minpoly.natDegree_le _

theorem natDegree_minpoly_le_of_root (F : IntermediateField ℚ_[p] (PadicAlgCl p)) {y : (PadicAlgCl p)} {e : ℕ} (he : 0 < e) (a : F)
    (hy : y ^ e = (a : (PadicAlgCl p))) : (minpoly F y).natDegree ≤ e := by
  have hne : (X ^ e - C a : F[X]) ≠ 0 := X_pow_sub_C_ne_zero he a
  have hdvd : minpoly F y ∣ X ^ e - C a := minpoly.dvd _ _ (by simp [hy])
  calc (minpoly F y).natDegree ≤ (X ^ e - C a : F[X]).natDegree := natDegree_le_of_dvd hdvd hne
    _ = e := natDegree_X_pow_sub_C

theorem exists_root_close {M : ℕ} (hM : 0 < M) {ζ : (PadicAlgCl p)} (hζ : IsPrimitiveRoot ζ (p ^ M - 1)) {u : (PadicAlgCl p)} (hu : ‖u‖ = 1)
    (h : ‖u ^ p ^ M - u‖ < 1) : ∃ i : ℕ, ‖u - ζ ^ i‖ < 1 := by
  have hp1 := hp.out.one_lt
  have hN : 0 < p ^ M - 1 := by
    have : p ≤ p ^ M := Nat.le_self_pow hM.ne' p
    omega
  have hpM : p ^ M = (p ^ M - 1) + 1 := by omega
  have h1 : ‖u ^ (p ^ M - 1) - 1‖ < 1 := by
    have : u ^ p ^ M - u = u * (u ^ (p ^ M - 1) - 1) := by
      conv_lhs => rw [hpM]
      ring
    rwa [this, norm_mul, hu, one_mul] at h
  have hprod := congrArg (eval u) (X_pow_sub_one_eq_prod hN hζ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hprod
  by_contra hcon
  push Not at hcon
  have h2 : 1 ≤ ‖u ^ (p ^ M - 1) - 1‖ := by
    rw [hprod, norm_prod]
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun η hη => ?_)
    have hη1 : η ^ (p ^ M - 1) = 1 := (Polynomial.mem_nthRootsFinset hN 1).1 hη
    have : NeZero (p ^ M - 1) := ⟨hN.ne'⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hη1
    rw [← hi]
    exact hcon i
  linarith

theorem core {m₀ e M : ℕ} {π ζ : (PadicAlgCl p)} (he : e = m₀.factorial / p ^ (m₀.factorial).factorization p)
    (hπ : π ^ e = (p : (PadicAlgCl p))) (hM : ∀ k, 1 ≤ k → k ≤ m₀ * e → k ∣ M) (hM0 : 0 < M) (hζ : IsPrimitiveRoot ζ (p ^ M - 1))
    (τ : Gal((PadicAlgCl p)/ℚ_[p])) (hτπ : τ π = π) (hτζ : τ ζ = ζ) {x : (PadicAlgCl p)} (hx : x ≠ 0)
    (hdeg : (minpoly ℚ_[p] x).natDegree ≤ m₀) : ‖τ x - x‖ < ‖x‖ := by
  have hpp := hp.out
  set m := (minpoly ℚ_[p] x).natDegree with hmdef
  have hm1 : 0 < m := minpoly.natDegree_pos (isIntegral x)
  obtain ⟨v, hv⟩ := norm_pow_natDegree_zpow hx
  rw [← hmdef] at hv
  set s := m.factorization p with hsdef
  set m' := m / p ^ s with hm'def
  have hmm : p ^ s * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hdvd : m ∣ m₀.factorial := Nat.dvd_factorial hm1 hdeg
  have hm'e : m' ∣ e := by rw [he]; exact Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
  have he0 : 0 < e := by rw [he]; exact Nat.ordCompl_pos p (Nat.factorial_ne_zero m₀)
  have hm'0 : 0 < m' := Nat.pos_of_dvd_of_pos hm'e he0
  obtain ⟨c, hc⟩ := hm'e
  set y := x ^ p ^ s with hydef
  have hy0 : y ≠ 0 := pow_ne_zero _ hx
  have hyv : ‖y‖ ^ m' = (p : ℝ) ^ (-v) := by
    rw [hydef, norm_pow, ← pow_mul, hmm, hv]
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow he0.ne'] at hπ
    exact (Nat.cast_ne_zero.2 hpp.ne_zero) hπ.symm
  have hπn : ‖π‖ ^ e = (p : ℝ)⁻¹ := by rw [← norm_pow, hπ, norm_p]
  have hπpos : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  set k : ℤ := v * c with hkdef
  have hpk : ‖π ^ k‖ ^ m' = (p : ℝ) ^ (-v) := by
    rw [norm_zpow, ← zpow_natCast, ← zpow_mul, hkdef]
    have : (v * (c : ℤ) * (m' : ℤ)) = (e : ℤ) * v := by rw [hc]; push_cast; ring
    rw [this, zpow_mul, zpow_natCast, hπn, inv_zpow', zpow_neg]
  have hyk : ‖y‖ = ‖π ^ k‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm'0.ne', hyv, hpk]
  set u := y * (π ^ k)⁻¹ with hudef
  have hπk0 : π ^ k ≠ 0 := zpow_ne_zero k hπ0
  have hπkn : 0 < ‖π ^ k‖ := norm_pos_iff.2 hπk0
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_mul, norm_inv, hyk, mul_inv_cancel₀ hπkn.ne']
  have hudeg : (minpoly ℚ_[p] u).natDegree ≤ m₀ * e := by
    set F := ℚ_[p]⟮x⟯ with hF
    have : FiniteDimensional ℚ_[p] F := IntermediateField.adjoin.finiteDimensional (isIntegral x)
    have hxF : x ∈ F := IntermediateField.mem_adjoin_simple_self _ _
    have hmem : u ∈ F⟮π⟯ := by
      have hx' : x ∈ F⟮π⟯ := (F⟮π⟯).algebraMap_mem ⟨x, hxF⟩
      have hπ' : π ∈ F⟮π⟯ := IntermediateField.mem_adjoin_simple_self _ _
      rw [hudef, hydef]
      exact mul_mem (pow_mem hx' _) (inv_mem (zpow_mem hπ' k))
    have h1 := deg_tower F π u hmem
    have h2 : Module.finrank ℚ_[p] F = m := IntermediateField.adjoin.finrank (isIntegral x)
    have h3 : (minpoly F π).natDegree ≤ e :=
      natDegree_minpoly_le_of_root F he0 (p : F) (by rw [hπ]; simp)
    calc (minpoly ℚ_[p] u).natDegree ≤ m * e := by rw [← h2]; exact h1.trans (Nat.mul_le_mul_left _ h3)
      _ ≤ m₀ * e := Nat.mul_le_mul_right _ hdeg
  have hres : ‖u ^ p ^ M - u‖ < 1 :=
    res_pow hu1.le (fun k hk1 hk => hM k hk1 (hk.trans hudeg))
  obtain ⟨i, hi⟩ := exists_root_close hM0 hζ hu1 hres
  have hτu : ‖τ u - u‖ < 1 := by
    have h1 : τ u - u = τ (u - ζ ^ i) - (u - ζ ^ i) := by
      rw [map_sub, map_pow, hτζ]; ring
    rw [h1]
    exact lt_of_le_of_lt (norm_gal_sub_le τ _) hi
  have hτy : ‖τ y - y‖ < ‖y‖ := by
    have hyu : y = u * π ^ k := by rw [hudef, mul_assoc, inv_mul_cancel₀ hπk0, mul_one]
    have h1 : τ y - y = (τ u - u) * π ^ k := by
      rw [hyu, map_mul, map_zpow₀, hτπ]; ring
    rw [h1, norm_mul, hyk]
    calc ‖τ u - u‖ * ‖π ^ k‖ < 1 * ‖π ^ k‖ := by gcongr
      _ = ‖π ^ k‖ := one_mul _
  set z := τ x / x with hzdef
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hz1 : ‖z‖ = 1 := by rw [hzdef, norm_div, norm_gal, div_self hxn.ne']
  have hzs : z ^ p ^ s - 1 = (τ y - y) / y := by
    rw [hzdef, div_pow, hydef, map_pow, sub_div, div_self hy0]
  have hzs1 : ‖z ^ p ^ s - 1‖ < 1 := by
    rw [hzs, norm_div]
    exact (div_lt_one (norm_pos_iff.2 hy0)).2 hτy
  have hz : ‖z - 1‖ < 1 := norm_sub_one_lt_of_pow_pow hz1.le s hzs1
  have h1 : τ x - x = (z - 1) * x := by
    rw [hzdef, sub_mul, div_mul_cancel₀ _ hx, one_mul]
  rw [h1, norm_mul]
  calc ‖z - 1‖ * ‖x‖ < 1 * ‖x‖ := by gcongr
    _ = ‖x‖ := one_mul _
 
end ArtinAllFieldsProofs.TameRamificationKillingField
