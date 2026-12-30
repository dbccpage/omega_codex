import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.SchurHensel

open Polynomial
open scoped NumberField

namespace MumfordTateTateForms

theorem isIntegral_rat_algebraicNumber (x : Qb) : IsIntegral ℚ x :=
  (isIntegral_algHom_iff Qb.val Subtype.val_injective).mp x.2

theorem padicAlgCl_norm_le_one_of_isIntegral₂ {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hPm, hP⟩ := hx
  by_contra hlt
  push_neg at hlt
  have hrep := hPm.as_sum
  rw [hrep] at hP
  simp only [eval₂_add, eval₂_X_pow, eval₂_finset_sum, eval₂_mul, eval₂_C] at hP
  set n := P.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hP
    exact one_ne_zero hP
  have h1 : x ^ n = -∑ i ∈ Finset.range n, algebraMap ℤ (PadicAlgCl p) (P.coeff i) * x ^ i :=
    eq_neg_of_add_eq_zero_left hP
  have h2 : ‖x ^ n‖ ≤ ‖x‖ ^ (n - 1) := by
    rw [h1, norm_neg]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    have hi' : i ≤ n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [norm_mul, norm_pow, eq_intCast]
    calc ‖((P.coeff i : ℤ) : PadicAlgCl p)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
          mul_le_mul (padicAlgCl_norm_intCast_le_one₂ _) (pow_le_pow_right₀ hlt.le hi') (by positivity)
            zero_le_one
      _ = ‖x‖ ^ (n - 1) := one_mul _
  rw [norm_pow] at h2
  have h3 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem padicAlgCl_norm_intCast_eq_one_of_lt {p : ℕ} [Fact p.Prime] {y : ℤ} (hy : y ≠ 0)
    (hyp : y.natAbs < p) : ‖(y : PadicAlgCl p)‖ = 1 := by
  have h : (y : PadicAlgCl p) = ((y : ℚ_[p]) : PadicAlgCl p) :=
    (map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) y).symm
  rw [h, PadicAlgCl.norm_extends]
  refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun hlt => ?_)
  have hd := Padic.norm_intCast_lt_one_iff.mp hlt
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hy
  simp only [Int.natAbs_natCast] at hle
  omega

theorem padic_norm_eq_one_of_large_prime (x : Qb) (hx : x ≠ 0) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime],
    B < p → ∀ ι : Qb →+* PadicAlgCl p, ‖ι x‖ = 1 := by
  have halg : ∀ y : Qb, IsAlgebraic ℤ y := fun y =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).mpr (isIntegral_rat_algebraicNumber y).isAlgebraic
  obtain ⟨y1, hy1, hi1⟩ := (halg x).exists_integral_multiple
  obtain ⟨y2, hy2, hi2⟩ := (halg x⁻¹).exists_integral_multiple
  refine ⟨y1.natAbs * y2.natAbs, ?_⟩
  intro p _ hBp ι
  have h1pos : 0 < y1.natAbs := Int.natAbs_pos.mpr hy1
  have h2pos : 0 < y2.natAbs := Int.natAbs_pos.mpr hy2
  have hn1 : ‖(y1 : PadicAlgCl p)‖ = 1 := padicAlgCl_norm_intCast_eq_one_of_lt hy1
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h2pos) hBp)
  have hn2 : ‖(y2 : PadicAlgCl p)‖ = 1 := padicAlgCl_norm_intCast_eq_one_of_lt hy2
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1pos) hBp)
  have hle1 : ‖ι x‖ ≤ 1 := by
    have h := padicAlgCl_norm_le_one_of_isIntegral₂ (hi1.map ι.toIntAlgHom)
    have e : ι.toIntAlgHom (y1 • x) = (y1 : PadicAlgCl p) * ι x := by
      show ι (y1 • x) = _
      rw [zsmul_eq_mul, map_mul, map_intCast]
    rw [e, norm_mul, hn1, one_mul] at h
    exact h
  have hle2 : ‖ι x‖⁻¹ ≤ 1 := by
    have h := padicAlgCl_norm_le_one_of_isIntegral₂ (hi2.map ι.toIntAlgHom)
    have e : ι.toIntAlgHom (y2 • x⁻¹) = (y2 : PadicAlgCl p) * (ι x)⁻¹ := by
      show ι (y2 • x⁻¹) = _
      rw [zsmul_eq_mul, map_mul, map_intCast, map_inv₀]
    rw [e, norm_mul, hn2, one_mul, norm_inv] at h
    exact h
  have hpos : 0 < ‖ι x‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hx)
  exact le_antisymm hle1 ((inv_le_one₀ hpos).mp hle2)

theorem exists_split_prime_norm_sub_eq_one {J : Type} [Finite J] (lam : J → Qb)
    (inj : Function.Injective lam) (m : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime), m < p ∧
      ∀ ι : Qb →+* PadicAlgCl p,
      (∀ x ∈ IntermediateField.adjoin ℚ (Set.range lam), ι x ∈ Set.range (algebraMap ℚ_[p] _)) ∧
      ∀ i j, i ≠ j → ‖ι (lam i) - ι (lam j)‖ = 1 := by
  classical
  haveI := Fintype.ofFinite J
  set K := IntermediateField.adjoin ℚ (Set.range lam) with hK
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => isIntegral_rat_algebraicNumber x)
  set E := IntermediateField.normalClosure ℚ K Qb with hE
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  have hαint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  set g := minpoly ℚ α with hg
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable ℚ α
  have hdeg : 0 < g.natDegree := minpoly.natDegree_pos hαint
  have hB : ∀ ij : J × J, ∃ B : ℕ, ij.1 ≠ ij.2 → ∀ (p : ℕ) [Fact p.Prime], B < p →
      ∀ ι : Qb →+* PadicAlgCl p, ‖ι (lam ij.1 - lam ij.2)‖ = 1 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨B, hB⟩ := padic_norm_eq_one_of_large_prime (lam i - lam j) (sub_ne_zero.mpr (inj.ne hij))
      exact ⟨B, fun _ => hB⟩
  choose Bf hBf using hB
  obtain ⟨p, hpF, hMp, r, hr⟩ := exists_large_prime_padic_root_of_separable g hsep hdeg (max m (Finset.univ.sup Bf))
  refine ⟨p, hpF, lt_of_le_of_lt (le_max_left _ _) hMp, fun ι => ⟨?_, ?_⟩⟩
  · let i : E →+* PadicAlgCl p := ι.comp (algebraMap E Qb)
    have hsplit : (g.map (algebraMap ℚ E)).Splits := Normal.splits inferInstance α
    have hgE0 : g.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hαint)
    have hroot : ((g.map (algebraMap ℚ E)).map i).IsRoot (algebraMap ℚ_[p] (PadicAlgCl p) r) := by
      rw [Polynomial.map_map]
      have e : i.comp (algebraMap ℚ E) =
          (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℚ ℚ_[p]) := RingHom.ext_rat _ _
      rw [e, ← Polynomial.map_map]
      apply Polynomial.IsRoot.map
      rw [IsRoot.def, eval_map_algebraMap]
      exact hr
    obtain ⟨y, hy⟩ := hsplit.mem_range_of_isRoot hgE0 hroot
    have hyroot : aeval y g = 0 := by
      rw [← hy, IsRoot.def, eval_map, eval₂_at_apply, map_eq_zero_iff i i.injective,
        eval_map_algebraMap] at hroot
      exact hroot
    have hyint : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    have hgy : g = minpoly ℚ y :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hαint) hyroot (minpoly.monic hαint)
    have h1 := IntermediateField.adjoin.finrank hαint
    rw [hα, IntermediateField.finrank_top'] at h1
    have h2 := IntermediateField.adjoin.finrank hyint
    rw [← hgy] at h2
    have htop : IntermediateField.adjoin ℚ {y} = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top
        (by rw [h2, IntermediateField.finrank_top', h1])
    let SE : IntermediateField ℚ E :=
      (((algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange).comap i).toIntermediateField (fun q => by
        show i (algebraMap ℚ E q) ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange
        rw [eq_ratCast, map_ratCast]
        exact ⟨(q : ℚ_[p]), map_ratCast _ q⟩)
    have hySE : y ∈ SE := by
      show i y ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange
      rw [hy]
      exact ⟨r, rfl⟩
    have hSE : (⊤ : IntermediateField ℚ E) ≤ SE := by
      rw [← htop]
      exact IntermediateField.adjoin_simple_le_iff.mpr hySE
    intro x hx
    have hxE : x ∈ E := IntermediateField.le_normalClosure K hx
    have hmem : (⟨x, hxE⟩ : E) ∈ SE := hSE IntermediateField.mem_top
    obtain ⟨t, ht⟩ := RingHom.mem_fieldRange.mp (show i ⟨x, hxE⟩ ∈
      (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange from hmem)
    exact ⟨t, ht⟩
  · intro i j hij
    rw [← map_sub]
    exact hBf (i, j) hij p (lt_of_le_of_lt
      (le_trans (Finset.le_sup (f := Bf) (Finset.mem_univ (i, j))) (le_max_right _ _)) hMp) ι

end MumfordTateTateForms
