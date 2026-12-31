import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.ZetaMoebius
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Lo B2
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k p : ℕ} [Fact p.Prime]
  {W : GL (Fin k) K → ZMod p} (F : Lo.Fr O π ψ)

variable (O π) in
def IsColengthRatio (I J : ℕ) (g : GL (Fin k) K) : Prop := ∃ c, Len O π c I ∧ Len O π (g * c) J

theorem isColengthRatio_biinvariant (I J) : isIntegralBiinvariant O (IsColengthRatio (k := k) O π I J) := fun g h a h' b ⟨c, d, e⟩ =>
  ⟨h'⁻¹ * c, (isIntegralBiinvariant_mul_left_iff (isIntegralBiinvariant_length _) _ (inv_mem b)).2 d, by rw [← mul_assoc, mul_inv_cancel_right, mul_assoc]; exact (isIntegralBiinvariant_mul_left_iff (isIntegralBiinvariant_length _) _ a).2 e⟩

theorem heckeZ_indicator_maximalCompact (n : ℕ) (g : GL (Fin k) K) : Zn O π n (fun c => if c ∈ IntegralGeneralLinearSubgroup O k then (1 : ZMod p) else 0) g = if Len O π g⁻¹ n then 1 else 0 := by
  obtain ⟨h, a, e⟩ := pieri_out (O := O) g⁻¹
  rw [Zn, finsum_eq_single _ ((g⁻¹ : GL (Fin k) K) : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k) fun c z => ?_, e, finsum_eq_if, mul_inv_cancel_left, if_pos a, isIntegralBiinvariant_mul_right_iff (isIntegralBiinvariant_length n) _ a]
  rw [if_neg fun q => z ?_, finsum_zero]
  rw [← c.out_eq', eq_comm, QuotientGroup.eq, inv_inv]; exact q

include F
theorem exists_colength_of_integral {c : GL (Fin k) K} (h : Lo.Int O c) : ∃ n, Len O π c n := by
  obtain ⟨n, e⟩ := F.2.2.1 _ c.det_ne_zero
  lift n to ℕ using (valuation_uniformizer_zpow_le_zpow_iff₂ F).1 (by rw [← e, zpow_zero, O.valuation_le_one_iff]; exact det_mem_of_integral_matrix h)
  exact ⟨n, h, by rw [e, zpow_natCast]⟩

theorem len_unique₂ {c : GL (Fin k) K} {i j} (a : Len O π c i) (b : Len O π c j) : i = j :=
  pow_right_injective₀ (zero_lt_iff.2 valuation_uniformizer_ne_zero₃) F.2.1.ne (a.2.symm.trans b.2)

theorem isColengthRatio_inverseTranspose_iff {I J} {g : GL (Fin k) K} : IsColengthRatio O π I J (InverseTransposeHom g) ↔ IsColengthRatio O π J I g := by
  have : IsColengthRatio O π I J (InverseTransposeHom g) ↔ IsColengthRatio O π I J g⁻¹ := by
    obtain ⟨n, h, hh, h', hh', -, rfl⟩ := (iwasawa_holds K O π Om ψ k F g).2
    rw [map_mul, map_mul, isIntegralBiinvariant_mul_mul_iff (isColengthRatio_biinvariant I J) _ ((inverseTransposeHom_mem_Kg_iff _).2 hh) ((inverseTransposeHom_mem_Kg_iff _).2 hh'), _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc,
      isIntegralBiinvariant_mul_mul_iff (isColengthRatio_biinvariant I J) _ (inv_mem hh') (inv_mem hh), show InverseTransposeHom (pw π n) = (pw π n)⁻¹ from Units.ext (Matrix.diagonal_transpose _)]
  exact this.trans ⟨fun ⟨c, a, b⟩ => ⟨_, b, by rwa [mul_inv_cancel_left]⟩, fun ⟨c, a, b⟩ => ⟨_, b, by rwa [inv_mul_cancel_left]⟩⟩

variable (hp : (Nat.card (κ O) : ZMod p) = 0)
include hp
theorem heckeZ_succ_eq_heckeT_one (R : IsRightIntegralInvariant₄ O W) (n g) : Zn O π (n + 1) W g = LocalHeckeOperator₄ O π 1 (Zn O π n W) g := by
  have := F.2.2.2.1
  have e := (zMu_holds K O π Om ψ k F (fun g => ((W g).cast : ℤ)) (n + 1) g fun g h a => by simp only [R g h a]).2.1
  have s : ∀ (S : Type) [Field S] (W : GL (Fin k) K → S) i j, LocalHeckeOperator₄ O π i (Zn O π j W) g =
      ∑ c ∈ (pieri_fin F i).toFinset, ∑ d ∈ (finite_cosets_length F j).toFinset, W (g * c.out * d.out) := fun S _ W i j =>
    (doubleCosetOperator_eq_sum (A := fun c => Len O π c i ∧ Lo.Int O (pw π 1 * c⁻¹)) (pieri_fin F i) _ g).trans
      (Finset.sum_congr rfl fun c _ => doubleCosetOperator_eq_sum (A := fun c => Len O π c j) (finite_cosets_length F j) _ _)
  simp only [s, if_neg n.succ_ne_zero] at e
  have e2 : ∑ j ∈ Finset.range (n + 1 + 1), (-1) ^ j * (Nat.card (κ O) : ℤ) ^ j.choose 2 *
      ∑ c ∈ (pieri_fin F j).toFinset, ∑ d ∈ (finite_cosets_length F (n + 1 - j)).toFinset, ((W (g * c.out * d.out)).cast : ℤ) = 0 :=
    Int.cast_injective (α := Om) (by simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_zero] using e)
  have e3 := congrArg (Int.cast : ℤ → ZMod p) e2
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_zero, ZMod.intCast_zmod_cast, ← s, hp] at e3
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.choose_pos (by omega)).ne']; simp] at e3
  have e4 : LocalHeckeOperator₄ O π 0 (Zn O π (n + 1) W) g = _ := doubleCosetOperator_eq_self (A := fun c => Len O π c 0 ∧ Lo.Int O (pw π 1 * c⁻¹)) (fun c => ⟨fun h => length_zero_iff_mem_integralGeneralLinearSubgroup.1 h.1, fun h => ⟨length_zero_iff_mem_integralGeneralLinearSubgroup.2 h,
    integral_matrix_mul ((integral_uniformizerDiagonal_iff_nonneg F).2 zero_le_one) (int_of_mem_Kg (inv_mem h))⟩⟩) (doubleCosetOperator_rightInvariant (isIntegralBiinvariant_length _) R) g
  refine e4.symm.trans ?_
  exact Eq.symm (by simpa [neg_add_eq_zero] using e3)

theorem heckeModP_isAdelicFamily (R : IsRightIntegralInvariant₄ O W) (i j) : Zn O π i (Zn O π j W) = Zn O π (j + i) W := by
  have R' : IsRightIntegralInvariant₄ O (Zn O π j W) := doubleCosetOperator_rightInvariant (isIntegralBiinvariant_length _) R
  induction i with
  | zero => exact funext (doubleCosetOperator_eq_self (fun c => length_zero_iff_mem_integralGeneralLinearSubgroup) R')
  | succ i ih => funext g; rw [heckeZ_succ_eq_heckeT_one F hp R', ih, ← heckeZ_succ_eq_heckeT_one F hp R]; rfl

theorem heckeZ_const_one (hk : 1 ≤ k) (n) : Zn O π n (fun _ : GL (Fin k) K => (1 : ZMod p)) = fun _ => 1 := by
  induction n with
  | zero => exact funext (doubleCosetOperator_eq_self (W := fun _ => (1 : ZMod p)) (A := fun c => Len O π c 0) (fun c => length_zero_iff_mem_integralGeneralLinearSubgroup) fun _ _ _ => rfl)
  | succ n ih =>
    funext g
    have l : Len O π (pw π (1 : Fin k → ℤ)) (k - 1 + 1) := (length_uniformizerDiagonal_iff F).2 ⟨zero_le_one, by simp [hk]⟩
    have := heckeZ_succ_eq_heckeT_one F hp (W := fun c => if c ∈ IntegralGeneralLinearSubgroup O k then 1 else 0) (fun g h a => by simp only [mul_mem_cancel_right a]) (k - 1) (pw π 1)⁻¹
    rw [heckeZ_indicator_maximalCompact, inv_inv, if_pos l] at this
    rw [heckeZ_succ_eq_heckeT_one F hp fun _ _ _ => rfl, ih]
    refine Eq.trans (finsum_congr fun c => finsum_congr fun a => ?_) this.symm
    obtain ⟨m, b⟩ := exists_colength_of_integral F a.2
    have := length_mul_add b a.1
    rw [inv_mul_cancel_right] at this
    obtain rfl : m = k - 1 := Nat.add_right_cancel (len_unique₂ F this l)
    rw [heckeZ_indicator_maximalCompact, _root_.mul_inv_rev, inv_inv, ← pieriA_cen, if_pos b]

theorem heckeZ_indicator_colength (hk : 1 ≤ k) (I J) : Zn O π I (fun c : GL (Fin k) K => if Len O π c J then (1 : ZMod p) else 0) = fun g => if IsColengthRatio O π I J g then 1 else 0 := by
  funext g
  simp only [Zn, finsum_eq_if, ← ite_and]
  split_ifs with H
  swap
  · exact finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun a => H ⟨_, a⟩
  obtain ⟨a, h, hh, h', hh', -, rfl⟩ := (iwasawa_holds K O π Om ψ k F g).2
  obtain ⟨r, l1⟩ := exists_colength_of_integral F (integral_matrix_mul (int_of_mem_Kg (inv_mem hh')) ((integral_uniformizerDiagonal_iff_nonneg F).2 (negPart_nonneg a)))
  obtain ⟨s, l2⟩ := exists_colength_of_integral F (integral_matrix_mul (int_of_mem_Kg hh) ((integral_uniformizerDiagonal_iff_nonneg F).2 (posPart_nonneg a)))
  have e1 : ∀ c m, Len O π ((h'⁻¹ * pw π a⁻)⁻¹ * c) m → Len O π c (r + m) ∧ Len O π (h * pw π a * h' * c) (s + m) := fun c m b => by
    refine ⟨by simpa only [mul_inv_cancel_left] using length_mul_add l1 b, ?_⟩
    convert length_mul_add l2 b using 1
    rw [show a⁺ = a + a⁻ from (eq_add_of_sub_eq (posPart_sub_negPart a)), diagonalZpow_add]; group
  have e2 : ∀ c, Len O π c I → Len O π (h * pw π a * h' * c) J → ∃ m, Len O π ((h'⁻¹ * pw π a⁻)⁻¹ * c) m := fun c b d => by
    refine exists_colength_of_integral F ?_
    have x := integral_uniformizerDiagonal_inv_mul_mul_iff (O := O) (π := π) (h' * c)
    have b := integral_matrix_mul (int_of_mem_Kg hh') b.1
    have d := (x (-a) 0).1 (by
      convert integral_matrix_mul (int_of_mem_Kg (inv_mem hh)) d.1 using 1
      rw [← diagonalZpow_inv, uniformizerDiagonal_zero]; group)
    convert (x a⁻ 0).2 fun i j => ?_ using 1
    · rw [uniformizerDiagonal_zero]; group
    · rcases le_total (a i) 0 with q | q
      · simpa [negPart_of_nonpos q] using d i j
      · simpa [negPart_of_nonneg q] using isDivisibleByUniformizerPow_zero_iff_mem.2 (b i j)
  obtain ⟨c, b, d⟩ := H
  obtain ⟨n, q⟩ := e2 c b d
  obtain rfl := len_unique₂ F b (e1 _ _ q).1
  obtain rfl := len_unique₂ F d (e1 _ _ q).2
  refine Eq.trans ?_ ((doubleCosetOperator_mul_eq_finsum (W := fun _ => (1 : ZMod p)) (isIntegralBiinvariant_length (O := O) (π := π) n) (fun _ _ _ => rfl) 1 (h'⁻¹ * pw π a⁻)).symm.trans (congrFun (heckeZ_const_one F hp hk n) 1))
  refine finsum_congr fun e => if_congr ⟨fun y => ?_, e1 _ _⟩ rfl rfl
  obtain ⟨m, z⟩ := e2 _ y.1 y.2
  rwa [Nat.add_left_cancel (len_unique₂ F y.1 (e1 _ _ z).1)]

theorem finsum_isColengthRatio_add_left (hk : 1 ≤ k) (I J n) (g : GL (Fin k) K) : ∑ᶠ c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k, (if Len O π c.out n then (1 : ZMod p) else 0) *
    (if IsColengthRatio O π I J (g * c.out) then 1 else 0) = if IsColengthRatio O π (I + n) J g then 1 else 0 := by
  have := heckeModP_isAdelicFamily F hp (W := fun c : GL (Fin k) K => if Len O π c J then 1 else 0) (fun g h a => by simp only [isIntegralBiinvariant_mul_right_iff (isIntegralBiinvariant_length J) _ a]) n I
  rw [heckeZ_indicator_colength F hp hk, heckeZ_indicator_colength F hp hk] at this
  simpa only [Zn, finsum_eq_if, boole_mul] using congrFun this g

theorem finsum_isColengthRatio_add_right (hk : 1 ≤ k) (I J n) (g : GL (Fin k) K) : ∑ᶠ c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k, (if Len O π c.out⁻¹ n then (1 : ZMod p) else 0) *
    (if IsColengthRatio O π I J (g * c.out) then 1 else 0) = if IsColengthRatio O π I (J + n) g then 1 else 0 := by
  rw [← isColengthRatio_inverseTranspose_iff F, ← finsum_isColengthRatio_add_left F hp hk]
  refine (finsum_coset_out_reindex InverseTransposeHom inverseTransposeHom_inverseTransposeHom inverseTransposeHom_mem_Kg_iff (fun c : GL (Fin k) K => (if Len O π c⁻¹ n then (1 : ZMod p) else 0) * (if IsColengthRatio O π I J (g * c) then 1 else 0))
    fun x h a => ?_).symm.trans (finsum_congr fun c => ?_)
  · simp only [_root_.mul_inv_rev, isIntegralBiinvariant_mul_left_iff (isIntegralBiinvariant_length n) _ (inv_mem a), ← mul_assoc, isIntegralBiinvariant_mul_right_iff (isColengthRatio_biinvariant I J) _ a]
  · rw [len_inverseTransposeHom_inv_iff, ← isColengthRatio_inverseTranspose_iff F, map_mul, inverseTransposeHom_inverseTransposeHom]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
