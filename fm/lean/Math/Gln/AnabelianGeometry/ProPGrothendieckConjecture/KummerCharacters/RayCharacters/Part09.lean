import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.IntegersOfSmallNorm

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles IntermediateField
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
theorem norm_le_of_norm_lt_of_same_place [CharZero Ω] {τ τ' : Ω →+* ℂ_[p]} {w} (h : IsPlaceOfEmbedding₃ τ w) (h' : IsPlaceOfEmbedding₃ τ' w) (a : 𝓞 Ω) (b : ℕ) (l : ‖τ a‖ < ‖(b : ℂ_[p])‖) : ‖τ' a‖ ≤ ‖(b : ℂ_[p])‖ := by
  have : FiniteDimensional ℚ ℚ⟮a.1⟯ := adjoin.finiteDimensional (IsIntegral.tower_top (R := ℤ) a.2)
  have : NumberField ℚ⟮a.1⟯ := .of_module_finite ℚ _
  let i := algebraMap ℚ⟮a.1⟯ Ω
  obtain ⟨m, m1⟩ := isMaximal_and_prime_mem_of_embedding (Ov_olI_one (τ.comp i))
  generalize hv : olI (τ.comp i) 1 one_pos = v at m m1
  have o : IsPlaceOfEmbedding₃ (τ.comp i) v := hv ▸ Ov_olI_one _
  have o' : IsPlaceOfEmbedding₃ (τ'.comp i) v := fun z => (o z).trans ((h (algebraMap _ _ z)).symm.trans (h' _))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ (fun e : v = ⊥ => Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero (e.le m1)) (Localization.AtPrime v)
  let x : 𝓞 ℚ⟮a.1⟯ := ⟨AdjoinSimple.gen ℚ a.1, (CompatibilityTheory.isIntegral_algebraMap_iff i.injective).1 a.2⟩
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime v) x) (algebraMap (𝓞 ℚ⟮a.1⟯) _ b)
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj v.primeCompl c
  have k : ∀ y z : 𝓞 ℚ⟮a.1⟯, algebraMap _ (Localization.AtPrime v) y * c = algebraMap _ _ z → ∀ t : ℚ⟮a.1⟯ →+* ℂ_[p], IsPlaceOfEmbedding₃ t v → ‖t z‖ ≤ ‖t y‖ := fun y z u t ht => by
    have : z * s = y * r := IsLocalization.injective (Localization.AtPrime v) v.primeCompl_le_nonZeroDivisors (by rw [map_mul, map_mul, ← u, mul_assoc, e])
    have := congrArg (fun q : 𝓞 ℚ⟮a.1⟯ => ‖t q‖) this
    simp only [map_mul, norm_mul, norm_embedding_eq_one_of_notMem₂ ht s.2, mul_one] at this
    exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_embedding_ringOfIntegers_le_one₂ t r))
  rcases hc with u | u
  · have := k _ _ u _ o
    simp only [map_natCast] at this
    exact absurd this l.not_ge
  · have := k _ _ u _ o'
    simp only [map_natCast] at this
    exact this
theorem exists_root_norm_mul_norm_sub_one_le [IsAlgClosed Ω] (τ : Ω →+* ℂ_[p]) {n : ℕ} {ζ η : Ω} (hζ : IsPrimitiveRoot ζ (n + 1)) (h : ‖τ η‖ = 1) : ∃ ρ, ρ ^ (n + 1) = η ∧ ‖((n + 1 : ℕ) : ℂ_[p])‖ * ‖τ ρ - 1‖ ≤ ‖τ η - 1‖ := by
  obtain ⟨ρ, m, hm⟩ := (Polynomial.nthRoots (n + 1) η).toFinset.exists_min_image (fun ρ => ‖1 - τ ρ‖)
    ((IsAlgClosed.exists_pow_nat_eq η n.succ_pos).imp fun ρ e => by simpa using e)
  simp only [Multiset.mem_toFinset, Polynomial.mem_nthRoots n.succ_pos] at m hm
  refine ⟨ρ, m, ?_⟩
  have r1 : ‖τ ρ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n.succ_ne_zero).1 (by rw [← norm_pow, ← map_pow, m, h])
  have e1 := congrArg (fun q => ‖τ (Polynomial.eval 1 q)‖) (X_pow_sub_C_eq_prod hζ n.succ_pos m)
  have e2 := congrArg (fun q => ‖τ q‖) hζ.prod_one_sub_pow_eq_order
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, map_prod, norm_prod, map_sub, map_one, map_add, map_natCast] at e1 e2
  rw [norm_sub_rev, norm_sub_rev (τ η), e1, Finset.prod_range_succ', Nat.cast_succ, ← e2, pow_zero, one_mul]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
  rw [← mul_one ‖_‖, ← r1, ← norm_mul, show (1 - τ (ζ ^ (i + 1))) * τ ρ = 1 - τ (ζ ^ (i + 1) * ρ) + -(1 - τ ρ) by rw [map_mul]; ring]
  exact padicComplex_norm_add_le_of_le₆ le_rfl (by rw [norm_neg]; exact hm _ (by rw [mul_pow, m, ← pow_mul, mul_comm (i + 1), pow_mul, hζ.1, one_pow, one_mul]))
theorem norm_log_eq_norm_sub_one {lg : ℂ_[p] → ℂ_[p]} (H : IsPadicLogOnNormOne lg) {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : ‖lg u‖ = ‖u - 1‖ := by
  have a := norm_padicLog_sub_le_half H h
  have b := IsUltrametricDist.norm_add_le_max (lg u) (-(lg u - (u - 1)))
  have c := padicComplex_norm_add_le_of_le₆ (a.trans (half_le_self (norm_nonneg _))) (le_refl ‖u - 1‖)
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at b
  rw [sub_add_cancel] at c
  exact c.antisymm ((le_max_iff.1 b).elim id fun d => by linarith [norm_nonneg (lg u)])
theorem kummerCharacterUnitLogarithm_of_properties : KummerCharacterProperties → KummerCharacterUnitLogarithm := by
  intro ky p _ Ω _ _ _ hp κ lg τ w n ε c g km H o gw g1 gε rel
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have p2 := two_le_prime_cast_real (p := p)
  have p0 : (0 : ℝ) < p := by linarith
  have u1 : ∀ x : (𝓞 Ω)ˣ, ‖τ (x : 𝓞 Ω)‖ = 1 := fun x => norm_embedding_eq_one_of_notMem₂ o fun m => (isMaximal_and_prime_mem_of_embedding o).1.ne_top (Ideal.eq_top_of_isUnit_mem _ m x.isUnit)
  have x0 : ∀ x : (𝓞 Ω)ˣ, ((x : 𝓞 Ω) : Ω) ≠ 0 := fun x e => by simpa [e] using u1 x
  choose M M0 hM using fun i => exists_norm_pow_sub_one_le_zpow_neg_two (u1 (ε i))
  have hN : ∀ i, ‖τ (ε i : 𝓞 Ω) ^ ∏ j, M j - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun i => by
    obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ i)
    rw [e, pow_mul]; exact norm_pow_sub_one_le_zpow_neg_two (hM i) d
  have N0 : ∏ j, M j ≠ 0 := (Finset.prod_pos fun j _ => M0 j).ne'
  generalize ∏ j, M j = N at hN N0
  let P : (𝓞 Ω)ˣ → ℤ_[p] × ℂ_[p] → Prop := fun x y => g (x : 𝓞 Ω) = (x : 𝓞 Ω) ∧ (κ (x : 𝓞 Ω) g, lg (τ (x : 𝓞 Ω))) = y
  have P1 : P 1 0 := ⟨by simp, Prod.ext (((ky p Ω hp κ km _ (x0 1)).2 g g1 (by simp)).2.2.1 (by simp)) (by simpa using padicLog_pow_of_norm_eq_one₂ H (u1 1) 0)⟩
  have Pm : ∀ x y x' y', P x y → P x' y' → P (x * x') (y + y') := by
    rintro x _ x' _ ⟨a, rfl⟩ ⟨a', rfl⟩
    exact ⟨by simp [a, a'], Prod.ext (by simpa using ((ky p Ω hp κ km _ (x0 x)).2 g g1 a).2.1 _ (x0 x') a') (by simpa using H.1 _ _ (u1 x) (u1 x'))⟩
  have Pp : ∀ x y (m : ℕ), P x y → P (x ^ m) (m • y) := fun x y m h => by
    induction m with
    | zero => simpa using P1
    | succ m ih => rw [pow_succ, succ_nsmul]; exact Pm _ _ _ _ ih h
  refine (mul_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun k => ?_)).resolve_left (Nat.cast_ne_zero.2 N0)
  choose d hd using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec (k + 1) (c i))
  generalize ha : (fun i => (c i).appr (k + 1)) = a
  replace hd : ∀ i, (a i : ℤ_[p]) = c i - p ^ (k + 1) * d i := fun i => by rw [← hd, ← ha]; ring
  have all : ∀ s : Finset (Fin n), P (∏ i ∈ s, ε i ^ (N * a i)) (∑ i ∈ s, (N * a i) • (κ (ε i : 𝓞 Ω) g, lg (τ (ε i : 𝓞 Ω)))) ∧ ‖τ ((∏ i ∈ s, ε i ^ (N * a i) : (𝓞 Ω)ˣ) : 𝓞 Ω) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨P1, by simp⟩
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine ⟨Pm _ _ _ _ (Pp _ _ _ ⟨gε i, rfl⟩) ih.1, ?_⟩
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, pow_mul] using norm_mul_sub_one_le_zpow_neg_two (norm_pow_sub_one_le_zpow_neg_two (hN i) (a i)) ih.2
  obtain ⟨⟨gη, e⟩, nη⟩ := all Finset.univ
  generalize ∏ i, ε i ^ (N * a i) = η at gη e nη
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, nsmul_eq_mul, Nat.cast_mul] at e1 e2
  have b1 : ‖τ (η : 𝓞 Ω) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ (k + 1) * (p : ℝ) ^ (-2 : ℤ) := by
    have : lg (τ (η : 𝓞 Ω)) = -(p ^ (k + 1) * ∑ i, (d i : ℚ_[p]) • lg (τ (ε i : 𝓞 Ω) ^ N)) := by
      rw [e2, ← zero_sub, ← mul_zero (N : ℂ_[p]), ← rel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (a i : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (c i) - p ^ (k + 1) * algebraMap ℚ_[p] ℂ_[p] (d i) := by
        have := congrArg ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) (hd i)
        rwa [map_natCast, map_sub, map_mul, map_pow, map_natCast] at this
      rw [padicLog_pow_of_norm_eq_one₂ H (u1 _), Algebra.smul_def, Algebra.smul_def, this]; ring
    rw [← norm_log_eq_norm_sub_one H nη, this, norm_neg, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_) (by positivity)
    rw [norm_smul, norm_log_eq_norm_sub_one H (hN i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (d i).2).trans (hN i)
  obtain ⟨ζ, hζ, hk⟩ := km k
  have q0 : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨ρ, r1, r2⟩ := exists_root_norm_mul_norm_sub_one_le τ (n := p ^ k - 1) (by rwa [Nat.sub_one_add_one q0]) (u1 η)
  rw [Nat.sub_one_add_one q0] at r1 r2
  have n2 : ‖((p ^ 2 : ℕ) : ℂ_[p])‖ = (p : ℝ) ^ (-2 : ℤ) := by rw [Nat.cast_pow, norm_pow, norm_p_padicComplex₂, inv_pow, zpow_neg]; rfl
  have r3 : ‖τ ρ - 1‖ < (p : ℝ) ^ (-2 : ℤ) := by
    have := r2.trans b1
    rw [Nat.cast_pow, norm_pow, pow_succ, mul_assoc, norm_p_padicComplex₂] at this
    exact (le_of_mul_le_mul_left this (by positivity)).trans_lt (mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)))
  have cz : CharZero Ω := algebraRat.charZero Ω
  have r4 := norm_le_of_norm_lt_of_same_place o (τ' := τ.comp g) (fun z => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), gw]; exact o _) (⟨ρ, IsIntegral.of_pow (Nat.pos_of_ne_zero q0) (r1 ▸ η.1.2)⟩ - 1) (p ^ 2) (by rw [n2]; exact (congrArg (‖·‖) ((map_sub τ ρ 1).trans (by rw [map_one]))).trans_lt r3)
  have ρ0 : ρ ≠ 0 := fun e => x0 η (by rw [← r1, e, zero_pow q0])
  have r5 := hk ρ g ρ0 g1 (by rw [r1, gη])
  rw [r1] at r5
  generalize hv : PadicInt.toZModPow k (κ (η : 𝓞 Ω) g) = v at r5
  have r6 : ‖τ (ζ ^ v.val) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [← mul_one ‖_‖, ← norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one r3.le).2, ← norm_mul, show (τ (ζ ^ v.val) - 1) * τ ρ = τ (g ρ) - 1 + -(τ ρ - 1) by rw [r5, map_mul]; ring]
    exact padicComplex_norm_add_le_of_le₆ (by rw [← n2, ← map_one τ, ← map_one g, ← map_sub, ← map_sub]; exact r4) (by rw [norm_neg]; exact r3.le)
  have r7 := padicLog_pow_of_norm_eq_one₂ H (norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one r6).2) (p ^ k)
  rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.1, one_pow, show lg (τ 1) = 0 from congrArg Prod.snd P1.2] at r7
  have r8 := norm_log_eq_norm_sub_one H r6
  rw [(mul_eq_zero.1 r7.symm).resolve_left (Nat.cast_ne_zero.2 q0), norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, map_eq_one_iff _ τ.injective, hζ.pow_eq_one_iff_dvd] at r8
  have : NeZero (p ^ k) := ⟨q0⟩
  rw [map_zero, ← (ZMod.val_eq_zero v).1 (Nat.eq_zero_of_dvd_of_lt r8 v.val_lt), ← hv, ← e1.symm, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]
  rw [hd, pow_succ]
  simp only [map_mul, map_sub, z]
  ring
end ProPGrothendieck.KummerCharacters₂.E
