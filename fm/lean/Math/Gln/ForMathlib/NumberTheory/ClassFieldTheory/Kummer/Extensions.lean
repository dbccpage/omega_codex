import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Basic
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.CongruenceSubgroups
import Gln.ForMathlib.NumberTheory.NumberField.GaloisExtensions
import Gln.ForMathlib.NumberTheory.NumberField.RootsOfUnityValuation

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
lemma exists_algebraMap_eq_of_pow_eq_one {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {r : L} (hr : r ^ n = 1) :
    ∃ s : K, s ^ n = 1 ∧ algebraMap K L s = r := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hr
  exact ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], by rw [map_pow, hi]⟩

omit [NumberField K] [NumberField L] in
theorem exists_rootsOfUnity_mul_of_pow_eq_pow (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (θ θ' : L) (h0 : θ ≠ 0)
    (h : θ' ^ n = θ ^ n) : ∃ η : rootsOfUnity n K, θ' = algebraMap K L ((η : Kˣ) : K) * θ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, hs, hs'⟩ := exists_algebraMap_eq_of_pow_eq_one hn hζ
    (show (θ' / θ) ^ n = 1 by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
  exact ⟨rootsOfUnity.mkOfPowEq s hs, by rw [rootsOfUnity.coe_mkOfPowEq, hs', div_mul_cancel₀ _ h0]⟩

omit [NumberField K] [NumberField L] in
theorem ne_zero_of_pow_eq_algebraMap {n : ℕ} (hn : 0 < n) {θ : L} {a : K} (h : θ ^ n = algebraMap K L a) (ha : a ≠ 0) :
    θ ≠ 0 :=
  ne_zero_pow hn.ne' (h ▸ (map_ne_zero _).2 ha)

theorem valuation_eq_one_of_pow_eq_algebraMap {n : ℕ} (hn : 0 < n) {θ : L} {a : K} (h : θ ^ n = algebraMap K L a)
    {w : NonzeroPrime L} (ha : (w.under (𝓞 K)).valuation K a = 1) : w.valuation L θ = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 (by rw [← map_pow, h, valuation_algebraMap_eq_under_pow, ha, one_pow])

lemma exists_apply_radical_eq_mul {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {θ : L} {a : K}
    (h : θ ^ n = algebraMap K L a) (ha : a ≠ 0) (ht : IntermediateField.adjoin K {θ} = ⊤)
    (g : Gal(L/K)) : ∃ s : K, s ^ n = 1 ∧ g θ = algebraMap K L s * θ ∧ (s = 1 → g = 1) := by
  obtain ⟨η, hη⟩ := exists_rootsOfUnity_mul_of_pow_eq_pow n hn ζ hζ θ (g θ) (ne_zero_of_pow_eq_algebraMap hn h ha)
    (by rw [← map_pow, h, AlgEquiv.commutes])
  exact ⟨_, (mem_rootsOfUnity' _ _).1 η.2, hη, fun h1 =>
    gal_ext_of_adjoin_simple_eq_top θ ht g 1 (by rw [hη, h1, map_one, one_mul]; rfl)⟩

omit [NumberField K] [NumberField L] in
theorem exists_kummerCharacter (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (θ : L) (x : Kˣ)
    (h : θ ^ n = algebraMap K L x) :
    ∃ ψ : Gal(L/K) →* rootsOfUnity n K, ∀ σ, σ θ = algebraMap K L ((ψ σ : Kˣ) : K) * θ := by
  have h0 := ne_zero_of_pow_eq_algebraMap hn h x.ne_zero
  have key : ∀ σ : Gal(L/K), ∃ η : rootsOfUnity n K, σ θ = algebraMap K L ((η : Kˣ) : K) * θ :=
    fun σ => exists_rootsOfUnity_mul_of_pow_eq_pow n hn ζ hζ θ (σ θ) h0 (by rw [← map_pow, h, AlgEquiv.commutes])
  choose ψ hψ using key
  refine ⟨MonoidHom.mk' ψ fun σ τ => ?_, hψ⟩
  apply Subtype.ext; apply Units.ext
  apply (algebraMap K L).injective
  apply mul_right_cancel₀ h0
  rw [← hψ, AlgEquiv.mul_apply, hψ τ, map_mul, AlgEquiv.commutes, hψ σ]
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  ring

open Polynomial in
theorem exists_kummerExtension (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : Kˣ) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsAbelianGalois K M) (θ : M),
      θ ^ n = algebraMap K M x ∧ IntermediateField.adjoin K {θ} = ⊤ := by
  let p : K[X] := X ^ n - C (x : K)
  let M := p.SplittingField
  have hsep : p.Separable := separable_X_pow_sub_C _ (by exact_mod_cast hn.ne') x.ne_zero
  have hG : IsGalois K M := IsGalois.of_separable_splitting_field hsep
  have hN : NumberField M := NumberField.of_module_finite K M
  have hp0 : p ≠ 0 := X_pow_sub_C_ne_zero hn _
  have hroot : ∀ y : M, y ∈ p.rootSet M ↔ y ^ n = algebraMap K M x := by
    intro y
    rw [mem_rootSet_of_ne hp0]
    simp [p, sub_eq_zero]
  obtain ⟨θ, hθ⟩ : ∃ θ : M, θ ^ n = algebraMap K M x := by
    obtain ⟨θ, hθ⟩ := (SplittingField.splits p).exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_sub_C hn]; exact_mod_cast hn.ne')
    refine ⟨θ, ?_⟩
    simpa [p, sub_eq_zero] using hθ
  have h0 := ne_zero_of_pow_eq_algebraMap hn hθ x.ne_zero
  have ht : IntermediateField.adjoin K {θ} = ⊤ := by
    rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.1
      (inferInstance : p.IsSplittingField K M)).2, IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨η, hη⟩ := exists_rootsOfUnity_mul_of_pow_eq_pow n hn ζ hζ θ y h0 (by rw [(hroot y).1 hy, hθ])
    rw [hη]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self K θ)
  obtain ⟨ψ, hψ⟩ := exists_kummerCharacter n hn ζ hζ θ x hθ
  have hc : IsMulCommutative Gal(M/K) := ⟨⟨fun σ τ => gal_ext_of_adjoin_simple_eq_top θ ht _ _ (by
    rw [hψ, hψ (τ * σ), map_mul, map_mul, mul_comm (ψ σ)])⟩⟩
  exact ⟨M, inferInstance, hN, inferInstance, { }, θ, hθ, ht⟩

theorem exists_split_of_valuation_sub_one_le (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : NonzeroPrime K) :
    ∃ k₀ : ℕ, ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (θ : M) (a : K),
      θ ^ n = algebraMap K M a → IntermediateField.adjoin K {θ} = ⊤ →
      v.valuation K (a - 1) ≤ WithZero.exp (-(k₀ : ℤ)) → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(M/K)) := by
  obtain ⟨D, hD⟩ := exists_exp_neg_le_valuation_sub_roots (v.valuation K) hn
  refine ⟨n * D + 1, fun M _ _ _ _ θ a hθ htop hk => ?_⟩
  have hlt : v.valuation K (a - 1) < WithZero.exp (-(D : ℤ)) ^ n := by
    refine hk.trans_lt ?_
    rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp, nsmul_eq_mul, mul_neg, ← Nat.cast_mul]
    omega
  have ha : v.valuation K a = 1 := valuation_eq_one_of_sub_one_lt_one v (hlt.trans_le (pow_le_one₀ zero_le (by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)))
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rw [isUnramifiedIn_and_isFrobeniusAbove_one_iff]
  intro w hw
  subst hw
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  set e := w.asIdeal.ramificationIdx (𝓞 K)
  have hB : ∀ r s : M, r ^ n = 1 → s ^ n = 1 → r ≠ s →
      WithZero.exp (-(D : ℤ)) ^ e ≤ w.valuation M (r - s) := by
    intro r s hr hs hne
    obtain ⟨r', hr', rfl⟩ := exists_algebraMap_eq_of_pow_eq_one hn hζ hr
    obtain ⟨s', hs', rfl⟩ := exists_algebraMap_eq_of_pow_eq_one hn hζ hs
    rw [← map_sub, valuation_algebraMap_eq_under_pow]
    exact pow_le_pow_left₀ zero_le (hD r' s' hr' hs' (fun h => hne (h ▸ rfl))) e
  obtain ⟨r, hr, hclose, -⟩ := exists_pow_eq_one_valuation_sub_mul_eq (w.valuation M) hn
    (hζ.map_of_injective (algebraMap K M).injective) θ _ hB (by
      rw [hθ, show (1 : M) = algebraMap K M 1 from (map_one _).symm, ← map_sub, valuation_algebraMap_eq_under_pow,
        ← pow_mul, mul_comm e n, pow_mul]
      exact pow_lt_pow_left₀ hlt zero_le (w.asIdeal.ramificationIdx_pos _).ne')
  obtain ⟨r', -, hr'⟩ := exists_algebraMap_eq_of_pow_eq_one hn hζ hr
  obtain ⟨s, hs, hgθ, htriv⟩ := exists_apply_radical_eq_mul hn hζ hθ ha0 htop g
  refine htriv (by_contra fun hne => ?_)
  have hg1 : w.valuation M (g θ - r) = w.valuation M (θ - r) := by
    rw [← valuation_apply_of_mem_stabilizer g w hg (θ - r), map_sub g, ← hr', AlgEquiv.commutes]
  have hθ1 := valuation_eq_one_of_pow_eq_algebraMap hn hθ ha
  have h2 : w.valuation M ((g θ - r) - (θ - r)) < WithZero.exp (-(D : ℤ)) ^ e :=
    Valuation.map_sub_lt _ (hg1 ▸ hclose) hclose
  rw [sub_sub_sub_cancel_right, hgθ, ← sub_one_mul, map_mul, hθ1, mul_one] at h2
  exact not_le.2 h2 (hB _ _ (by rw [← map_pow, hs, map_one]) (one_pow n)
    (fun h => hne ((algebraMap K M).injective (h.trans (map_one _).symm))))

theorem isUnramifiedIn_of_radical [IsGalois K L] (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (θ : L) (a : K)
    (h : θ ^ n = algebraMap K L a) (ht : IntermediateField.adjoin K {θ} = ⊤) (v : NonzeroPrime K)
    (ha : v.valuation K a = 1) (hv : ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}) : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  obtain ⟨w, rfl⟩ := exists_under_eq (L := L) v
  rw [isUnramifiedIn_under_iff_inertia_eq_bot, Subgroup.eq_bot_iff_forall]
  intro g hg
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨s, hs, hgθ, htriv⟩ := exists_apply_radical_eq_mul hn hζ h ha0 ht g
  refine htriv ?_
  obtain ⟨b, ⟨c, hc⟩, hbc⟩ := (w.under (𝓞 K)).exists_primeCompl_mul_eq_of_integer a ha.le
  have hc1 : (w.under (𝓞 K)).valuation K (c : K) = 1 :=
    (w.under (𝓞 K)).valuation_eq_one_iff_notMem.2 hc
  set C : L := algebraMap K L (c : K)
  have hint : IsIntegral ℤ (C * θ) := by
    refine IsIntegral.of_pow hn ?_
    rw [mul_pow, h, ← map_pow, ← map_mul]
    refine IsIntegral.algebraMap ?_
    rw [show ((c : K) ^ n * a) = (c : K) ^ (n - 1) * (a * (c : K)) by
      rw [mul_comm a, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]]
    exact (c.isIntegral_coe.pow _).mul (hbc ▸ b.isIntegral_coe)
  obtain ⟨t, ht'⟩ : ∃ t : 𝓞 L, (t : L) = C * θ := ⟨⟨_, hint⟩, rfl⟩
  have hlt : w.valuation L (((g • t - t : 𝓞 L)) : L) < 1 :=
    (w.valuation_lt_one_iff_mem _).2 (hg t)
  change w.valuation L (g (t : L) - (t : L)) < 1 at hlt
  rw [ht', map_mul g, AlgEquiv.commutes, hgθ, ← mul_sub, ← sub_one_mul, map_mul, map_mul,
    show (1 : L) = algebraMap K L 1 from (map_one _).symm, ← map_sub, valuation_algebraMap_eq_under_pow,
    valuation_algebraMap_eq_under_pow] at hlt
  have hθ1 := valuation_eq_one_of_pow_eq_algebraMap hn h ha
  rw [hc1, hθ1, one_pow, one_mul, mul_one] at hlt
  exact eq_one_of_pow_eq_one_of_valuation_sub_lt _ hn (valuation_natCast_eq_one n _ hv) hs
    (lt_of_pow_lt_pow_left₀ _ zero_le (hlt.trans_eq (one_pow _).symm))

theorem exists_split_of_mem_nthPowers_sup (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (S : Finset (NonzeroPrime K)) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k, k₀ ≤ k → ∀ T : Finset (NonzeroPrime K), ∀ x ∈ nthPowers K n ⊔ congruenceClosure T k,
      ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (θ : M),
      θ ^ n = algebraMap K M x → IntermediateField.adjoin K {θ} = ⊤ →
      ∀ v ∈ S, v ∈ T → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(M/K)) := by
  choose k₀ hk₀ using exists_split_of_valuation_sub_one_le n hn ζ hζ
  refine ⟨S.sup k₀ + 1, by omega, fun k hk T x hx M _ _ _ _ θ hθ ht v hvS hvT => ?_⟩
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
  have hy0 : algebraMap K M y ≠ 0 := by simp
  refine hk₀ v M (θ / algebraMap K M y) z ?_ ?_ ?_
  · rw [div_pow, hθ]
    simp only [powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    field_simp
  · rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    have := mul_mem (IntermediateField.mem_adjoin_simple_self K (θ / algebraMap K M y))
      (IntermediateField.algebraMap_mem _ (y : K))
    rwa [div_mul_cancel₀ _ hy0] at this
  · have : k₀ v ≤ S.sup k₀ := Finset.le_sup hvS
    exact (valuation_sub_one_le_of_mem_congruenceClosure T k (by omega) z hz v hvT).trans (exp_neg_natCast_anti (by omega))

end ClassFieldTheory
