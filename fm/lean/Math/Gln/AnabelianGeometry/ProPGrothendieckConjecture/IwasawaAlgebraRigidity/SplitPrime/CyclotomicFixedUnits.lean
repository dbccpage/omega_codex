import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.NormaliserStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityDistance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
open Polynomial ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.ForallProSigmaSurfaceQuotients IntermediateField IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime]
theorem local_cyclotomicCharacter_surjective : Function.Surjective (cy p ℚ_[p] (Qb p)) := fun u => by
  have hc := (isCompact_range (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qb p)))).isClosed
  obtain ⟨g, e⟩ : (u : ℤ_[p]) ∈ _ := hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ (k + 1))
    have pr := hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow (k + 1)).toMonoidHom u))
    obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ_[p]) ((pr.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p k)).symm.trans (hζ.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p k)))
    have h := cyclotomicCharacter.spec p (n := k + 1) (MulSemiringAction.toRingAut (G0 p) _ g) ζ hζ.pow_eq_one
    have e := ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hg.symm.trans h))
    refine ⟨_, ⟨g, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact (((toZModPow_eq_iff_norm_sub_le₃ (k + 1) _ _).1 e).trans (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hk)
  exact ⟨g, Units.ext e⟩
theorem map_root_of_unity_eq_pow_cyclotomicCharacter (g : G0 p) {ζ : Qb p} (h : ζ ^ p = 1) : g ζ = ζ ^ (PadicInt.toZMod (cy p ℚ_[p] (Qb p) g : ℤ_[p])).val := by
  have e : g ζ = ζ ^ (PadicInt.toZModPow 1 (cy p ℚ_[p] (Qb p) g : ℤ_[p])).val := cyclotomicCharacter.spec p (n := 1) (MulSemiringAction.toRingAut (G0 p) _ g) ζ (by rwa [pow_one])
  generalize (cy p ℚ_[p] (Qb p) g : ℤ_[p]) = x at e ⊢
  have : x - (PadicInt.toZModPow 1 x).val ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at this
  rw [this, ZMod.val_natCast, ← pow_eq_pow_mod _ h, e]
theorem padicAlgCl_norm_add_lt {x y : Qb p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c := (norm_add_le_max x y).trans_lt (max_lt a b)
theorem padicAlgCl_norm_sub_lt {x y : Qb p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := by rw [sub_eq_add_neg]; exact padicAlgCl_norm_add_lt a (by rwa [norm_neg])
theorem padicAlgCl_norm_mul_lt_of_le_one {x y : Qb p} {c : ℝ} (a : ‖x‖ ≤ 1) (b : ‖y‖ < c) : ‖x * y‖ < c := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) a).trans_lt b
theorem norm_pow_sub_pow_lt_one {x y : Qb p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + y ^ n * (x - y) by ring]
    exact padicAlgCl_norm_add_lt (padicAlgCl_norm_mul_lt_of_le_one a i) (padicAlgCl_norm_mul_lt_of_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) b) h)
theorem norm_pow_sub_one_sub_mul_lt {w : Qb p} {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (h : ‖w - 1‖ ≤ s) (k : ℕ) : ‖w ^ k - 1 - k * (w - 1)‖ < s := by
  rw [← geom_sum_mul, ← sub_mul, norm_mul]
  exact (mul_le_mul ((norm_pow_sub_one_and_geom_sum_le (h.trans s1.le) k).2.trans h) h (norm_nonneg _) s0.le).trans_lt (mul_lt_of_lt_one_left s0 s1)
theorem padicAlgCl_norm_natCast_eq_one₂ {m : ℕ} (h : ¬ p ∣ m) : ‖(m : Qb p)‖ = 1 := by rwa [norm_natCast_eq_padic_norm, Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
variable {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p)
include hζ
theorem norm_primitiveRoot_sub_one_pos₂ : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (hζ.ne_one hp.out.one_lt))
theorem norm_primitiveRoot_sub_one_lt_one₂ : ‖ζ - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ (n := 1) (by rw [pow_one, hζ.pow_eq_one])
theorem norm_primitiveRoot_pow_sub_one₂ {k : ℕ} (h : ¬ p ∣ k) : ‖ζ ^ k - 1‖ = ‖ζ - 1‖ := by
  have a := norm_pow_sub_one_sub_mul_lt (norm_primitiveRoot_sub_one_pos₂ hζ) (norm_primitiveRoot_sub_one_lt_one₂ hζ) le_rfl k
  have b : ‖(k : Qb p) * (ζ - 1)‖ = ‖ζ - 1‖ := by rw [norm_mul, padicAlgCl_norm_natCast_eq_one₂ h, one_mul]
  have := norm_add_eq_max_of_norm_ne_norm (a.trans_eq b.symm).ne
  rwa [sub_add_cancel, b, max_eq_right a.le] at this
theorem norm_algebraMap_eq_norm_zeta_sub_one_zpow {c : ℚ_[p]} (h : c ≠ 0) : ∃ v : ℤ, ‖algebraMap _ (Qb p) c‖ = ‖ζ - 1‖ ^ (((p - 1 : ℕ) : ℤ) * v) := by
  have e : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
    have q := Nat.sub_add_cancel hp.out.one_le
    have := congrArg norm (IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := p - 1) (μ := ζ) (by rwa [q]))
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, q, norm_natCast_eq_padic_norm, Padic.norm_p, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖ζ - 1‖) fun k m => by
      rw [norm_sub_rev, norm_primitiveRoot_pow_sub_one₂ hζ (Nat.not_dvd_of_pos_of_lt k.succ_pos (by have := Finset.mem_range.1 m; omega))]] at this
    simpa using this
  exact ⟨c.valuation, by rw [norm_algebraMap', Padic.norm_eq_zpow_neg_valuation h, zpow_mul, zpow_natCast, e, inv_zpow']⟩
theorem eq_of_norm_mul_uniformizer_pow_eq {c d : ℚ_[p]} (h : c ≠ 0) {i k : ℕ} (a : i < p - 1) (b : k < p - 1) (e : ‖algebraMap _ (Qb p) c * (ζ - 1) ^ i‖ = ‖algebraMap _ (Qb p) d * (ζ - 1) ^ k‖) : i = k := by
  have r0 := norm_primitiveRoot_sub_one_pos₂ hζ
  have : d ≠ 0 := by
    rintro rfl
    simp [h, r0.ne'] at e
  obtain ⟨v, hv⟩ := norm_algebraMap_eq_norm_zeta_sub_one_zpow hζ h
  obtain ⟨w, hw⟩ := norm_algebraMap_eq_norm_zeta_sub_one_zpow hζ this
  rw [norm_mul, norm_mul, hv, hw, norm_pow, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ r0.ne', ← zpow_add₀ r0.ne', zpow_right_inj₀ r0 (norm_primitiveRoot_sub_one_lt_one₂ hζ).ne] at e
  have := congrArg (· % ((p - 1 : ℕ) : ℤ)) e
  simp only [Int.mul_add_emod_self_left] at this
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
  omega
theorem exists_norm_aeval_eq_norm_term {f : ℚ_[p][X]} (h : f ≠ 0) (d : f.natDegree < p - 1) : ∃ i ∈ f.support, ‖aeval (ζ - 1) f‖ = ‖algebraMap _ (Qb p) (f.coeff i) * (ζ - 1) ^ i‖ := by
  have n := nonempty_support_iff.2 h
  rw [aeval_def, eval₂_eq_sum, sum_def, norm_sum_eq_sup'_of_pairwise_ne n fun i a k b o e => o (eq_of_norm_mul_uniformizer_pow_eq hζ (mem_support_iff.1 a)
    ((le_natDegree_of_mem_supp _ a).trans_lt d) ((le_natDegree_of_mem_supp _ b).trans_lt d) e)]
  exact Finset.exists_mem_eq_sup' n _
theorem exists_eq_aeval_primitiveRoot_sub_one {x : Qb p} (h : ∀ g : G0 p, g ζ = ζ → g x = x) : ∃ f : ℚ_[p][X], f.natDegree < p - 1 ∧ x = aeval (ζ - 1) f := by
  have m : x ∈ ℚ_[p]⟮ζ⟯ := (InfiniteGalois.fixedField_fixingSubgroup _).le ((mem_fixedField_iff _ _).2 fun g o => h g ((IntermediateField.mem_fixingSubgroup_iff _ _).1 o _ (mem_adjoin_simple_self _ _)))
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ
  obtain ⟨f, a, b⟩ := (adjoin.powerBasis i).exists_eq_aeval ⟨x, m⟩
  have : NeZero (p : Qb p) := ⟨l1_p0⟩
  rw [adjoin.powerBasis_dim, ← hζ.minpoly_eq_cyclotomic_of_irreducible (by simpa using AbsoluteGenusZero.N.s1_irr p 0), natDegree_cyclotomic, Nat.totient_prime hp.out] at a
  refine ⟨f.comp (X + C 1), by rwa [natDegree_comp, natDegree_X_add_C, mul_one], ?_⟩
  have := congrArg (algebraMap _ (Qb p)) b
  rw [← aeval_algebraMap_apply, adjoin.powerBasis_gen, AdjoinSimple.algebraMap_gen] at this
  simpa [aeval_comp] using this
theorem exists_norm_eq_zpow_of_fixed {x : Qb p} (h : ∀ g : G0 p, g ζ = ζ → g x = x) (o : x ≠ 0) : ∃ n : ℤ, ‖x‖ = ‖ζ - 1‖ ^ n := by
  obtain ⟨f, a, rfl⟩ := exists_eq_aeval_primitiveRoot_sub_one hζ h
  obtain ⟨i, b, c⟩ := exists_norm_aeval_eq_norm_term hζ (fun e => o (by simp [e])) a
  obtain ⟨v, hv⟩ := norm_algebraMap_eq_norm_zeta_sub_one_zpow hζ (mem_support_iff.1 b)
  exact ⟨_, by rw [c, norm_mul, hv, norm_pow, ← zpow_natCast, ← zpow_add₀ (norm_primitiveRoot_sub_one_pos₂ hζ).ne']⟩
theorem exists_nat_norm_sub_lt_one_of_fixed {x : Qb p} (h : ∀ g : G0 p, g ζ = ζ → g x = x) (o : ‖x‖ ≤ 1) : ∃ c : ℕ, ‖x - c‖ < 1 := by
  obtain ⟨f, a, rfl⟩ := exists_eq_aeval_primitiveRoot_sub_one hζ h
  have e : aeval (ζ - 1) f = aeval (ζ - 1) (f.erase 0) + algebraMap _ _ (f.coeff 0) := by
    conv_lhs => rw [← monomial_add_erase f 0]
    simp [add_comm]
  have : ‖aeval (ζ - 1) (f.erase 0)‖ < 1 ∧ ‖f.coeff 0‖ ≤ 1 := by
    rcases eq_or_ne (f.erase 0) 0 with z | z
    · simpa [e, z] using o
    have a' := (natDegree_le_natDegree (degree_erase_le f 0)).trans_lt a
    obtain ⟨i, b, c⟩ := exists_norm_aeval_eq_norm_term hζ z a'
    have n : ∀ d : ℚ_[p], ‖aeval (ζ - 1) (f.erase 0)‖ ≠ ‖algebraMap _ (Qb p) d‖ := fun d q => by
      obtain rfl := eq_of_norm_mul_uniformizer_pow_eq hζ (mem_support_iff.1 b) ((le_natDegree_of_mem_supp _ b).trans_lt a') (k := 0) (d := d) (by omega) (by rw [← c, q, pow_zero, mul_one])
      simp at b
    rw [e, norm_add_eq_max_of_norm_ne_norm (n _), max_le_iff, norm_algebraMap'] at o
    exact ⟨o.1.lt_of_ne (by simpa using n 1), o.2⟩
  refine ⟨PadicInt.zmodRepr ⟨_, this.2⟩, ?_⟩
  rw [e, add_sub_assoc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), ← map_sub]
  exact padicAlgCl_norm_add_lt this.1 (by rw [norm_algebraMap']; exact PadicInt.norm_sub_zmodRepr_lt_one ⟨_, this.2⟩)
theorem norm_pow_pred_sub_one_lt_one_of_fixed {x : Qb p} (h : ∀ g : G0 p, g ζ = ζ → g x = x) (o : ‖x‖ = 1) : ‖x ^ (p - 1) - 1‖ < 1 := by
  obtain ⟨c, e⟩ := exists_nat_norm_sub_lt_one_of_fixed hζ h o.le
  have d : ∀ m : ℕ, p ∣ m → ‖(m : Qb p)‖ < 1 := by
    rintro _ ⟨m, rfl⟩
    rw [Nat.cast_mul, mul_comm]
    exact padicAlgCl_norm_mul_lt_of_le_one (norm_natCast_le_one _ m) norm_natCast_p_lt_one
  have n : ¬ p ∣ c := fun q => by simpa [o] using padicAlgCl_norm_add_lt e (d c q)
  have m : 1 ≤ c ^ (p - 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (l1_ne n))
  have := padicAlgCl_norm_add_lt (norm_pow_sub_pow_lt_one o.le (norm_natCast_le_one _ c) e (p - 1)) (d _ ((Nat.modEq_iff_dvd' m).1
    (Nat.totient_prime hp.out ▸ Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 n).symm).symm))
  simpa [Nat.cast_sub m] using this
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
