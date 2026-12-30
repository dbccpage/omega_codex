import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.LocalWeights
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermLemmas
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2 Finset.HasAntidiagonal
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {V : P ka K} {t : Kˣ} {N : B.HDiv ka K}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem sum_translation_positiveHeckeWeight_eq_nsmul (hZ : Lo.ZMu) (hQ : OrbitSumCombinatorics.SubspaceSumOverFiniteField) (hG : G1) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (ht : B.IsUnif V (t : K)) (k : ℕ) :
    (∀ n, {c : GL (Fin k) K ⧸ Kx k V | (ColengthIndicator V t n c.out : Om) ≠ 0}.Finite) ∧ (∀ n, {c : GL (Fin k) K ⧸ Kx k V | (HeckeWeightOfPosIndex V n c.out : Om) ≠ 0}.Finite) ∧
    ∀ (G : Type) [Group G] (i : GL (Fin k) K →* G) (f : G → Om) (g : G), (∀ c, ∀ h ∈ Kx k V, f (g * i (c * h)) = f (g * i c)) → ∀ n,
      ∑ p ∈ antidiagonal n, WeightedTranslationOperator i (Kx k V) (ColengthIndicator V t p.1) (WeightedTranslationOperator i (Kx k V) (HeckeWeightOfPosIndex V p.2) f) g = n • WeightedTranslationOperator i (Kx k V) (ColengthIndicator V t n) f g := by
  obtain ⟨hq, ψ', hL, -⟩ := (hG ka K Om gen K0 om ψ k F).1 V t ht
  have := hL.1
  have := F.2.2.1
  have Z := hZ K V.1 t Om ψ' k hL
  have f0 : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | Lo.Len V.1 t c.out n}.Finite := fun n => (Z 0 n 1 fun _ _ _ => rfl).1
  have f1 : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | (ColengthIndicator V t n c.out : Om) ≠ 0}.Finite := fun n => (f0 n).subset fun c h => by
    by_contra e; exact h (if_neg e)
  have f2 : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | (HeckeWeightOfPosIndex V n c.out : Om) ≠ 0}.Finite := fun n => (f0 n).subset fun c h => len_of_positiveHeckeWeight_ne_zero ht h
  have f3 : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | (SignedHeckeWeight V t n c.out : Om) ≠ 0}.Finite := fun n => (f0 n).subset fun c h => by
    by_contra e; exact h (if_neg fun a => e a.1)
  refine ⟨f1, f2, fun G _ i f g hf n => ?_⟩
  have := sum_antidiagonal_eq_nsmul_of_inverse_series (fun n => WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (SignedHeckeWeight V t n)) (fun n => WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (ColengthIndicator V t n))
    (fun n => WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (HeckeWeightOfPosIndex V n)) (weightedTranslationOperator_injective _ fun c => ?_) (Lo.IsRightIntegralInvariant₄ V.1) (fun c => f (g * i c)) hf
    (fun n x h hh => ?_) (fun n W hW => funext fun x => ?_) (fun n => funext fun x => ?_) n
  · simpa [weightedTranslationOperator_apply _ (f1 _), weightedTranslationOperator_apply _ (f2 _), mul_assoc] using congrFun this 1
  · simp only [SignedHeckeWeight, colength_zero_iff_mem_maximalCompact, pow_zero, Nat.choose_zero_succ, mul_one]
    refine if_congr (and_iff_left_of_imp fun h => isIntegralAtPlace_mul (fun a b => ?_) (mem_kx_iff_isIntegralAtPlace.1 h).2) rfl rfl
    rw [uniformizerDiagonal_val₃, diagonal_apply]
    split_ifs
    · simpa using (V.1.valuation_le_one_iff _).1 ht.1.le
    · exact zero_mem _
  · simp only [weightedTranslationOperator_apply _ (f2 _), mul_assoc]
    exact finsum_weight_mul_left_of_mem (W := fun c => f (g * i (x * c))) positiveHeckeWeight_biinvariant (fun a b d => by rw [← mul_assoc x, hf _ b d]) h hh
  · have := (Z W n x hW).2.1
    rw [Finset.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ite_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
    simp only [weightedTranslationOperator_apply _ (f1 _), weightedTranslationOperator_apply _ (f3 _), Lo.LocalHeckeOperator₄, Lo.Zn, finsum_eq_if, SignedHeckeWeight, ColengthIndicator, ite_mul, one_mul, zero_mul]
    rw [mul_finsum]
    simp only [mul_ite, mul_zero]
    rfl
  · have f4 : ∀ p ∈ antidiagonal n, {m : GL (Fin k) K ⧸ Kx k V | ∃ c, (SignedHeckeWeight V t p.1 c * ColengthIndicator V t p.2 (c⁻¹ * m.out) : Om) ≠ 0}.Finite :=
      fun p _ => (f0 _).subset fun m ⟨c, h⟩ => (colength_of_weight_mul_indicator_ne_zero h).2.2
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun p hp => congrArg (p.1 • ·)
      (weightedTranslationOperator_comp_eq_convolution (W := fun c => f (g * i c)) (f3 p.1) (f1 p.2) (fun a b d => (colengthIndicator_biinvariant a b d).2) hf x (f4 p hp)), weightedTranslationOperator_apply _ (f2 _)]
    simp only [positiveHeckeWeight_eq_neg_sum_antidiagonal ht F.2.1 hQ hq f0, neg_mul, finsum_neg_distrib, Finset.sum_mul, nsmul_eq_mul, mul_assoc]
    rw [finsum_sum_comm]
    · simp only [← mul_finsum]; rfl
    · refine fun p hp => (f4 p hp).subset fun m hm => ?_
      by_contra e
      refine left_ne_zero_of_mul (right_ne_zero_of_mul hm) (finsum_eq_zero_of_forall_eq_zero fun c => ?_)
      by_contra e'; exact e ⟨_, e'⟩

theorem au_top_weighted_coset_sum {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) (hV : N V = 0) {w : GL (Fin k) K → Om}
    (hw : ∀ y, ∀ h ∈ Kx k V, w (h * y) = w y ∧ w (y * h) = w y) :
    IsLeftRightInvariantOfLevel ⊤ N fun g => ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, w c.out * φ (g * Pi.mulSingle V c.out) := by
  refine ⟨h.1, fun g a γ _ x b => Eq.trans (finsum_congr fun c => ?_)
    (finsum_weight_mul_left_of_mem (W := fun c => φ (g * Pi.mulSingle V c)) hw (automorphic_mul_mulSingle_mul_of_mem h hV a) (x V) (b V).1)⟩
  rw [← h.2 _ (ad_mul a (ad_single V _)) γ trivial (Function.update x V 1) fun W => ?_]
  · congr 2
    funext W
    by_cases e : W = V
    · subst e; simp [mul_assoc]
    · simp [e]
  · by_cases e : W = V
    · subst e; simpa using cong_one _ _
    · simpa [e] using b W

theorem sum_ct_eq_of_linear_relation (hC : C0) (h1 : F1) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {I : Type} (T : Finset I) (a : I → Om) (f : I → Fam ka K k → Om)
    (c : Om) (φ : Fam ka K k → Om) (hf : ∀ i, IsLeftRightInvariantOfLevel ⊤ N (f i)) (hφ : IsLeftRightInvariantOfLevel ⊤ N φ) (e : ∀ g, IsAdelicFamily g → ∑ i ∈ T, a i * f i g = c * φ g) (j : ℕ) {g} (hg : IsAdelicFamily g) :
    ∑ i ∈ T, a i * ct j (f i) g = c * ct j φ g := by
  have s := fun (φ : Fam ka K k → Om) (a : IsLeftRightInvariantOfLevel ⊤ N φ) u => ((hC ka K Om gen K0 om ψ k F N φ).2 j).2 g u ⟨a.1, fun g x γ _ => a.2 g x γ trivial⟩ hg
  have s' := fun φ a => (s φ a 0 fun _ => zero_mem _).1
  have H := h1 ka K Om gen K0 om ψ k F (Fin k × Fin k)
  have : IsInvariantModDivisorAndRational (∑ i ∈ T, a i • fun u => f i (uj j u * g)) ∧ av (∑ i ∈ T, a i • fun u => f i (uj j u * g)) = ∑ i ∈ T, a i * ct j (f i) g := by
    clear e
    induction T using Finset.induction_on with
    | empty =>
      have : IsInvariantModDivisorAndRational (0 : PlaceIndexedVector ka K (Fin k × Fin k) → Om) := ⟨0, fun _ _ _ _ _ => rfl⟩
      exact ⟨this, (H _ this).2.2.1 0 fun _ _ => rfl⟩
    | insert i T hi ih =>
      have := (H _ (s' _ (hf i))).2.2.2.1 _ (a i) ih.1
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
      exact ⟨this.1, this.2.2⟩
  have h2 := (H _ (s' _ hφ)).2.2.2.1 _ (-c) this.1
  rw [(H _ h2.1).2.2.1 0 fun u hu => by simp [e _ (ad_mul (s φ hφ u hu).2.1 hg)], this.2] at h2
  exact eq_of_sub_eq_zero (by rw [h2.2.2, ct]; ring)

theorem zg_eq_finsum_colengthIndicator (f : Fam ka K k → Om) (n : ℕ) (g) :
    IntegralCosetSum V t n f g = ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, ColengthIndicator V t n c.out * f (g * Pi.mulSingle V c.out) := by
  simp only [IntegralCosetSum, finsum_eq_if, ColengthIndicator, ite_mul, one_mul, zero_mul]
  exact finsum_congr fun c => if_congr Iff.rfl rfl rfl

theorem constantTerm_hecke_eq_add (hZ : Lo.ZMu) (hQ : OrbitSumCombinatorics.SubspaceSumOverFiniteField) (hG : G1) (hB : B0) (hC : C0) (h1 : F1) (hP : ConstantTermHeckeFormula) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {a b : ℕ}
    {φ : Fam ka K (a + b) → Om} (hφ : IsLeftRightInvariantOfLevel ⊤ N φ) (hV : N V = 0) {x : Fam ka K a} {y : Fam ka K b} {h} (hx : IsAdelicFamily x) (hy : IsAdelicFamily y) (hh : IsInPrincipalCongruenceLevel 0 h) {n : ℕ} (hn : n ≠ 0) :
    ct a (ConstantExtensionBaseChange.hk V n φ) (bd x y * h) = (Nat.card ka : Om) ^ (b * V.deg * n) * ConstantExtensionBaseChange.hk V n (fun x' => ct a φ (bd x' y * h)) x +
      ConstantExtensionBaseChange.hk V n (fun y' => ct a φ (bd x y' * h)) y := by
  obtain ⟨t, ht⟩ := F.2.2.2.2.1.2.2.1 V
  lift t to Kˣ using IsUnit.mk0 t (ne_zero_of_isUnif₁₂ ht)
  obtain ⟨a1, a2, a3⟩ := sum_translation_positiveHeckeWeight_eq_nsmul hZ hQ hG F ht a
  obtain ⟨b1, b2, b3⟩ := sum_translation_positiveHeckeWeight_eq_nsmul hZ hQ hG F ht b
  obtain ⟨c1, c2, c3⟩ := sum_translation_positiveHeckeWeight_eq_nsmul hZ hQ hG F ht (a + b)
  let q : Om := (Nat.card ka : Om) ^ (b * V.deg)
  let C : (Fam ka K (a + b) → Om) → GL (Fin a) K × GL (Fin b) K → Om := fun φ p => ct a φ (bd (x * Pi.mulSingle V p.1) (y * Pi.mulSingle V p.2) * h)
  let z := fun m => q ^ m • WeightedTranslationOperator (MonoidHom.inl _ (GL (Fin b) K)) (Kx a V) (ColengthIndicator (Om := Om) V t m)
  let z' := fun m => WeightedTranslationOperator (MonoidHom.inr (GL (Fin a) K) _) (Kx b V) (ColengthIndicator (Om := Om) V t m)
  let O := WeightedTranslationOperator (Om := Om) (MonoidHom.mulSingle (fun _ => GL (Fin (a + b)) K) V) (Kx (a + b) V)
  have P := fun φ (hφ : IsLeftRightInvariantOfLevel ⊤ N φ) m (p : GL (Fin a) K × GL (Fin b) K) =>
    hP ka K Om gen K0 om ψ a F b N φ V t m _ _ h hφ hV ht (ad_mul hx (ad_single V p.1)) (ad_mul hy (ad_single V p.2)) hh
  have e1 : ∀ m φ, O (ColengthIndicator V t m) φ = IntegralCosetSum V t m φ := fun m φ => funext fun g => (weightedTranslationOperator_apply _ (c1 _) _ _).trans (zg_eq_finsum_colengthIndicator _ _ _).symm
  have e2 : ∀ m φ, IsLeftRightInvariantOfLevel ⊤ N φ → PowerSeries.coeff m (PowerSeries.mk z * PowerSeries.mk z') (C φ) = C (O (ColengthIndicator V t m) φ) := fun m φ hφ => funext fun p => by
    rw [e1, coeff_mul_apply_end, Finset.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (P φ hφ m p).2.2.2.symm
    simp [z, z', q, C, zg_eq_finsum_colengthIndicator, weightedTranslationOperator_apply _ (a1 _), weightedTranslationOperator_apply _ (b1 _), Pi.mulSingle_mul, mul_assoc, pow_mul]
  have u1 : ∀ m φ, IsLeftRightInvariantOfLevel ⊤ N φ → IsLeftRightInvariantOfLevel ⊤ N (O (ColengthIndicator V t m) φ) := fun m φ hφ =>
    (funext (weightedTranslationOperator_apply _ (c1 m) φ) : O _ φ = _) ▸ au_top_weighted_coset_sum hφ hV colengthIndicator_biinvariant
  have u2 : ∀ m, IsLeftRightInvariantOfLevel ⊤ N (O (HeckeWeightOfPosIndex V m) φ) := fun m =>
    (funext (weightedTranslationOperator_apply _ (c2 m) φ) : O _ φ = _) ▸ au_top_weighted_coset_sum hφ hV positiveHeckeWeight_biinvariant
  have := logDeriv_coeff_mul_eq_add z (fun m => q ^ m • WeightedTranslationOperator (MonoidHom.inl _ (GL (Fin b) K)) (Kx a V) (HeckeWeightOfPosIndex V m)) z'
    (fun m => WeightedTranslationOperator (MonoidHom.inr (GL (Fin a) K) _) (Kx b V) (HeckeWeightOfPosIndex V m)) ?_ (weightedTranslationOperator_injective _ fun c => if_congr colength_zero_iff_mem_maximalCompact rfl rfl)
    (fun i j => (weightedTranslationOperator_commute _ _ (fun a b => MonoidHom.commute_inl_inr a b) (a1 i) (b1 j)).smul_left _) (C φ) (fun m => C (O (HeckeWeightOfPosIndex V m) φ))
    (fun n => funext fun p => ?_) (fun n => funext fun p => ?_) (fun n => funext fun p => ?_) n
  · have e : O (HeckeWeightOfPosIndex V n) φ = ConstantExtensionBaseChange.hk V n φ := funext fun g => (weightedTranslationOperator_apply _ (c2 _) _ _).trans (by simp [HeckeWeightOfPosIndex, hn, ConstantExtensionBaseChange.hk])
    simpa [e, C, q, weightedTranslationOperator_apply _ (a2 _), weightedTranslationOperator_apply _ (b2 _), HeckeWeightOfPosIndex, hn, ConstantExtensionBaseChange.hk, pow_mul] using congrFun this 1
  · simp only [z, pow_zero, one_smul]
    exact weightedTranslationOperator_injective _ fun c => if_congr colength_zero_iff_mem_maximalCompact rfl rfl
  · have := a3 _ (MonoidHom.inl _ (GL (Fin b) K)) (C φ) p (fun c d e => by
      simpa [C, mul_assoc] using automorphic_mul_mulSingle_mul_of_mem (P φ hφ 0 p).1 hV hx (p.1 * c) d e) n
    simp only [z, Finset.sum_apply, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_comm n, ← this, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun p hp => by rw [← mem_antidiagonal.1 hp, pow_add, mul_comm]
  · have := b3 _ (MonoidHom.inr (GL (Fin a) K) _) (C φ) p (fun c d e => by
      simpa [C, mul_assoc] using automorphic_mul_mulSingle_mul_of_mem (P φ hφ 0 p).2.1 hV hy (p.2 * c) d e) n
    simp only [z', Finset.sum_apply, Pi.smul_apply, this]
  · simp only [e2 _ _ hφ, e2 _ _ (u2 _), Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul]
    have := sum_ct_eq_of_linear_relation hC h1 F (antidiagonal n) 1 (fun p => O (ColengthIndicator V t p.1) (O (HeckeWeightOfPosIndex V p.2) φ)) n _ (fun p => u1 _ _ (u2 _)) (u1 n φ hφ)
      (fun g hg => by simpa using c3 _ (MonoidHom.mulSingle (fun _ => GL (Fin (a + b)) K) V) φ g (automorphic_mul_mulSingle_mul_of_mem hφ hV hg) n) a
      (ad_mul ((hB ka K Om gen K0 om ψ a F b _ 1 _ 1).2.1.2 ⟨ad_mul hx (ad_single V p.1), ad_mul hy (ad_single V p.2)⟩) (ad_K (KN_zero_iff_forall_mem_Kx.1 hh)))
    simpa using this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
