import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.WeightCharacter
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology IntermediateField
variable {p : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem norm_up (a : PadicAlgCl p) : ‖algebraMap _ ℂ_[p] a‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem norm_embIn (σ : Emb p K) (z : K) : ‖embIn ℂ_[p] σ z‖ = ‖z‖ := (norm_up _).trans (LocalCharacterWeights.norm_emb σ z)
theorem mem_OK_iff {a : PadicAlgCl p} : a ∈ NormalClosureIntegers K ↔ a ∈ normalClosure ℚ_[p] K (PadicAlgCl p) ∧ ‖a‖ ≤ 1 := by rw [← norm_up]; rfl

theorem dvd_iff {a b : NormalClosureIntegers K} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := by
  refine ⟨fun ⟨c, e⟩ => ?_, fun h => ⟨⟨b / a, mem_OK_iff.2 ⟨div_mem (mem_OK_iff.1 b.2).1 (mem_OK_iff.1 a.2).1, ?_⟩⟩, Subtype.ext ?_⟩⟩
  · rw [e, Subring.coe_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mem_OK_iff.1 c.2).2
  · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  · exact (mul_div_cancel_of_imp' fun e => norm_le_zero_iff.1 (by rwa [e, norm_zero] at h)).symm

theorem compact : CompactSpace (NormalClosureIntegers K) := by
  have := FiniteDimensional.proper ℚ_[p] (normalClosure ℚ_[p] K (PadicAlgCl p))
  refine isCompact_iff_compactSpace (s := (NormalClosureIntegers K : Set (PadicAlgCl p))).1 ?_
  convert (isCompact_closedBall (0 : normalClosure ℚ_[p] K (PadicAlgCl p)) 1).image continuous_subtype_val
  exact Set.ext fun a => mem_OK_iff.trans ⟨fun h => ⟨⟨a, h.1⟩, mem_closedBall_zero_iff.2 h.2, rfl⟩, by rintro ⟨a, h, rfl⟩; exact ⟨a.2, (mem_closedBall_zero_iff (a := a)).1 h⟩⟩

theorem isUnit_iff {a : NormalClosureIntegers K} : IsUnit a ↔ 1 ≤ ‖a.1‖ := by rw [isUnit_iff_dvd_one, dvd_iff]; simp

variable (K) in
theorem exists_unif : ∃ π ∈ K, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x ∈ K, x ≠ 0 → ‖x‖ ≤ 1 → ∃ j : ℕ, ‖x‖ = ‖π‖ ^ j := by
  obtain ⟨U⟩ : Nonempty (C.Rec.Unif p K) := inferInstance
  have ne := C.Rec.LF.unif_ne p U.max
  exact ⟨U.π, U.π.2, by simpa, U.lt, fun x m h => C.Rec.LF.exists_pow ne U.lt U.max (a := ⟨x, m⟩) fun e => h congr($e.1)⟩

theorem isDiscreteValuationRing_integers₇ : IsDiscreteValuationRing (NormalClosureIntegers K) := by
  obtain ⟨π, m, h0, lt, hv⟩ := exists_unif (normalClosure ℚ_[p] K (PadicAlgCl p))
  replace hv (x : NormalClosureIntegers K) (h) := hv x (mem_OK_iff.1 x.2).1 h (mem_OK_iff.1 x.2).2
  obtain ⟨π, rfl⟩ : ∃ a : NormalClosureIntegers K, a.1 = π := ⟨⟨π, mem_OK_iff.2 ⟨m, lt.le⟩⟩, rfl⟩
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨π, ⟨fun h => lt.not_ge (isUnit_iff.1 h), fun a b h => ?_⟩, fun {x} x0 => ?_⟩
  · have h : π.1 = a * b := congrArg Subtype.val h
    obtain ⟨i, hi⟩ := hv a (left_ne_zero_of_mul (h ▸ h0))
    obtain ⟨j, hj⟩ := hv b (right_ne_zero_of_mul (h ▸ h0))
    have : i + j = 1 := (pow_right_inj₀ (norm_pos_iff.2 h0) lt.ne).1 (by rw [pow_add, ← hi, ← hj, ← norm_mul, ← h, pow_one])
    rw [isUnit_iff, isUnit_iff, hi, hj]
    obtain rfl | rfl : i = 0 ∨ j = 0 := by omega
    all_goals simp
  · obtain ⟨j, hj⟩ := hv x (by simpa)
    rw [← norm_pow, ← Subring.coe_pow] at hj
    exact ⟨j, associated_of_dvd_dvd (dvd_iff.2 hj.le) (dvd_iff.2 hj.ge)⟩

theorem complete {a : NormalClosureIntegers K} (h : ‖a.1‖ < 1) : IsAdicComplete (Ideal.span {a}) (NormalClosureIntegers K) := by
  have := compact (K := K)
  have key (n : ℕ) (x y : NormalClosureIntegers K) : x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule (NormalClosureIntegers K) (NormalClosureIntegers K))] ↔ dist x y ≤ ‖a.1‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff, dist_eq_norm, ← norm_pow]; rfl
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h
  refine { haus' := fun x k => dist_le_zero.1 (ge_of_tendsto' t fun n => (key ..).1 (k n)), prec' := fun f k => ?_ }
  simp only [key] at k ⊢
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ (fun _ _ => k) t)
  exact ⟨l, fun n => le_of_tendsto (tendsto_const_nhds.dist hl) (eventually_atTop.2 ⟨n, fun _ => k⟩)⟩

theorem norm_p_pow (e : ℕ) : ‖((p : NormalClosureIntegers K) ^ e).1‖ = (p : ℝ)⁻¹ ^ e := by rw [← Pow.norm_p p (PadicAlgCl p)]; simp

theorem emb_mem (σ : Emb p K) {z : K} (h : ‖z‖ ≤ 1) : σ z ∈ NormalClosureIntegers K :=
  mem_OK_iff.2 ⟨σ.fieldRange_le_normalClosure ⟨z, rfl⟩, (LocalCharacterWeights.norm_emb σ z).trans_le h⟩

theorem small_emb {z : K} (h : ‖z‖ < 1) : (fun σ => embIn ℂ_[p] σ z) ∈ small K := Submodule.subset_span ⟨z, h, rfl⟩
theorem small_smul {t : ℂ_[p]} (ht : ‖t‖ ≤ 1) {c} (h : c ∈ small K) : (fun σ => t * c σ) ∈ small K := (small K).smul_mem ⟨t, ht⟩ h

theorem small_mul {z : K} (hz : ‖z‖ ≤ 1) {c} (h : c ∈ small K) : (fun σ => embIn ℂ_[p] σ z) * c ∈ small K := by
  induction h using Submodule.span_induction with
  | mem c h =>
    obtain ⟨y, h, rfl⟩ := h
    simpa only [map_mul, Pi.mul_def] using small_emb (z := z * y) (by grw [norm_mul, hz, one_mul]; exact h)
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul t _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ t a

variable (K) in
theorem small_nhds : ∀ᶠ c in 𝓝 0, c ∈ small K := by
  have key (c : Emb p K → PadicAlgCl p) : ∀ᶠ t : ℂ_[p] in 𝓝 0, (fun σ => t * algebraMap _ _ (c σ)) ∈ small K := by
    have h := (LocalCharacterWeights.span_emb p K).ge (Submodule.mem_top (x := c))
    induction h using Submodule.span_induction with
    | mem c h =>
      obtain ⟨z, rfl⟩ := h
      obtain ⟨n, h⟩ := ((LocalCharacterWeights.tendsto_pow_mul p z).norm.eventually_lt_const (norm_zero.trans_lt one_pos)).exists
      have ne : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (mod_cast P.out.ne_zero)
      filter_upwards [((tendsto_id (x := 𝓝 0)).div_const ((p : ℂ_[p]) ^ n)).norm.eventually_le_const (u := 1) (by simp)] with t ht
      convert small_smul ht (small_emb h) using 2
      rw [map_mul, map_pow, map_natCast, ← mul_assoc, div_mul_cancel₀ _ ne]; rfl
    | zero => simp [← Pi.zero_def]
    | add _ _ _ _ a b => exact (a.and b).mono fun t h => by simpa only [Pi.add_def, map_add, mul_add] using add_mem h.1 h.2
    | smul a _ _ h =>
      exact (((continuous_mul_const (algebraMap _ ℂ_[p] a)).tendsto' 0 0 (zero_mul _)).eventually h).mono fun t h => by
        simpa only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] using h
  filter_upwards [eventually_all.2 fun σ : Emb p K => ((continuous_apply σ).tendsto (0 : Emb p K → ℂ_[p])).eventually (key (Pi.single σ 1))] with c h
  convert sum_mem fun σ (_ : σ ∈ Finset.univ) => h σ
  ext σ; simp [Pi.single_apply, apply_ite]

theorem mem_of_fixed_by_fixingSubgroup₂ {a : PadicAlgCl p} (h : ∀ g ∈ (Q2 p).fixingSubgroup, g a = a) : a ∈ Q2 p :=
  (InfiniteGalois.fixedField_fixingSubgroup (Q2 p)).le fun g => h g g.2

theorem prod_comp {M : Type} [CommMonoid M] {g} (hg : g ∈ (Q2 p).fixingSubgroup) (f : Emb p K → M) (s) :
    ∏ σ ∈ cmType K s, f (g.toAlgHom.comp σ) = ∏ σ ∈ cmType K s, f σ := by
  refine Finset.prod_bijective g.toAlgHom.comp (Finite.injective_iff_bijective.1 fun _ _ e => AlgHom.ext fun x => g.injective congr($e x)) (fun σ => ?_) fun _ _ => rfl
  have : side (g.toAlgHom.comp σ) = side σ := decide_eq_decide.2 <| forall₂_congr fun x e =>
    Eq.congr_left (hg ⟨σ x, (unramifiedQuadratic_le_iff_hasQuad.1 le_rfl).mem _ (by rw [← map_pow, e])⟩)
  simp only [cmType, Finset.mem_filter_univ, this]

theorem prod_mem (z : K) (s) : ∏ σ ∈ cmType K s, σ z ∈ Q2 p := mem_of_fixed_by_fixingSubgroup₂ fun g h => (map_prod g ..).trans (prod_comp h (fun σ : Emb p K => σ z) s)

theorem le_of_lt_one {a : PadicAlgCl p} (m : a ∈ Q2 p) (h : ‖a‖ < 1) : ‖a‖ ≤ (p : ℝ)⁻¹ := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  obtain ⟨n, e : ‖a‖ = _⟩ := Q2.exists_norm (k := ⟨a, m⟩) fun e => ne congr($e.1)
  have one : (1 : ℝ) < p := mod_cast P.out.one_lt
  rw [e, zpow_lt_one_iff_right₀ one] at h
  rw [e, ← zpow_neg_one]; exact zpow_le_zpow_right₀ one.le (by omega)

theorem norm_prod_small {c} (h : c ∈ small K) (s) : ‖∏ σ ∈ cmType K s, (1 + c σ) - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨n, t, v, rfl⟩ := Submodule.mem_span_set'.1 h
  choose z lt e using fun i => (v i).2
  let L (σ : Emb p K) : MvPolynomial (Fin n) (PadicAlgCl p) := 1 + ∑ i, .C (σ (z i)) * .X i
  have add (a b : PadicAlgCl p) (h : ‖a‖ < 1) (k : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
  have sum {ι : Type} {S : Finset ι} {f : ι → PadicAlgCl p} (h : ∀ i, ‖f i‖ < 1) : ‖∑ i ∈ S, f i‖ < 1 :=
    Finset.sum_induction f (‖·‖ < 1) add (by simp) fun i _ => h i
  have A : ∀ m, ‖(∏ σ ∈ cmType K s, L σ - 1).coeff m‖ < 1 := by
    refine Finset.prod_induction L (fun F => ∀ m, ‖(F - 1).coeff m‖ < 1) (fun F G a b m => ?_) (by simp) fun σ _ m => ?_
    · rw [show F * G - 1 = (F - 1) + (G - 1) + (F - 1) * (G - 1) by ring, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_mul]
      exact add _ _ (add _ _ (a m) (b m)) (sum fun i => by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (a _) (b _).le)
    · simp only [L, add_sub_cancel_left, CompatibilityTheory.MvPolynomial.coeff_sum, MvPolynomial.C_mul_X_eq_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
      exact sum fun i => by split_ifs; exacts [(LocalCharacterWeights.norm_emb σ _).trans_lt (lt i), by simp]
  have B (m) : (∏ σ ∈ cmType K s, L σ - 1).coeff m ∈ Q2 p := mem_of_fixed_by_fixingSubgroup₂ fun g h => by
    refine (CompatibilityTheory.MvPolynomial.coeff_map g.toAlgHom.toRingHom _ m).symm.trans (congrArg _ ?_)
    conv_rhs => rw [← prod_comp h]
    simp [L]
  have : ∏ σ ∈ cmType K s, (1 + (∑ i, t i • (v i).1) σ) - 1 = MvPolynomial.aeval (fun i => (t i).1) (∏ σ ∈ cmType K s, L σ - 1) := by
    simp only [L, map_sub, map_prod, map_add, map_one, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.sum_apply, e, mul_comm _ (t _).1]; rfl
  rw [this, MvPolynomial.aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => ?_
  exact (norm_mul_le_of_le ((norm_up _).trans_le (le_of_lt_one (B m) (A m)))
    (show _ ∈ C.Rec.padicComplexIntegers₄ p from Subring.prod_mem _ fun i _ => pow_mem (t i).2 _)).trans_eq (mul_one _)

theorem exists_unit {a : PadicAlgCl p} (m : a ∈ Q2 p) (ne : a ≠ 0) : ∃ k : ℤ, ‖(a * (p : PadicAlgCl p) ^ k) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨n, e : ‖a‖ = _⟩ := Q2.exists_norm (k := ⟨a, m⟩) fun e => ne congr($e.1)
  have one : ‖a * (p : PadicAlgCl p) ^ n‖ = 1 := by rw [norm_mul, norm_zpow, Pow.norm_p p, inv_zpow, ← e, mul_inv_cancel₀ (norm_ne_zero_iff.2 ne)]
  obtain ⟨⟨t, _⟩, ht, le : ‖a * _ - t‖ ≤ _⟩ := Q2.exists_digit (k := ⟨a * (p : PadicAlgCl p) ^ n, mul_mem m (zpow_mem (_root_.natCast_mem _ p) n)⟩) one.le
  replace ht : t ^ p ^ 2 = t := congr($ht.1)
  have lt := le.trans_lt (Pow.inv_p_lt p)
  have t0 : t ≠ 0 := by rintro rfl; exact lt.ne (by rwa [sub_zero])
  have : t ^ (p ^ 2 - 1) = 1 := mul_right_cancel₀ t0 (by rw [pow_sub_one_mul (pow_ne_zero _ P.out.ne_zero), ht, one_mul])
  exact ⟨n, this ▸ (C.Rec.LF.norm_pow_sub_le one.le (C.Rec.LF.norm_le_of_near one.le lt) _).trans le⟩

end ArtinAllFields.EF.An.WeightCharacter
