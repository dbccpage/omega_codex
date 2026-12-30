import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.GaussFieldDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Slices

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

section Dens

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

def truncFirstVarDegree (N : ℕ) (f : MvPowerSeries (Fin (g + 1)) C') : MvPowerSeries (Fin (g + 1)) C' :=
  fun I => if I 0 < N then coeff I f else 0

theorem coeff_truncFirstVarDegree (N : ℕ) (f : MvPowerSeries (Fin (g + 1)) C') (I : Fin (g + 1) →₀ ℕ) :
    coeff I (truncFirstVarDegree N f) = if I 0 < N then coeff I f else 0 := rfl

theorem truncFirstVarDegree_zero (f : MvPowerSeries (Fin (g + 1)) C') : truncFirstVarDegree 0 f = 0 := by
  ext I
  rw [coeff_truncFirstVarDegree, if_neg (Nat.not_lt_zero _), map_zero]

theorem sub_single_zero_eq_cons_tail (I : Fin (g + 1) →₀ ℕ) (N : ℕ) :
    I - Finsupp.single 0 N = Finsupp.cons (I 0 - N) (Finsupp.tail I) := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]

theorem truncFirstVarDegree_succ (N : ℕ) (f : MvPowerSeries (Fin (g + 1)) C') :
    truncFirstVarDegree (N + 1) f = truncFirstVarDegree N f + rename (Fin.succEmb g) (seriesSliceFirstVar f N) * X 0 ^ N := by
  classical
  ext I
  rw [map_add, coeff_truncFirstVarDegree, coeff_truncFirstVarDegree, X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hI : I 0 = N
  · have hle : Finsupp.single 0 N ≤ I := by
      rw [Finsupp.le_def]
      intro i
      cases i using Fin.cases with
      | zero => simp [hI]
      | succ j => simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
    rw [if_pos (by omega), if_neg (by omega), if_pos hle, zero_add, sub_single_zero_eq_cons_tail, hI,
      Nat.sub_self, finsupp_cons_zero_eq_embDomain_succEmb, coeff_rename_emb]
    show coeff I f = coeff (Finsupp.cons N (Finsupp.tail I)) f
    rw [← hI, Finsupp.cons_tail]
  · by_cases hlt : I 0 < N
    · rw [if_pos (by omega), if_pos hlt, if_neg, add_zero]
      intro hle
      have := (Finsupp.le_def.mp hle) 0
      simp at this
      omega
    · rw [if_neg (by omega), if_neg hlt, zero_add]
      split_ifs with hle
      · rw [sub_single_zero_eq_cons_tail, coeff_rename_ne]
        rintro ⟨x, hx⟩
        have h0 := DFunLike.congr_fun hx 0
        rw [Finsupp.cons_zero, Finsupp.embDomain_notin_range] at h0
        · have := (Finsupp.le_def.mp hle) 0
          simp at this
          omega
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j (by simpa using hj)
      · rfl

theorem truncFirstVarDegree_close (ρ : Fin (g + 1) → ℝ) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : IsRestricted ρ f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, polyradiusGaussNorm ρ (f - truncFirstVarDegree N f) ≤ ε := by
  classical
  have hbad : {I | ¬ ‖coeff I f‖ * I.prod (ρ · ^ ·) < ε}.Finite :=
    Filter.eventually_cofinite.mp (hf.eventually (gt_mem_nhds hε))
  refine ⟨hbad.toFinset.sup (fun I => I 0) + 1, polyradiusGaussNorm_le_of_forall_le hε.le fun I => ?_⟩
  rw [map_sub, coeff_truncFirstVarDegree]
  split_ifs with h
  · rw [sub_self, norm_zero, zero_mul]
    exact hε.le
  · rw [sub_zero]
    by_contra hc
    have hmem : I ∈ hbad.toFinset := (Set.Finite.mem_toFinset hbad).mpr (not_lt.mpr (not_le.mp hc).le)
    have := Finset.le_sup (f := fun I : Fin (g + 1) →₀ ℕ => I 0) hmem
    exact h (Nat.lt_succ_of_le this)

theorem slice_X0 (k : ℕ) :
    seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') k = if k = 1 then 1 else 0 := by
  classical
  funext I
  show coeff (Finsupp.cons k I) (X 0 : MvPowerSeries (Fin (g + 1)) C') =
    coeff I (if k = 1 then (1 : MvPowerSeries (Fin g) C') else 0)
  rw [coeff_X]
  have key : Finsupp.cons k I = Finsupp.single 0 1 ↔ k = 1 ∧ I = 0 := by
    constructor
    · intro h
      refine ⟨by simpa using DFunLike.congr_fun h 0, ?_⟩
      ext j
      simpa [Finsupp.single_apply, (Fin.succ_ne_zero j).symm] using DFunLike.congr_fun h j.succ
    · rintro ⟨rfl, rfl⟩
      ext i
      cases i using Fin.cases <;> simp [Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
  by_cases hk : k = 1
  · rw [if_pos hk, coeff_one]
    by_cases hI : I = 0
    · rw [if_pos (key.mpr ⟨hk, hI⟩), if_pos hI]
    · rw [if_neg (fun h => hI (key.mp h).2), if_neg hI]
  · rw [if_neg (fun h => hk (key.mp h).1), if_neg hk, map_zero]

end Dens

theorem sliceTateDerivationExists_thm : sliceTateDerivationExists := by
  intro C' _ _ _ g ρ _ _ c hc F₁ _ _ _ j₁ J F' _ _ _ ι κ hj₁n hj₁d hJc hJg hι hκ hκι D hD ε0 hε0 hDle
  classical
  have hρ : ∀ i, 0 < ρ i := Fact.out
  obtain ⟨d₀, hd0G, hd0L, hd0ι, hyp381, hCj⟩ :=
    subfieldDerivationInTate_thm (C' := C') (F₁ := F₁) ρ c j₁ J F' ι κ hJc hι hκ hκι D hD ε0 hε0 hDle
  let d₀' : tateGaussField C' g (fun i => ρ i.succ) →+ MvPowerSeries (Fin 1) F₁ :=
    (tateAlgebraEqualRadius F₁ 1 1).subtype.toAddMonoidHom.comp d₀
  have hd0'L : ∀ x y, d₀' (x * y) = d₀' x * C (j₁ y) + C (j₁ x) * d₀' y := fun x y => by
    have := congrArg Subtype.val (hd0L x y)
    simpa [d₀', constEmbeddingTateHom_coe] using this
  obtain ⟨d, hdR, hdG, hdL, hdj⟩ := derivationExtendsFromDense_thm F₁ (tateGaussField C' g (fun i => ρ i.succ)) j₁ hj₁n hj₁d 1 d₀'
    ε0 hε0 (fun x => (d₀ x).2) hd0G hd0'L
  set c' := algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
    (tateConst (fun i => ρ i.succ) c) with hc'
  have hjc : ‖j₁ c'‖ = ρ 0 := by
    rw [hj₁n, hc', norm_algebraMap_tateGaussField_eq_gaussNorm]
    exact (polyradiusGaussNorm_C _ c).trans hc
  have hjc0 : j₁ c' ≠ 0 := by
    intro h
    have := hjc
    rw [h, norm_zero] at this
    exact (hρ 0).ne this
  have hXR : IsRestricted ρ (X 0 : MvPowerSeries (Fin (g + 1)) C') := by
    rw [MvPowerSeries.X_def]; exact isRestricted_monomial _ _ _
  let X0 : polyradiusTateAlgebra C' (g + 1) ρ := ⟨X 0, hXR⟩
  have hX1 : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (X 0 : MvPowerSeries (Fin 1) F₁) := by
    rw [MvPowerSeries.X_def]; exact isRestricted_monomial _ _ _
  have hJX : ((J X0 : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) = C (j₁ c') * X 0 := by
    ext n
    have hn : n = Finsupp.single 0 (n 0) := Finsupp.ext fun i => by
      fin_cases i
      simp
    rw [hn]
    have hk : seriesSliceFirstVar ((X0 : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') (n 0) ∈
        polyradiusTateAlgebra C' g (fun i => ρ i.succ) := by
      show seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) ∈ _
      rw [slice_X0]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [hJc _ _ hk, coeff_C_mul, coeff_X]
    by_cases h1 : n 0 = 1
    · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 1 := Subtype.ext (by
        show seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) = 1
        rw [slice_X0, if_pos h1])
      rw [hb, h1, map_one, map_one, one_mul, pow_one, if_pos rfl, mul_one]
    · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 0 := Subtype.ext (by
        show seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) = 0
        rw [slice_X0, if_neg h1])
      rw [hb, map_zero, map_zero, zero_mul, if_neg, mul_zero]
      intro hs
      exact h1 (by simpa using DFunLike.congr_fun hs 0)
  set w : MvPowerSeries (Fin 1) F₁ := ((J (D X0) : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) -
    d (j₁ c') * X 0 with hw
  have hwR : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) w :=
    isRestricted_unitRadius_sub (J (D X0)).2 (isRestricted_unitRadius_mul (hdR _) hX1)
  set u : MvPowerSeries (Fin 1) F₁ := C (j₁ c')⁻¹ * w with hu
  have huR : u ∈ tateAlgebraEqualRadius F₁ 1 1 := isRestricted_unitRadius_mul (isRestricted_one_C _) hwR
  have hug : polyradiusGaussNorm (fun _ => (1 : ℝ)) u ≤ ε0 := by
    rw [hu, gaussNorm_one_C_mul _ hwR, norm_inv, hjc]
    have hρ0 := hρ 0
    have hwle : polyradiusGaussNorm (fun _ => (1 : ℝ)) w ≤ ε0 * ρ 0 := by
      refine (unitRadius_gaussNorm_sub_le_max (J (D X0)).2 (isRestricted_unitRadius_mul (hdR _) hX1)).trans (max_le ?_ ?_)
      · rw [hJg]
        refine (hDle X0).trans ?_
        show ε0 * polyradiusGaussNorm ρ (X 0 : MvPowerSeries (Fin (g + 1)) C') ≤ ε0 * ρ 0
        rw [polyradiusGaussNorm_X hρ]
      · rw [polyradiusGaussNorm_mul (fun _ => one_pos) (hdR _) hX1, polyradiusGaussNorm_X (fun _ => one_pos), mul_one,
          ← hjc]
        exact hdG _
    calc (ρ 0)⁻¹ * polyradiusGaussNorm (fun _ => (1 : ℝ)) w ≤ (ρ 0)⁻¹ * (ε0 * ρ 0) :=
          mul_le_mul_of_nonneg_left hwle (inv_nonneg.mpr hρ0.le)
      _ = ε0 := by field_simp
  obtain ⟨D', hD'L, hD'G, hD'C, hD'X⟩ := leibnizMapExtendsToTate_thm F₁ d ε0 hε0 hdR hdG hdL u huR hug
  refine ⟨D', hD'L, hD'G, ?_⟩
  let E : polyradiusTateAlgebra C' (g + 1) ρ → MvPowerSeries (Fin 1) F₁ := fun a =>
    ((D' (J a) : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) - ((J (D a) : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁)
  have hER : ∀ a, IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (E a) := fun a =>
    isRestricted_unitRadius_sub (D' (J a)).2 (J (D a)).2
  have hEadd : ∀ a b, E (a + b) = E a + E b := fun a b => by
    simp only [E, map_add, Subring.coe_add]
    ring
  have hEzero : E 0 = 0 := by simp [E]
  have hEmul : ∀ a b, E (a * b) = E a * (J b : MvPowerSeries (Fin 1) F₁) + (J a : MvPowerSeries (Fin 1) F₁) * E b := fun a b => by
    simp only [E, map_mul, hD, map_add, hD'L, Subring.coe_add, Subring.coe_mul]
    ring
  have hEG : ∀ a, polyradiusGaussNorm (fun _ => (1 : ℝ)) (E a) ≤ ε0 * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin (g + 1)) C') := fun a => by
    refine (unitRadius_gaussNorm_sub_le_max (D' (J a)).2 (J (D a)).2).trans (max_le ?_ ?_)
    · exact (hD'G _).trans (by rw [hJg])
    · rw [hJg]; exact hDle a
  have hElift : ∀ s, E (tateAddFirstVarHom ρ s) = 0 := fun s => by
    have hJs : J (tateAddFirstVarHom ρ s) = ⟨C (j₁ (algebraMap _ _ s)), isRestricted_C _ _⟩ :=
      Subtype.ext (sliceEmbedding_rename_succEmb ρ c j₁ J hJc s)
    simp only [E]
    rw [hJs, sub_eq_zero]
    refine (hD'C _ _).trans ?_
    rw [hdj, ← hyp381]
    rfl
  have hEX : E X0 = 0 := by
    have hJX' : J X0 = ⟨C (j₁ c'), isRestricted_C _ _⟩ * ⟨X 0, hX1⟩ := Subtype.ext hJX
    have e : ((D' (J X0) : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) =
        d (j₁ c') * X 0 + C (j₁ c') * u := by
      rw [hJX', hD'L, Subring.coe_add, Subring.coe_mul, Subring.coe_mul]
      exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (hD'C _ _) rfl) (congrArg₂ (· * ·) rfl (hD'X _))
    simp only [E]
    rw [e, sub_eq_zero, hu, hw]
    have hinv : (C (j₁ c') : MvPowerSeries (Fin 1) F₁) * C (j₁ c')⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hjc0, map_one]
    rw [← mul_assoc, hinv, one_mul]
    ring
  have hEpow : ∀ N : ℕ, E (X0 ^ N) = 0 := by
    intro N
    induction N with
    | zero =>
      rw [pow_zero]
      have h := hEmul 1 1
      rw [one_mul, map_one, Subring.coe_one, mul_one, one_mul] at h
      linear_combination -h
    | succ N ih => rw [pow_succ, hEmul, ih, hEX, zero_mul, mul_zero, add_zero]
  have hEQ : ∀ (a : polyradiusTateAlgebra C' (g + 1) ρ) (N : ℕ), ∃ h : truncFirstVarDegree N (a : MvPowerSeries (Fin (g + 1)) C') ∈ polyradiusTateAlgebra C' (g + 1) ρ,
      E ⟨_, h⟩ = 0 := by
    intro a N
    induction N with
    | zero =>
      have h0 : truncFirstVarDegree 0 (a : MvPowerSeries (Fin (g + 1)) C') ∈ polyradiusTateAlgebra C' (g + 1) ρ := by
        rw [truncFirstVarDegree_zero]; exact zero_mem _
      refine ⟨h0, ?_⟩
      have : (⟨_, h0⟩ : polyradiusTateAlgebra C' (g + 1) ρ) = 0 := Subtype.ext (truncFirstVarDegree_zero (a : MvPowerSeries (Fin (g + 1)) C'))
      rw [this, hEzero]
    | succ N ih =>
      obtain ⟨h, hE⟩ := ih
      have hs : seriesSliceFirstVar (a : MvPowerSeries (Fin (g + 1)) C') N ∈ polyradiusTateAlgebra C' g (fun i => ρ i.succ) :=
        AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion.isRestricted_seriesSliceFirstVar hρ a.2 N
      let P : polyradiusTateAlgebra C' (g + 1) ρ := ⟨_, h⟩ + tateAddFirstVarHom ρ ⟨_, hs⟩ * X0 ^ N
      have heq : truncFirstVarDegree (N + 1) (a : MvPowerSeries (Fin (g + 1)) C') = (P : MvPowerSeries (Fin (g + 1)) C') := by
        rw [truncFirstVarDegree_succ, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, tateAddFirstVarHom_coe]
      have hmem : truncFirstVarDegree (N + 1) (a : MvPowerSeries (Fin (g + 1)) C') ∈ polyradiusTateAlgebra C' (g + 1) ρ := by
        rw [heq]; exact P.2
      refine ⟨hmem, ?_⟩
      have : (⟨_, hmem⟩ : polyradiusTateAlgebra C' (g + 1) ρ) = P := Subtype.ext heq
      rw [this, hEadd, hE, hEmul, hElift, hEpow, zero_mul, mul_zero, add_zero, zero_add]
  have hE0 : ∀ a, E a = 0 := by
    intro a
    refine eq_zero_of_forall_unitRadius_gaussNorm_le (hER a) fun δ hδ => ?_
    have hε1 : 0 < ε0 + 1 := by linarith
    obtain ⟨N, hN⟩ := truncFirstVarDegree_close ρ a.2 (δ / (ε0 + 1)) (div_pos hδ hε1)
    obtain ⟨h, hE⟩ := hEQ a N
    have hsplit : E a = E (a - ⟨_, h⟩) := by
      have := hEadd (a - ⟨_, h⟩) ⟨_, h⟩
      rw [sub_add_cancel, hE, add_zero] at this
      exact this
    rw [hsplit]
    refine (hEG _).trans ?_
    calc ε0 * polyradiusGaussNorm ρ (((a - ⟨_, h⟩ : polyradiusTateAlgebra C' (g + 1) ρ)) : MvPowerSeries (Fin (g + 1)) C')
        ≤ (ε0 + 1) * (δ / (ε0 + 1)) := mul_le_mul (by linarith) hN (polyradiusGaussNorm_nonneg _ _) hε1.le
      _ = δ := by field_simp
  have hDJ : ∀ a, D' (J a) = J (D a) := fun a => Subtype.ext (sub_eq_zero.mp (hE0 a))
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁) = 0 := by
      rw [← hι, hf, norm_zero]
    exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) f.2).mp h0)
  intro x f hxf
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' (g + 1) ρ) x
  set A := algebraMap (polyradiusTateAlgebra C' (g + 1) ρ) (tateGaussField C' (g + 1) ρ) a
  set B := algebraMap (polyradiusTateAlgebra C' (g + 1) ρ) (tateGaussField C' (g + 1) ρ) b
  have hB : B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfJ : f * J b = J a := hιinj (by
    rw [map_mul, ← hxf, ← hκι, ← hκι, ← map_mul, div_mul_cancel₀ A hB])
  have h1 : D' f * J b + f * J (D b) = J (D a) := by
    rw [← hDJ, ← hDJ, ← hD'L, hfJ]
  have h2 : gaussFieldDerivation D hD (A / B) * B + A / B * algebraMap _ _ (D b) = algebraMap _ _ (D a) := by
    rw [← gaussFieldDerivation_alg D hD b, ← gaussFieldDerivation_alg D hD a, ← gaussFieldDerivation_mul D hD, div_mul_cancel₀ A hB]
  have h3 := congrArg κ h2
  rw [map_add, map_mul, map_mul, hκι, hκι, hκι, hxf, ← h1, map_add, map_mul, map_mul] at h3
  have hJb : ι (J b) ≠ 0 := by
    rw [← hκι]
    exact (map_ne_zero κ).mpr hB
  exact mul_right_cancel₀ hJb (add_right_cancel h3)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
