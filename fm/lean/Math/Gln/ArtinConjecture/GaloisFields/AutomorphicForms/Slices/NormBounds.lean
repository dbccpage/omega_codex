import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.ExponentLowerBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

def levelLocalNorm (Lv : ℕ) (w : RamanujanSelberg.Pl k) : ℝ := ‖(Lv : w.adicCompletion k)‖

theorem nL_eq_norm_embedding_algebraMap (Lv : ℕ) (w : RamanujanSelberg.Pl k) :
    levelLocalNorm Lv w = ‖FinitePlace.embedding w (algebraMap (𝓞 k) k (Lv : 𝓞 k))‖ := by
  simp [levelLocalNorm]

theorem norm_level_le_one (Lv : ℕ) (w : RamanujanSelberg.Pl k) : levelLocalNorm Lv w ≤ 1 := by
  rw [nL_eq_norm_embedding_algebraMap]; exact FinitePlace.norm_le_one (K := k) w _

theorem localNormLevel_pos {Lv : ℕ} (hL : 0 < Lv) (w : RamanujanSelberg.Pl k) : 0 < levelLocalNorm Lv w :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hL.ne')

theorem norm_level_lt_one_iff (Lv : ℕ) (w : RamanujanSelberg.Pl k) : levelLocalNorm Lv w < 1 ↔ (Lv : 𝓞 k) ∈ w.asIdeal := by
  rw [nL_eq_norm_embedding_algebraMap]; exact FinitePlace.norm_lt_one_iff_mem (K := k) w _

theorem norm_level_le_inv_q {Lv : ℕ} (w : RamanujanSelberg.Pl k) (h : (Lv : 𝓞 k) ∈ w.asIdeal) : levelLocalNorm Lv w ≤ (RamanujanSelberg.q w)⁻¹ := by
  rw [nL_eq_norm_embedding_algebraMap, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : w.intValuation (Lv : 𝓞 k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ 1).mpr (by simpa using h)
  have h2 := (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h1
  have h3 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne_zero
      (WithZero.exp (-((1 : ℕ) : ℤ))) = ((Ideal.absNorm w.asIdeal : NNReal))⁻¹ := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)]
    have e : WithZero.unzero (WithZero.exp_ne_zero (a := -((1 : ℕ) : ℤ))) = Multiplicative.ofAdd (-((1 : ℕ) : ℤ)) := rfl
    rw [e, toAdd_ofAdd]
    simp
  rw [h3] at h2
  unfold RamanujanSelberg.q
  exact_mod_cast h2

def lam (r Lv : ℕ) (v : (places k).V) : ℝ := (∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w) ^ r

theorem prod_conjPair_localNormLevel_pos {Lv : ℕ} (hL : 0 < Lv) (v : (places k).V) :
    0 < ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w := Finset.prod_pos fun w _ => localNormLevel_pos hL w
theorem prod_conjPair_localNormLevel_le_one (Lv : ℕ) (v : (places k).V) :
    ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w ≤ 1 :=
  Finset.prod_le_one₀ (fun w _ => norm_nonneg _) fun w _ => norm_level_le_one Lv w
theorem lam_pos (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (v : (places k).V) : 0 < lam r Lv v := pow_pos (prod_conjPair_localNormLevel_pos hL v) r
theorem lam_le_one (r Lv : ℕ) (v : (places k).V) : lam r Lv v ≤ 1 :=
  pow_le_one₀ (Finset.prod_nonneg fun w _ => norm_nonneg _) (prod_conjPair_localNormLevel_le_one Lv v)

theorem q_one_lt (w : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w

theorem lam_small {r Lv : ℕ} (hr : 1 ≤ r) (hL : 0 < Lv) (v : (places k).V) (h : lam r Lv v < 1) :
    (∃ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), (Lv : 𝓞 k) ∈ w.asIdeal) ∧ lam r Lv v ≤ (RamanujanSelberg.q v.1)⁻¹ := by
  have hP : ∃ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w < 1 := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    have : ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w = 1 :=
      Finset.prod_eq_one fun w hw => le_antisymm (norm_level_le_one Lv w) (hc w hw)
    rw [lam, this, one_pow] at h
    exact lt_irrefl _ h
  obtain ⟨w, hw, hw1⟩ := hP
  have hmem := (norm_level_lt_one_iff Lv w).mp hw1
  refine ⟨⟨w, hw, hmem⟩, ?_⟩
  have hqw : RamanujanSelberg.q w = RamanujanSelberg.q v.1 := by
    rcases Finset.mem_insert.mp hw with e | e
    · rw [e]
    · rw [Finset.mem_singleton.mp e]; unfold RamanujanSelberg.q; rw [ArtinGaloisProofs.g1true.absNorm_conjOf]
  calc lam r Lv v ≤ ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), levelLocalNorm Lv w :=
        pow_le_of_le_one (Finset.prod_nonneg fun w _ => norm_nonneg _) (prod_conjPair_localNormLevel_le_one Lv v) (by omega)
    _ = levelLocalNorm Lv w * ∏ u ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)).erase w, levelLocalNorm Lv u := (Finset.mul_prod_erase _ _ hw).symm
    _ ≤ levelLocalNorm Lv w * 1 := by
        gcongr
        · exact (localNormLevel_pos hL w).le
        · exact Finset.prod_le_one₀ (fun u _ => norm_nonneg _) fun u _ => norm_level_le_one Lv u
    _ = levelLocalNorm Lv w := mul_one _
    _ ≤ (RamanujanSelberg.q w)⁻¹ := norm_level_le_inv_q w hmem
    _ = (RamanujanSelberg.q v.1)⁻¹ := by rw [hqw]

theorem ex_e (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (v : (places k).V) : ∃ m : ℕ, 1 ≤ RamanujanSelberg.q v.1 ^ m * lam r Lv v := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (lam r Lv v)⁻¹ (q_one_lt v.1)
  refine ⟨m, ?_⟩
  have := lam_pos r hL v
  rw [inv_lt_iff_one_lt_mul₀ this] at hm
  linarith [mul_comm (lam r Lv v) (RamanujanSelberg.q v.1 ^ m)]

def eN (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (v : (places k).V) : ℕ := Nat.find (ex_e r hL v)

theorem lam_lt_one_of_exponent_ne_zero {r Lv : ℕ} (hL : 0 < Lv) (v : (places k).V) (h : eN r hL v ≠ 0) : lam r Lv v < 1 := by
  by_contra hc
  apply h
  unfold eN
  rw [Nat.find_eq_zero]
  simp only [pow_zero, one_mul]
  linarith

theorem finite_setOf_natCast_mem_asIdeal (Lv : ℕ) (hL : 0 < Lv) : {w : RamanujanSelberg.Pl k | (Lv : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hne : Ideal.span {(Lv : 𝓞 k)} ≠ 0 := by
    rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hL.ne'
  refine (Ideal.finite_factors hne).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  exact Ideal.dvd_span_singleton.mpr hw

theorem finite_support_eN (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) :
    (Function.support fun v : (places k).V => (eN r hL v : ℤ)).Finite := by
  have hf : ((fun v : (places k).V => v.1) ⁻¹' {w | (Lv : 𝓞 k) ∈ w.asIdeal} ∪
      (fun v : (places k).V => conjOf v.1) ⁻¹' {w | (Lv : 𝓞 k) ∈ w.asIdeal}).Finite := by
    refine Set.Finite.union ((finite_setOf_natCast_mem_asIdeal Lv hL).preimage fun a _ b _ e => Subtype.ext e) ?_
    refine (finite_setOf_natCast_mem_asIdeal Lv hL).preimage fun a _ b _ e => Subtype.ext ?_
    have := congrArg conjOf e
    simpa only [ArtinGaloisProofs.g1true.conjOf_conjOf] using this
  refine hf.subset fun v hv => ?_
  have h1 : eN r hL v ≠ 0 := by exact_mod_cast Function.mem_support.mp hv
  obtain ⟨⟨w, hw, hm⟩, -⟩ := lam_small hr hL v (lam_lt_one_of_exponent_ne_zero hL v h1)
  rcases Finset.mem_insert.mp hw with e | e
  · rw [e] at hm; exact Or.inl hm
  · rw [Finset.mem_singleton.mp e] at hm; exact Or.inr hm

def eS (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) : ValuationSlice k :=
  Finsupp.ofSupportFinite (fun v => (eN r hL v : ℤ)) (finite_support_eN r hL hr)

theorem sliceExponent_apply (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) (v : (places k).V) :
    eS r hL hr v = (eN r hL v : ℤ) := rfl

theorem lower (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) (t : ValuationSlice k)
    (ht : ∀ v, RamanujanSelberg.q v.1 ^ (-t v) * lam r Lv v ≤ 1) (v : (places k).V) : 0 ≤ t v + eS r hL hr v := by
  rw [sliceExponent_apply]
  by_contra hc
  push Not at hc
  have hs := Nat.find_spec (ex_e r hL v)
  have hq := q_one_lt v.1
  have hlam := lam_pos r hL v
  have h1 : RamanujanSelberg.q v.1 ^ ((eN r hL v : ℤ) + 1) ≤ RamanujanSelberg.q v.1 ^ (-t v) :=
    zpow_le_zpow_right₀ hq.le (by omega)
  rw [zpow_add₀ (by linarith), zpow_one, zpow_natCast] at h1
  have h2 := ht v
  have : RamanujanSelberg.q v.1 ^ eN r hL v * lam r Lv v * RamanujanSelberg.q v.1 ≤ 1 := by
    calc RamanujanSelberg.q v.1 ^ eN r hL v * lam r Lv v * RamanujanSelberg.q v.1 = RamanujanSelberg.q v.1 ^ eN r hL v * RamanujanSelberg.q v.1 * lam r Lv v := by ring
      _ ≤ RamanujanSelberg.q v.1 ^ (-t v) * lam r Lv v := by gcongr
      _ ≤ 1 := h2
  unfold eN at this
  nlinarith

theorem e_le (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) (v : (places k).V) :
    RamanujanSelberg.q v.1 ^ (eN r hL v) ≤ ((lam r Lv v)⁻¹) ^ 2 := by
  have hlam := lam_pos r hL v
  have hl1 := lam_le_one r Lv v
  by_cases h0 : eN r hL v = 0
  · rw [h0, pow_zero]
    exact one_le_pow₀ (one_le_inv₀ hlam |>.mpr hl1)
  · have hlt := lam_lt_one_of_exponent_ne_zero hL v h0
    obtain ⟨-, hsm⟩ := lam_small hr hL v hlt
    have hmin := Nat.find_min (ex_e r hL v) (show eN r hL v - 1 < eN r hL v by omega)
    push Not at hmin
    have hq := q_one_lt v.1
    have e1 : RamanujanSelberg.q v.1 ^ (eN r hL v) = RamanujanSelberg.q v.1 ^ (eN r hL v - 1) * RamanujanSelberg.q v.1 := by
      rw [← pow_succ]; congr 1; omega
    have hqle : RamanujanSelberg.q v.1 ≤ (lam r Lv v)⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hlam]; exact hsm
    have hpow : RamanujanSelberg.q v.1 ^ (eN r hL v - 1) < (lam r Lv v)⁻¹ := by
      have : RamanujanSelberg.q v.1 ^ (eN r hL v - 1) < 1 / lam r Lv v := by
        rw [lt_div_iff₀ hlam]; exact hmin
      rwa [one_div] at this
    rw [e1, sq]
    exact mul_le_mul hpow.le hqle (by linarith) (inv_nonneg.mpr hlam.le)

theorem nL_eq_norm_embedding_natCast (Lv : ℕ) (w : RamanujanSelberg.Pl k) : levelLocalNorm Lv w = ‖FinitePlace.embedding w (Lv : k)‖ := by
  simp [levelLocalNorm]

theorem prodT {Lv : ℕ} (hL : 0 < Lv) (T : Finset (RamanujanSelberg.Pl k)) (hT : ∀ w, (Lv : 𝓞 k) ∈ w.asIdeal → w ∈ T) :
    ∏ w ∈ T, levelLocalNorm Lv w = ((Lv : ℝ) ^ Module.finrank ℚ k)⁻¹ := by
  have hpf := FinitePlace.prod_eq_inv_abs_norm (K := k) (x := (Lv : k)) (Nat.cast_ne_zero.mpr hL.ne')
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hpf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) ?_] at hpf
  · have hn : Algebra.norm ℚ (Lv : k) = (Lv : ℚ) ^ Module.finrank ℚ k := by
      rw [show (Lv : k) = algebraMap ℚ k (Lv : ℚ) by simp, Algebra.norm_algebraMap]
    rw [hn] at hpf
    simp only [nL_eq_norm_embedding_natCast]
    rw [hpf]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  · intro w hw
    rw [Function.mem_mulSupport] at hw
    apply hT
    rw [← norm_level_lt_one_iff, nL_eq_norm_embedding_natCast]
    exact lt_of_le_of_ne (by rw [← nL_eq_norm_embedding_natCast]; exact norm_level_le_one Lv w) hw

theorem pair_prod (f : RamanujanSelberg.Pl k → ℝ) (v : {w : RamanujanSelberg.Pl k // Chosen w}) :
    (if conjOf v.1 ≠ v.1 then f v.1 * f (conjOf v.1) else f v.1) = ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), f w := by
  by_cases h : conjOf v.1 ≠ v.1
  · rw [if_pos h, Finset.prod_pair (Ne.symm h)]
  · rw [if_neg h]
    have e : conjOf v.1 = v.1 := not_not.mp h
    rw [e, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.prod_singleton]

theorem Q_eS_le_level_pow (r : ℕ) {Lv : ℕ} (hL : 0 < Lv) (hr : 1 ≤ r) :
    (eS (k := k) r hL hr).Q ≤ (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k) := by
  set T0 : Finset (RamanujanSelberg.Pl k) := (finite_setOf_natCast_mem_asIdeal Lv hL).toFinset with hT0
  set T : Finset (RamanujanSelberg.Pl k) := T0 ∪ T0.image conjOf with hTdef
  have hT : ∀ w ∈ T, conjOf w ∈ T := by
    intro w hw
    rw [hTdef, Finset.mem_union, Finset.mem_image] at hw ⊢
    rcases hw with h | ⟨w', h, rfl⟩
    · exact Or.inr ⟨w, h, rfl⟩
    · left; rwa [ArtinGaloisProofs.g1true.conjOf_conjOf]
  have hTL : ∀ w, (Lv : 𝓞 k) ∈ w.asIdeal → w ∈ T := by
    intro w hw
    rw [hTdef, Finset.mem_union]; left
    exact (finite_setOf_natCast_mem_asIdeal Lv hL).mem_toFinset.mpr hw
  obtain ⟨VT, hVT⟩ : ∃ VT : Finset (places k).V, VT = T.subtype Chosen := ⟨_, rfl⟩
  have hsub : (eS (k := k) r hL hr).support ⊆ VT := by
    intro v hv
    rw [hVT]
    refine Finset.mem_subtype.mpr ?_
    have h1 : eN r hL v ≠ 0 := by
      have := Finsupp.mem_support_iff.mp hv
      rw [sliceExponent_apply] at this
      exact_mod_cast this
    obtain ⟨⟨w, hw, hm⟩, -⟩ := lam_small hr hL v (lam_lt_one_of_exponent_ne_zero hL v h1)
    rcases Finset.mem_insert.mp hw with e | e
    · rw [← e]; exact hTL w hm
    · have := hT w (hTL w hm)
      rw [Finset.mem_singleton.mp e, ArtinGaloisProofs.g1true.conjOf_conjOf] at this
      exact this
  have hprod : ∏ v ∈ VT, lam r Lv v = ((Lv : ℝ) ^ Module.finrank ℚ k)⁻¹ ^ r := by
    rw [← prodT hL T hTL, prod_group T hT, ← Finset.prod_pow, hVT]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [lam]
    exact congrArg (· ^ r) (pair_prod (levelLocalNorm Lv) v).symm
  have hge : ∀ v ∈ VT, 1 ≤ ((lam r Lv v)⁻¹) ^ 2 := fun v _ =>
    one_le_pow₀ ((one_le_inv₀ (lam_pos r hL v)).mpr (lam_le_one r Lv v))
  calc (eS (k := k) r hL hr).Q = ∏ v ∈ (eS (k := k) r hL hr).support, RamanujanSelberg.q v.1 ^ (eN r hL v) := by
        rw [Q_eq]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [sliceExponent_apply, zpow_natCast]
    _ ≤ ∏ v ∈ (eS (k := k) r hL hr).support, ((lam r Lv v)⁻¹) ^ 2 :=
        Finset.prod_le_prod₀ (fun v _ => pow_nonneg (q_pos v.1).le _) fun v _ => e_le r hL hr v
    _ ≤ ∏ v ∈ VT, ((lam r Lv v)⁻¹) ^ 2 := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ v ∈ VT \ (eS (k := k) r hL hr).support, ((lam r Lv v)⁻¹) ^ 2 := by
          simpa using Finset.prod_le_prod₀ (s := VT \ (eS (k := k) r hL hr).support) (f := fun _ => (1 : ℝ))
            (fun _ _ => zero_le_one) (fun v hv => hge v (Finset.sdiff_subset hv))
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun v _ => pow_nonneg (inv_nonneg.mpr (lam_pos r hL v).le) _) h1
    _ = ((∏ v ∈ VT, lam r Lv v)⁻¹) ^ 2 := by rw [Finset.prod_pow, Finset.prod_inv_distrib]
    _ = (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k) := by
        rw [hprod]
        simp only [inv_pow, inv_inv, ← pow_mul]
        ring_nf

end ArtinGaloisProofs.SliceMinorEstimates
