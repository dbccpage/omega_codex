import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.LatticePointCount
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField Matrix Set Filter Module
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct ArchimedeanCompletionProduct φK eA aT adK matL pF e_norm e_snd aT_inv adelicEmbedding_rational_eq_map isClosedEmbedding_jG adeleRingProduct_ext)
open SimpleTraceFormula (Gam Soft)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ}
def tv {R : Type} [CommRing R] (i j : Fin N) (h : i ≠ j) (z : R) : GL (Fin N) R :=
  ⟨Matrix.transvection i j z, Matrix.transvection i j (-z),
    by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel, Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel, Matrix.transvection_zero]⟩
theorem transvection_val₂ {R : Type} [CommRing R] (i j : Fin N) (h : i ≠ j) (z : R) :
    (tv i j h z).val = 1 + Matrix.single i j z := rfl
theorem transvection_conj_entry {R : Type} [CommRing R] (i j : Fin N) (h : i ≠ j) (z : R) (g : GL (Fin N) R) (p q : Fin N) :
    (g * tv i j h z * g⁻¹).val p q = (1 : Matrix (Fin N) (Fin N) R) p q + g.val p i * z * (g⁻¹).val j q := by
  rw [Units.val_mul, Units.val_mul, transvection_val₂, mul_add, mul_one, add_mul, Units.mul_inv, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro b _ hb; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · simp
theorem continuous_transvection₂ (i j : Fin N) (h : i ≠ j) : Continuous fun z : AdeleRingProduct K => tv i j h z := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun p q => ?_, continuous_matrix fun p q => ?_⟩
  · show Continuous fun z : AdeleRingProduct K => (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct K)) p q + Matrix.single i j z p q
    simp only [Matrix.single_apply]
    split_ifs <;> fun_prop
  · show Continuous fun z : AdeleRingProduct K => (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct K)) p q + Matrix.single i j (-z) p q
    simp only [Matrix.single_apply]
    split_ifs <;> fun_prop
theorem evd (hN : 0 < N) (s : Soft K N) {c0 : ℝ} (hc : 0 < c0) {a : ℕ} (ha0 : 0 < a) (ha : a < N) {O : Set (GA K (Fin N))}
    (hO : IsCompact O) (b : GA K (Fin N)) :
    ∀ᶠ m : ℕ in atTop, ∀ γ : Gam K N c0, (ArtinAllFieldsProofs.P3_11.sA K N a m)⁻¹ * γ.1 * b ∉ O := by
  classical
  have := s.lgA
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 1)
  set i0 : Fin N := ⟨0, hN⟩ with hi0
  set L : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩ with hL
  have ne : i0 ≠ L := fun e => by have := congrArg Fin.val e; simp [i0, L] at this; omega
  let u : GL (Fin N) K := tv i0 L ne 1
  have hG : IsCompact ((fun ω : GA K (Fin N) => jG (b * ω⁻¹)) '' O) :=
    hO.image (isClosedEmbedding_jG.continuous.comp (continuous_const.mul continuous_inv))
  obtain ⟨M1, hM1⟩ := hG.exists_bound_of_continuousOn (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K)).continuousOn
  obtain ⟨M2, hM2⟩ := hG.exists_bound_of_continuousOn
    ((LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K)).comp continuous_inv).continuousOn
  have := FiniteDimensional.proper_real (ArchimedeanCompletionProduct K)
  have hZ : IsCompact (Metric.closedBall (0 : ArchimedeanCompletionProduct K) 1 ×ˢ ({1} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) :=
    (isCompact_closedBall 0 1).prod isCompact_singleton
  have hK : IsCompact ((fun p : GL (Fin N) (AdeleRingProduct K) × AdeleRingProduct K => p.1 * tv i0 L ne p.2 * p.1⁻¹) ''
      (((fun ω : GA K (Fin N) => jG (b * ω⁻¹)) '' O) ×ˢ (Metric.closedBall (0 : ArchimedeanCompletionProduct K) 1 ×ˢ ({1} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K))))) :=
    (hG.prod hZ).image ((continuous_fst.mul ((continuous_transvection₂ i0 L ne).comp continuous_snd)).mul continuous_fst.inv)
  have hfin := LocalHarmonicAnalysis.FlathNumberField.rat_fin (D := adK χ) hK
  have inj : Function.Injective fun x : K => (φK K x).1 := ((RingHom.fst _ _).comp (φK K)).injective
  have lim : Tendsto (fun m : ℕ => |M1| * Real.exp (-((N : ℝ) * m)) * |M2|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (N : ℝ) * m) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hN)
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul |M1|).mul_const |M2|
  have ev : ∀ᶠ m : ℕ in atTop, ∀ q ∈ hfin.toFinset, q ≠ 1 →
      ∃ p : Fin N × Fin N, |M1| * Real.exp (-((N : ℝ) * m)) * |M2| <
        ‖(φK K (q.val p.1 p.2)).1 - (φK K ((1 : Matrix (Fin N) (Fin N) K) p.1 p.2)).1‖ := by
    refine (Filter.eventually_all_finset _).2 fun q _ => ?_
    by_cases hq : q = 1
    · exact Eventually.of_forall fun m h => absurd hq h
    obtain ⟨p1, p2, hp⟩ : ∃ p1 p2, q.val p1 p2 ≠ (1 : Matrix (Fin N) (Fin N) K) p1 p2 := by
      by_contra h
      push Not at h
      exact hq (Units.ext (Matrix.ext h))
    filter_upwards [lim.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (inj e))))] with m hm _
    exact ⟨(p1, p2), hm⟩
  filter_upwards [ev] with m hm γ hγ
  set σ := ArtinAllFieldsProofs.P3_11.sA K N a m with hσ
  obtain ⟨⟨η, k⟩, eγ⟩ := ((s.mem hN c0 hc γ.1).1 γ.2).exists
  set ω := σ⁻¹ * γ.1 * b with hω
  set q := η⁻¹ * u * η with hq
  have q1 : q ≠ 1 := fun e => by
    have : u = 1 := by
      calc u = η * q * η⁻¹ := by rw [hq]; group
        _ = 1 := by rw [e, mul_one, mul_inv_cancel]
    have := congrArg (fun g : GL (Fin N) K => g.val i0 L) this
    simp [u, transvection_val₂, Matrix.one_apply_ne ne] at this
  have cm : ∀ g : GA K (Fin N), scA (aI c0) ^ k * g = g * scA (aI c0) ^ k := fun g =>
    (Commute.zpow_left (show Commute (scA (aI c0)) g from AutomorphicRepresentationsGL.adelicScalar_comm (aI c0) g) k)
  have e1 : rationalToAdelicGL₄ K _ q = b * ω⁻¹ * (σ⁻¹ * rationalToAdelicGL₄ K _ u * σ) * (b * ω⁻¹)⁻¹ := by
    have h1 : b * ω⁻¹ = γ.1⁻¹ * σ := by rw [hω]; group
    rw [h1, eγ, hq, map_mul, map_mul, map_inv]
    generalize rationalToAdelicGL₄ K (Fin N) η = A
    generalize rationalToAdelicGL₄ K (Fin N) u = U
    have := cm (A⁻¹ * U * A)
    calc A⁻¹ * U * A = (scA (aI c0) ^ k)⁻¹ * ((scA (aI c0) ^ k) * (A⁻¹ * U * A)) := by rw [inv_mul_cancel_left]
      _ = (scA (aI c0) ^ k)⁻¹ * ((A⁻¹ * U * A) * scA (aI c0) ^ k) := by rw [this]
      _ = _ := by group
  set z : AdeleRingProduct K := eA (-((N : ℝ) * m)) with hz
  have e2 : jG (σ⁻¹ * rationalToAdelicGL₄ K _ u * σ) = tv i0 L ne z := by
    rw [map_mul, map_mul, map_inv, hσ, splitTorus_eq_diag_exponent, aT_inv, adelicEmbedding_rational_eq_map]
    refine Units.ext (Matrix.ext fun p r => ?_)
    rw [aT_ent, transvection_val₂]
    show eA _ * (Matrix.map (Matrix.transvection i0 L (1 : K)) (φK K)) p r * eA _ = _
    rw [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, map_add, mul_add, add_mul, Matrix.add_apply]
    congr 1
    · by_cases h : p = r
      · subst h
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one, mul_one, ← LocalHarmonicAnalysis.FlathNumberField.e_add]
        simp [LocalHarmonicAnalysis.FlathNumberField.e_zero]
      · simp [Matrix.one_apply_ne h]
    · by_cases h : i0 = p ∧ L = r
      · obtain ⟨rfl, rfl⟩ := h
        rw [Matrix.single_apply_same, Matrix.single_apply_same, map_one, mul_one, ← LocalHarmonicAnalysis.FlathNumberField.e_add, hz]
        congr 1
        have h0 : (i0 : ℕ) < a := ha0
        have h1 : ¬(L : ℕ) < a := by simp [L]; omega
        simp only [Pi.neg_apply, ex, h0, h1, if_true, if_false]; ring
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, Matrix.single_apply_of_ne _ _ _ _ _ h, map_zero, mul_zero, zero_mul]
  have e3 : jG (rationalToAdelicGL₄ K _ q) = jG (b * ω⁻¹) * tv i0 L ne z * (jG (b * ω⁻¹))⁻¹ := by
    rw [e1, map_mul, map_mul, map_inv, e2]
  have z2 : z.2 = 1 := rfl
  have z1 : ‖z.1‖ = Real.exp (-((N : ℝ) * m)) := by
    have := e_norm (-((N : ℝ) * m)) (1 : AdeleRingProduct K)
    rwa [mul_one, Prod.fst_one, norm_one, mul_one] at this
  have hg : jG (b * ω⁻¹) ∈ (fun ω : GA K (Fin N) => jG (b * ω⁻¹)) '' O := ⟨ω, hγ, rfl⟩
  have qm : q ∈ hfin.toFinset := hfin.mem_toFinset.2
    ⟨(jG (b * ω⁻¹), z), ⟨hg, mem_closedBall_zero_iff.2 (by rw [z1]; exact Real.exp_le_one_iff.2 (by
      have : 0 ≤ (N : ℝ) * m := by positivity
      linarith)), z2⟩, by
        show jG (b * ω⁻¹) * tv i0 L ne z * (jG (b * ω⁻¹))⁻¹ = _
        rw [← e3, adelicEmbedding_rational_eq_map]; rfl⟩
  obtain ⟨⟨p, r⟩, hp⟩ := hm q qm q1
  have e4 : φK K (q.val p r) = (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct K)) p r +
      (jG (b * ω⁻¹)).val p i0 * z * ((jG (b * ω⁻¹))⁻¹).val L r := by
    rw [← transvection_conj_entry i0 L ne z, ← e3, adelicEmbedding_rational_eq_map]; rfl
  have e5 : (φK K ((1 : Matrix (Fin N) (Fin N) K) p r)) = (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct K)) p r := by
    by_cases h : p = r
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  refine absurd hp (not_lt.2 ?_)
  rw [e4, e5, Prod.fst_add, add_sub_cancel_left, Prod.fst_mul, Prod.fst_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ?_ z1.le (norm_nonneg _)
    (abs_nonneg _))) ?_ (norm_nonneg _) (by positivity))
  · exact (norm_entry_le_norm_archMatrix _ _ _).trans ((hM1 _ hg).trans (le_abs_self _))
  · exact (norm_entry_le_norm_archMatrix _ _ _).trans ((hM2 _ hg).trans (le_abs_self _))
end ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
