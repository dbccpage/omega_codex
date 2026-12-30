import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.EntryBounds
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
open SimpleTraceFormula.CuspFormSmoothing
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ}
def ex (N a : ℕ) (t : ℝ) (i : Fin N) : ℝ := if (i : ℕ) < a then ((N : ℝ) - a) * t else -(a : ℝ) * t
theorem splitTorus_eq_diag_exponent (a : ℕ) (t : ℝ) : jG (ArtinAllFieldsProofs.P3_11.sA K N a t) = aT (ex N a t) := by
  refine Units.ext (Matrix.ext fun i j => adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_)
  · show (Matrix.diagonal (fun i => algebraMap ℝ ℝ (Real.exp (ex N a t i))) : Matrix _ _ ℝ) i j = LocalHarmonicAnalysis.FlathNumberField.eR w ((Matrix.diagonal (fun i => (eA (ex N a t i) : AdeleRingProduct K))) i j)
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]; rfl
    · simp only [Matrix.diagonal_apply_ne _ h]; exact (map_zero _).symm
  · show (Matrix.diagonal (fun i => algebraMap ℝ ℂ (Real.exp (ex N a t i))) : Matrix _ _ ℂ) i j = LocalHarmonicAnalysis.FlathNumberField.eC w ((Matrix.diagonal (fun i => (eA (ex N a t i) : AdeleRingProduct K))) i j)
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]; rfl
    · simp only [Matrix.diagonal_apply_ne _ h]; exact (map_zero _).symm
  · show (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j = ((Matrix.diagonal (fun i => (eA (ex N a t i) : AdeleRingProduct K))) i j).2
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; rfl
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]; rfl
theorem aT_ent (u v : Fin N → ℝ) (x : GL (Fin N) (AdeleRingProduct K)) (i j : Fin N) :
    (aT u * x * aT v).val i j = eA (u i) * x.val i j * eA (v j) := by
  show (Matrix.diagonal (fun i => (eA (u i) : AdeleRingProduct K)) * x.val * Matrix.diagonal (fun i => (eA (v i) : AdeleRingProduct K))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
theorem ex_le (a : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    ex N a t i - ex N a t j ≤ ((if (i : ℕ) < a ∧ ¬(j : ℕ) < a then 1 else 0 : ℕ) : ℝ) * ((N : ℝ) * t) := by
  have : 0 ≤ (N : ℝ) * t := by positivity
  unfold ex
  by_cases h1 : (i : ℕ) < a <;> by_cases h2 : (j : ℕ) < a <;> simp [h1, h2] <;> nlinarith
theorem ncard_lattice_points_box_le {C : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} (hC : IsCompact C) : ∃ c : ℝ, 0 ≤ c ∧ ∀ T ≥ (1 : ℝ),
    {q : K | ‖(φK K q).1‖ ≤ T ∧ (φK K q).2 ∈ C}.Finite ∧
    ({q : K | ‖(φK K q).1‖ ≤ T ∧ (φK K q).2 ∈ C}.ncard : ℝ) ≤ c * T ^ Module.finrank ℚ K := by
  classical
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 1)
  let D := adK χ
  have rk : Module.finrank ℝ (ArchimedeanCompletionProduct K) = Module.finrank ℚ K := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank K,
      show InfinitePlace.nrRealPlaces K = Fintype.card (AutomorphicRepresentationsGL.RP K) from by
        unfold InfinitePlace.nrRealPlaces; simp only [← Nat.card_eq_fintype_card],
      show InfinitePlace.nrComplexPlaces K = Fintype.card (AutomorphicRepresentationsGL.CP K) from by
        unfold InfinitePlace.nrComplexPlaces; simp only [← Nat.card_eq_fintype_card]]
    ring
  let e := (Module.finBasisOfFinrankEq ℝ (ArchimedeanCompletionProduct K) rk).equivFunL
  let M := ‖e.toContinuousLinearMap‖
  have M0 : 0 ≤ M := norm_nonneg _
  have fN : {q : K | φK K q ∈ (e.symm '' Metric.closedBall 0 1) ×ˢ ((fun p : AutomorphicRepresentationsGL.FiniteAdeles₄ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K => p.1 - p.2) '' (C ×ˢ C))}.Finite :=
    D.disc _ (((isCompact_closedBall 0 1).image e.symm.continuous).prod ((hC.prod hC).image continuous_sub))
  refine ⟨fN.toFinset.card * (2 * M + 3) ^ Module.finrank ℚ K, by positivity, fun T hT => ?_⟩
  have := FiniteDimensional.proper_real (ArchimedeanCompletionProduct K)
  have fs : {q : K | ‖(φK K q).1‖ ≤ T ∧ (φK K q).2 ∈ C}.Finite :=
    (D.disc _ ((isCompact_closedBall 0 T).prod hC)).subset fun q h => ⟨mem_closedBall_zero_iff.2 h.1, h.2⟩
  refine ⟨fs, ?_⟩
  let f : K → Fin (Module.finrank ℚ K) → ℤ := fun q i => ⌊e (φK K q).1 i⌋
  have h1 := Finset.card_le_mul_card_image (f := f) fs.toFinset fN.toFinset.card fun a ha => by
    obtain ⟨q0, h0, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.card_le_card_of_injOn (· - q0) (fun q hq => ?_) fun _ _ _ _ h => sub_left_injective h
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_setOf_eq] at hq h0
    simp only [Finite.coe_toFinset, mem_setOf_eq, map_sub]
    refine ⟨⟨e ((φK K q).1 - (φK K q0).1), mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_),
      e.symm_apply_apply _⟩, ⟨_, _⟩, ⟨hq.1.2, h0.2⟩, rfl⟩
    rw [map_sub]
    exact (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hq.2 i)).le
  have h2 : (fs.toFinset.image f).card ≤ (Fintype.piFinset fun _ : Fin (Module.finrank ℚ K) =>
      Finset.Icc (-(⌈M * T⌉₊ : ℤ)) ⌈M * T⌉₊).card := Finset.card_le_card fun a ha => by
    obtain ⟨q, h0, rfl⟩ := Finset.mem_image.1 ha
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have := abs_le.1 (((norm_le_pi_norm _ i).trans (e.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl
      (fs.mem_toFinset.1 h0).1)).trans (Nat.le_ceil _))
    exact ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩
  rw [Fintype.card_piFinset_const, Int.card_Icc] at h2
  have h3 : ((((⌈M * T⌉₊ : ℤ) + 1 - -(⌈M * T⌉₊ : ℤ)).toNat : ℕ) : ℝ) ≤ (2 * M + 3) * T := by
    rw [show ((⌈M * T⌉₊ : ℤ) + 1 - -(⌈M * T⌉₊ : ℤ)).toNat = 2 * ⌈M * T⌉₊ + 1 by omega]
    have := (Nat.ceil_lt_add_one (show 0 ≤ M * T by positivity)).le
    push_cast; nlinarith
  rw [Set.ncard_eq_toFinset_card _ fs, mul_assoc, ← mul_pow]
  refine (Nat.cast_le.2 (h1.trans (Nat.mul_le_mul_left _ h2))).trans ?_
  push_cast
  gcongr
theorem sum_w {a : ℕ} (ha : a ≤ N) :
    ∑ p : Fin N × Fin N, (if (p.1 : ℕ) < a ∧ ¬(p.2 : ℕ) < a then 1 else 0 : ℕ) = a * (N - a) := by
  have e : (Finset.univ.filter fun i : Fin N => (i : ℕ) < a).card = a := by
    rw [← Fintype.card_subtype, Fintype.card_congr (⟨fun i => ⟨i.1.1, i.2⟩, fun i => ⟨⟨i.1, i.2.trans_le ha⟩, i.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : {i : Fin N // (i : ℕ) < a} ≃ Fin a), Fintype.card_fin]
  have e' : (Finset.univ.filter fun i : Fin N => ¬(i : ℕ) < a).card = N - a := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N => (i : ℕ) < a)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [← Finset.card_filter, show (Finset.univ.filter fun p : Fin N × Fin N => (p.1 : ℕ) < a ∧ ¬(p.2 : ℕ) < a) =
    (Finset.univ.filter fun i : Fin N => (i : ℕ) < a) ×ˢ (Finset.univ.filter fun i : Fin N => ¬(i : ℕ) < a) from
    by ext p; simp, Finset.card_product, e, e']
theorem norm_entry_le_norm_archMatrix (g : GL (Fin N) (AdeleRingProduct K)) (i j : Fin N) : ‖(g.val i j).1‖ ≤ ‖matL g‖ :=
  (norm_le_pi_norm (matL g i) j).trans (norm_le_pi_norm (matL g) i)
theorem conj_eq {G : Type} [Group G] (s g : G) : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
theorem norm_entry_rational_conj {a : ℕ} {t τ : ℝ} {η : GL (Fin N) K} {σ x g : GA K (Fin N)} (hσ : σ = ArtinAllFieldsProofs.P3_11.sA K N a t)
    (h : rationalToAdelicGL₄ K _ η = scA (aI τ) * g) (hg : g = σ * x * σ⁻¹) (i j : Fin N) :
    ‖(φK K (η.val i j)).1‖ = Real.exp (τ + (ex N a t i - ex N a t j)) * ‖((jG x).val i j).1‖ ∧
    (φK K (η.val i j)).2 = ((jG x).val i j).2 := by
  have e : (GeneralLinearGroup.map (φK K) η : GL (Fin N) (AdeleRingProduct K)) =
      aT ((fun _ => τ) + ex N a t) * jG x * aT (-ex N a t) := by
    rw [← adelicEmbedding_rational_eq_map, h, hg, map_mul, map_mul, map_mul, map_inv, UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, LocalHarmonicAnalysis.FlathNumberField.aT_add, ← aT_inv, hσ, splitTorus_eq_diag_exponent]
    simp only [mul_assoc]
  have e2 : φK K (η.val i j) = eA (τ + (ex N a t i - ex N a t j)) * (jG x).val i j := by
    refine ((congrArg (fun g : GL (Fin N) (AdeleRingProduct K) => g.val i j) e).trans (aT_ent _ _ _ i j)).trans ?_
    rw [mul_comm _ (eA ((-ex N a t) j)), ← mul_assoc, ← LocalHarmonicAnalysis.FlathNumberField.e_add]
    congr 2
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [e2]
  exact ⟨e_norm _ _, e_snd _ _⟩
theorem card_points_conj_le_exp (hN : 0 < N) (s : Soft K N) {c0 : ℝ} (hc : 0 < c0) {a : ℕ} (ha : a ≤ N) {O : Set (GA K (Fin N))}
    (hO : IsCompact O) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      {γ : Gam K N c0 | (ArtinAllFieldsProofs.P3_11.sA K N a m)⁻¹ * γ.1 * ArtinAllFieldsProofs.P3_11.sA K N a m ∈ O}.Finite ∧
      ({γ : Gam K N c0 | (ArtinAllFieldsProofs.P3_11.sA K N a m)⁻¹ * γ.1 * ArtinAllFieldsProofs.P3_11.sA K N a m ∈ O}.ncard : ℝ) ≤
        C * Real.exp ((Module.finrank ℚ K : ℝ) * a * ((N : ℝ) - a) * N * m) := by
  classical
  have := s.lgA
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨R, hR⟩ := hO.exists_bound_of_continuousOn AutomorphicRepresentationsGL.continuous_logNormDet.continuousOn
  have hOj : IsCompact ((jG : GA K (Fin N) → _) '' O) := hO.image isClosedEmbedding_jG.continuous
  obtain ⟨M, hM⟩ := hOj.exists_bound_of_continuousOn (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K)).continuousOn
  have hCf : IsCompact (⋃ p : Fin N × Fin N, (fun g : GL (Fin N) (AdeleRingProduct K) => (g.val p.1 p.2).2) '' (jG '' O)) :=
    isCompact_iUnion fun p => hOj.image (continuous_snd.comp (SymplecticTransfer.gl_entry_cont p.1 p.2))
  obtain ⟨c, c00, hcl⟩ := ncard_lattice_points_box_le hCf
  set A : ℝ := 1 + Real.exp |R| * |M| with hA
  have A1 : 1 ≤ A := by have : 0 ≤ Real.exp |R| * |M| := by positivity
                        linarith
  have tγ : ∀ p : GL (Fin N) K × ℤ, AutomorphicRepresentationsGL.tG (rationalToAdelicGL₄ K _ p.1 * scA (aI c0) ^ p.2 : GA K (Fin N)) = p.2 * c0 := fun p => by
    rw [AutomorphicRepresentationsGL.logNormDet_mul, logModulus_ratG_eq_zero, tGa_zpow, AutomorphicRepresentationsGL.tG_scA_aI]; ring
  choose f hf1 using fun γ : Gam K N c0 => ((s.mem hN c0 hc γ.1).1 γ.2).exists
  have fi : Function.Injective f := fun x y e => Subtype.ext (by rw [hf1 x, hf1 y, e])
  have tf : ∀ γ : Gam K N c0, AutomorphicRepresentationsGL.tG γ.1 = (f γ).2 * c0 := fun γ => by
    conv_lhs => rw [hf1 γ]
    exact tγ _
  have pf : ∀ γ : Gam K N c0, scA (aI (-AutomorphicRepresentationsGL.tG γ.1)) * γ.1 = rationalToAdelicGL₄ K _ (f γ).1 := fun γ => by
    have : (AutomorphicRepresentationsGL.pj γ.1).1 = rationalToAdelicGL₄ K _ (f γ).1 := by
      conv_lhs => rw [hf1 γ]
      rw [AutomorphicRepresentationsGL.normOneProj_mul, pj_scA_zpow_eq_one hN, mul_one, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem _⟩]
    exact this
  refine ⟨c ^ Fintype.card (Fin N × Fin N) * A ^ (Fintype.card (Fin N × Fin N) * Module.finrank ℚ K) * (2 * |R| / c0 + 1),
    by positivity, fun m => ?_⟩
  set σ := ArtinAllFieldsProofs.P3_11.sA K N a m with hσ
  set Z := {γ : Gam K N c0 | σ⁻¹ * γ.1 * σ ∈ O}
  have ginv : ∀ γ ∈ Z, |AutomorphicRepresentationsGL.tG γ.1| ≤ R := fun γ hγ => by
    have := hR _ hγ
    have i : AutomorphicRepresentationsGL.tG σ⁻¹ = - AutomorphicRepresentationsGL.tG σ := by
      have := AutomorphicRepresentationsGL.logNormDet_mul σ σ⁻¹; rw [mul_inv_cancel, tGa_one] at this; linarith
    rw [AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul, i, Real.norm_eq_abs] at this
    convert this using 2; ring
  let w : Fin N × Fin N → ℕ := fun p => if (p.1 : ℕ) < a ∧ ¬(p.2 : ℕ) < a then 1 else 0
  set P : ℝ := Real.exp ((N : ℝ) * m) with hP
  have P1 : 1 ≤ P := Real.one_le_exp (by positivity)
  let T : Fin N × Fin N → ℝ := fun p => A * P ^ w p
  have T1 : ∀ p, 1 ≤ T p := fun p => one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ P1)
  have ent : ∀ γ ∈ Z, ∀ p : Fin N × Fin N, ‖(φK K ((f γ).1.val p.1 p.2)).1‖ ≤ T p ∧
      (φK K ((f γ).1.val p.1 p.2)).2 ∈ ⋃ p : Fin N × Fin N, (fun g : GL (Fin N) (AdeleRingProduct K) => (g.val p.1 p.2).2) '' (jG '' O) := by
    intro γ hγ p
    obtain ⟨q1, q2⟩ := norm_entry_rational_conj (σ := σ) (x := σ⁻¹ * γ.1 * σ) hσ (τ := -AutomorphicRepresentationsGL.tG γ.1) (pf γ).symm (conj_eq σ γ.1) p.1 p.2
    have hb : ‖((jG (σ⁻¹ * γ.1 * σ)).val p.1 p.2).1‖ ≤ |M| :=
      (norm_entry_le_norm_archMatrix (jG (σ⁻¹ * γ.1 * σ)) p.1 p.2).trans ((hM _ (mem_image_of_mem jG hγ)).trans (le_abs_self _))
    refine ⟨?_, mem_iUnion.2 ⟨p, _, mem_image_of_mem jG hγ, q2.symm⟩⟩
    have h1 : -AutomorphicRepresentationsGL.tG γ.1 + (ex N a m p.1 - ex N a m p.2) ≤ |R| + (w p : ℝ) * ((N : ℝ) * m) := by
      have := ex_le a (Nat.cast_nonneg m) p.1 p.2
      have := (abs_le.1 ((ginv γ hγ).trans (le_abs_self _))).1
      simp only [w]; linarith
    refine q1.trans_le ((mul_le_mul (Real.exp_le_exp.2 h1) hb (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [Real.exp_add, Real.exp_nat_mul, ← hP]
    have : 0 ≤ P ^ w p := by positivity
    simp only [T, hA]
    nlinarith
  have lf := fun p => (hcl (T p) (T1 p)).1
  let S : Set (GL (Fin N) K) := (fun γ => (f γ).1) '' Z
  have mS : MapsTo (fun (η : GL (Fin N) K) (p : Fin N × Fin N) => η.val p.1 p.2) S
      (Fintype.piFinset fun p : Fin N × Fin N => (lf p).toFinset) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => (lf p).mem_toFinset.2 (ent γ hγ p)
  have iS : InjOn (fun (η : GL (Fin N) K) (p : Fin N × Fin N) => η.val p.1 p.2) S := fun x _ y _ e =>
    Units.ext (Matrix.ext fun i j => congrFun e (i, j))
  have F1 : S.Finite := Finite.of_injOn mS iS (Finset.finite_toSet _)
  obtain ⟨Tf, Tc⟩ := ncard_T (lo := 0) (R := R) hc
  have mp : MapsTo f Z (S ×ˢ {k : ℤ | |k * c0 - 0| ≤ R}) := fun γ hγ =>
    ⟨⟨γ, hγ, rfl⟩, by
      show |((f γ).2 : ℝ) * c0 - 0| ≤ R
      rw [sub_zero, ← tf]; exact ginv γ hγ⟩
  have fin := F1.prod Tf
  refine ⟨Finite.of_injOn mp fi.injOn fin, ?_⟩
  refine (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp fi.injOn fin)).trans ?_
  rw [ncard_prod, Nat.cast_mul]
  have F2 : (S.ncard : ℝ) ≤ ∏ p : Fin N × Fin N, c * T p ^ Module.finrank ℚ K := by
    refine (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mS iS (Finset.finite_toSet _))).trans ?_
    rw [ncard_coe_finset, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p _ => ?_
    rw [← Set.ncard_eq_toFinset_card _ (lf p)]
    exact (hcl (T p) (T1 p)).2
  refine (mul_le_mul F2 Tc (Nat.cast_nonneg _) (Finset.prod_nonneg fun p _ => by have := T1 p; positivity)).trans (le_of_eq ?_)
  have eP : P ^ (Module.finrank ℚ K * (a * (N - a))) =
      Real.exp ((Module.finrank ℚ K : ℝ) * a * ((N : ℝ) - a) * N * m) := by
    rw [hP, ← Real.exp_nat_mul]; push_cast [Nat.cast_sub ha]; congr 1; ring
  simp only [T, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.sum_mul, sum_w ha, mul_comm (a * (N - a)) (Module.finrank ℚ K), eP,
    mul_comm (Module.finrank ℚ K) (Fintype.card (Fin N × Fin N))]
  ring
end ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
