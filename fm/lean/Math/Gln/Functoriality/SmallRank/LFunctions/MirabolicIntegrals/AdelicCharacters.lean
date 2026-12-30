import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AdelicCharacters
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
attribute [local instance] ra
local instance : MeasurableConstVAdd (Fin n → K) (AdelicRowVector K (Fin n)) := ⟨fun ξ => measurable_const_add (rv ξ)⟩
local instance (μ : Measure (AdelicRowVector K (Fin n))) [μ.IsAddLeftInvariant] : VAddInvariantMeasure (Fin n → K) (AdelicRowVector K (Fin n)) μ :=
  ⟨fun ξ s _ => measure_preimage_add μ (rv ξ) s⟩
theorem orth_gen (e : AdelicRowVector K (Fin n) → ℂ) (ea : ∀ x y, e (x + y) = e x * e y)
    (er : ∀ ξ, e (rv ξ) = 1) {y} (hy : e y ≠ 1) : ∫ x in AdelicVectorFundamentalDomain K (Fin n), e x ∂μV K (Fin n) = 0 := by
  have h := (fdT (μV K (Fin n)) (.refl _) (measurable_add_const y) fun _ _ => add_assoc _ _ _).setIntegral_eq fdV
    (f := fun x => e (x + y)) fun η x => by
      show e (rv η + x + y) = _
      rw [add_assoc, ea, er, one_mul]
  rw [(measurePreserving_add_right (μV K (Fin n)) y).setIntegral_preimage_emb (measurableEmbedding_addRight y) e] at h
  simp only [ea, integral_mul_const] at h
  exact by_contra fun c => hy (mul_left_cancel₀ c (h.symm.trans (mul_one _).symm))
variable (E : Emb K L)
theorem A_cont : Continuous E.A := by
  have r : Continuous E.R := (AddMonoidHomClass.isometry_of_norm E.R E.R_norm).continuous
  exact (r.comp continuous_fst).prodMk (E.F_cont.comp continuous_snd)
theorem A_rat (a : K) : E.A (φK K a) = φK L (algebraMap K L a) := E.rat a
def eC (ξ : Fin n → L) (u : AdelicRowVector K (Fin n)) : ℂ := χa E.δ (rv ξ ⬝ᵥ fun i => E.A (u i))
theorem χa_ap (a : Lˣ) (x : AdeleRingProduct L) : χa a x = χK L (φK L a * x) := by
  simp only [χa, AddChar.mulShift_apply]
theorem adelicCharacter_add (ξ : Fin n → L) (x y) : eC E ξ (x + y) = eC E ξ x * eC E ξ y := by
  simp only [eC, Pi.add_apply, map_add]
  rw [show (fun i => E.A (x i) + E.A (y i)) = (fun i => E.A (x i)) + fun i => E.A (y i) from rfl, dotProduct_add,
    AddChar.map_add_eq_mul]
theorem adelicCharacter_rational (ξ : Fin n → L) (q : Fin n → K) : eC E ξ (rv q) = 1 := by
  have : (rv ξ ⬝ᵥ fun i => E.A (rv q i)) = φK L (ξ ⬝ᵥ fun i => algebraMap K L (q i)) := by
    simp [rv, dotProduct, map_sum, A_rat]
  rw [eC, this, χa_ap, ← map_mul]
  exact psK.rat _
theorem norm_eC (ξ : Fin n → L) (u) : ‖eC E ξ u‖ = 1 := by rw [eC, χa_ap]; exact psK.nrm _
theorem continuous_adelicCharacter (ξ : Fin n → L) : Continuous (eC E ξ) := by
  have : eC E ξ = fun u => χK L (φK L E.δ * (rv ξ ⬝ᵥ fun i => E.A (u i))) := funext fun u => χa_ap _ _
  rw [this]
  refine psK.cont.comp (continuous_const.mul (continuous_const.dotProduct ?_))
  exact continuous_pi fun i => (A_cont E).comp (continuous_apply i)
theorem eC_algebraMap (ξ : Fin n → K) (u) : eC E (fun i => algebraMap K L (ξ i)) u = 1 := by
  have : (rv (fun i => algebraMap K L (ξ i)) ⬝ᵥ fun i => E.A (u i)) = E.A (rv ξ ⬝ᵥ u) := by
    simp [rv, dotProduct, map_sum, A_rat]
  rw [eC, this, χa_ap]
  exact E.trA _
theorem archimedeanTrace_smul (r : ℝ) (x : ArchimedeanCompletionProduct L) : trI (r • x) = r * trI x := by
  simp only [trI, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum, mul_add]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp; ring
theorem exists_adelicCharacter_ne_one {ξ : Fin n → L} (h : ∀ q : Fin n → K, ξ ≠ fun i => algebraMap K L (q i)) : ∃ y, eC E ξ y ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ξ i ∉ range (algebraMap K L) := by
    by_contra! c
    choose q hq using c
    exact h q (funext fun i => (hq i).symm)
  obtain ⟨x, hx⟩ := not_forall.1 (mt (E.nd (ξ i)) hi)
  set T := trI ((φK L (E.δ * ξ i)).1 * E.R x) with hT
  have T0 : T ≠ 0 := hx
  let r : ℝ := 1 / (2 * T)
  refine ⟨Pi.single i (r • x, 0), ?_⟩
  have e1 : (fun j => E.A ((Pi.single i (r • x, 0) : AdelicRowVector K (Fin n)) j)) = Pi.single i (r • E.R x, 0) := by
    funext j
    by_cases e : j = i
    · subst e
      simp only [Pi.single_eq_same]
      exact Prod.ext (E.R_smul r x) (map_zero E.F)
    · simp only [Pi.single_eq_of_ne e, map_zero]
  rw [eC, e1, dotProduct_single, χa_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]
  have e2 : (φK L E.δ * (rv ξ i * (r • E.R x, (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ L)))).1 = r • ((φK L (E.δ * ξ i)).1 * E.R x) := by
    simp only [rv, Prod.fst_mul, map_mul, mul_smul_comm, mul_assoc]
  have e3 : (φK L E.δ * (rv ξ i * (r • E.R x, (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ L)))).2 = 0 := by
    simp only [Prod.snd_mul, mul_zero]
  rw [e2, e3, archimedeanTrace_smul, AddChar.map_zero_eq_one, Circle.coe_exp, ← hT,
    show ((2 * Real.pi * (r * T) : ℝ) : ℂ) = Real.pi by
      have : 2 * Real.pi * (r * T) = Real.pi := by simp only [r]; field_simp
      rw [this], Complex.exp_pi_mul_I]
  norm_num
end RankinSelbergTheory.AdelicCharacters
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AdelicCharacters
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
open SymplecticTransfer (eA)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
theorem em_em {k : ℕ} (h : n ≤ m) (h' : k ≤ n) (g : G K k) : em h (em h' g) = em (h'.trans h) g :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [toAdelicGL_blockEmbedding, toAdelicGL_blockEmbedding, toAdelicGL_blockEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb])
theorem adelicMatrix_unipotentColumn_eq_xk (x : AdelicRowVector K (Fin n)) : jG (uu x) = LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self n) x := jH_yk_eq_xk _ x
theorem blockEmbedding_unipotentColumn (l : n < m) (x : AdelicRowVector K (Fin n)) : em (show n + 1 ≤ m from l) (uu x) = (yk l x).1 :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [toAdelicGL_blockEmbedding, adelicMatrix_unipotentColumn_eq_xk, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_xk']; exact (jH_yk_eq_xk l x).symm)
theorem c_sum (hJ : Conj) (a : Lˣ) (l : n < m) (hn : 0 < n) {φ : G L m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    {γ : {ξ : Fin n → L // ξ ≠ 0} → GL (Fin n) L} (hγ : ∀ ξ, eA n L ᵥ* (γ ξ).val = ξ.1) (h : G L n) :
    Summable fun ξ => ‖PartialWhittakerCoefficient (χa a) n φ (em l.le (rationalToAdelicGL₄ L _ (γ ξ) * h))‖ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M, M0, H⟩ := (hJ L a).2.2 n m l φ hn hφ
  obtain ⟨N, hN⟩ := exists_nat_gt (nd L (Fin n))
  obtain ⟨C, C0, hC⟩ := H N
  obtain ⟨c, -, hc⟩ := th_bd hN
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => (hC _).trans_eq ?_)
    ((hc M 1 _ h M0 (bd_wt M N)).1.mul_left (C * small2 h ^ N))
  simp only [small2, ad_G, dd_ratG_mul, dd'_rat, lr_rat, hγ, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]
theorem Z_exp (E : Emb K L) (hC : Cmp) (hJ : Conj) (l : n < m) (hn : 0 < n) {φ : G L m → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    {γ : {ξ : Fin n → L // ξ ≠ 0} → GL (Fin n) L} (hγ : ∀ ξ, eA n L ᵥ* (γ ξ).val = ξ.1) (h : G K n) (u : AdelicRowVector K (Fin n)) :
    E.Z (n + 1) l φ (uu u * em n.le_succ h) =
      ∑' ξ, eC E ξ.1 u * PartialWhittakerCoefficient (χa E.δ) n φ (em l.le (rationalToAdelicGL₄ L _ (γ ξ) * E.ι h)) := by
  have hχ := (hJ L E.δ).1
  set a : AdelicRowVector L (Fin n) := fun i => E.A (u i) with ha
  set x : AdelicRowVector L (Fin n) := ((jG (E.ι h))⁻¹).val *ᵥ a with hx
  have xa : (jG (E.ι h)).val *ᵥ x = a := by
    rw [hx, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have g : em (show n + 1 ≤ m from l) (E.ι (uu u * em n.le_succ h)) = em l.le (E.ι h) * (yk l x).1 := by
    rw [map_mul, (hC K L E n).2.2.2.1, (hC K L E n).2.2.1, map_mul, blockEmbedding_unipotentColumn l, em_em, blockEmbedding_mul_columnUnipotent l, xa]
  have s := RankinSelbergTheory.L2.smoothCuspidal_rightTranslate hφ (yk l x).1
  have e := expand hχ s.toCu hn l (γ := γ) (fun ξ i => by rw [← eA_vecMul_eq_last_row hn (γ ξ).val, hγ]) (E.ι h)
    (c_sum hJ E.δ l hn s hγ _).of_norm
  rw [Emb.Z, g, ← RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, ← e]
  refine tsum_congr fun ξ => ?_
  rw [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂, partialWhittakerCoefficient_mul_columnUnipotent hχ (pa_of_au hφ.toAu) l, lr_rat, hγ, eC, act, ← dotProduct_mulVec]
  exact congrArg (fun y => χa E.δ (rv ξ.1 ⬝ᵥ y) * _) xa
theorem I_K (E : Emb K L) (ξ : Fin n → K) :
    ∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E (fun i => algebraMap K L (ξ i)) u ∂μV K (Fin n) = 1 := by
  simp only [eC_algebraMap, integral_const, probReal_univ, one_smul]
theorem I_ne (E : Emb K L) {ξ : Fin n → L} (h : ∀ q : Fin n → K, ξ ≠ fun i => algebraMap K L (q i)) :
    ∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E ξ u ∂μV K (Fin n) = 0 := by
  obtain ⟨y, hy⟩ := exists_adelicCharacter_ne_one E h
  exact orth_gen _ (adelicCharacter_add E ξ) (adelicCharacter_rational E ξ) hy
end RankinSelbergTheory.AdelicCharacters
namespace CMBaseChange
open RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (jG)
open SymplecticTransfer (eA)
theorem averagedFourierExpansion_of (hC : Cmp) (hJ : Conj) : AveragedFourierExpansion := by
  intro K L _ _ _ _ _ E n m l φ γ hn hφ hγ h
  obtain ⟨γ0, h0, -⟩ := exists_mirabolic_coset_representatives (F := L) hn
  let j : {ξ : Fin n → K // ξ ≠ 0} → {ξ : Fin n → L // ξ ≠ 0} := fun ξ =>
    ⟨fun i => algebraMap K L (ξ.1 i), fun e => ξ.2 (funext fun i => (algebraMap K L).injective (by simpa using congrFun e i))⟩
  have ji : Function.Injective j := fun a b e =>
    Subtype.ext (funext fun i => (algebraMap K L).injective (congrFun (congrArg Subtype.val e) i))
  let γ' := Function.extend j (fun ξ => GeneralLinearGroup.map (algebraMap K L) (γ ξ)) γ0
  have e1 : ∀ ξ, γ' (j ξ) = GeneralLinearGroup.map (algebraMap K L) (γ ξ) := fun ξ => ji.extend_apply _ _ _
  have hγ' : ∀ ξ, eA n L ᵥ* (γ' ξ).val = ξ.1 := fun ξ => by
    by_cases hξ : ∃ ξ0, j ξ0 = ξ
    · obtain ⟨ξ0, rfl⟩ := hξ
      rw [e1]
      funext i
      rw [eA_vecMul_eq_last_row hn]
      show algebraMap K L ((γ ξ0).val _ i) = _
      rw [← eA_vecMul_eq_last_row hn (γ ξ0).val, hγ]
    · rw [show γ' ξ = γ0 ξ from Function.extend_apply' _ _ _ hξ]
      exact h0 ξ
  let c := fun ξ => PartialWhittakerCoefficient (χa E.δ) n φ (em l.le (rationalToAdelicGL₄ L _ (γ' ξ) * E.ι h))
  have cs : Summable fun ξ => ‖c ξ‖ := c_sum hJ E.δ l hn hφ hγ' _
  have e2 : ∫ u in AdelicVectorFundamentalDomain K (Fin n), E.Z (n + 1) l φ (uu u * em n.le_succ h) ∂μV K (Fin n) =
      ∑' ξ, (∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E ξ.1 u ∂μV K (Fin n)) * c ξ := by
    simp only [Z_exp E hC hJ l hn hφ hγ' h]
    rw [← integral_tsum_of_summable_integral_norm]
    · simp only [integral_mul_const, c]
    · exact fun ξ => .of_bound ((continuous_adelicCharacter E _).mul continuous_const).aestronglyMeasurable ‖c ξ‖
        (.of_forall fun u => by simp [norm_eC, c])
    · simpa [norm_eC, c] using cs
  have e3 : Function.support (fun ξ : {ξ : Fin n → L // ξ ≠ 0} => (∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E ξ.1 u ∂μV K (Fin n)) * c ξ) ⊆
      Set.range j := fun ξ hξ => by
    by_contra hr
    refine hξ ?_
    show (∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E ξ.1 u ∂μV K (Fin n)) * c ξ = 0
    rw [I_ne E fun q e => hr ⟨⟨q, fun z => ξ.2 (by rw [e, z]; funext i; simp)⟩, Subtype.ext e.symm⟩, zero_mul]
  rw [e2, ← ji.tsum_eq e3]
  refine tsum_congr fun ξ => ?_
  rw [show (∫ u in AdelicVectorFundamentalDomain K (Fin n), eC E (j ξ).1 u ∂μV K (Fin n)) = 1 from I_K E ξ.1, one_mul]
  simp only [c, e1, Emb.Z, map_mul, (hC K L E n).2.1]
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AdelicCharacters
open AutomorphicRepresentationsGL hiding SC
open CMBaseChange RankinSelbergTheory RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG psK)
open SymplecticTransfer (eA)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
instance disc1 (j : ℕ) : DiscreteTopology ((ΓR K n j).comap (G1 K (Fin n)).subtype) :=
  DiscreteTopology.of_continuous_injective (f := fun x => (⟨x.1.1, x.2⟩ : ΓR K n j))
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : ΓR K n j => x.1) e))
theorem Γtop : (ΓR K n n).comap (G1 K (Fin n)).subtype = Γ1 K (Fin n) := by
  ext x
  rw [Subgroup.mem_comap, Γ1, Subgroup.mem_subgroupOf]
  exact L2.mem_ΓR_top
theorem Z_bd (E : Emb K L) (hC : Cmp) (hJ : Conj) (l : n < m) (hn : 0 < n) {φ : G L m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {γ : {ξ : Fin n → K // ξ ≠ 0} → GL (Fin n) K}, (∀ ξ, eA n K ᵥ* (γ ξ).val = ξ.1) → ∀ h : G K n, ad h = 1 →
      Summable (fun ξ => ‖E.Z n l.le φ (rationalToAdelicGL₄ K _ (γ ξ) * h)‖) ∧ ∑' ξ, ‖E.Z n l.le φ (rationalToAdelicGL₄ K _ (γ ξ) * h)‖ ≤ B := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M, M0, H⟩ := (hJ L E.δ).2.2 n m l φ hn hφ
  obtain ⟨N, hN⟩ := exists_nat_gt (nd K (Fin n))
  obtain ⟨C, C0, hC'⟩ := H N
  obtain ⟨c, c0, hc⟩ := th_bd hN
  refine ⟨C * (c * 1 * (M : ℝ) ^ (N : ℝ)), by positivity, fun {γ} hγ h h1 => ?_⟩
  have dp : 0 < mv h := mv_pos h
  have dm : dd h = mv h := by rw [dd, pj_eq_self_of_ad_eq_one h1]
  obtain ⟨s, b, -⟩ := hc M 1 _ h M0 (bd_wt M N)
  have pt : ∀ ξ, ‖E.Z n l.le φ (rationalToAdelicGL₄ K _ (γ ξ) * h)‖ ≤ C * mv h ^ N * ‖((wt M N (act (rv ξ.1) h) : ℝ) : ℂ)‖ := fun ξ => by
    set g := rationalToAdelicGL₄ K _ (γ ξ) * h with hg
    have g1 : ad g = 1 := by rw [hg, ad_G, h1]
    obtain ⟨a1, a2, a3⟩ := (hC K L E n).2.2.2.2.1 g
    have a4 := (hC K L E n).2.2.2.2.2.1 M N (lr g)
    have a5 : ad (E.ι g) = 1 := by rw [a1, g1, one_pow]
    have sm : small2 (E.ι g) ≤ mv h := by
      have : small2 (E.ι g) ≤ dd (E.ι g) := by
        simp only [small2, a5, inv_one, max_self, one_pow, mul_one]
        exact (min_le_right _ _).trans (min_le_left _ _)
      exact this.trans ((a3 hn).1.trans (by rw [hg, dd_ratG_mul, dm]))
    refine (hC' (E.ι g)).trans ?_
    rw [a2, a4, hg, lr_rat, hγ, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]
    have := small2_nonneg hn (E.ι g)
    have := wt_nonneg M N (act (rv ξ.1) h)
    gcongr
  have s2 := s.mul_left (C * mv h ^ N)
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pt s2, ?_⟩
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pt s2).tsum_le_tsum pt s2).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ C * mv h ^ N * (c * 1 * (M : ℝ) ^ (N : ℝ) * mv h ^ (-(N : ℝ))) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg dp.le]
      simp only [Real.rpow_natCast]
      field_simp
end RankinSelbergTheory.AdelicCharacters
namespace CMBaseChange
open RankinSelbergTheory RankinSelbergTheory.C2 RankinSelbergTheory.AdelicCharacters AutomorphicRepresentationsGL AsaiHolomorphy
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG)
theorem intZ_of_cmp_of_conj (hC : Cmp) (hJ : Conj) : AsaiMirabolicConvergence := by
  intro K L _ _ _ _ _ E n μ hμ
  refine ⟨fun j => ?_, fun m l φ D hn hφ hD => ?_⟩
  · obtain ⟨D, -, h⟩ := L2.exists_fd ((ΓR K n j).comap (G1 K (Fin n)).subtype)
    exact ⟨D, h μ⟩
  obtain ⟨γ, a, b⟩ := exists_coset_representatives_normOne (K := K) hn
  obtain ⟨D1, -, h1⟩ := L2.exists_fd ((ΓR K n n).comap (G1 K (Fin n)).subtype)
  have d1 := h1 μ
  have fin : μ D1 < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D1 hμ (Γtop (K := K) (n := n) ▸ d1)).1
  obtain ⟨B, B0, HB⟩ := Z_bd E hC hJ l hn hφ
  have zc : Continuous fun h : GG K n => E.Z n l.le φ h.1 := (Z_cont E hC hJ n l.le hφ).comp continuous_subtype_val
  refine ⟨zc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_unfolding_fundamentalDomain d1 hD (Subgroup.comap_mono (ΓR_le (n.sub_le 1))) b
    (f := fun h => ‖E.Z n l.le φ h.1‖ₑ) zc.measurable.enorm fun δ d z => ?_]
  · refine (lintegral_mono (g := fun _ => ENNReal.ofReal B) fun z => ?_).trans_lt ?_
    · obtain ⟨s, t⟩ := HB a z.1 (mem_normOneSubgroup.1 z.2)
      simp only [← ofReal_norm]
      show ∑' i, ENNReal.ofReal ‖E.Z n l.le φ (rationalToAdelicGL₄ K _ (γ i) * z.1)‖ ≤ _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s]
      exact ENNReal.ofReal_le_ofReal t
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  · have := Z_rat E hC hJ (j := n - 1) l.le (by omega) hφ δ.1 d z.1
    rw [show n - 1 + 1 = n by omega] at this
    exact congrArg _ this
end CMBaseChange
end
end
