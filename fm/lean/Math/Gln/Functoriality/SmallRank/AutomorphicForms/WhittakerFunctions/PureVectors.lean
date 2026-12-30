import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP)
section kf
variable {H : Type} [Group H] [TopologicalSpace H]
theorem kf_mul (π : UnitaryContinuousRep H) {A B : Set H} (c : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {x} (hA : IsKFiniteVector₂ π A x) (hB : IsKFiniteVector₂ π B x) :
    IsKFiniteVector₂ π (A * B) x := by
  set UA := Submodule.span ℂ ((fun k => π.ρ k x) '' A)
  have : FiniteDimensional ℂ UA := hA
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k x) '' B)) := hB
  obtain ⟨t, ts, te⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (Module.Finite.iff_fg.1 (inferInstance : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k x) '' B))))
  have sel : ∀ y : t, ∃ b ∈ B, π.ρ b x = y.1 := fun y => ts y.2
  choose bs hb e using sel
  let W := ⨆ y : t, UA.map (π.ρ (bs y)).toLinearEquiv.toLinearMap
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨a, ha, b, hb', rfl⟩, rfl⟩
  have m : π.ρ b x ∈ Submodule.span ℂ (t : Set π.E) := te ▸ Submodule.subset_span ⟨b, hb', rfl⟩
  show π.ρ (a * b) x ∈ W
  rw [π.mul]
  refine Submodule.span_induction (p := fun z _ => π.ρ a z ∈ W) (fun y hy => ?_) (by simp) (fun _ _ _ _ p q => by
    rw [map_add]; exact add_mem p q) (fun c _ _ p => by rw [map_smul]; exact Submodule.smul_mem _ c p) m
  refine Submodule.mem_iSup_of_mem ⟨y, hy⟩ ⟨π.ρ a x, Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
  show π.ρ (bs ⟨y, hy⟩) (π.ρ a x) = π.ρ a y
  refine (?_ : π.ρ (bs ⟨y, hy⟩) (π.ρ a x) = π.ρ a (π.ρ (bs ⟨y, hy⟩) x)).trans (congrArg _ (e ⟨y, hy⟩))
  rw [← π.mul, ← π.mul, c a ha _ (hb _)]
end kf
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
instance rpE : IsEmpty (AutomorphicRepresentationsGL.RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
def ιv (v : CP K) : GL (Fin n) ℂ →* ArchimedeanGL₃ K n := (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) v)
theorem ιv_cont (v : CP K) : Continuous (ιv (n := n) v) :=
  (Continuous.prodMk_right 1).comp (continuous_mulSingle (A := fun _ : CP K => GL (Fin n) ℂ) v)
theorem gi_one (g : ArchimedeanGL₃ K n) : g.1 = 1 := funext fun w => isEmptyElim w
def eI : (CP K → GL (Fin n) ℂ) ≃ₜ* ArchimedeanGL₃ K n where
  toFun f := (1, f)
  invFun g := g.2
  left_inv f := rfl
  right_inv g := Prod.ext (gi_one g).symm rfl
  map_mul' f f' := Prod.ext (one_mul 1).symm rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd
theorem archEquiv_mulSingle (v : CP K) (g : GL (Fin n) ℂ) : eI (Pi.mulSingle v g) = ιv v g := rfl
def pT (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) : ArchimedeanMatrixAlgebra₂ K n → ℂ := fun M => ∏ v, a v (M.2 v)
theorem productTestFunction_apply (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (g : ArchimedeanGL₃ K n) : pT a (rI g) = ∏ v, a v (g.2 v).val := rfl
theorem pT_test {a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ v, (glV n).Test (a v)) :
    (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test (pT a) := by
  refine ⟨contDiff_prod fun v _ => (h v).1.comp ((contDiff_apply (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℂ) v).comp contDiff_snd),
    HasCompactSupport.intro ((isCompact_univ_pi fun v => (h v).2).image eI.continuous) fun g hg => ?_⟩
  by_contra z
  refine hg ⟨g.2, fun v _ => subset_tsupport _ ?_, eI.apply_symm_apply g⟩
  exact fun e => z (Finset.prod_eq_zero (Finset.mem_univ v) e)
theorem pT_tr (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (g : ArchimedeanGL₃ K n) :
    (fun y => pT a (rI (g⁻¹ * y))) = fun y => pT (fun v M => a v ((glV n).r (g.2 v)⁻¹ * M)) (rI y) := rfl
theorem pT_tr' {a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ v, (glV n).Test (a v)) (g : ArchimedeanGL₃ K n) :
    ∀ v, (glV n).Test (fun M => a v ((glV n).r (g.2 v)⁻¹ * M)) := fun v => test_l (h v) _
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
variable (n) in
def μV : Measure (GL (Fin n) ℂ) := (Measure.haar : Measure (ArchimedeanGL₂ Empty Unit n)).map (qV n)
instance : (μV n).IsHaarMeasure := by unfold μV; infer_instance
instance : SigmaFinite (μV n) := inferInstance
theorem measurableEmbedding_qV : MeasurableEmbedding (qV n) := (qV n).toHomeomorph.measurableEmbedding
theorem measurableEmbedding_eI : MeasurableEmbedding (eI (K := K) (n := n)) := eI.toHomeomorph.measurableEmbedding
variable (K n) in
def νP : Measure (ArchimedeanGL₃ K n) := (Measure.pi fun _ : CP K => μV n).map eI
instance : (νP K n).IsHaarMeasure := by
  have : (Measure.pi fun _ : CP K => μV n).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact eI.isHaarMeasure_map _
theorem approxV {U : Set (GL (Fin n) ℂ)} (hU : U ∈ 𝓝 1) : ∃ r : GL (Fin n) ℂ → ℝ, ∃ a : Matrix (Fin n) (Fin n) ℂ → ℂ,
    (glV n).Test a ∧ (∀ g, a g.val = r g) ∧ (∀ g, 0 ≤ r g) ∧ ∫ g, r g ∂μV n = 1 ∧ ∀ g, r g ≠ 0 → g ∈ U := by
  let μ : Measure (ArchimedeanGL₂ Empty Unit n) := Measure.haar
  have := isMulRightInvariant_archimedeanGL μ
  obtain ⟨a, a1, a2, a3, a4⟩ := IntertwinerWhittakerLemmas.approx (glL Empty Unit n) μ (U := qV n ⁻¹' U)
    ((qV n).continuous.continuousAt.preimage_mem_nhds (by exact hU))
  let e : Matrix (Fin n) (Fin n) ℂ → ArchimedeanMatrixAlgebra Empty Unit n := fun M => (0, fun _ => M)
  have ce : ContDiff ℝ (⊤ : ℕ∞) e := contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_id)
  have re : ∀ g, e (qV n g).val = (glL Empty Unit n).r g := fun g =>
    Prod.ext (funext fun w => isEmptyElim w) (funext fun _ => rfl)
  refine ⟨fun g => a (e g.val), fun M => a (e M), ⟨a1.1.comp ce, ?_⟩, fun g => rfl, fun g => a2 _, ?_, fun g h => ?_⟩
  · have k : (fun g : GL (Fin n) ℂ => (a (e g.val) : ℂ)) = (fun g' => (a ((glL Empty Unit n).r g') : ℂ)) ∘
        (qV n).symm.toHomeomorph := funext fun g => by
      show (a (e g.val) : ℂ) = a ((glL Empty Unit n).r ((qV n).symm g))
      rw [← re, ContinuousMulEquiv.apply_symm_apply]
    show HasCompactSupport fun g : GL (Fin n) ℂ => (a (e g.val) : ℂ)
    rw [k]; exact a1.2.comp_homeomorph _
  · rw [μV, measurableEmbedding_qV.integral_map]
    simpa [re] using a3
  · have := a4 ((qV n).symm g) (by rwa [← re, ContinuousMulEquiv.apply_symm_apply])
    simpa using this
theorem int_νP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ArchimedeanGL₃ K n → E) :
    ∫ g, f g ∂νP K n = ∫ p, f (eI p) ∂Measure.pi fun _ : CP K => μV n :=
  measurableEmbedding_eI.integral_map f
theorem sep_prod (E1 : URep (ArchimedeanGL₃ K n)) {x : E1.E} (x0 : x ≠ 0) : ∃ a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ,
    (∀ v, (glV n).Test (a v)) ∧ ∫ g, pT a (rI g) • E1.ρ g x ∂νP K n ≠ 0 := by
  set δ := ‖x‖ / 2
  have δ0 : 0 < δ := by positivity
  have hU : {g : ArchimedeanGL₃ K n | ‖E1.ρ g x - x‖ < δ} ∈ 𝓝 1 :=
    (isOpen_lt ((E1.cont x).sub continuous_const).norm continuous_const).mem_nhds (by simpa using δ0)
  have hP := (eI (K := K) (n := n)).continuous.continuousAt.preimage_mem_nhds (x := 1)
    (by exact hU)
  rw [nhds_pi] at hP
  obtain ⟨I, t, ht, hs⟩ := Filter.mem_pi'.1 hP
  choose r a ta ra r0 r1 rs using fun v => approxV (ht v)
  refine ⟨a, ta, fun z => ?_⟩
  have pr : ∀ g : ArchimedeanGL₃ K n, pT a (rI g) = ((∏ v, r v (g.2 v) : ℝ) : ℂ) := fun g => by
    rw [productTestFunction_apply]; push_cast; exact Finset.prod_congr rfl fun v _ => ra v _
  have P1 : ∫ g, (∏ v, r v (g.2 v)) ∂νP K n = 1 := by
    rw [int_νP]
    exact (integral_fintype_prod_eq_prod (fun v (z : GL (Fin n) ℂ) => r v z)).trans (by simp [r1])
  have ic : Integrable (fun g : ArchimedeanGL₃ K n => ((∏ v, r v (g.2 v) : ℝ) : ℂ)) (νP K n) :=
    ((tc (pT_test ta)).1.integrable_of_hasCompactSupport (tc (pT_test ta)).2).congr (.of_forall pr)
  have it : Integrable (fun g : ArchimedeanGL₃ K n => ∏ v, r v (g.2 v)) (νP K n) :=
    ic.re.congr (.of_forall fun g => Complex.ofReal_re _)
  have i1 : Integrable (fun g : ArchimedeanGL₃ K n => ((∏ v, r v (g.2 v) : ℝ) : ℂ) • E1.ρ g x) (νP K n) :=
    (((tc (pT_test ta)).1.smul (E1.cont x)).integrable_of_hasCompactSupport (tc (pT_test ta)).2.smul_right).congr
      (.of_forall fun g => by simp only [Pi.smul_apply', pr])
  have sub : ∀ g : ArchimedeanGL₃ K n, (∏ v, r v (g.2 v)) ≠ 0 → ‖E1.ρ g x - x‖ < δ := fun g h => by
    have : g.2 ∈ (I : Set (CP K)).pi t := fun v _ => rs v _ (fun e => h (Finset.prod_eq_zero (Finset.mem_univ v) e))
    have := hs this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at this
    rwa [show eI.toHomeomorph g.2 = g from eI.apply_symm_apply g] at this
  have e : ∫ g, ((∏ v, r v (g.2 v) : ℝ) : ℂ) • E1.ρ g x ∂νP K n - x =
      ∫ g, ((∏ v, r v (g.2 v) : ℝ) : ℂ) • (E1.ρ g x - x) ∂νP K n := by
    simp only [smul_sub]
    rw [integral_sub i1 (ic.smul_const x), integral_smul_const, integral_complex_ofReal, P1]; simp
  have b : ‖∫ g, ((∏ v, r v (g.2 v) : ℝ) : ℂ) • (E1.ρ g x - x) ∂νP K n‖ ≤ δ := by
    refine (norm_integral_le_of_norm_le (it.mul_const δ) (.of_forall fun g => ?_)).trans_eq (by
      rw [integral_mul_const, P1, one_mul])
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun v _ => r0 v _)]
    by_cases h : (∏ v, r v (g.2 v)) = 0
    · rw [h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (sub g h).le (Finset.prod_nonneg fun v _ => r0 v _)
  rw [show (fun g : ArchimedeanGL₃ K n => pT a (rI g) • E1.ρ g x) = fun g => ((∏ v, r v (g.2 v) : ℝ) : ℂ) • E1.ρ g x from
    funext fun g => by rw [pr]] at z
  rw [← e, z, zero_sub, norm_neg] at b
  have : ‖x‖ ≤ ‖x‖ / 2 := b
  exact x0 (norm_le_zero_iff.1 (by linarith))
end RankinSelbergTheory.WhittakerModels
end
end
