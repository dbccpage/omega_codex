import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.TwistedTraceData
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.WeightZero
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.ComplexParameters
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjugateCoefficientVector
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr
section co
variable {n : ℕ}
theorem kFiniteCoefficientSpan_eq (Y : URep (GL (Fin n) ℂ)) (u : Y.E) : kFiniteCoefficientSpan Y u = MatrixCoefficientModule Y u := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, funext fun g => by simp [cf, URep.co]⟩
  · rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨v.1, v.2, funext fun g => by simp [cf, URep.co]⟩
theorem continuous_complexConjGL : Continuous (Loc.cjG : GL (Fin n) ℂ → GL (Fin n) ℂ) :=
  Units.continuous_map (continuous_id.matrix_map Complex.continuous_conj)
def complexConjugateRep (σ : URep (GL (Fin n) ℂ)) : URep (GL (Fin n) ℂ) :=
  { E := σ.E, ρ := σ.ρ.comp Loc.cjG, cont := fun x => (σ.cont x).comp continuous_complexConjGL, nontriv := σ.nontriv,
    irr := fun W h1 h2 => σ.irr W h1 fun g x hx => by
      have := h2 (Loc.cjG g) x hx
      rwa [MonoidHom.comp_apply, Loc.conjGL_conjGL₃] at this }
theorem conjugateRep_apply (σ : URep (GL (Fin n) ℂ)) (g x) : (complexConjugateRep σ).ρ g x = σ.ρ (Loc.cjG g) x := rfl
theorem image_KU_twc_eq (σ : URep (GL (Fin n) ℂ)) (u : σ.E) :
    (fun k => (complexConjugateRep σ).ρ k u) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _) = (fun k => σ.ρ k u) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _) := by
  ext x; constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨Loc.cjG k, Loc.conjGL_mem_unitaryMaximalCompact hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Loc.cjG k, Loc.conjGL_mem_unitaryMaximalCompact hk, congrArg (fun g => σ.ρ g u) (Loc.conjGL_conjGL₃ k)⟩
theorem mem_VK_of_VK_twc (σ : URep (GL (Fin n) ℂ)) (v : KFiniteVectorSpace (complexConjugateRep σ)) : (show σ.E from v.1) ∈ KFiniteVectorSpace σ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => (complexConjugateRep σ).ρ k v.1) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _))) := v.2
  rw [image_KU_twc_eq σ v.1] at this
  exact this
theorem mem_VK_twc_of_VK (σ : URep (GL (Fin n) ℂ)) (v : KFiniteVectorSpace σ) : (show (complexConjugateRep σ).E from v.1) ∈ KFiniteVectorSpace (complexConjugateRep σ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k v.1) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _))) := v.2
  rw [← image_KU_twc_eq σ v.1] at this
  exact this
theorem comp_cjG_mem_UM_of_twc (σ : URep (GL (Fin n) ℂ)) (a : σ.E) {f} (hf : f ∈ MatrixCoefficientModule (complexConjugateRep σ) a) : f ∘ Loc.cjG ∈ MatrixCoefficientModule σ a := by
  obtain ⟨v, rfl⟩ := hf
  refine ⟨⟨_, mem_VK_of_VK_twc σ v⟩, funext fun g => ?_⟩
  show (1 : ℂ) * _ = (1 : ℂ) * ⟪a, (complexConjugateRep σ).ρ (Loc.cjG g) v.1⟫_ℂ
  rw [conjugateRep_apply, Loc.conjGL_conjGL₃]
theorem comp_cjG_mem_UM_twc (σ : URep (GL (Fin n) ℂ)) (a : σ.E) {f} (hf : f ∈ MatrixCoefficientModule σ a) :
    f ∘ Loc.cjG ∈ MatrixCoefficientModule (complexConjugateRep σ) a := by
  obtain ⟨v, rfl⟩ := hf
  refine ⟨⟨_, mem_VK_twc_of_VK σ v⟩, funext fun g => ?_⟩
  show (1 : ℂ) * ⟪a, σ.ρ (Loc.cjG g) v.1⟫_ℂ = (1 : ℂ) * _
  rfl
theorem maps_coefficientModule_of_equiv {σ σ' : URep (GL (Fin n) ℂ)} (h : BoundedIntertwiners σ (ur σ') (MonoidHom.id _) ≠ ⊥) {a : σ.E} {a' : σ'.E}
    (ha : a ≠ 0) (ha' : a' ≠ 0) : Maps (MonoidHom.id _) (MatrixCoefficientModule σ a) (MatrixCoefficientModule σ' a') := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  have c1 : Ch (1 : GL (Fin n) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  have kf : ∀ u : KFiniteVectorSpace σ, T u.1 ∈ KFiniteVectorSpace σ' := fun u =>
    IsKFiniteVector₂.map (π := ur σ) (π' := ur σ') u.2 T.toLinearMap fun k hk => ⟨k, hk, (hT k u.1).symm⟩
  let L : KFiniteVectorSpace σ →ₗ[ℂ] KFiniteVectorSpace σ' := (T.toLinearMap ∘ₗ (KFiniteVectorSpace σ).subtype).codRestrict _ kf
  obtain ⟨s, hs⟩ := (cf σ 1 a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective σ c1 ha))
  have sf : ∀ u, s (cf σ 1 a u) = u := fun u => DFunLike.congr_fun hs u
  let M := cf σ' 1 a' ∘ₗ L ∘ₗ s
  have hM : ∀ u, M (cf σ 1 a u) = cf σ' 1 a' (L u) := fun u => by
    show cf σ' 1 a' (L (s _)) = _
    rw [sf]
  have hK : ∀ k (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) u, L (kV σ hk u) = kV σ' hk (L u) := fun k hk u =>
    Subtype.ext (hT k u.1)
  have hD : ∀ X u, L (DL σ X u) = DL σ' X (L u) := fun X u => Subtype.ext (by
    have d1 := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_lieAction σ X u)
    refine d1.unique ((hasDerivAt_lieAction σ' X (L u)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    exact hT _ _)
  have inj : Function.Injective T := by
    rcases σ.irr (LinearMap.ker T.toLinearMap) (ContinuousLinearMap.isClosed_ker T) (fun g x hx => by
      have hx' : T x = 0 := hx
      show T (σ.ρ g x) = 0
      rw [hT g x, hx', map_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (ContinuousLinearMap.ext fun u => (show T u = 0 from (e ▸ Submodule.mem_top : u ∈ LinearMap.ker T.toLinearMap))) T0
  refine ⟨M, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨⟨L u, (hM u).symm⟩, fun k hk => ?_, fun X g => ?_⟩
    · show M (rt k (cf σ 1 a u)) = rt k (M (cf σ 1 a u))
      rw [rt_cf_eq_cf_kV σ c1 a hk, hM, hM, hK, rt_cf_eq_cf_kV σ' c1 a' hk]
    · show HasDerivAt (fun t : ℝ => M (cf σ 1 a u) (g * matrixExpGL X t)) (M (Loc.lD X (cf σ 1 a u)) g) 0
      have e : M (Loc.lD X (cf σ 1 a u)) = Loc.lD X (cf σ' 1 a' (L u)) := by
        rw [lD_cf_eq_cf_DL_add σ c1, hM, map_add, map_smul, hD, ← lD_cf_eq_cf_DL_add σ' c1]
      rw [e, hM]
      exact Loc.hasDerivAt_lD_of_smoothG ((irrGK_range_coefficient σ' c1 ha').1 _ ⟨_, rfl⟩).1 X g
  · obtain ⟨f, ⟨u, rfl⟩, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (irrGK_range_coefficient σ c1 ha).2.1
    refine ⟨_, ⟨u, rfl⟩, fun z => f0 ?_⟩
    rw [hM] at z
    have e1 : L u = 0 := matrixCoefficient_injective σ' c1 ha' (by rw [z, map_zero])
    have e2 : u = 0 := Subtype.ext (inj ((congrArg Subtype.val e1).trans (map_zero T).symm))
    rw [e2, map_zero]
end co
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem loc_maps (D : Dat π) (s0 : D.s = 0) (w : CP K) :
    ∃ (A : URep (GL (Fin n) ℂ)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur D.E) (jC w) ≠ ⊥ ∧ Maps (jC w) (MatrixCoefficientModule A a) π.1 := by
  obtain ⟨A, χ, a, hA, e, hχ, a0, hs⟩ := arch' D tp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
      ((continuous_apply w).comp continuous_snd) (by simp)
      (fun a b h => Prod.ext (by simp) (funext fun u => by
        by_cases e : u = w
        · subst e; simp [show b.2 u = 1 from h]
        · simp [e])) (fun k hk => ⟨one_mem _, fun u _ => by
        by_cases e : u = w
        · subst e; simpa using hk
        · simp [e]⟩)
      (fun k hk => hk.2 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) fun g => by
      rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
      simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
  obtain rfl : χ = fun _ => 1 := funext fun g => by rw [e, s0, zero_mul, Complex.exp_zero]
  refine ⟨A, a, a0, hA, ?_⟩
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  by_contra c
  refine h0 (Subtype.ext ((Submodule.span_le (p := ⊥)).2 ?_ (hs h1)))
  rintro _ ⟨T, t, -, f, hf, rfl⟩
  by_contra z
  exact c ⟨T, t, f, hf, z⟩
end gen
section cm
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}
theorem centralExponent_zero_of_isConjugateSelfDual {π : Cusp K (Fin n)} (h : IsConjugateSelfDual₂ π) : Cen π.1 0 := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (IsCMField.complexConj K).toRingEquiv).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have h' : π.cj (IsCMField.complexConj K).toRingEquiv = π.dual := h
  have := π.dual.cen_unique (h' ▸ h1) (π.cen_dual hs)
  rwa [show s = 0 by linear_combination this / 2] at hs
end cm
end UnitaryBaseChange.ConjugateCoefficientVector
