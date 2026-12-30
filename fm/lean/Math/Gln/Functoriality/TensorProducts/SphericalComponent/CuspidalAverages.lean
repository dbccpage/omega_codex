import Gln.Functoriality.TensorProducts.ExactParameter.Defs
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory
namespace CuspidalAverages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer (rt IntegralGLSubgroup PrincipalCongruenceSubgroupGL integralGLSubgroup_compact integralGLSubgroup_open)
open SymplecticTransfer.LB (fx pi_mul)
open LocalHarmonicAnalysis.Jac (Inv EqOn sub)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule AtI Fin' HasAdelicLeviComponent InIndI HasSubquotientSatakeParameter)
open AutomorphicRepComparison.V (vr)
open AutomorphicRepComparison.ScalarSubquotient (Stab IsIrreducibleSubquotient Line)
open InducedModule (AdelicLeviFunction AdelicLevi slc finiteVectorTensor globalInducedModule finitePlaceProjection leviBlockDiagonalHom adelicBlockDiagonal₂ dlt)
open InducedModule.IsotypicModuleQuotient (SmV localRightTranslationRep)
open InducedModule.SphericalLine₃ (rt_rt_eq_rt_mul p_j p_j' finite_place_commute_of_proj_eq_one rt_mem_of_stb_of_fst_eq_one)
open RamanujanSelberg (GK Pl)
open FontaineMazurTheory.CompactSubgroupAverage
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
theorem fin_fin (hn : 0 < n) (π : Cusp K (Fin n)) : ∀ φ ∈ AutomorphicRepComparison.fin π, Fin' φ := fun φ hφ =>
  ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K n hn π).1.2 φ hφ).1.toFin'
theorem finiteVectors_le_smoothVectors (hn : 0 < n) (π : Cusp K (Fin n)) (u : Pl K) : AutomorphicRepComparison.fin π ≤ SmV (localRightTranslationRep u) := InducedModule.IsotypicModuleQuotient.smV InducedModule.placeStructure_holds (fin_fin hn π)
theorem linOn {V : Submodule ℂ (Fa K n)} (h : ∀ φ ∈ V, Fin' φ) {u : Pl K} {A} (a : A ∈ OperatorsAwayFrom n u) : LinOn V A :=
  ⟨(line_operatorsAwayFrom u (fun φ p => (h φ p).sm) A a).1, fun c φ _ => (line_operatorsAwayFrom u (fun φ p => (h φ p).sm) A a).2 c φ⟩
theorem ops_mem {V : Submodule ℂ (Fa K n)} (s : IsAdelicLieCompactSubmodule V) {u : Pl K} {A} (a : A ∈ OperatorsAwayFrom n u) {φ} (p : φ ∈ V) : A φ ∈ V :=
  (stable_iff_operatorsAwayFrom u).1 s φ p A (.inl a)
theorem inv_of {V : Submodule ℂ (Fa K n)} (s : IsAdelicLieCompactSubmodule V) (u : Pl K) : Inv (localRightTranslationRep u) V := fun g φ p => rt_mem_of_stb_of_fst_eq_one s (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst u g) p
theorem av_tauR_comm_operators_away {V : Submodule ℂ (Fa K n)} (s : IsAdelicLieCompactSubmodule V) (h : ∀ φ ∈ V, Fin' φ) {u : Pl K} {C : Subgroup (GLv (Fin n) u)}
    (hC : IsCompact (C : Set (GLv (Fin n) u))) {A} (a : A ∈ OperatorsAwayFrom n u) {φ} (p : φ ∈ V) :
    A (av (localRightTranslationRep u) hC φ) = av (localRightTranslationRep u) hC (A φ) :=
  map_compactAverage_of_equivariant hC (linOn h a) (fun c _ x q => inv_of s u c x q) (InducedModule.IsotypicModuleQuotient.smV InducedModule.placeStructure_holds h)
    (fun x q => InducedModule.IsotypicModuleQuotient.smV InducedModule.placeStructure_holds h (ops_mem s a q)) (fun c _ x _ => operatorsAwayFrom_comm a c x) p
theorem cuspidalAveragingOfFiniteDim_proof : CuspidalAveragingOfFiniteDim := by
  intro hFD K _ _ n hn π u su
  obtain ⟨e, st, -⟩ := AutomorphicRepComparison.u1 K n hn π
  obtain ⟨ρ, hg, ha, hs⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin u
  have fd : ∀ L : Subgroup (GLv (Fin n) u), IsOpen (L : Set (GLv (Fin n) u)) → FiniteDimensional ℂ (fx ρ.π L) := fun L o => by
    obtain ⟨W, hW, h⟩ := ha.2 L o
    exact Submodule.finiteDimensional_of_le (S₂ := W) fun ξ p => h ξ p
  have sp : AutomorphicRepComparison.fin π ≤ Submodule.span ℂ {x | ∃ j ∈ {j : ρ.Y →ₗ[ℂ] Fa K n | (∀ y, j y ∈ AutomorphicRepComparison.fin π) ∧
      ∀ g y, j (ρ.π g y) = localRightTranslationRep u g (j y)}, ∃ y, x = j y} := fun φ p => by
    refine Submodule.span_mono ?_ (hs (e ▸ p : φ ∈ π.fin))
    rintro _ ⟨j, a, b, y, rfl⟩
    exact ⟨j, ⟨fun y => Submodule.subset_span (a y), b⟩, y, rfl⟩
  refine ⟨fun L o => ?_, fun x => ?_⟩
  · have o' : IsOpen ((L ⊓ IntegralGLSubgroup u (Fin n) : Subgroup _) : Set (GLv (Fin n) u)) := o.inter integralGLSubgroup_open
    have c' : IsCompact ((L ⊓ IntegralGLSubgroup u (Fin n) : Subgroup _) : Set (GLv (Fin n) u)) :=
      integralGLSubgroup_compact.inter_left (Subgroup.isClosed_of_isOpen L o)
    obtain ⟨s, hs'⟩ := hFD _ _ _ (localRightTranslationRep u) ρ.π (IntegralGLSubgroup u (Fin n)) (L ⊓ IntegralGLSubgroup u (Fin n)) integralGLSubgroup_compact c' (AutomorphicRepComparison.fin π) hg.1 (fd _ integralGLSubgroup_open) (fd _ o')
      (sp.trans (Submodule.span_mono (by rintro _ ⟨j, a, y, rfl⟩; exact ⟨j, a.2, y, rfl⟩)))
    refine ⟨s, fun φ p f z => ?_⟩
    let Q : Submodule ℂ (Fa K n) := AutomorphicRepComparison.fin π ⊓ ⨅ g, LinearMap.ker (av (localRightTranslationRep u) (C := IntegralGLSubgroup u (Fin n)) integralGLSubgroup_compact ∘ₗ localRightTranslationRep u g)
    have hQ : ∀ ψ, ψ ∈ Q ↔ ψ ∈ AutomorphicRepComparison.fin π ∧ ∀ g, av (localRightTranslationRep u) (C := IntegralGLSubgroup u (Fin n)) integralGLSubgroup_compact (localRightTranslationRep u g ψ) = 0 := fun ψ => by
      simp only [Q, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
    have sQ : IsAdelicLieCompactSubmodule Q := (stable_iff_operatorsAwayFrom u).2 fun ψ q A a => by
      obtain ⟨q1, q2⟩ := (hQ ψ).1 q
      rcases a with a | ⟨h, rfl⟩
      · refine (hQ _).2 ⟨ops_mem st a q1, fun g => ?_⟩
        have e1 : localRightTranslationRep u g (A ψ) = A (localRightTranslationRep u g ψ) := (operatorsAwayFrom_comm a g ψ).symm
        rw [e1, ← av_tauR_comm_operators_away st (fin_fin hn π) _ a (inv_of st u g ψ q1), q2]
        simpa using (linOn (fin_fin hn π) a).2 0 0 (zero_mem _)
      · exact (hQ _).2 ⟨inv_of st u h ψ q1, fun g => by rw [← pi_mul]; exact q2 _⟩
    have pQ : φ ∈ Q := (hQ φ).2 ⟨p, fun g => by
      obtain ⟨c, hc⟩ := hs' g
      rw [hc φ p fun l hl => f l hl.1]
      exact Finset.sum_eq_zero fun x hx => by rw [show av _ _ (localRightTranslationRep u x φ) = 0 from z x hx, smul_zero]⟩
    rcases (AutomorphicRepComparison.u4 AutomorphicRepComparison.u1 K n hn π).2.2 Q inf_le_left sQ with q | q
    · rw [q] at pQ; exact pQ
    · exfalso
      obtain ⟨j, j0, j1, j2⟩ := (AutomorphicRepComparison.u6 K n hn π).1 u
      obtain ⟨y, y0, hy⟩ := su
      have inj : Function.Injective j := EqOn.inj (π := (π.loc u).π) (τ := localRightTranslationRep u) (fun g y _ => j2 g y) (LocalHarmonicAnalysis.locAll.1 K n π u).1.1.2 j0
      have m1 : j y ∈ AutomorphicRepComparison.fin π := Submodule.subset_span (j1 y)
      have := ((hQ _).1 (q.ge m1)).2 1
      rw [map_one, Module.End.one_apply, compactAverage_eq_self_of_fixed _ (finiteVectors_le_smoothVectors hn π u m1) fun c hc => (j2 c y).symm.trans (by rw [hy c hc])] at this
      exact y0 (inj (this.trans (map_zero j).symm))
  · obtain ⟨y0, h0⟩ := InducedModule.SphericalLine₃.sph_gen ρ hg
    have := isCompact_iff_compactSpace.1 (integralGLSubgroup_compact (v := u) (ι := Fin n))
    obtain ⟨c, hc⟩ := h0 (av ρ.π (C := IntegralGLSubgroup u (Fin n)) integralGLSubgroup_compact (ρ.π x y0)) fun k hk => apply_av_of_mem _ _ hk
    refine ⟨c, fun φ p f => ?_⟩
    have sm : (⊤ : Submodule ℂ ρ.Y) ≤ SmV ρ.π := fun y _ => LocalHarmonicAnalysis.Jac.smooth_iff.1 hg.1 y
    have key := InducedModule.SphericalLine₃.fix_span (IntegralGLSubgroup u (Fin n)) (fun g => localRightTranslationRep u g) hg.1 h0 _ (fun j hj => hj.2) (sp p) f
    refine (Submodule.span_le (p := LinearMap.eqLocus (av (localRightTranslationRep u) (C := IntegralGLSubgroup u (Fin n)) integralGLSubgroup_compact ∘ₗ localRightTranslationRep u x) (c • LinearMap.id))).2 ?_ key
    rintro _ ⟨j, hj, rfl⟩
    show av _ _ (localRightTranslationRep u x (j y0)) = c • j y0
    rw [← hj.2, ← map_compactAverage_of_equivariant (τ := ρ.π) (A := ⊤) integralGLSubgroup_compact (linOn_lin _ j) (fun _ _ _ _ => trivial) sm
      (fun a _ => finiteVectors_le_smoothVectors hn π u (hj.1 a)) (fun c _ a _ => hj.2 c a) trivial, hc, map_smul]
def updateVariableLinearMap (i : Fin r) (y : AdelicLevi K m) : AdelicLeviFunction K m →ₗ[ℂ] Fa K (m i) := LinearMap.funLeft ℂ ℂ (Function.update y i)
theorem updateVariableLinearMap_mem {π : ∀ i, Cusp K (Fin (m i))} (i : Fin r) (y : AdelicLevi K m) {Φ} (h : Φ ∈ finiteVectorTensor π) : updateVariableLinearMap i y Φ ∈ AutomorphicRepComparison.fin (π i) := by
  refine (Submodule.span_le (p := (AutomorphicRepComparison.fin (π i)).comap (updateVariableLinearMap i y))).2 ?_ h
  rintro _ ⟨φ, hφ, rfl⟩
  have : updateVariableLinearMap i y (fun y => ∏ l, φ l (y l)) = (∏ l ∈ Finset.univ.erase i, φ l (y l)) • φ i := funext fun g => by
    show ∏ l, φ l (Function.update y i g l) = _ * φ i g
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  show updateVariableLinearMap i y _ ∈ AutomorphicRepComparison.fin (π i)
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hφ i))
theorem jM_mulSingle (u : Pl K) (i : Fin r) (x : GLv (Fin (m i)) u) : jM m u (Pi.mulSingle i x) = Pi.mulSingle i (finitePlaceEmbeddingGL u x) := funext fun l => by
  show finitePlaceEmbeddingGL u (Pi.mulSingle (M := fun l => GLv (Fin (m l)) u) i x l) = _
  by_cases e : l = i
  · subst e; simp
  · simp [e]
theorem updateVariableLinearMap_mulSingle (u : Pl K) (i : Fin r) (y : AdelicLevi K m) (x : GLv (Fin (m i)) u) (Φ : AdelicLeviFunction K m) :
    updateVariableLinearMap i y (leviRightTranslation m u (Pi.mulSingle i x) Φ) = localRightTranslationRep u x (updateVariableLinearMap i y Φ) := by
  rw [leviRightTranslation_apply, jM_mulSingle]
  exact AutomorphicRepComparison.V.LeviCentreFiniteness.inVariable_rightTranslate_mulSingle Φ i y _
theorem updateVariableLinearMap_apply_self (i : Fin r) (y : AdelicLevi K m) (Φ : AdelicLeviFunction K m) : updateVariableLinearMap i y Φ (y i) = Φ y := AutomorphicRepComparison.V.LeviCentreFiniteness.vr_apply_self Φ i y
theorem tensorAveragingOfProductCuspidal_proof : TensorAveragingOfProductCuspidal := by
  intro hP hC K _ _ r m h π u
  have sm : finiteVectorTensor π ≤ SmV (leviRightTranslation m u) := Submodule.span_le.2 (by
    rintro _ ⟨φ, hφ, rfl⟩
    have : ∀ᶠ y in 𝓝 (1 : ∀ i, GLv (Fin (m i)) u), ∀ i, localRightTranslationRep u (y i) (φ i) = φ i := eventually_all.2 fun i =>
      ((continuous_apply (A := fun i => GLv (Fin (m i)) u) i).tendsto' 1 1 rfl).eventually
        (show ∀ᶠ g in 𝓝 (1 : GLv (Fin (m i)) u), localRightTranslationRep u g (φ i) = φ i from finiteVectors_le_smoothVectors (h i) (π i) u (Submodule.subset_span (hφ i)))
    exact this.mono fun y e => funext fun g => by
      show ∏ i, localRightTranslationRep u (y i) (φ i) (g i) = ∏ i, φ i (g i)
      exact Finset.prod_congr rfl fun i _ => congrFun (e i) (g i))
  have iv : Inv (leviRightTranslation m u) (finiteVectorTensor π) := fun y Φ p => ((InducedModule.ind0 K r m h π).2.2.2.2.2 Φ p).2.2 _ fun i => Or.inr (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst u _)
  refine ⟨sm, iv, fun su => ?_⟩
  obtain ⟨A, B⟩ := hP (Fin r) (fun i => GLv (Fin (m i)) u) _ (leviRightTranslation m u) (finiteVectorTensor π) (fun i => IntegralGLSubgroup u (Fin (m i))) (fun _ => integralGLSubgroup_compact)
    (isCompact_KM₂ m u) sm iv
  have smoothInverse : ∀ i, finiteVectorTensor π ≤ SmV ((leviRightTranslation m u).comp (MonoidHom.mulSingle (fun i => GLv (Fin (m i)) u) i)) := fun i Φ p =>
    ((continuous_mulSingle i).tendsto' 1 1 (Pi.mulSingle_one i)).eventually (sm p)
  have avi : ∀ i y, ∀ Φ ∈ finiteVectorTensor π, updateVariableLinearMap i y (av ((leviRightTranslation m u).comp (MonoidHom.mulSingle (fun i => GLv (Fin (m i)) u) i))
      (C := IntegralGLSubgroup u (Fin (m i))) integralGLSubgroup_compact Φ) = av (localRightTranslationRep u) (C := IntegralGLSubgroup u (Fin (m i))) integralGLSubgroup_compact (updateVariableLinearMap i y Φ) := fun i y Φ p =>
    map_compactAverage_of_equivariant integralGLSubgroup_compact (linOn_lin (finiteVectorTensor π) _) (fun c _ a q => iv _ a q) (smoothInverse i) (fun a q => finiteVectors_le_smoothVectors (h i) (π i) u (updateVariableLinearMap_mem i y q))
      (fun c _ a _ => updateVariableLinearMap_mulSingle u i y c a) p
  refine ⟨fun L o => ?_, B fun i x => ?_⟩
  · choose s hs using fun i => (hC K (m i) (h i) (π i) u (su i)).1 (L i) (o i)
    refine ⟨s, A L (fun i => s i) fun i Φ p f z => funext fun y => ?_⟩
    have := hs i (updateVariableLinearMap i y Φ) (updateVariableLinearMap_mem i y p) (fun l hl => (updateVariableLinearMap_mulSingle u i y l Φ).symm.trans (by rw [f l hl])) fun x hx => by
      have e1 : rt (finitePlaceEmbeddingGL u x) (updateVariableLinearMap i y Φ) = updateVariableLinearMap i y (leviRightTranslation m u (Pi.mulSingle i x) Φ) := (updateVariableLinearMap_mulSingle u i y x Φ).symm
      rw [e1, ← avi i y _ (iv _ _ p), z x hx, map_zero]
    rw [← updateVariableLinearMap_apply_self i y Φ, this]; rfl
  · obtain ⟨c, hc⟩ := (hC K (m i) (h i) (π i) u (su i)).2 x
    refine ⟨c, fun Φ p f => funext fun y => ?_⟩
    have := hc (updateVariableLinearMap i y Φ) (updateVariableLinearMap_mem i y p) fun l hl => (updateVariableLinearMap_mulSingle u i y l Φ).symm.trans (by rw [f l hl])
    have e1 : rt (finitePlaceEmbeddingGL u x) (updateVariableLinearMap i y Φ) = updateVariableLinearMap i y (leviRightTranslation m u (Pi.mulSingle i x) Φ) := (updateVariableLinearMap_mulSingle u i y x Φ).symm
    rw [e1, ← avi i y _ (iv _ _ p), ← map_smul] at this
    exact (updateVariableLinearMap_apply_self i y _).symm.trans ((congrFun this (y i)).trans (updateVariableLinearMap_apply_self i y _))
end CuspidalAverages
theorem cuspidalAveragingOfFiniteDim_holds : CuspidalAveragingOfFiniteDim := CuspidalAverages.cuspidalAveragingOfFiniteDim_proof
theorem tensorAveragingOfProductCuspidal_holds : TensorAveragingOfProductCuspidal := CuspidalAverages.tensorAveragingOfProductCuspidal_proof
end FontaineMazurTheory
