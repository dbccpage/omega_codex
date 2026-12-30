import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.BlockTriangular
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct AdelicMaximalCompact₂ jG tG jG_tG_eq_self tG_jG_eq_self)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem adelicLevi_leviEmbedding₂ (y : AdelicLevi K m) : HasAdelicLeviComponent (adelicBlockDiagonal₂ y) y :=
  ⟨fun w => levi_leviMatrix₂ _, fun w => levi_leviMatrix₂ _, levi_leviMatrix₂ _⟩
theorem adelicLeviEmbedding_mul (y y' : AdelicLevi K m) : adelicBlockDiagonal₂ (y * y') = adelicBlockDiagonal₂ y * adelicBlockDiagonal₂ y' :=
  Prod.ext (Prod.ext (funext fun w => map_mul leviBlockDiagonalHom (fun i => (y i).1.1 w) (fun i => (y' i).1.1 w))
    (funext fun w => map_mul leviBlockDiagonalHom (fun i => (y i).1.2 w) (fun i => (y' i).1.2 w)))
    (map_mul leviBlockDiagonalHom (fun i => (y i).2) (fun i => (y' i).2))
theorem adelicLeviEmbedding_one : adelicBlockDiagonal₂ (1 : AdelicLevi K m) = 1 :=
  Prod.ext (Prod.ext (funext fun w => map_one leviBlockDiagonalHom) (funext fun w => map_one leviBlockDiagonalHom)) (map_one leviBlockDiagonalHom)
theorem continuous_adelicLeviEmbedding : Continuous (adelicBlockDiagonal₂ : AdelicLevi K m → _) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact continuous_leviMatrix₂.comp (continuous_pi fun i => (continuous_apply w).comp
      (continuous_fst.comp (continuous_fst.comp (continuous_apply i))))
  · exact continuous_leviMatrix₂.comp (continuous_pi fun i => (continuous_apply w).comp
      (continuous_snd.comp (continuous_fst.comp (continuous_apply i))))
  · exact continuous_leviMatrix₂.comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
theorem leviModulus_mul₂ (y y' : AdelicLevi K m) : dlt (y * y') = dlt y * dlt y' := by
  simp only [dlt, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, AutomorphicRepresentationsGL.adelicDet_mul, ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
theorem leviModulus_ne_zero₂ (y : AdelicLevi K m) : dlt y ≠ 0 := by
  simp only [dlt]
  exact Complex.ofReal_ne_zero.2 (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ideleNorm_pos₂ _) _).ne'
theorem continuous_dlt : Continuous (dlt : AdelicLevi K m → ℂ) :=
  Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
    ((abDet_cont.comp (continuous_apply i))).rpow_const fun _ => Or.inl (ideleNorm_pos₂ _).ne')
theorem adelicLevi_mul₂ {p p' : GK K (∑ i, m i)} {y y' : AdelicLevi K m} (h : HasAdelicLeviComponent p y) (h' : HasAdelicLeviComponent p' y') : HasAdelicLeviComponent (p * p') (y * y') :=
  ⟨fun w => levi_mul (h.1 w) (h'.1 w), fun w => levi_mul (h.2.1 w) (h'.2.1 w), levi_mul h.2.2 h'.2.2⟩
theorem adelicLevi_inv₂ {p : GK K (∑ i, m i)} {y : AdelicLevi K m} (h : HasAdelicLeviComponent p y) : HasAdelicLeviComponent p⁻¹ y⁻¹ :=
  ⟨fun w => levi_inv (h.1 w), fun w => levi_inv (h.2.1 w), levi_inv h.2.2⟩
theorem levi_uniq {A : Type} [CommRing A] {p : GL (Fin (∑ i, m i)) A} {y y' : ∀ i, GL (Fin (m i)) A}
    (h : HasLeviBlocks p y) (h' : HasLeviBlocks p y') : y = y' :=
  funext fun i => Units.ext (Matrix.ext fun a b => (h.2 i a b).symm.trans (h'.2 i a b))
theorem adelicLevi_unique {p : GK K (∑ i, m i)} {y y' : AdelicLevi K m} (h : HasAdelicLeviComponent p y) (h' : HasAdelicLeviComponent p y') : y = y' :=
  funext fun i => Prod.ext (Prod.ext (funext fun w => congrFun (levi_uniq (h.1 w) (h'.1 w)) i)
    (funext fun w => congrFun (levi_uniq (h.2.1 w) (h'.2.1 w)) i)) (congrFun (levi_uniq h.2.2 h'.2.2) i)
theorem mem_compact_iff_mem_unitaryGroup {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {k : GL (Fin n) 𝕜} : k ∈ UnitaryMaximalCompact 𝕜 (Fin n) ↔ k ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 (Fin n) :=
  AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.trans mul_eq_one_comm
theorem levi_component_mem_compact {𝕜 : Type} [RCLike 𝕜] {p : GL (Fin (∑ i, m i)) 𝕜} {y : ∀ i, GL (Fin (m i)) 𝕜}
    (h : HasLeviBlocks p y) (hp : p ∈ UnitaryMaximalCompact 𝕜 _) (i : Fin r) : y i ∈ UnitaryMaximalCompact 𝕜 _ :=
  mem_compact_iff_mem_unitaryGroup.2 (levi_component_mem_unitaryGroup h (mem_compact_iff_mem_unitaryGroup.1 hp) i)
theorem leviMatrix_mem_compact {𝕜 : Type} [RCLike 𝕜] {y : ∀ i, GL (Fin (m i)) 𝕜} (hy : ∀ i, y i ∈ UnitaryMaximalCompact 𝕜 _) : leviBlockDiagonalHom y ∈ UnitaryMaximalCompact 𝕜 _ :=
  mem_compact_iff_mem_unitaryGroup.2 (leviMatrix_mem_unitaryGroup₂ fun i => mem_compact_iff_mem_unitaryGroup.1 (hy i))
theorem adelicLevi_component_mem_adelicCompact {p : GK K (∑ i, m i)} {y : AdelicLevi K m} (h : HasAdelicLeviComponent p y) (hp : p ∈ StandardMaximalCompactAdelic K _) (i : Fin r) : y i ∈ StandardMaximalCompactAdelic K _ := by
  obtain ⟨h1, h2, h3⟩ := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hp
  refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => levi_component_mem_compact (h.1 w) (h1 w) i, fun w => levi_component_mem_compact (h.2.1 w) (h2 w) i, ?_⟩
  exact AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => levi_integralGLSubgroup (levi_map (ev v) h.2.2) (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h3 v) i
theorem adelicLeviEmbedding_mem_adelicCompact {y : AdelicLevi K m} (hy : ∀ i, y i ∈ StandardMaximalCompactAdelic K _) : adelicBlockDiagonal₂ y ∈ StandardMaximalCompactAdelic K _ := by
  refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => leviMatrix_mem_compact fun i => (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 (hy i)).1 w,
    fun w => leviMatrix_mem_compact fun i => (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 (hy i)).2.1 w, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_⟩
  show GeneralLinearGroup.map (ev v) (leviBlockDiagonalHom fun i => (y i).2) ∈ _
  rw [map_leviMatrix₂]
  exact levM_integralGLSubgroup fun i => AutomorphicRepresentationsGL.Loc.mem_Kf.1 (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 (hy i)).2.2 v
theorem abs_det_eq_one_of_mem_adelicCompact {n : ℕ} {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : abI (adelicDet k) = 1 :=
  AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs hk)
theorem leviModulus_eq_one_of_mem_adelicCompact {y : AdelicLevi K m} (hy : ∀ i, y i ∈ StandardMaximalCompactAdelic K _) : dlt y = 1 := by
  simp only [dlt, abs_det_eq_one_of_mem_adelicCompact (hy _), Real.one_rpow, Finset.prod_const_one, Complex.ofReal_one]
end InducedModule.Grp
