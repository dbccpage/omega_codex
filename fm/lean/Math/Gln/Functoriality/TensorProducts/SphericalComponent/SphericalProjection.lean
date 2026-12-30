import Gln.Functoriality.TensorProducts.SphericalComponent.CuspidalAverages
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
def IntegralParabolicSubgroup (m : Fin r → ℕ) (u : Pl K) : Subgroup (GLv (Fin (∑ i, m i)) u) where
  carrier := {b | b ∈ IntegralGLSubgroup u (Fin (∑ i, m i)) ∧ ∃ y, HasLeviBlocks b y}
  one_mem' := ⟨one_mem _, _, InducedModule.Grp.levi_one⟩
  mul_mem' := fun ⟨a, y, p⟩ ⟨b, y', q⟩ => ⟨mul_mem a b, _, InducedModule.Grp.levi_mul p q⟩
  inv_mem' := fun ⟨a, y, p⟩ => ⟨inv_mem a, _, InducedModule.Grp.levi_inv p⟩
theorem levi_finiteInclusion {u : Pl K} {p : GLv (Fin (∑ i, m i)) u} {y} (h : HasLeviBlocks p y) : HasAdelicLeviComponent (finitePlaceEmbeddingGL u p) (jM m u y) := ((InducedModule.placeStructure_holds K).2 u).levJ r m p y h
theorem levi_finitePlaceProjection {u : Pl K} {p : GK K (∑ i, m i)} {y} (h : HasAdelicLeviComponent p y) : HasLeviBlocks (finitePlaceProjection u p) fun i => finitePlaceProjection u (y i) := ((InducedModule.placeStructure_holds K).2 u).levR r m p y h
theorem isCompact_PB (m : Fin r → ℕ) (u : Pl K) : IsCompact (IntegralParabolicSubgroup m u : Set (GLv (Fin (∑ i, m i)) u)) := by
  have c : IsClosed {p : GK K (∑ i, m i) | ∃ y, HasAdelicLeviComponent p y} := (InducedModule.grp K r m).2.2.2.2.2.2.2.2.2.2.1
  have e : (IntegralParabolicSubgroup m u : Set (GLv (Fin (∑ i, m i)) u)) = (IntegralGLSubgroup u (Fin (∑ i, m i)) : Set _) ∩ finitePlaceEmbeddingGL u ⁻¹' {p | ∃ y, HasAdelicLeviComponent p y} := Set.ext fun b =>
    and_congr Iff.rfl ⟨fun ⟨y, p⟩ => ⟨_, levi_finiteInclusion p⟩, fun ⟨y, p⟩ => ⟨_, p_j u b ▸ levi_finitePlaceProjection (u := u) p⟩⟩
  rw [e]
  exact integralGLSubgroup_compact.inter_right (c.preimage (((InducedModule.placeStructure_holds K).2 u).cJ _))
theorem iwasawa_decomposition_parabolic₃ (m : Fin r → ℕ) (u : Pl K) (g : GLv (Fin (∑ i, m i)) u) : ∃ κ ∈ IntegralGLSubgroup u (Fin (∑ i, m i)), ∃ y, HasLeviBlocks (g * κ⁻¹) y := by
  obtain ⟨p, y, k, hk, a, e⟩ := (InducedModule.grp K r m).2.2.2.2.2.2.2.2.2.1 (finitePlaceEmbeddingGL u g)
  refine ⟨finitePlaceProjection u k, ((InducedModule.placeStructure_holds K).2 u).kR _ _ hk, fun i => finitePlaceProjection u (y i), ?_⟩
  rw [← p_j u g, e, map_mul, mul_inv_cancel_right]
  exact levi_finitePlaceProjection a
def kap (m : Fin r → ℕ) (u : Pl K) (g : GLv (Fin (∑ i, m i)) u) : GLv (Fin (∑ i, m i)) u := (iwasawa_decomposition_parabolic₃ m u g).choose
theorem kap_K (u : Pl K) (g) : kap m u g ∈ IntegralGLSubgroup u (Fin (∑ i, m i)) := (iwasawa_decomposition_parabolic₃ m u g).choose_spec.1
theorem kap_P (u : Pl K) (g) : ∃ y, HasLeviBlocks (g * (kap m u g)⁻¹) y := (iwasawa_decomposition_parabolic₃ m u g).choose_spec.2
def ex0 (m : Fin r → ℕ) (u : Pl K) : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i) :=
  LinearMap.funLeft ℂ ℂ fun g => g * (finitePlaceEmbeddingGL u (kap m u (finitePlaceProjection u g)))⁻¹
section ext
variable {u : Pl K} {F : Fa K (∑ i, m i)}
theorem sphericalExtension_apply (F : Fa K (∑ i, m i)) (g) : ex0 m u F g = F (g * (finitePlaceEmbeddingGL u (kap m u (finitePlaceProjection u g)))⁻¹) := rfl
theorem sphericalExtension_eq_of_levi (hF : ∀ b ∈ IntegralParabolicSubgroup m u, rt (finitePlaceEmbeddingGL u b) F = F) {g : GK K (∑ i, m i)} {k} (hk : k ∈ IntegralGLSubgroup u (Fin (∑ i, m i)))
    (hp : ∃ y, HasLeviBlocks (finitePlaceProjection u g * k⁻¹) y) : ex0 m u F g = F (g * (finitePlaceEmbeddingGL u k)⁻¹) := by
  obtain ⟨y, p⟩ := hp
  obtain ⟨y', p'⟩ := kap_P (m := m) u (finitePlaceProjection u g)
  have b : k * (kap m u (finitePlaceProjection u g))⁻¹ ∈ IntegralParabolicSubgroup m u := ⟨mul_mem hk (inv_mem (kap_K u _)), _, by
    have := InducedModule.Grp.levi_mul (InducedModule.Grp.levi_inv p) p'
    rwa [show (finitePlaceProjection u g * k⁻¹)⁻¹ * (finitePlaceProjection u g * (kap m u (finitePlaceProjection u g))⁻¹) = k * (kap m u (finitePlaceProjection u g))⁻¹ by group] at this⟩
  rw [sphericalExtension_apply, ← congrFun (hF _ b) (g * (finitePlaceEmbeddingGL u k)⁻¹)]
  show _ = F _
  congr 1
  simp only [map_mul, map_inv]
  group
theorem rightTranslate_sphericalExtension_of_integral (hF : ∀ b ∈ IntegralParabolicSubgroup m u, rt (finitePlaceEmbeddingGL u b) F = F) {k} (hk : k ∈ IntegralGLSubgroup u (Fin (∑ i, m i))) : rt (finitePlaceEmbeddingGL u k) (ex0 m u F) = ex0 m u F :=
  funext fun g => by
    show ex0 m u F (g * finitePlaceEmbeddingGL u k) = _
    rw [sphericalExtension_eq_of_levi hF (mul_mem (kap_K u (finitePlaceProjection u g)) hk) (by
      rw [map_mul, p_j, mul_inv_rev, mul_assoc, mul_inv_cancel_left]; exact kap_P u _), sphericalExtension_apply]
    congr 1
    simp only [map_mul]
    group
theorem sphericalExtension_apply_mul (F : Fa K (∑ i, m i)) (g) {x : GK K (∑ i, m i)} (hx : finitePlaceProjection u x = 1) :
    ex0 m u F (g * x) = F (g * (finitePlaceEmbeddingGL u (kap m u (finitePlaceProjection u g)))⁻¹ * x) := by
  rw [sphericalExtension_apply, map_mul, hx, mul_one, ← map_inv, mul_assoc, mul_assoc, finite_place_commute_of_proj_eq_one u _ hx]
theorem sphericalExtension_rightTranslate (F : Fa K (∑ i, m i)) {x : GK K (∑ i, m i)} (hx : finitePlaceProjection u x = 1) : ex0 m u (rt x F) = rt x (ex0 m u F) :=
  funext fun g => (sphericalExtension_apply_mul F g hx).symm
theorem p_inf {x : GK K n} (h : x.2 = 1) : finitePlaceProjection u x = 1 := by
  show Matrix.GeneralLinearGroup.map _ x.2 = 1
  rw [h, map_one]
theorem sphericalExtension_comm_operators {A} (a : A ∈ OperatorsAwayFrom (∑ i, m i) u) (F : Fa K (∑ i, m i)) : ex0 m u (A F) = A (ex0 m u F) := by
  have L : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin (∑ i, m i)) 𝕜 →* GK K (∑ i, m i)) X, (∀ a, (j a).2 = 1) →
      ex0 m u (lieDerivativeAlong j X F) = lieDerivativeAlong j X (ex0 m u F) := fun j X hj => funext fun g => by
    rw [sphericalExtension_apply]
    simp only [lieDerivativeAlong, sphericalExtension_apply_mul F g (p_inf (hj _))]
  rcases a with ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨k, -, rfl⟩ | ⟨x, -, b, rfl⟩
  exacts [L _ X fun _ => rfl, L _ X fun _ => rfl, L _ X fun _ => rfl, sphericalExtension_rightTranslate F (p_inf rfl), sphericalExtension_rightTranslate F b]
theorem away (u : Pl K) (k : GK K n) : finitePlaceProjection u (k * (finitePlaceEmbeddingGL u (finitePlaceProjection u k))⁻¹) = 1 := by rw [map_mul, map_inv, p_j, mul_inv_cancel]
theorem away_K (u : Pl K) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : k * (finitePlaceEmbeddingGL u (finitePlaceProjection u k))⁻¹ ∈ StandardMaximalCompactAdelic K n :=
  mul_mem hk (inv_mem (((InducedModule.placeStructure_holds K).2 u).kJ _ _ (((InducedModule.placeStructure_holds K).2 u).kR _ _ hk)))
theorem finite_sphericalExtension (hF : ∀ b ∈ IntegralParabolicSubgroup m u, rt (finitePlaceEmbeddingGL u b) F = F) (h : Fin' F) : Fin' (ex0 m u F) := by
  refine ⟨fun g => ?_, ?_, ?_⟩
  · have := h.sm (g * (finitePlaceEmbeddingGL u (kap m u (finitePlaceProjection u g)))⁻¹)
    rwa [show RankinSelbergTheory.lc F (g * (finitePlaceEmbeddingGL u (kap m u (finitePlaceProjection u g)))⁻¹) = RankinSelbergTheory.lc (ex0 m u F) g from funext fun M => (sphericalExtension_apply_mul F g (p_inf rfl)).symm] at this
  · obtain ⟨U, oU, fU⟩ := h.lev
    let S : Subgroup (GF K (∑ i, m i)) := ⟨⟨⟨{x | ∀ g, ex0 m u F (g * (1, x)) = ex0 m u F g}, fun {a b} ha hb g => by
      rw [show ((1, a * b) : GK K _) = (1, a) * (1, b) by simp, ← mul_assoc, hb, ha]⟩, fun g => congrArg _ (mul_one g)⟩, fun {a} ha g => by
      rw [← ha (g * (1, a⁻¹)), mul_assoc, show ((1, a⁻¹) : GK K _) * (1, a) = 1 from Prod.ext (mul_one _) (inv_mul_cancel a), mul_one]⟩
    refine ⟨S, S.isOpen_of_mem_nhds (g := 1) ?_, fun x hx => hx⟩
    have P := (InducedModule.placeStructure_holds K).2 u
    have c1 : Continuous fun x : GF K (∑ i, m i) => finitePlaceProjection u ((1, x) : GK K _) := (P.cR _).comp (by fun_prop)
    have c2 : Continuous fun x : GF K (∑ i, m i) => (((1, x) : GK K _) * (finitePlaceEmbeddingGL u (finitePlaceProjection u ((1, x) : GK K _)))⁻¹).2 :=
      ((continuous_const.prodMk continuous_id).mul ((P.cJ _).comp c1).inv).snd
    filter_upwards [(integralGLSubgroup_open.preimage c1).mem_nhds (by
      show finitePlaceProjection u (1 : GK K (∑ i, m i)) ∈ IntegralGLSubgroup u (Fin (∑ i, m i))
      rw [map_one]; exact one_mem _), (oU.preimage c2).mem_nhds (by
      show ((1 : GK K (∑ i, m i)) * (finitePlaceEmbeddingGL u (finitePlaceProjection u (1 : GK K (∑ i, m i))))⁻¹).2 ∈ U
      simpa using U.one_mem)] with x h1 h2 g
    set z : GK K (∑ i, m i) := (1, x) * (finitePlaceEmbeddingGL u (finitePlaceProjection u ((1, x) : GK K _)))⁻¹ with hz
    have e1 : ((1, x) : GK K _) = z * finitePlaceEmbeddingGL u (finitePlaceProjection u ((1, x) : GK K _)) := by rw [hz, inv_mul_cancel_right]
    have e2 : z = (1, z.2) := Prod.ext (by simp [hz, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) rfl
    rw [e1, ← mul_assoc]
    refine (congrFun (rightTranslate_sphericalExtension_of_integral hF h1) _).trans ?_
    rw [sphericalExtension_apply_mul F g (x := z) (away u _), e2, fU _ h2, sphericalExtension_apply]
  · have := h.kf
    unfold IsRightTranslationFinite at this
    refine AutomorphicRepresentationsGL.CM.finiteUnder_of_translates_mem ((Submodule.span ℂ ((fun k => rt k F) '' ((fun k => ((k, 1) : GK K _)) '' (ArchimedeanMaximalCompactGL K (∑ i, m i) : Set _)))).map (ex0 m u)) ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [← sphericalExtension_rightTranslate F (p_inf rfl)]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
theorem sphericalExtension_parabolic_mul_compact (hF : ∀ b ∈ IntegralParabolicSubgroup m u, rt (finitePlaceEmbeddingGL u b) F = F) {p k : GK K (∑ i, m i)} {y} (q : HasAdelicLeviComponent p y) (hk : k ∈ StandardMaximalCompactAdelic K _) :
    ex0 m u F (p * k) = F (p * (k * (finitePlaceEmbeddingGL u (finitePlaceProjection u k))⁻¹)) := by
  rw [sphericalExtension_eq_of_levi hF (((InducedModule.placeStructure_holds K).2 u).kR _ _ hk) ⟨_, by rw [map_mul, mul_inv_cancel_right]; exact levi_finitePlaceProjection q⟩, mul_assoc]
end ext
section ind
variable {h : ∀ i, 0 < m i} {π : ∀ i, Cusp K (Fin (m i))} {u : Pl K}
include h
theorem ind_fin : ∀ f ∈ globalInducedModule π, Fin' f := fun f p => (((InducedModule.ind0 K r m h π).1 f).1 p).1
theorem slc_rt_mem_tenS {f} (p : f ∈ globalInducedModule π) {k} (hk : k ∈ StandardMaximalCompactAdelic K _) : slc (rt k f) ∈ finiteVectorTensor π := ((InducedModule.ind0 K r m h π).2.1 f p k hk).2.1
theorem slc_rt_jF_of_levi {f} (p : f ∈ globalInducedModule π) {k} (hk : k ∈ StandardMaximalCompactAdelic K _) (k1 : finitePlaceProjection u k = 1) {b y} (q : HasLeviBlocks b y) :
    slc (rt k (rt (finitePlaceEmbeddingGL u b) f)) = dlt (jM m u y) • leviRightTranslation m u y (slc (rt k f)) := funext fun x => by
  obtain ⟨-, g2, g3, -, -, -, g7, -⟩ := InducedModule.grp K r m
  have e := ((InducedModule.ind0 K r m h π).2.1 f p k hk).2.2 _ _ (g7 _ _ _ _ (g2 x) (levi_finiteInclusion q))
  show (dlt x)⁻¹ * f (adelicBlockDiagonal₂ x * k * finitePlaceEmbeddingGL u b) = dlt (jM m u y) * slc (rt k f) (x * jM m u y)
  rw [mul_assoc, ← finite_place_commute_of_proj_eq_one u b k1, ← mul_assoc, e, (g3 _ _).2.1, mul_assoc, inv_mul_cancel_left₀ (g3 x 1).2.2]
theorem slc_rt_jF_of_levi_of_integral {f} (p : f ∈ globalInducedModule π) {k} (hk : k ∈ StandardMaximalCompactAdelic K _) (k1 : finitePlaceProjection u k = 1) {b y} (q : HasLeviBlocks b y) (hb : b ∈ IntegralGLSubgroup u _) :
    slc (rt k (rt (finitePlaceEmbeddingGL u b) f)) = leviRightTranslation m u y (slc (rt k f)) := by
  rw [slc_rt_jF_of_levi (h := h) p hk k1 q, (((InducedModule.grp K r m).2.2.2.2.2.2.2.1 _ _ (levi_finiteInclusion q)).2.2 (((InducedModule.placeStructure_holds K).2 u).kJ _ _ hb)).2, one_smul]
theorem eq_zero_of_slc_rt_eq_zero {f} (p : f ∈ globalInducedModule π) (z : ∀ k ∈ StandardMaximalCompactAdelic K (∑ i, m i), finitePlaceProjection u k = 1 → ∀ c ∈ IntegralGLSubgroup u (Fin (∑ i, m i)), slc (rt k (rt (finitePlaceEmbeddingGL u c) f)) = 0) :
    f = 0 := (InducedModule.ind0 K r m h π).2.2.2.1 f p fun k hk => by
  have := z _ (away_K u hk) (away u k) _ (((InducedModule.placeStructure_holds K).2 u).kR _ _ hk)
  rwa [rt_rt_eq_rt_mul, inv_mul_cancel_right] at this
end ind
theorem mem_integralLeviSubgroup {u : Pl K} {y} : y ∈ IntegralLeviSubgroup₂ m u ↔ ∀ i, y i ∈ IntegralGLSubgroup u (Fin (m i)) := by simp [IntegralLeviSubgroup₂, Subgroup.mem_pi]
theorem betaOfTensorAveraging_proof : BetaOfTensorAveraging := by
  intro hT K _ _ r m h π u
  have st := InducedModule.indSt K r m h π
  have iv := inv_of st u
  have sm := InducedModule.IsotypicModuleQuotient.smV (v := u) InducedModule.placeStructure_holds (ind_fin (h := h) (π := π))
  refine ⟨ex0 m u ∘ₗ av (localRightTranslationRep u) (isCompact_PB m u), fun f p => ?_⟩
  have pF : av (localRightTranslationRep u) (isCompact_PB m u) f ∈ globalInducedModule π := compactAverage_mem _ (sm p) fun c _ => iv c f p
  have hF : ∀ b ∈ IntegralParabolicSubgroup m u, rt (finitePlaceEmbeddingGL u b) (av (localRightTranslationRep u) (isCompact_PB m u) f) = av (localRightTranslationRep u) (isCompact_PB m u) f := fun b hb => apply_av_of_mem (τ := localRightTranslationRep u) _ f hb
  obtain ⟨f1, f2⟩ := ((InducedModule.ind0 K r m h π).1 _).1 pF
  refine ⟨Submodule.subset_span ⟨finite_sphericalExtension hF f1, fun k hk => ?_⟩, fun k hk => rightTranslate_sphericalExtension_of_integral hF hk, fun A a => ?_, fun k hk k1 => ?_⟩
  · obtain ⟨Φ, a, b⟩ := f2 _ (away_K u hk)
    exact ⟨Φ, a, fun q y l => (sphericalExtension_parabolic_mul_compact hF l hk).trans (b q y l)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← av_tauR_comm_operators_away st (ind_fin (h := h)) _ a p, sphericalExtension_comm_operators a]
  · have e : slc (rt k (ex0 m u (av (localRightTranslationRep u) (isCompact_PB m u) f))) = slc (rt k (av (localRightTranslationRep u) (isCompact_PB m u) f)) := funext fun y => by
      show _ * ex0 m u _ (adelicBlockDiagonal₂ y * k) = _ * av (localRightTranslationRep u) (isCompact_PB m u) f (adelicBlockDiagonal₂ y * k)
      rw [sphericalExtension_parabolic_mul_compact hF ((InducedModule.grp K r m).2.1 y) hk, k1, map_one, inv_one, mul_one]
    refine e.trans (map_compactAverage_of_compatible (isCompact_PB m u) (isCompact_KM₂ m u) (A := globalInducedModule π) (linOn_lin _ (slc ∘ₗ SymplecticTransfer.rtL k)) (fun c _ a q => iv c a q) sm
      (fun a q => (hT K r m h π u).1 (slc_rt_mem_tenS (h := h) q hk)) (fun c hc => ?_) (fun y hy => ?_) p)
    · obtain ⟨c1, y, c2⟩ := hc
      exact ⟨y, mem_integralLeviSubgroup.2 (InducedModule.Grp.levi_integralGLSubgroup c2 c1), fun a q => slc_rt_jF_of_levi_of_integral (h := h) q hk k1 c2 c1⟩
    · have c1 := InducedModule.Grp.levM_integralGLSubgroup (mem_integralLeviSubgroup.1 hy)
      exact ⟨leviBlockDiagonalHom y, ⟨c1, y, InducedModule.Grp.levi_leviMatrix₂ y⟩, fun a q => slc_rt_jF_of_levi_of_integral (h := h) q hk k1 (InducedModule.Grp.levi_leviMatrix₂ y) c1⟩
end CuspidalAverages
theorem betaOfTensorAveraging_holds : BetaOfTensorAveraging := CuspidalAverages.betaOfTensorAveraging_proof
end FontaineMazurTheory
