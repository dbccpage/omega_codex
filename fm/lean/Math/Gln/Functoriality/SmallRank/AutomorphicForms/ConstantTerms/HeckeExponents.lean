import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerSeries
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.B
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (Blocks IntegralGLSubgroup dg zBlk qv unif rt URep IsRightInvariantSpace rightTranslate_apply₂ rightTranslate_mul₂ FSmooth)
open SymplecticTransfer.HeckeIntegralRelation (polyShift_rev mid)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne isLocalProductRight_finitePlace jS)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL scA aI pj tG dK)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {l : Lev n} {P : LocalFunctionSpaces S n}
theorem hasLeviComponent_one_of_mem_radical {v : Pl K} {u} (hu : u ∈ SymplecticTransfer.unipotentRadicalGL l.β.wt (Fv K v)) : HasLeviComponent₂ l 1 (finitePlaceEmbeddingGL v u) := by
  have := inParabolicWithLeviPart_localEmbedding (l := l) (v := v) (g := 1) (p := u) (by simpa only [Pi.one_apply, map_one] using SymplecticTransfer.mem_unipotentRadicalGL_wt.1 hu)
  simpa only [InParabolicWithLeviPart, HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using this
theorem kills (hP : LocFam P) {B : URep (L1 K l)}
    (schur : ∀ y ∈ Subgroup.center (L1 K l), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) {H}
    (hH : IsEquivariantAutomorphicFamily P B H) {v : SymplecticTransfer.Pf K S} {W₀} (hu : IsSphericalGenerator (P v) W₀) :
    ∃ Q : Fin l.β.r → Polynomial ℂ, (∀ i, (Q i).eval 0 ≠ 0) ∧ ∀ W, Pure P W → W v = W₀ →
      ∀ g₀ : GLAdeles K n, cA v.1 g₀ = 1 → ∀ i, CellEstimates.MirabolicSeriesAndConstantTerms.Kills (Q i) i (Real.log (qv v.1) / dK K)
        fun z => H (productOutside W) (SplitCentreHom K l (.ofAdd z) * g₀) := by
  obtain ⟨h0, -, hK, h1, hsp⟩ := hu
  choose N f κ c c0 hf rel using sat_loc (LocalHarmonicAnalysis.Sph.e6Satake K n) l.β v.1
  choose lam hlam using fun i j => eigen (hP.rinv v) h0 hK h1 (hf i j)
  choose s y p s0 hs hp e using z_act B schur v.1
  choose Q hQ kQ using fun i => polyShift_rev (fun j => κ i j * lam i j * s i j)
    (mul_ne_zero (c0 i) (s0 i (N i)))
  refine ⟨Q, hQ, fun W hW hv g₀ hg i z => kQ i _ _ _ fun x => ?_⟩
  obtain ⟨-, eH, rH⟩ := hH.1 _ hW.mem
  set w := SplitCentreHom K l (.ofAdd (Function.update z i x)) * g₀ with hw
  have hw2 : cA v.1 w = 1 := by rw [hw, map_mul, cA_splitCentre_eq_one, hg, one_mul]
  have cm := mul_localEmbedding_comm_of_component_eq_one hw2
  have ex : ∀ g a, H (tensorExtensionAt W v (rt g W₀)) a = H (productOutside W) (a * finitePlaceEmbeddingGL v.1 g) := fun g a => by
    rw [← rt_jF_extL_eq, ← hv, tensorExtensionAt_self hW.2, rH _ (jF_snd_mem_GS v g)]; rfl
  have zz : ∀ k : ℕ, H (productOutside W) (finitePlaceEmbeddingGL v.1 (zBlk l.β v.1 i ^ k) * w) = s i k • H (productOutside W)
      (SplitCentreHom K l (.ofAdd (Function.update z i (x - k * (Real.log (qv v.1) / dK K)))) * g₀) := fun k => by
    rw [e, mul_assoc, eH _ _ _ (hp i k), hs, hw, ← mul_assoc, ← map_mul, ← ofAdd_add]
    refine congrArg (fun t => s i k • H (productOutside W) (SplitCentreHom K l (.ofAdd t) * g₀)) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  have := rel i B.E (fun g => H (productOutside W) (finitePlaceEmbeddingGL v.1 g * w)) (fun g k hk => by
      simp only [← cm, ← ex, rightTranslate_mul₂, hK k hk]) (fun g u hu => by
      have := eH 1 _ (finitePlaceEmbeddingGL v.1 g * w) (hasLeviComponent_one_of_mem_radical hu)
      rw [map_one] at this
      simp only [map_mul, mul_assoc]
      exact this)
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)) this
  · rw [zz, mul_smul]
  have h3 := hlam i j B.E (LinearMap.proj (finitePlaceEmbeddingGL v.1 (zBlk l.β v.1 i ^ (j : ℕ)) * w) ∘ₗ H ∘ₗ tensorExtensionAt W v)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, ex, mul_assoc, cm] at h3
  simp only [map_mul (finitePlaceEmbeddingGL v.1), mul_assoc]
  rw [h3, ← hv, tensorExtensionAt_self hW.2, zz, mul_smul, mul_smul]
theorem gen_step {v : SymplecticTransfer.Pf K S} {W₀} (hsp : Submodule.span ℂ (Set.range fun g => rt g W₀) = P v)
    {U : Submodule ℂ (GLFiniteAdeles K n → ℂ)} (hU : ∀ h : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, ∀ ξ ∈ U, rt h.1 ξ ∈ U) {W} (hW : Pure P W)
    (h : tensorExtensionAt W v W₀ ∈ U) : productOutside W ∈ U := by
  have : P v ≤ U.comap (tensorExtensionAt W v) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    show tensorExtensionAt W v (rt g W₀) ∈ U
    rw [← rt_jF_extL_eq]; exact hU ⟨_, jF_snd_mem_GS v g⟩ _ h
  rw [← tensorExtensionAt_self hW.2 v]; exact this (hW.1 v)
theorem exists_char (hP : LocFam P) {B : URep (L1 K l)}
    (schur : ∀ y ∈ Subgroup.center (L1 K l), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) {H} (hH : IsEquivariantAutomorphicFamily P B H) :
    ∃ (s : Fin l.β.r → ℂ) (H' : (GLFiniteAdeles K n → ℂ) →ₗ[ℂ] GLAdeles K n → B.E), (∃ ξ ∈ Pif P, H' ξ ≠ 0) ∧
      (∀ ξ ∈ Pif P, ∀ y p g t, HasLeviComponent₂ l y p → H' ξ (p * SplitCentreHom K l (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • B.ρ y (H' ξ g)) ∧
      ∀ ξ ∈ Pif P, ∀ g (h : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n), H' (rt h.1 ξ) g = H' ξ (g * jS S h) := by
  classical
  obtain ⟨v, v', ⟨W₀, hv, -⟩, ⟨W₁, hv', -⟩, p, p', a, b, hp, hp', hne, ha, hb, e, e'⟩ := SymplecticTransfer.exists_two_places_distinct_residue_char hP.sph
  have irr := CellEstimates.MirabolicSeriesAndConstantTerms.logIrr p p' a b hp hp' hne ha hb
  rw [← e, ← e'] at irr
  have vne : v ≠ v' := by
    rintro rfl
    rw [div_self (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ _)).ne'] at irr
    exact not_irrational_one irr
  obtain ⟨Q, hQ, kQ⟩ := kills hP schur hH hv
  obtain ⟨Q', hQ', kQ'⟩ := kills hP schur hH hv'
  obtain ⟨h0, -, hK, -, hsp⟩ := hv
  obtain ⟨h1, -, hK', -, hsp'⟩ := hv'
  refine mid (fun _ => Real.log (qv v.1) / dK K) (fun _ => Real.log (qv v'.1) / dK K) Q Q' (fun i => ?_) hQ hQ'
    (SplitCentreHom K l) (HasLeviComponent₂ l) (fun y => (B.ρ y).toLinearEquiv.toLinearMap) (jS S) (fun h => rt h.1) (Pif P) H
    (productOutside '' {W | Pure P W ∧ W v = W₀ ∧ W v' = W₁})
    {h | ∃ k ∈ IntegralGLSubgroup v.1 (Fin n), ∃ k' ∈ IntegralGLSubgroup v'.1 (Fin n), h.1 = (finitePlaceEmbeddingGL v.1 k).2 * (finitePlaceEmbeddingGL v'.1 k').2}
    {g | cA v.1 g = 1 ∧ cA v'.1 g = 1}
    hasLeviComponent_conj_splitCentre (fun ξ hξ g => (hH.1 ξ hξ).1.comp (continuous_leviSplitCentre.mul continuous_const))
    (fun ξ hξ => (hH.1 ξ hξ).2.1) (fun ξ hξ g h => congrFun ((hH.1 ξ hξ).2.2 h.1 h.2) g) hH.2
    ?_ ?_ ?_ (fun g => ?_) ?_
  rotate_left
  · rintro _ ⟨W, hW, rfl⟩; exact hW.1.mem
  · rintro _ ⟨W, ⟨-, a1, a2⟩, rfl⟩ h ⟨k, hk, k', hk', e⟩
    rw [e, rightTranslate_mul₂, rt_jF_prodW_eq_update W v', a2, hK' k' hk', ← a2, Function.update_eq_self, rt_jF_prodW_eq_update, a1,
      hK k hk, ← a1, Function.update_eq_self]
  · rw [Pif, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩
    have inv : ∀ h : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, ∀ ξ ∈ Submodule.span ℂ {x | ∃ h : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, ∃ ξ ∈ productOutside ''
        {W | Pure P W ∧ W v = W₀ ∧ W v' = W₁}, x = rt h.1 ξ}, rt h.1 ξ ∈ Submodule.span ℂ {x | ∃ h : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n,
        ∃ ξ ∈ productOutside '' {W | Pure P W ∧ W v = W₀ ∧ W v' = W₁}, x = rt h.1 ξ} := fun h ξ hξ =>
      Submodule.span_induction (p := fun x _ => rt h.1 x ∈ _) (by
        rintro _ ⟨h', ξ, hξ, rfl⟩
        exact Submodule.subset_span ⟨h * h', ξ, hξ, SymplecticTransfer.rightTranslate_rightTranslate _ _ _⟩) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun c _ _ => Submodule.smul_mem _ c) hξ
    refine gen_step hsp inv hW ?_
    rw [tensorExtensionAt_eq_productOutside_update hW.2]
    refine gen_step hsp' inv (hW.update v h0) ?_
    rw [tensorExtensionAt_eq_productOutside_update (hW.update v h0).2]
    exact Submodule.subset_span ⟨1, _, ⟨_, ⟨(hW.update v h0).update v' h1, by
      rw [Function.update_of_ne vne, Function.update_self], Function.update_self ..⟩, rfl⟩,
      (SymplecticTransfer.rightTranslate_one₃ _).symm⟩
  · obtain ⟨y, p, t, g₀, hg, k, hk, k', hk', hp, e⟩ := iwasawa_decomposition_two_places l (fun e => vne (Subtype.ext e)) g
    exact ⟨y, p, t, g₀, hg, ⟨_, mul_mem (jF_snd_mem_GS v k) (jF_snd_mem_GS v' k')⟩, ⟨k, hk, k', hk', rfl⟩, hp,
      e.trans (congrArg _ (Prod.ext (mul_one _) rfl))⟩
  · rintro _ ⟨W, ⟨hW, a1, a2⟩, rfl⟩ g hg i
    exact ⟨kQ W hW a1 g hg.1 i, kQ' W hW a2 g hg.2 i⟩
  · rwa [div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 AutomorphicRepresentationsGL.dK_pos.ne')]
theorem open_of {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    (B : URep H) (j : G →* H) {x : B.E} (h : ∀ᶠ g in 𝓝 1, B.ρ (j g) x = x) : IsOpen {g | B.ρ (j g) x = x} := by
  have := LocalHarmonicAnalysis.NumberFieldFlath.isOpen_stabilizer_of_mem_nhds (LocalHarmonicAnalysis.SmoothVectorRep (LocalHarmonicAnalysis.ur B) j) ⟨x, h⟩ (h.mono fun g e => Subtype.ext e)
  simp only [Subtype.ext_iff] at this
  exact this
def localLeviHom (l : Lev n) (v : Pl K) : (∀ i, GL (Fin (l.m i)) (Fv K v)) →* L1 K l :=
  MonoidHom.mk' (leviLocalToNormOne l v) fun a b => funext fun i => by
    show pj (finitePlaceEmbeddingGL v (a i * b i)) = pj _ * pj _
    rw [map_mul, AutomorphicRepresentationsGL.normOneProj_mul]
theorem heckeRelationsLocalMaps_holds : HeckeRelationsLocalMaps₂ := by
  intro K _ _ S n P _ hP l ρ R H hH
  obtain ⟨s, H', h0, eH, rH⟩ := exists_char hP R.schur hH
  obtain ⟨W, hW, h0⟩ := exists_pure H' h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  refine ⟨fun i => s i / (Fintype.card (Fin (l.m i)) * dK K : ℝ) - l.β.rho i, fun v => ?_⟩
  obtain ⟨⟨b, hb⟩, g₀, rfl⟩ := (isLocalProductRight_finitePlace v.1).surj a
  let F : (GL (Fin n) (Fv K v.1) → ℂ) → GL (Fin n) (Fv K v.1) → R.B.E := fun ξ g => H' (tensorExtensionAt W v ξ) (b * finitePlaceEmbeddingGL v.1 g)
  have key : ∀ ξ ∈ P v, ∀ m p g, l.β.HasLeviComponent (fun i => l.r _ i (m i)) p →
      F ξ (p * g) = Complex.exp (∑ i, s i * tG (finitePlaceEmbeddingGL v.1 (m i))) • R.B.ρ (leviLocalToNormOne l v.1 m) (F ξ g) := fun ξ hξ m p g hp => by
    obtain ⟨p', hp', e⟩ := keyQ (inParabolicWithLeviPart_localEmbedding hp)
    refine Eq.trans ?_ (eH _ (hW.tensorExtensionAt_mem_Pif v hξ) _ p' _ _ hp')
    rw [← e, ← mul_assoc, ← mul_localEmbedding_comm_of_component_eq_one hb, mul_assoc, ← map_mul]
  have eqv : ∀ ξ ∈ P v, ∀ h g, F (rt h ξ) g = F ξ (g * h) := fun ξ hξ h g => by
    refine Eq.trans ?_ ((rH _ (hW.tensorExtensionAt_mem_Pif v hξ) (b * finitePlaceEmbeddingGL v.1 g) ⟨_, jF_snd_mem_GS v h⟩).trans ?_)
    · rw [rt_jF_extL_eq]
    · show _ = H' _ _
      rw [map_mul, ← mul_assoc]; rfl
  have sm : ∀ ξ ∈ P v, FSmooth (F ξ) := fun ξ hξ => SymplecticTransfer.smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [(hP.smooth v ξ hξ).mem_nhds (SymplecticTransfer.rightTranslate_one₃ ξ)] with j hj
    funext g
    rw [rightTranslate_apply₂, ← eqv ξ hξ, show rt j ξ = ξ from hj])
  have lsm : ∀ ξ ∈ P v, ∀ g, IsOpen {m | R.B.ρ (leviLocalToNormOne l v.1 m) (F ξ g) = F ξ g} := fun ξ hξ g => by
    refine open_of R.B (localLeviHom l v.1) ?_
    have c1 : IsLocallyConstant fun m : ∀ i, GL (Fin (l.m i)) (Fv K v.1) =>
        F ξ (l.β.levi (fun i => l.r _ i (m i)) * g) := (sm ξ hξ).isLocallyConstant.comp_continuous
      ((SymplecticTransfer.HeckeIntegralRelation.levi_cont'.comp (continuous_pi fun i => (r_cont i).comp (continuous_apply i))).mul continuous_const)
    filter_upwards [c1.eventually_eq 1, eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds
      (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (IntegralGLSubgroup v.1 (Fin (l.m i))).one_mem)] with m h1 h2
    rw [key ξ hξ m _ g (Blocks.hasLeviComponent_levi _), key ξ hξ 1 _ g (Blocks.hasLeviComponent_levi _), show leviLocalToNormOne l v.1 1 = 1 from (localLeviHom l v.1).map_one,
      map_one] at h1
    have t : ∀ i, ∀ k ∈ IntegralGLSubgroup v.1 (Fin (l.m i)), tG (finitePlaceEmbeddingGL v.1 k) = 0 := fun i k hk => LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)
    simp only [t _ _ (h2 _), Pi.one_apply, t _ _ (one_mem _)] at h1
    exact smul_right_injective _ (Complex.exp_ne_zero _) h1
  have e0 : F (W v) g₀ = H' (productOutside W) (b * finitePlaceEmbeddingGL v.1 g₀) := by rw [← tensorExtensionAt_self hW.2 v]
  obtain ⟨q, hq, hqe⟩ := R.loc v.1 (F (W v) g₀) (e0 ▸ ha) (lsm _ (hW.1 v) g₀)
  let T : (GL (Fin n) (Fv K v.1) → ℂ) →ₗ[ℂ] (GL (Fin n) (Fv K v.1) → ⨂[ℂ] i, ((ρ i).loc v.1).Y) :=
    LinearMap.pi fun g => q ∘ₗ LinearMap.proj (b * finitePlaceEmbeddingGL v.1 g) ∘ₗ H' ∘ₗ tensorExtensionAt W v
  refine ⟨T, fun ξ hξ => Submodule.subset_span ⟨(sm ξ hξ).comp q, fun m p g hp => ?_⟩,
    fun h ξ hξ => funext fun g => congrArg q (eqv ξ hξ h g), W v, hW.1 v, Function.ne_iff.2 ⟨g₀, hq⟩⟩
  show q (F ξ (p * g)) = _ • PiTensorProduct.map (fun i => ((ρ i).loc v.1).π (sL l _ i (m i))) (q (F ξ g))
  rw [key ξ hξ (fun i => sL l _ i (m i)) p g (by simpa only [r_s] using hp), map_smul, hqe _ _ (lsm ξ hξ g)]
  congr 1
  simp only [Complex.exp_sum, sub_add_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos : 0 < ‖(m i).val.det‖ := norm_pos_iff.2 (m i).det_ne_zero
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pos.ne'), ← Complex.ofReal_log pos.le, logDet_localEmbedding₂, det_s]
  congr 1
  push_cast
  ring
end UnitaryConverseTheorem.B
theorem UnitaryConverseTheorem.heckeRelationsLocalMaps : UnitaryConverseTheorem.HeckeRelationsLocalMaps₂ := UnitaryConverseTheorem.B.heckeRelationsLocalMaps_holds
end
end
section
namespace UnitaryConverseTheorem
theorem sec5 : SemilocalConverseTheorem := semilocalConverseTheorem_of_realisation t51 tSpec existsCuspidalRealisation heckeRelationsLocalMaps
end UnitaryConverseTheorem
end
