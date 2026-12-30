import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Commutation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GeneratingIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open NumberField Matrix Filter Topology
open scoped TensorProduct Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open SymplecticTransfer (IntegralGLSubgroup rt qv Blocks rightTranslate_apply₂)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL pj tG dK)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne isLocalProductRight_finitePlace)
open UnitaryConverseTheorem (LeviCuspRealisation)
open UnitaryConverseTheorem.B (SplitCentreHom keyQ inParabolicWithLeviPart_localEmbedding mul_localEmbedding_comm_of_component_eq_one logDet_localEmbedding₂ r_s sL det_s r_cont)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InducedLocalComponent
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem one_inc_eq_finitePlace_embedding (v : Pl K) (g : GLv (Fin n) v) : ((1, UnitaryTraceFormula.inc v g) : AutomorphicRepresentationsGL.GA K (Fin n)) = finitePlaceEmbeddingGL v g :=
  Prod.ext rfl (AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    obtain ⟨a, b⟩ := TwistedTraceFormula.HeckeCommutation.inc_spec v g
    by_cases e : u = v
    · subst e; exact a.trans (AutomorphicRepresentationsGL.Loc.cp_jF_snd u g).symm
    · exact (b u e).trans (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e g).symm)
theorem hR_eq_sum_cosets (v : Pl K) (k : ℕ) (φ : SimpleTraceFormula.GF K n → ℂ) (x : SimpleTraceFormula.GF K n) : TwistedTraceFormula.S.hR v k φ x =
    ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, φ (x * UnitaryTraceFormula.inc v d.out) :=
  finsum_mem_eq_finite_toFinset_sum _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)
theorem isArchimedeanSplitCentral_levi (l : UnitaryConverseTheorem.Lev n) (t : Fin l.β.r → ℝ) : TwistedTraceFormula.S.IsArchimedeanSplitCentral (K := K) l t (SplitCentreHom K l (.ofAdd t)) := by
  refine ⟨fun w a b => ?_, fun w a b => ?_, ?_⟩
  · show (Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (SymplecticTransfer.dg fun a => UnitaryConverseTheorem.B.eU (t (l.β.blk a)))).val a b = _
    by_cases h : a = b <;> simp [h, SymplecticTransfer.dg, UnitaryConverseTheorem.B.eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, LocalHarmonicAnalysis.FlathNumberField.eR, diagonal]
  · show (Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (SymplecticTransfer.dg fun a => UnitaryConverseTheorem.B.eU (t (l.β.blk a)))).val a b = _
    by_cases h : a = b <;> simp [h, SymplecticTransfer.dg, UnitaryConverseTheorem.B.eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, LocalHarmonicAnalysis.FlathNumberField.eC, diagonal]
  · exact (SymplecticTransfer.map_diagonalGL₂ _ _).trans ((congrArg SymplecticTransfer.dg (funext fun a => Units.ext rfl)).trans SymplecticTransfer.diagonalGL_one₃)
theorem sum_m (l : UnitaryConverseTheorem.Lev n) (P : Fin l.β.r → Prop) :
    ∑ j ∈ Finset.univ.filter P, l.m j = (Finset.univ.filter fun a => P (l.β.blk a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l.β.blk) (t := Finset.univ.filter P) (by
    intro a ha; simpa using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : l.m j = Fintype.card (l.β.B j) := by simpa using (Fintype.card_congr (l.e j).toEquiv).symm
  rw [e, Fintype.card_subtype]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hj).2, h⟩, fun h => h.2⟩
theorem rP_eq_rho (l : UnitaryConverseTheorem.Lev n) (i) : TwistedTraceFormula.S.halfModulusExponent₃ l i = l.β.rho i := by
  unfold TwistedTraceFormula.S.halfModulusExponent₃ Blocks.rho
  have h1 : (∑ j ∈ Finset.univ.filter (i < ·), l.m j) = (Finset.univ.filter fun a => i < l.β.blk a).card := by
    convert sum_m l (i < ·)
  have h2 : (∑ j ∈ Finset.univ.filter (· < i), l.m j) = (Finset.univ.filter fun a => l.β.blk a < i).card := by
    convert sum_m l (· < i)
  rw [h1, h2]
theorem dK_eq_finrank : (dK K : ℂ) = (Module.finrank ℚ K : ℂ) := by
  have a : dK K = Module.finrank ℚ K := by
    rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank]
    unfold dK NumberField.InfinitePlace.nrRealPlaces NumberField.InfinitePlace.nrComplexPlaces
    congr!
  rw [a]
theorem exp_leviExponent_finitePlace (l : UnitaryConverseTheorem.Lev n) {v : Pl K} (z : Fin l.β.r → ℂ) (m : ∀ i, GL (Fin (l.m i)) (Fv K v)) :
    Complex.exp (TwistedTraceFormula.S.eA K l z fun i => tG (finitePlaceEmbeddingGL v (m i))) =
      ∏ i, ((‖(m i).val.det‖ : ℝ) : ℂ) ^ (z i + l.β.rho i) := by
  simp only [TwistedTraceFormula.S.eA, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos : 0 < ‖(m i).val.det‖ := norm_pos_iff.2 (m i).det_ne_zero
  have h2 : (l.m i : ℂ) ≠ 0 := by
    have : NeZero (l.m i) := ⟨fun h => by
      have := Fintype.card_congr (l.e i).toEquiv
      rw [Fintype.card_fin, h] at this
      exact (Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B l.β i)).ne' this⟩
    exact Nat.cast_ne_zero.2 (NeZero.ne _)
  have h3 : (Module.finrank ℚ K : ℂ) ≠ 0 := by
    rw [← dK_eq_finrank]; exact Nat.cast_ne_zero.2 AutomorphicRepresentationsGL.dK_pos.ne'
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pos.ne'), ← Complex.ofReal_log pos.le, logDet_localEmbedding₂, rP_eq_rho]
  congr 1
  push_cast
  simp only [Fintype.card_fin, dK_eq_finrank]
  field_simp
end UnitaryTraceFormula.InducedLocalComponent
end
end
section
open NumberField Matrix Filter Topology
open scoped TensorProduct Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open SymplecticTransfer (IntegralGLSubgroup rt qv Blocks rightTranslate_apply₂)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL pj tG dK)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne isLocalProductRight_finitePlace)
open UnitaryConverseTheorem (LeviCuspRealisation)
open UnitaryConverseTheorem.B (SplitCentreHom keyQ inParabolicWithLeviPart_localEmbedding mul_localEmbedding_comm_of_component_eq_one logDet_localEmbedding₂ r_s sL det_s r_cont)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InducedLocalComponent
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
variable {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem key (hT : TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ) {v : Pl K} {b : AutomorphicRepresentationsGL.GA K (Fin n)} (hb : cA v b = 1)
    (m : ∀ i, GL (Fin (l.m i)) (Fv K v)) (p g : GL (Fin n) (Fv K v)) (hp : l.β.HasLeviComponent (fun i => l.r _ i (m i)) p) :
    Φ (b * finitePlaceEmbeddingGL v (p * g)) = (∏ i, ((‖(m i).val.det‖ : ℝ) : ℂ) ^ (z i + l.β.rho i)) •
      R.B.ρ (UnitaryConverseTheorem.leviLocalToNormOne l v m) (Φ (b * finitePlaceEmbeddingGL v g)) := by
  obtain ⟨p', hp', e⟩ := keyQ (inParabolicWithLeviPart_localEmbedding hp)
  have e1 : b * finitePlaceEmbeddingGL v (p * g) = p' * (SplitCentreHom K l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i))) * (b * finitePlaceEmbeddingGL v g)) := by
    rw [map_mul, ← mul_assoc, mul_localEmbedding_comm_of_component_eq_one hb, e]
    simp only [mul_assoc]
  have a1 := hT.eqv (fun i => pj (finitePlaceEmbeddingGL v (m i))) p' (SplitCentreHom K l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i))) * (b * finitePlaceEmbeddingGL v g)) hp'
  have a2 := hT.eqvA (fun i => tG (finitePlaceEmbeddingGL v (m i))) (SplitCentreHom K l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i)))) (b * finitePlaceEmbeddingGL v g) (isArchimedeanSplitCentral_levi l fun i => tG (finitePlaceEmbeddingGL v (m i)))
  have a3 : R.B.ρ (fun i => pj (finitePlaceEmbeddingGL v (m i))) (Complex.exp (TwistedTraceFormula.S.eA K l z fun i => tG (finitePlaceEmbeddingGL v (m i))) • Φ (b * finitePlaceEmbeddingGL v g)) =
      Complex.exp (TwistedTraceFormula.S.eA K l z fun i => tG (finitePlaceEmbeddingGL v (m i))) • R.B.ρ (fun i => pj (finitePlaceEmbeddingGL v (m i))) (Φ (b * finitePlaceEmbeddingGL v g)) :=
    map_smul (R.B.ρ (fun i => pj (finitePlaceEmbeddingGL v (m i)))) _ _
  refine (congrArg Φ e1).trans (a1.trans ((congrArg (R.B.ρ fun i => pj (finitePlaceEmbeddingGL v (m i))) a2).trans (a3.trans ?_)))
  exact congrArg (· • R.B.ρ (fun i => pj (finitePlaceEmbeddingGL v (m i))) (Φ (b * finitePlaceEmbeddingGL v g))) (exp_leviExponent_finitePlace l z m)
set_option maxHeartbeats 1000000 in
theorem loc_of (hT : TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ) (v : Pl K) (c : ℕ → ℂ)
    (hK : ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a)
    (hH : ∀ k ∈ Finset.Icc 1 n, ∀ (ℓ : R.B.E →L[ℂ] ℂ) a, TwistedTraceFormula.S.hR v k (fun x => ℓ (Φ (a.1, x))) a.2 = c k * ℓ (Φ a)) :
    ∃ f0 ∈ l.I ρ z v, f0 ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f0 = f0) ∧
      ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, rt d.out f0 = c k • f0 := by
  obtain ⟨a, ha⟩ := hT.ne
  obtain ⟨⟨b, hb⟩, g₀, rfl⟩ := (isLocalProductRight_finitePlace v).surj a
  have hb' : cA v b = 1 := hb
  let F : GL (Fin n) (Fv K v) → R.B.E := fun g => Φ (b * finitePlaceEmbeddingGL v g)
  have FK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), F (g * k) = F g := fun g k hk => by
    have := hK (finitePlaceEmbeddingGL v k).2 ((show Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (finitePlaceEmbeddingGL v k).2 = k from cA_jF_eq_self v k).symm ▸ hk)
      (fun u hu => cA_jF_eq_one_of_ne hu k) (b * finitePlaceEmbeddingGL v g)
    show Φ (b * finitePlaceEmbeddingGL v (g * k)) = _
    rw [map_mul, ← mul_assoc]
    exact this
  have sm : SymplecticTransfer.FSmooth F := SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨_, SymplecticTransfer.integralGLSubgroup_open, fun k hk => funext fun g => FK g k hk⟩
  have lsm : ∀ g, IsOpen {m | R.B.ρ (UnitaryConverseTheorem.leviLocalToNormOne l v m) (F g) = F g} := fun g => by
    refine UnitaryConverseTheorem.B.open_of R.B (UnitaryConverseTheorem.B.localLeviHom l v) ?_
    have c1 : IsLocallyConstant fun m : ∀ i, GL (Fin (l.m i)) (Fv K v) =>
        F (l.β.levi (fun i => l.r _ i (m i)) * g) := sm.isLocallyConstant.comp_continuous
      ((SymplecticTransfer.HeckeIntegralRelation.levi_cont'.comp (continuous_pi fun i => (r_cont i).comp (continuous_apply i))).mul continuous_const)
    filter_upwards [c1.eventually_eq 1, eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds
      (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (IntegralGLSubgroup v (Fin (l.m i))).one_mem)] with m h1 h2
    have k1 := key hT hb' m _ g (Blocks.hasLeviComponent_levi _)
    have k2 := key hT hb' 1 _ g (Blocks.hasLeviComponent_levi _)
    have t : ∀ (m : ∀ i, GL (Fin (l.m i)) (Fv K v)), (∀ i, m i ∈ IntegralGLSubgroup v (Fin (l.m i))) →
        (∏ i, ((‖(m i).val.det‖ : ℝ) : ℂ) ^ (z i + l.β.rho i)) = 1 := fun m h =>
      Finset.prod_eq_one fun i _ => by rw [SymplecticTransfer.norm_det_integralGLSubgroup (h i)]; simp
    rw [t m h2] at k1
    rw [t 1 fun i => one_mem _, show UnitaryConverseTheorem.leviLocalToNormOne l v 1 = 1 from (UnitaryConverseTheorem.B.localLeviHom l v).map_one, map_one] at k2
    simp only [one_smul, LinearIsometryEquiv.coe_one, id_eq] at k1 k2
    exact k1.symm.trans (h1.trans k2)
  obtain ⟨q, hq, hqe⟩ := R.loc v (F g₀) ha (lsm g₀)
  let X := ⨂[ℂ] i, ((ρ i).loc v).Y
  let f1 : GL (Fin n) (Fv K v) → X := fun g => q (F g)
  have HK : ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, rt d.out f1 = c k • f1 := fun k hk => funext fun g => by
    have h : ∀ ℓ : R.B.E →L[ℂ] ℂ, ℓ (∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, F (g * d.out)) = ℓ (c k • F g) := fun ℓ => by
      have := (hR_eq_sum_cosets v k (fun x => ℓ (Φ ((b * finitePlaceEmbeddingGL v g).1, x))) (b * finitePlaceEmbeddingGL v g).2).symm.trans (hH k hk ℓ (b * finitePlaceEmbeddingGL v g))
      have E : ∀ h, b * finitePlaceEmbeddingGL v (g * h) = ((b * finitePlaceEmbeddingGL v g).1, (b * finitePlaceEmbeddingGL v g).2 * UnitaryTraceFormula.inc v h) := fun h => by
        rw [map_mul, ← mul_assoc, ← one_inc_eq_finitePlace_embedding v h]
        exact Prod.ext (mul_one _) rfl
      exact ((map_sum ℓ _ _).trans (Finset.sum_congr rfl fun d _ => congrArg (fun a => ℓ (Φ a)) (E d.out))).trans
        (this.trans (map_smul ℓ _ _).symm)
    have h2 := h (innerSL ℂ (∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, F (g * d.out) - c k • F g))
    simp only [innerSL_apply_apply] at h2
    rw [← sub_eq_zero, ← inner_sub_right] at h2
    have h3 := sub_eq_zero.1 (inner_self_eq_zero.1 h2)
    refine (Finset.sum_apply _ _ _).trans ?_
    exact (map_sum q _ _).symm.trans ((congrArg q h3).trans (map_smul q _ _))
  refine ⟨f1, Submodule.subset_span ⟨sm.comp q, fun m p g hp => ?_⟩,
    Function.ne_iff.2 ⟨g₀, hq⟩, fun k hk => funext fun g => congrArg q (FK g k hk), HK⟩
  show q (F (p * g)) = _ • PiTensorProduct.map (fun i => ((ρ i).loc v).π (sL l _ i (m i))) (q (F g))
  have e := key hT hb' (fun i => sL l _ i (m i)) p g (by simpa only [r_s] using hp)
  have e' : F (p * g) = _ := e
  rw [e', map_smul, hqe _ _ (lsm g)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [det_s]
end UnitaryTraceFormula.InducedLocalComponent
end
end
section
namespace TwistedTraceFormula.S
theorem satakeOfConstantTerm_holds : SatakeOfConstantTerm := fun K _ n l ρ z R Φ v c hT hK hH => by
  obtain ⟨f0, hf, n0, fK, fH⟩ := UnitaryTraceFormula.InducedLocalComponent.loc_of hT v c hK hH
  exact UnitaryTraceFormula.InducedLocalComponent.loc_sat l.e (fun i => (ρ i).loc v) (fun i => RankinSelbergTheory.GammaVerticalStrips.good (ρ i) v) z hf n0 fK c fH
end TwistedTraceFormula.S
end
section
open NumberField Matrix
open TwistedTraceFormula.S (BlockDiagonalMatrices₃ BlockDiagonalCommutingPoints blockIndexEmbedding blkEq blockGLEmbedding bI halfModulusExponent₃ eA IsInducedRepresentationElement)
open UnitaryConverseTheorem (HasLeviComponent₂)
open UnitaryConverseTheorem.B (InParabolicWithLeviPart keyQ r_val)
open LocalHarmonicAnalysis.FlathNumberField (jG adeleRingProduct_ext)
open AutomorphicRepresentationsGL (jR jC pj tG dK adelicDet abI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanBlockInduction
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem inParabolic_block_single (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (h : GL (Fin (l.m i)) 𝕜) :
    l.β.HasLeviComponent (fun i' => l.r 𝕜 i' ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) 𝕜) i')) (blockGLEmbedding l i h) := by
  refine ⟨fun a b hab => ?_, fun i' a b => ?_⟩
  · obtain ⟨p, rfl⟩ := (blkEq l i).surjective a
    obtain ⟨q, rfl⟩ := (blkEq l i).surjective b
    rw [blockGLEmbedding_val, kap_eq]
    rcases p with p | p <;> rcases q with q | q
    · exfalso
      have h1 : l.β.blk (blkEq l i (Sum.inl p)) = i := p.2
      have h2 : l.β.blk (blkEq l i (Sum.inl q)) = i := q.2
      rw [h1, h2] at hab; exact lt_irrefl _ hab
    · rfl
    · rfl
    · rw [fromBlocks_apply₂₂, one_apply_ne]
      rintro rfl; exact lt_irrefl _ hab
  · by_cases e : i' = i
    · subst e
      have : ∀ x : l.β.B i', x.1 = blkEq l i' (Sum.inl x) := fun _ => rfl
      beta_reduce
      rw [Pi.mulSingle_eq_same, blockGLEmbedding_val, this a, this b, kap_eq, fromBlocks_apply₁₁]
    · have na : ¬ l.β.blk a.1 = i := fun h => e (a.2.symm.trans h)
      have nb : ¬ l.β.blk b.1 = i := fun h => e (b.2.symm.trans h)
      have ea : a.1 = blkEq l i (Sum.inr ⟨a.1, na⟩) := rfl
      have eb : b.1 = blkEq l i (Sum.inr ⟨b.1, nb⟩) := rfl
      beta_reduce
      rw [Pi.mulSingle_eq_of_ne e, map_one, Units.val_one, blockGLEmbedding_val, ea, eb, kap_eq, fromBlocks_apply₂₂]
      simp only [one_apply, Subtype.mk.injEq]
      simp [Subtype.ext_iff]
theorem unipotentRadical_inQ (l : UnitaryConverseTheorem.Lev n) {u : GL (Fin n) 𝕜} (hu : u ∈ TwistedTraceFormula.S.BlockUnipotentMatrices₂ (𝕜 := 𝕜) l.β) :
    l.β.HasLeviComponent (fun i => l.r 𝕜 i (1 : GL (Fin (l.m i)) 𝕜)) u := by
  refine ⟨hu.1, fun i a b => ?_⟩
  beta_reduce
  rw [hu.2 _ _ (a.2.trans b.2.symm), map_one, Units.val_one, one_apply]
  simp [Subtype.ext_iff]
theorem one_e {A : Type} [CommRing A] (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (a b : l.β.B i) :
    (1 : Matrix (Fin n) (Fin n) A) a.1 b.1 = (1 : Matrix (Fin (l.m i)) (Fin (l.m i)) A) (l.e i a) (l.e i b) := by
  simp [one_apply, Subtype.ext_iff]
theorem one_lt {A : Type} [CommRing A] {β : SymplecticTransfer.Blocks n} {a b : Fin n} (h : β.blk b < β.blk a) :
    (1 : Matrix (Fin n) (Fin n) A) a b = 0 :=
  one_apply_ne (by rintro rfl; exact lt_irrefl _ h)
end loc
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
section R
variable {m : ℕ} (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin m) ℝ)
theorem realPlace_embedding_apply_same : (jR w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 w = g := by simp [jR]
theorem realPlace_embedding_apply_ne {w' : AutomorphicRepresentationsGL.RP K} (e : w' ≠ w) : (jR w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 w' = 1 := by simp [jR, e]
theorem realPlace_embedding_complex_part : (jR w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 = 1 := rfl
theorem jR_snd_eq_one : (jR w g : AutomorphicRepresentationsGL.GA K (Fin m)).2 = 1 := rfl
end R
section C
variable {m : ℕ} (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin m) ℂ)
theorem complexPlace_embedding_apply_same : (jC w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 w = g := by simp [jC]
theorem complexPlace_embedding_apply_ne {w' : AutomorphicRepresentationsGL.CP K} (e : w' ≠ w) : (jC w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 w' = 1 := by simp [jC, e]
theorem complexPlace_embedding_real_part : (jC w g : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 = 1 := rfl
theorem jC_snd_eq_one₂ : (jC w g : AutomorphicRepresentationsGL.GA K (Fin m)).2 = 1 := rfl
end C
theorem inParabolicWithLeviPart_realPlace (l : UnitaryConverseTheorem.Lev n) (w : AutomorphicRepresentationsGL.RP K) {g : ∀ i, GL (Fin (l.m i)) ℝ} {p : GL (Fin n) ℝ}
    (h : l.β.HasLeviComponent (fun i => l.r _ i (g i)) p) : InParabolicWithLeviPart l (fun i => jR w (g i)) (jR w p) := by
  refine ⟨fun a b hab => adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_, fun i a b => ?_⟩
  · rw [map_zero]
    show ((jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w').val a b = 0
    by_cases e : w' = w
    · subst e; rw [realPlace_embedding_apply_same]; exact h.1 a b hab
    · rw [realPlace_embedding_apply_ne _ _ e]; exact one_lt hab
  · rw [map_zero]
    show ((jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w').val a b = 0
    rw [realPlace_embedding_complex_part]; exact one_lt hab
  · show (jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).2.val a b = 0
    rw [jR_snd_eq_one]; exact one_lt hab
  · rw [r_val]
    refine adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_
    · show ((jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w').val a.1 b.1 = ((jR w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).1.1 w').val _ _
      by_cases e : w' = w
      · subst e; rw [realPlace_embedding_apply_same, realPlace_embedding_apply_same]; exact h.2 i a b
      · rw [realPlace_embedding_apply_ne _ _ e, realPlace_embedding_apply_ne _ _ e]; exact one_e l i a b
    · show ((jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w').val a.1 b.1 = ((jR w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).1.2 w').val _ _
      rw [realPlace_embedding_complex_part, realPlace_embedding_complex_part]; exact one_e l i a b
    · show (jR w p : AutomorphicRepresentationsGL.GA K (Fin n)).2.val a.1 b.1 = (jR w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).2.val _ _
      rw [jR_snd_eq_one, jR_snd_eq_one]; exact one_e l i a b
theorem inParabolicWithLeviPart_complexPlace (l : UnitaryConverseTheorem.Lev n) (w : AutomorphicRepresentationsGL.CP K) {g : ∀ i, GL (Fin (l.m i)) ℂ} {p : GL (Fin n) ℂ}
    (h : l.β.HasLeviComponent (fun i => l.r _ i (g i)) p) : InParabolicWithLeviPart l (fun i => jC w (g i)) (jC w p) := by
  refine ⟨fun a b hab => adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_, fun i a b => ?_⟩
  · rw [map_zero]
    show ((jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w').val a b = 0
    rw [complexPlace_embedding_real_part]; exact one_lt hab
  · rw [map_zero]
    show ((jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w').val a b = 0
    by_cases e : w' = w
    · subst e; rw [complexPlace_embedding_apply_same]; exact h.1 a b hab
    · rw [complexPlace_embedding_apply_ne _ _ e]; exact one_lt hab
  · show (jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).2.val a b = 0
    rw [jC_snd_eq_one₂]; exact one_lt hab
  · rw [r_val]
    refine adeleRingProduct_ext (fun w' => ?_) (fun w' => ?_) ?_
    · show ((jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w').val a.1 b.1 = ((jC w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).1.1 w').val _ _
      rw [complexPlace_embedding_real_part, complexPlace_embedding_real_part]; exact one_e l i a b
    · show ((jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w').val a.1 b.1 = ((jC w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).1.2 w').val _ _
      by_cases e : w' = w
      · subst e; rw [complexPlace_embedding_apply_same, complexPlace_embedding_apply_same]; exact h.2 i a b
      · rw [complexPlace_embedding_apply_ne _ _ e, complexPlace_embedding_apply_ne _ _ e]; exact one_e l i a b
    · show (jC w p : AutomorphicRepresentationsGL.GA K (Fin n)).2.val a.1 b.1 = (jC w (g i) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))).2.val _ _
      rw [jC_snd_eq_one₂, jC_snd_eq_one₂]; exact one_e l i a b
theorem x_R (x : AutomorphicRepresentationsGL.GA K (Fin n)) (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin n) ℝ) :
    x * jR w g = jR w (x.1.1 w * g * (x.1.1 w)⁻¹) * x := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
  · show x.1.1 w' * (jR w g : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w' = (jR w _ : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 w' * x.1.1 w'
    by_cases e : w' = w
    · subst e; rw [realPlace_embedding_apply_same, realPlace_embedding_apply_same]; group
    · rw [realPlace_embedding_apply_ne _ _ e, realPlace_embedding_apply_ne _ _ e]; group
  · show x.1.2 * (jR w g : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 = (jR w _ : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 * x.1.2
    rw [realPlace_embedding_complex_part, realPlace_embedding_complex_part, mul_one, one_mul]
  · show x.2 * (jR w g : AutomorphicRepresentationsGL.GA K (Fin n)).2 = (jR w _ : AutomorphicRepresentationsGL.GA K (Fin n)).2 * x.2
    rw [jR_snd_eq_one, jR_snd_eq_one, mul_one, one_mul]
theorem x_C (x : AutomorphicRepresentationsGL.GA K (Fin n)) (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin n) ℂ) :
    x * jC w g = jC w (x.1.2 w * g * (x.1.2 w)⁻¹) * x := by
  refine Prod.ext (Prod.ext ?_ (funext fun w' => ?_)) ?_
  · show x.1.1 * (jC w g : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 = (jC w _ : AutomorphicRepresentationsGL.GA K (Fin n)).1.1 * x.1.1
    rw [complexPlace_embedding_real_part, complexPlace_embedding_real_part, mul_one, one_mul]
  · show x.1.2 w' * (jC w g : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w' = (jC w _ : AutomorphicRepresentationsGL.GA K (Fin n)).1.2 w' * x.1.2 w'
    by_cases e : w' = w
    · subst e; rw [complexPlace_embedding_apply_same, complexPlace_embedding_apply_same]; group
    · rw [complexPlace_embedding_apply_ne _ _ e, complexPlace_embedding_apply_ne _ _ e]; group
  · show x.2 * (jC w g : AutomorphicRepresentationsGL.GA K (Fin n)).2 = (jC w _ : AutomorphicRepresentationsGL.GA K (Fin n)).2 * x.2
    rw [jC_snd_eq_one₂, jC_snd_eq_one₂, mul_one, one_mul]
end UnitaryTraceFormula.ArchimedeanBlockInduction
end
end
section
open NumberField Matrix
open TwistedTraceFormula.S (BlockDiagonalMatrices₃ BlockDiagonalCommutingPoints blockIndexEmbedding blkEq blockGLEmbedding bI halfModulusExponent₃ eA IsInducedRepresentationElement)
open UnitaryConverseTheorem (HasLeviComponent₂)
open UnitaryConverseTheorem.B (InParabolicWithLeviPart keyQ)
open AutomorphicRepresentationsGL (jR jC pj tG dK adelicDet abI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanBlockInduction
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem ideleNorm_det_realPlace {m : ℕ} (w : AutomorphicRepresentationsGL.RP K) (h : GL (Fin m) ℝ) : abI (adelicDet (jR w h : AutomorphicRepresentationsGL.GA K (Fin m))) = |h.val.det| := by
  have c1 : ∏ w', |((adelicDet (jR w h : AutomorphicRepresentationsGL.GA K (Fin m))).1.1 w' : ℝ)| = |h.val.det| := by
    rw [Finset.prod_eq_single w (fun w' _ e => ?_) (by simp)]
    · show |((jR w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 w).val.det| = _
      rw [realPlace_embedding_apply_same]
    · show |((jR w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 w').val.det| = 1
      rw [realPlace_embedding_apply_ne _ _ e]; simp
  have c2 : ∏ w', ‖((adelicDet (jR w h : AutomorphicRepresentationsGL.GA K (Fin m))).1.2 w' : ℂ)‖ ^ 2 = 1 := Finset.prod_eq_one fun w' _ => by
    show ‖((jR w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 w').val.det‖ ^ 2 = 1
    rw [realPlace_embedding_complex_part]; simp
  have c3 : ∏ᶠ v, ‖AutomorphicRepresentationsGL.ev v (adelicDet (jR w h : AutomorphicRepresentationsGL.GA K (Fin m))).2.val‖ = 1 := finprod_eq_one_of_forall_eq_one fun v => by
    show ‖AutomorphicRepresentationsGL.ev v (jR w h : AutomorphicRepresentationsGL.GA K (Fin m)).2.val.det‖ = 1
    rw [jR_snd_eq_one]; simp
  rw [abI, c1, c2, c3, mul_one, mul_one]
theorem ideleNorm_det_complexPlace {m : ℕ} (w : AutomorphicRepresentationsGL.CP K) (h : GL (Fin m) ℂ) : abI (adelicDet (jC w h : AutomorphicRepresentationsGL.GA K (Fin m))) = ‖h.val.det‖ ^ 2 := by
  have c1 : ∏ w', |((adelicDet (jC w h : AutomorphicRepresentationsGL.GA K (Fin m))).1.1 w' : ℝ)| = 1 := Finset.prod_eq_one fun w' _ => by
    show |((jC w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.1 w').val.det| = 1
    rw [complexPlace_embedding_real_part]; simp
  have c2 : ∏ w', ‖((adelicDet (jC w h : AutomorphicRepresentationsGL.GA K (Fin m))).1.2 w' : ℂ)‖ ^ 2 = ‖h.val.det‖ ^ 2 := by
    rw [Finset.prod_eq_single w (fun w' _ e => ?_) (by simp)]
    · show ‖((jC w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 w).val.det‖ ^ 2 = _
      rw [complexPlace_embedding_apply_same]
    · show ‖((jC w h : AutomorphicRepresentationsGL.GA K (Fin m)).1.2 w').val.det‖ ^ 2 = 1
      rw [complexPlace_embedding_apply_ne _ _ e]; simp
  have c3 : ∏ᶠ v, ‖AutomorphicRepresentationsGL.ev v (adelicDet (jC w h : AutomorphicRepresentationsGL.GA K (Fin m))).2.val‖ = 1 := finprod_eq_one_of_forall_eq_one fun v => by
    show ‖AutomorphicRepresentationsGL.ev v (jC w h : AutomorphicRepresentationsGL.GA K (Fin m)).2.val.det‖ = 1
    rw [jC_snd_eq_one₂]; simp
  rw [abI, c1, c2, c3, one_mul, mul_one]
theorem detParameter_one {m : ℕ} : tG (1 : AutomorphicRepresentationsGL.GA K (Fin m)) = 0 := by
  have := AutomorphicRepresentationsGL.logNormDet_mul (1 : AutomorphicRepresentationsGL.GA K (Fin m)) 1
  rw [mul_one] at this; linarith
theorem normOne_projection_one {m : ℕ} : pj (1 : AutomorphicRepresentationsGL.GA K (Fin m)) = 1 := AutomorphicRepresentationsGL.normOneProj_coe (1 : AutomorphicRepresentationsGL.G1 K (Fin m))
theorem m_ne (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : (l.m i : ℂ) ≠ 0 := by
  obtain ⟨a, ha⟩ := l.β.surj i
  exact Nat.cast_ne_zero.2 (Fin.pos (l.e i ⟨a, ha⟩)).ne'
theorem d_ne : (Module.finrank ℚ K : ℂ) ≠ 0 := by
  rw [← UnitaryTraceFormula.InducedLocalComponent.dK_eq_finrank]; exact Nat.cast_ne_zero.2 (AutomorphicRepresentationsGL.dK_pos (K := K)).ne'
theorem leviExponent_of_single_support (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (i : Fin l.β.r) (t : Fin l.β.r → ℝ) (hz : ∀ i', i' ≠ i → t i' = 0) :
    eA K l z t = (Module.finrank ℚ K : ℂ) * l.m i * (z i + halfModulusExponent₃ l i) * t i := by
  rw [eA, Finset.sum_eq_single i (fun i' _ e => by rw [hz i' e]; simp) (by simp)]
theorem exp_leviExponent_realPlace (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (h : GL (Fin (l.m i)) ℝ) :
    Complex.exp (eA K l z fun i' => tG (jR w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) =
      ((|h.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) := by
  have hd : h.val.det ≠ 0 := fun e => by simpa [e] using h.isUnit.map (Matrix.detMonoidHom (n := Fin (l.m i)) (R := ℝ))
  have hp : |h.val.det| ≠ 0 := abs_ne_zero.2 hd
  rw [leviExponent_of_single_support l z i _ (fun i' e => by rw [Pi.mulSingle_eq_of_ne e, map_one, detParameter_one]), Pi.mulSingle_eq_same, tG, ideleNorm_det_realPlace,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hp), ← Complex.ofReal_log (abs_nonneg _)]
  congr 1
  have h1 := m_ne l i
  have h2 := d_ne (K := K)
  push_cast
  rw [UnitaryTraceFormula.InducedLocalComponent.dK_eq_finrank, Fintype.card_fin]
  field_simp
theorem exp_leviExponent_complexPlace (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (h : GL (Fin (l.m i)) ℂ) :
    Complex.exp (eA K l z fun i' => tG (jC w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) =
      ((‖h.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) := by
  have hd : h.val.det ≠ 0 := fun e => by simpa [e] using h.isUnit.map (Matrix.detMonoidHom (n := Fin (l.m i)) (R := ℂ))
  have hp : ‖h.val.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
  rw [leviExponent_of_single_support l z i _ (fun i' e => by rw [Pi.mulSingle_eq_of_ne e, map_one, detParameter_one]), Pi.mulSingle_eq_same, tG, ideleNorm_det_complexPlace,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hp), ← Complex.ofReal_log (norm_nonneg _), Real.log_pow]
  congr 1
  have h1 := m_ne l i
  have h2 := d_ne (K := K)
  push_cast
  rw [UnitaryTraceFormula.InducedLocalComponent.dK_eq_finrank, Fintype.card_fin]
  field_simp
section
variable {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem bI_mul (i : Fin l.β.r) (a b : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) : bI l i (a * b) = bI l i a * bI l i b := by
  simp only [bI, AutomorphicRepresentationsGL.normOneProj_mul, Pi.mulSingle_mul]
theorem lev_R (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (h : GL (Fin (l.m i)) ℝ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) :
    Φ (jR w (blockGLEmbedding l i h) * a) = ((|h.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) • R.B.ρ (bI l i (jR w h)) (Φ a) := by
  have hq : InParabolicWithLeviPart l (fun i' => (jR w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) (jR w (blockGLEmbedding l i h)) :=
    inParabolicWithLeviPart_realPlace (K := K) l w (g := fun i' => (Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') (inParabolic_block_single l i h)
  obtain ⟨p', hp, e⟩ := keyQ hq
  have ey : (fun i' => pj (jR w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) = bI l i (jR w h) := by
    funext i'
    by_cases c : i' = i
    · subst c; rw [bI, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [bI, Pi.mulSingle_eq_of_ne c, Pi.mulSingle_eq_of_ne c, map_one, normOne_projection_one]
  rw [ey] at hp
  have h2 := hΦ.eqvA (fun i' => tG (jR w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) _ a (UnitaryTraceFormula.InducedLocalComponent.isArchimedeanSplitCentral_levi l _)
  rw [exp_leviExponent_realPlace] at h2
  have h1 := hΦ.eqv _ _ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd fun i' => tG (jR w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℝ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) * a) hp
  rw [h2, map_smul, ← mul_assoc, ← e] at h1
  exact h1
theorem lev_C (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (h : GL (Fin (l.m i)) ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) :
    Φ (jC w (blockGLEmbedding l i h) * a) = ((‖h.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) • R.B.ρ (bI l i (jC w h)) (Φ a) := by
  have hq : InParabolicWithLeviPart l (fun i' => (jC w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) (jC w (blockGLEmbedding l i h)) :=
    inParabolicWithLeviPart_complexPlace (K := K) l w (g := fun i' => (Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') (inParabolic_block_single l i h)
  obtain ⟨p', hp, e⟩ := keyQ hq
  have ey : (fun i' => pj (jC w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) = bI l i (jC w h) := by
    funext i'
    by_cases c : i' = i
    · subst c; rw [bI, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [bI, Pi.mulSingle_eq_of_ne c, Pi.mulSingle_eq_of_ne c, map_one, normOne_projection_one]
  rw [ey] at hp
  have h2 := hΦ.eqvA (fun i' => tG (jC w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) _ a (UnitaryTraceFormula.InducedLocalComponent.isArchimedeanSplitCentral_levi l _)
  rw [exp_leviExponent_complexPlace] at h2
  have h1 := hΦ.eqv _ _ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd fun i' => tG (jC w ((Pi.mulSingle i h : ∀ i', GL (Fin (l.m i')) ℂ) i') : AutomorphicRepresentationsGL.GA K (Fin (l.m i')))) * a) hp
  rw [h2, map_smul, ← mul_assoc, ← e] at h1
  exact h1
theorem det_conj {𝕜 : Type} [CommRing 𝕜] {m : ℕ} (h g : GL (Fin m) 𝕜) : (h * g * h⁻¹).val.det = g.val.det := by
  have e : h.val.det * (h⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  linear_combination g.val.det * e
theorem inv_Q (hΦ : IsInducedRepresentationElement l z R Φ) {p : AutomorphicRepresentationsGL.GA K (Fin n)} (h : HasLeviComponent₂ l 1 p) (x : AutomorphicRepresentationsGL.GA K (Fin n)) : Φ (p * x) = Φ x := by
  rw [hΦ.eqv _ _ _ h, map_one]; rfl
end
end UnitaryTraceFormula.ArchimedeanBlockInduction
end
end
section
open NumberField Matrix
open TwistedTraceFormula.S (BlockDiagonalMatrices₃ BlockDiagonalCommutingPoints blockIndexEmbedding blkEq blockGLEmbedding bI halfModulusExponent₃ eA IsInducedRepresentationElement)
open UnitaryConverseTheorem (HasLeviComponent₂)
open UnitaryConverseTheorem.B (InParabolicWithLeviPart keyQ)
open AutomorphicRepresentationsGL (jR jC pj tG dK adelicDet abI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanBlockInduction
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
section
variable {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem rep_mul_mul_apply {H : Type} [Group H] [TopologicalSpace H] (B : SymplecticTransfer.URep H) (a b c : H) (v : B.E) :
    B.ρ (a * b * c) v = B.ρ a (B.ρ b (B.ρ c v)) := by
  rw [map_mul, map_mul]; rfl
theorem fin_gen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ℓ : E →L[ℂ] ℂ) (c : ℂ) (u : E ≃ₗᵢ[ℂ] E)
    (v : E) : ℓ (c • u v) = c * (ℓ.comp u.toContinuousLinearEquiv.toContinuousLinearMap) v := by simp
theorem indR (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ)
    (hx : x.1.1 w ∈ BlockDiagonalMatrices₃ (𝕜 := ℝ) l.β) : ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (v : R.B.E), ∀ g, ℓ (Φ (x * jR w (blockGLEmbedding l i g))) =
      ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) * ℓ' (R.B.ρ (bI l i (jR w g)) v) := by
  have hc := conj_blk (l := l) (i := i) hx
  obtain ⟨h₀, hh⟩ := hc
  refine ⟨ℓ.comp (R.B.ρ (bI l i (jR w h₀))).toContinuousLinearEquiv.toContinuousLinearMap,
    R.B.ρ (bI l i (jR w h₀⁻¹)) (Φ x), fun g => ?_⟩
  have key : x * jR w (blockGLEmbedding l i g) = jR w (blockGLEmbedding l i (h₀ * g * h₀⁻¹)) * x :=
    (x_R x w _).trans (congrArg (· * x) (congrArg (jR w) (hh g)))
  have e1 : bI l i (jR w (h₀ * g * h₀⁻¹) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) =
      bI l i (jR w h₀) * bI l i (jR w g) * bI l i (jR w h₀⁻¹) := by
    rw [MonoidHom.map_mul, MonoidHom.map_mul, bI_mul, bI_mul]
  have e2 := lev_R hΦ w i (h₀ * g * h₀⁻¹) x
  have e5 : R.B.ρ (bI l i (jR w (h₀ * g * h₀⁻¹))) (Φ x) = R.B.ρ (bI l i (jR w h₀)) (R.B.ρ (bI l i (jR w g))
      (R.B.ρ (bI l i (jR w h₀⁻¹)) (Φ x))) := (congrArg (fun y => R.B.ρ y (Φ x)) e1).trans (rep_mul_mul_apply R.B _ _ _ _)
  exact (congrArg ℓ ((congrArg Φ key).trans (e2.trans (congrArg₂ (· • ·) (by rw [det_conj]) e5)))).trans (fin_gen ℓ _ _ _)
theorem indC (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ)
    (hx : x.1.2 w ∈ BlockDiagonalMatrices₃ (𝕜 := ℂ) l.β) : ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (v : R.B.E), ∀ g, ℓ (Φ (x * jC w (blockGLEmbedding l i g))) =
      ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) * ℓ' (R.B.ρ (bI l i (jC w g)) v) := by
  have hc := conj_blk (l := l) (i := i) hx
  obtain ⟨h₀, hh⟩ := hc
  refine ⟨ℓ.comp (R.B.ρ (bI l i (jC w h₀))).toContinuousLinearEquiv.toContinuousLinearMap,
    R.B.ρ (bI l i (jC w h₀⁻¹)) (Φ x), fun g => ?_⟩
  have key : x * jC w (blockGLEmbedding l i g) = jC w (blockGLEmbedding l i (h₀ * g * h₀⁻¹)) * x :=
    (x_C x w _).trans (congrArg (· * x) (congrArg (jC w) (hh g)))
  have e1 : bI l i (jC w (h₀ * g * h₀⁻¹) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) =
      bI l i (jC w h₀) * bI l i (jC w g) * bI l i (jC w h₀⁻¹) := by
    rw [MonoidHom.map_mul, MonoidHom.map_mul, bI_mul, bI_mul]
  have e2 := lev_C hΦ w i (h₀ * g * h₀⁻¹) x
  have e5 : R.B.ρ (bI l i (jC w (h₀ * g * h₀⁻¹))) (Φ x) = R.B.ρ (bI l i (jC w h₀)) (R.B.ρ (bI l i (jC w g))
      (R.B.ρ (bI l i (jC w h₀⁻¹)) (Φ x))) := (congrArg (fun y => R.B.ρ y (Φ x)) e1).trans (rep_mul_mul_apply R.B _ _ _ _)
  exact (congrArg ℓ ((congrArg Φ key).trans (e2.trans (congrArg₂ (· • ·) (by rw [det_conj]) e5)))).trans (fin_gen ℓ _ _ _)
end
end UnitaryTraceFormula.ArchimedeanBlockInduction
theorem TwistedTraceFormula.S.raiseVan : TwistedTraceFormula.S.RaiseVan := by
  intro n β H _
  refine ⟨fun j f hf a b hab x hx => ?_, fun s j f hf a b hab x hx => ?_, fun j f hf a b hab x hx => ?_,
    fun s j f hf a b hab x hx => ?_⟩
  · exact UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x (f x) (UnitaryTraceFormula.ArchimedeanBlockInduction.up_const hf hx hab 1)
  · rw [UnitaryTraceFormula.ArchimedeanBlockInduction.eH_eq_half_mul_lieD, UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x (f x) (UnitaryTraceFormula.ArchimedeanBlockInduction.up_const hf hx hab 1),
      UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x (f x) (UnitaryTraceFormula.ArchimedeanBlockInduction.up_const hf hx hab _)]
    simp
  · exact UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x 0 (UnitaryTraceFormula.ArchimedeanBlockInduction.same_zero hf hx hab 1)
  · rw [UnitaryTraceFormula.ArchimedeanBlockInduction.eH_eq_half_mul_lieD, UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x 0 (UnitaryTraceFormula.ArchimedeanBlockInduction.same_zero hf hx hab 1),
      UnitaryTraceFormula.ArchimedeanBlockInduction.lieD_eq_zero_of_const j _ f x 0 (UnitaryTraceFormula.ArchimedeanBlockInduction.same_zero hf hx hab _)]
    simp
theorem TwistedTraceFormula.S.blkBr : TwistedTraceFormula.S.BlockOperatorRestriction := by
  intro n l i H _
  refine ⟨fun j F x a b g => ?_, fun s j F x a b g => ?_⟩
  · exact UnitaryTraceFormula.ArchimedeanBlockInduction.lie_blk j F x _ _ (fun t => UnitaryTraceFormula.ArchimedeanBlockInduction.blockGLEmbedding_expG a b 1 t) g
  · rw [UnitaryTraceFormula.ArchimedeanBlockInduction.eH_eq_half_mul_lieD, UnitaryTraceFormula.ArchimedeanBlockInduction.eH_eq_half_mul_lieD, UnitaryTraceFormula.ArchimedeanBlockInduction.lie_blk j F x _ _ (fun t => UnitaryTraceFormula.ArchimedeanBlockInduction.blockGLEmbedding_expG a b 1 t) g,
      UnitaryTraceFormula.ArchimedeanBlockInduction.lie_blk j F x _ _ (fun t => UnitaryTraceFormula.ArchimedeanBlockInduction.blockGLEmbedding_expG a b Complex.I t) g]
theorem TwistedTraceFormula.S.indLev : TwistedTraceFormula.S.IndLev := by
  intro K _ n l ρ z R Φ hΦ
  refine ⟨fun w u x hu => ?_, fun w u x hu => ?_, fun w i x ℓ hx => ?_, fun w i x ℓ hx => ?_⟩
  · have := UnitaryTraceFormula.ArchimedeanBlockInduction.inParabolicWithLeviPart_realPlace (K := K) l w (g := fun _ => 1) (UnitaryTraceFormula.ArchimedeanBlockInduction.unipotentRadical_inQ l hu)
    exact UnitaryTraceFormula.ArchimedeanBlockInduction.inv_Q hΦ (by simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using this) x
  · have := UnitaryTraceFormula.ArchimedeanBlockInduction.inParabolicWithLeviPart_complexPlace (K := K) l w (g := fun _ => 1) (UnitaryTraceFormula.ArchimedeanBlockInduction.unipotentRadical_inQ l hu)
    exact UnitaryTraceFormula.ArchimedeanBlockInduction.inv_Q hΦ (by simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using this) x
  · exact UnitaryTraceFormula.ArchimedeanBlockInduction.indR hΦ w i x ℓ hx
  · exact UnitaryTraceFormula.ArchimedeanBlockInduction.indC hΦ w i x ℓ hx
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanLocalInduction
open LeviLieAction UnitaryTraceFormula.ArchimedeanBlockInduction
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {V : Finset (Pl K)}
  {c : Pl K → ℕ → ℂ} {d : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} {lam : (K →+* ℂ) → Multiset ℂ}
theorem exists_commuting_mul_realPlace (w : AutomorphicRepresentationsGL.RP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ o k, x = o * AutomorphicRepresentationsGL.jR w k ∧ ∀ g, o * AutomorphicRepresentationsGL.jR w g = AutomorphicRepresentationsGL.jR w g * o :=
  ⟨x * AutomorphicRepresentationsGL.jR w (x.1.1 w)⁻¹, x.1.1 w, by rw [mul_assoc, ← map_mul]; simp, fun g => by
    rw [x_R]; simp [realPlace_embedding_apply_same]⟩
theorem exists_commuting_mul_complexPlace (w : AutomorphicRepresentationsGL.CP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ o k, x = o * AutomorphicRepresentationsGL.jC w k ∧ ∀ g, o * AutomorphicRepresentationsGL.jC w g = AutomorphicRepresentationsGL.jC w g * o :=
  ⟨x * AutomorphicRepresentationsGL.jC w (x.1.2 w)⁻¹, x.1.2 w, by rw [mul_assoc, ← map_mul]; simp, fun g => by
    rw [x_C]; simp [complexPlace_embedding_apply_same]⟩
theorem evR {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hE : ∀ τ, HasGelfandEigenvalues F τ (lam τ)) (w : AutomorphicRepresentationsGL.RP K) (m) :
    ∃ c : ℂ, gelfandInvariantTrace (eR (AutomorphicRepresentationsGL.jR w)) m F = c • F := by
  have hm : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding w.1
  have hr : (InfinitePlace.mk w.1.embedding).IsReal := by rw [hm]; exact w.2
  have H := hE w.1.embedding
  rw [HasGelfandEigenvalues, dif_pos hr] at H
  obtain ⟨-, -, -, -, -, -, c, -, hc⟩ := H m
  have ew : (⟨InfinitePlace.mk w.1.embedding, hr⟩ : AutomorphicRepresentationsGL.RP K) = w := Subtype.ext hm
  rw [ew] at hc
  exact ⟨c, hc⟩
theorem evC {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hE : ∀ τ, HasGelfandEigenvalues F τ (lam τ)) (w : AutomorphicRepresentationsGL.CP K) (s : ℂ)
    (hs : s = Complex.I ∨ s = -Complex.I) (m) : ∃ c : ℂ, gelfandInvariantTrace (eH s (AutomorphicRepresentationsGL.jC w)) m F = c • F := by
  set τ1 := w.1.embedding
  set τ2 := ComplexEmbedding.conjugate τ1
  have hm : InfinitePlace.mk τ1 = w.1 := InfinitePlace.mk_embedding w.1
  have hm2 : InfinitePlace.mk τ2 = w.1 := (InfinitePlace.mk_conjugate_eq τ1).trans hm
  have n1 : ¬ (InfinitePlace.mk τ1).IsReal := by rw [hm]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have n2 : ¬ (InfinitePlace.mk τ2).IsReal := by rw [hm2]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e1 : τ1 = (InfinitePlace.mk τ1).embedding := by rw [hm]
  have e2 : ¬ τ2 = (InfinitePlace.mk τ2).embedding := by
    rw [hm2]; intro h
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 h)
  have H1 := hE τ1
  have H2 := hE τ2
  rw [HasGelfandEigenvalues, dif_neg n1] at H1
  rw [HasGelfandEigenvalues, dif_neg n2] at H2
  obtain ⟨-, -, -, -, -, c1, -, h1⟩ := H1 m
  obtain ⟨-, -, -, -, -, c2, -, h2⟩ := H2 m
  rw [if_pos e1] at h1
  rw [if_neg e2] at h2
  have ew1 : ∀ p, (⟨InfinitePlace.mk τ1, p⟩ : AutomorphicRepresentationsGL.CP K) = w := fun p => Subtype.ext hm
  have ew2 : ∀ p, (⟨InfinitePlace.mk τ2, p⟩ : AutomorphicRepresentationsGL.CP K) = w := fun p => Subtype.ext hm2
  rw [ew1] at h1
  rw [ew2] at h2
  rcases hs with rfl | rfl
  exacts [⟨c2, h2⟩, ⟨c1, h1⟩]
open Classical in
theorem exists_kil_aT_single (eqv : ∀ y p a, UnitaryConverseTheorem.HasLeviComponent₂ l y p → Φ (p * a) = R.B.ρ y (Φ a)) (h : Trans J V lam c Φ)
    (i : (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K) × Fin l.β.r) :
    ∃ L, ∀ (ℓ : R.B.E →L[ℂ] ℂ) x, KilledByDifferences₂ L fun t => ℓ (Φ (aT l (Pi.single i t) * x)) := by
  have inv : ∀ p, UnitaryConverseTheorem.HasLeviComponent₂ l 1 p → ∀ x, Φ (p * x) = Φ x := fun p hp x => by rw [eqv _ _ _ hp, map_one]; rfl
  obtain ⟨w | w, i⟩ := i
  · let φ : (R.B.E →L[ℂ] ℂ) →ₗ[ℂ] SmoothAlongSubmodule (AutomorphicRepresentationsGL.jR (ι := Fin n) w) :=
      { toFun := fun ℓ => ⟨fun a => ℓ (Φ a), fun a => h.smR w a ℓ⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    obtain ⟨L, hL⟩ := locR (β := l.β) raiseVan φ (fun ℓ u hu x => congrArg ℓ (inv _ (by
        simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using
          inParabolicWithLeviPart_realPlace (K := K) l w (g := fun _ => 1) (unipotentRadical_inQ l hu)) x))
      (fun m ℓ => evR (fun τ => h.arch τ ℓ) w m) (fun a => if l.β.blk a = i then 1 else 0)
      (fun a b e => by rw [e]) (exists_commuting_mul_realPlace w)
    refine ⟨L, fun ℓ x => ?_⟩
    convert hL ℓ x using 2 with t
    show ℓ _ = ℓ _
    congr 3
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) rfl
    · by_cases e : w' = w
      · subst e; rw [realPlace_embedding_apply_same]; show dG ℝ _ = _; congr 1; funext a; simp [Pi.single_apply]
      · rw [realPlace_embedding_apply_ne _ _ e, ← dG_zero_eq_one₂]; show dG ℝ _ = _; congr 1; funext a; simp [Pi.single_apply, e]
    · rw [realPlace_embedding_complex_part, Pi.one_apply, ← dG_zero_eq_one₂]; rfl
  · let φ : (R.B.E →L[ℂ] ℂ) →ₗ[ℂ] SmoothAlongSubmodule (AutomorphicRepresentationsGL.jC (ι := Fin n) w) :=
      { toFun := fun ℓ => ⟨fun a => ℓ (Φ a), fun a => h.smC w a ℓ⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    obtain ⟨L, hL⟩ := exists_killedByDifferences_diagonal_complex (β := l.β) raiseVan φ (fun ℓ u hu x => congrArg ℓ (inv _ (by
        simpa only [UnitaryConverseTheorem.B.InParabolicWithLeviPart, UnitaryConverseTheorem.HasLeviComponent₂, Pi.one_apply, map_one, OneMemClass.coe_one] using
          inParabolicWithLeviPart_complexPlace (K := K) l w (g := fun _ => 1) (unipotentRadical_inQ l hu)) x))
      (fun s hs m ℓ => evC (fun τ => h.arch τ ℓ) w s hs m) (fun a => if l.β.blk a = i then 1 else 0)
      (fun a b e => by rw [e]) (exists_commuting_mul_complexPlace w)
    refine ⟨L, fun ℓ x => ?_⟩
    convert hL ℓ x using 2 with t
    show ℓ _ = ℓ _
    congr 3
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) rfl
    · rw [complexPlace_embedding_real_part, Pi.one_apply, ← dG_zero_eq_one₂]; rfl
    · by_cases e : w' = w
      · subst e; rw [complexPlace_embedding_apply_same]; show dG ℂ _ = _; congr 1; funext a; simp [Pi.single_apply]
      · rw [complexPlace_embedding_apply_ne _ _ e, ← dG_zero_eq_one₂]; show dG ℂ _ = _; congr 1; funext a; simp [Pi.single_apply, e]
theorem eq_of_isArchimedeanSplitCentral {t : Fin l.β.r → ℝ} {p : AutomorphicRepresentationsGL.GA K (Fin n)} (h : IsArchimedeanSplitCentral l t p) : p = aT l fun i => t i.2 := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) h.2.2
  · ext a b; rw [h.1 w a b]; show _ = (dG ℝ _).val a b
    rw [dG_val_eq_diagonal_exp, diagonal_apply, Real.exp_eq_exp_ℝ]; rfl
  · ext a b; rw [h.2.1 w a b]; show _ = (dG ℂ _).val a b
    rw [dG_val_eq_diagonal_exp, diagonal_apply, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]; rfl
end TwistedTraceFormula.S.ArchimedeanLocalInduction
namespace TwistedTraceFormula.S
open ArchimedeanLocalInduction in
theorem expZ : InducedExponentsExist := by
  classical
  intro K _ n J V lam c d l ρ R Φ₀ hn hc hne eqv hT
  have g0 : Gd J V c d R Φ₀ Φ₀ := ⟨hc, eqv, hT.1.jinv, hT.1.hk, hT.1.finiteDimensionalCompactTranslates, hT.1.smR, hT.1.smC, hT.2,
    fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  obtain ⟨Ψ, h1, h2, κ, h3⟩ := torus (aT (K := K) l) aT_add (RegularFunctionSubmodule g0)
    (fun s Φ h => Gd.left h _ rfl (aT_conj s)) (fun i Φ h => by convert exists_kil_aT_single (Gd.eqv h) (Gd.trans h hT).1 i) Φ₀ g0
    (fun e => by obtain ⟨a, ha⟩ := hne; exact ha (congrFun e a))
  refine ⟨fun i => (∑ w, κ (w, i)) / ((Module.finrank ℚ K : ℂ) * l.m i) - halfModulusExponent₃ l i, Ψ,
    ⟨Gd.cont h1, Function.ne_iff.1 h2, Gd.eqv h1, fun t p a hp => ?_⟩, Gd.trans h1 hT⟩
  rw [eq_of_isArchimedeanSplitCentral hp, h3, eA, Fintype.sum_prod_type_right]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_add_cancel, mul_div_cancel₀ _ (mul_ne_zero UnitaryTraceFormula.ArchimedeanBlockInduction.d_ne (UnitaryTraceFormula.ArchimedeanBlockInduction.m_ne l i)), Finset.sum_mul]
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open scoped ContDiff
open TwistedTraceFormula.S (BlockDiagonalMatrices₃ blkEq blockGLEmbedding bI halfModulusExponent₃ IsInducedRepresentationElement)
open AutomorphicRepresentationsGL (jR jC)
open UnitaryTraceFormula.ArchimedeanBlockInduction (x_R x_C lev_R lev_C conj_blk bI_mul kap_eq blockGLEmbedding_val)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteSmoothVectors
theorem rep_mul_apply₂ {H : Type} [Group H] [TopologicalSpace H] (B : SymplecticTransfer.URep H) (a b : H) (v : B.E) :
    B.ρ (a * b) v = B.ρ a (B.ρ b v) := by
  rw [map_mul]; rfl
theorem fin2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ℓ : E →L[ℂ] ℂ) (a b : ℂ) (u : E ≃ₗᵢ[ℂ] E)
    (v : E) : ℓ ((a * b) • u v) = b * (a • ℓ.comp u.toContinuousLinearEquiv.toContinuousLinearMap) v := by
  simp; ring
theorem fin3 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ℓ : E →L[ℂ] ℂ) (a b : ℂ) (h : a * b = 1)
    (v : E) : a * ℓ (b • v) = ℓ v := by
  rw [map_smul, smul_eq_mul, ← mul_assoc, h, one_mul]
theorem blk_ent {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (a b : Fin n) :
    ∃ F : (Fin (l.m i) → Fin (l.m i) → 𝕜) → 𝕜, ContDiffOn ℝ ∞ F (AutomorphicRepresentationsGL.Loc.InvertibleMatrixSet 𝕜 _) ∧
      ∀ g : GL (Fin (l.m i)) 𝕜, (blockGLEmbedding l i g).val a b = F (AutomorphicRepresentationsGL.Loc.ent g) := by
  obtain ⟨p, rfl⟩ := (blkEq l i).surjective a
  obtain ⟨q, rfl⟩ := (blkEq l i).surjective b
  rcases p with p | p <;> rcases q with q | q
  · refine ⟨fun x => x (l.e i p) (l.e i q), by fun_prop, fun g => ?_⟩
    rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₁₁, UnitaryConverseTheorem.B.r_val]; rfl
  · exact ⟨fun _ => 0, contDiffOn_const, fun g => by rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₁₂]; rfl⟩
  · exact ⟨fun _ => 0, contDiffOn_const, fun g => by rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₂₁]; rfl⟩
  · exact ⟨fun _ => (1 : Matrix _ _ 𝕜) p q, contDiffOn_const, fun g => by rw [blockGLEmbedding_val, kap_eq, fromBlocks_apply₂₂]⟩
theorem detPower_neg_mul_real {m : ℕ} (s : ℂ) (g : GL (Fin m) ℝ) :
    AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (-s) g * ((|g.val.det| : ℝ) : ℂ) ^ s = 1 := by
  have e : AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow s g = ((|g.val.det| : ℝ) : ℂ) ^ s := by simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow, AutomorphicRepresentationsGL.BadulescuRenardClassification.nu]
  rw [← e]; exact AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow_neg_mul s g
theorem detPower_neg_mul_complex {m : ℕ} (s : ℂ) (g : GL (Fin m) ℂ) :
    AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (-s) g * ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * s) = 1 := by
  have hp : 0 < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
  have e : AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow s g = ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * s) := by
    rw [show AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow s g = ((AutomorphicRepresentationsGL.BadulescuRenardClassification.nu g : ℝ) : ℂ) ^ s from rfl, AutomorphicRepresentationsGL.BadulescuRenardClassification.ofReal_cpow_eq_exp_log (AutomorphicRepresentationsGL.BadulescuRenardClassification.nu_pos g), AutomorphicRepresentationsGL.BadulescuRenardClassification.ofReal_cpow_eq_exp_log hp, AutomorphicRepresentationsGL.BadulescuRenardClassification.nu,
      Real.log_pow, Complex.finrank_real_complex]
    congr 1; push_cast; ring
  rw [← e]; exact AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow_neg_mul s g
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem a_R (y : AutomorphicRepresentationsGL.GA K (Fin n)) (w : AutomorphicRepresentationsGL.RP K) (k : GL (Fin n) ℝ) :
    y * jR w (y.1.1 w)⁻¹ * jR w (k * y.1.1 w) = jR w k * y := by
  rw [mul_assoc, ← map_mul, x_R y w]; congr 2; group
theorem a_C (y : AutomorphicRepresentationsGL.GA K (Fin n)) (w : AutomorphicRepresentationsGL.CP K) (k : GL (Fin n) ℂ) :
    y * jC w (y.1.2 w)⁻¹ * jC w (k * y.1.2 w) = jC w k * y := by
  rw [mul_assoc, ← map_mul, x_C y w]; congr 2; group
section
variable {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ}
  {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E}
theorem vR (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ)
    (hx : x.1.1 w ∈ BlockDiagonalMatrices₃ (𝕜 := ℝ) l.β) : ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (y : AutomorphicRepresentationsGL.GA K (Fin n)), ∀ g,
      ℓ (Φ (x * jR w (blockGLEmbedding l i g))) = ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) * ℓ' (R.B.ρ (bI l i (jR w g)) (Φ y)) := by
  obtain ⟨h₀, hh⟩ := conj_blk (l := l) (i := i) hx
  refine ⟨(((|h₀.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i)) •
    ℓ.comp (R.B.ρ (bI l i (jR w h₀))).toContinuousLinearEquiv.toContinuousLinearMap, jR w (blockGLEmbedding l i h₀⁻¹) * x, fun g => ?_⟩
  have key : x * jR w (blockGLEmbedding l i g) = jR w (blockGLEmbedding l i (h₀ * g)) * (jR w (blockGLEmbedding l i h₀⁻¹) * x) := by
    rw [x_R x w, hh]; simp only [map_mul, mul_assoc]
  have e1 : bI l i (jR w (h₀ * g) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) = bI l i (jR w h₀) * bI l i (jR w g) := by
    rw [MonoidHom.map_mul, bI_mul]
  have e3 : ∀ v, R.B.ρ (bI l i (jR w (h₀ * g))) v = R.B.ρ (bI l i (jR w h₀)) (R.B.ρ (bI l i (jR w g)) v) := fun v =>
    (congrArg (fun q => R.B.ρ q v) e1).trans (rep_mul_apply₂ R.B _ _ _)
  have e4 : ((|(h₀ * g).val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) =
      ((|h₀.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) * ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  exact (congrArg ℓ ((congrArg Φ key).trans ((lev_R hΦ w i (h₀ * g) _).trans (congrArg₂ (· • ·) e4 (e3 _))))).trans
    (fin2 ℓ _ _ _ _)
theorem vC (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ)
    (hx : x.1.2 w ∈ BlockDiagonalMatrices₃ (𝕜 := ℂ) l.β) : ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (y : AutomorphicRepresentationsGL.GA K (Fin n)), ∀ g,
      ℓ (Φ (x * jC w (blockGLEmbedding l i g))) = ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) * ℓ' (R.B.ρ (bI l i (jC w g)) (Φ y)) := by
  obtain ⟨h₀, hh⟩ := conj_blk (l := l) (i := i) hx
  refine ⟨(((‖h₀.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i))) •
    ℓ.comp (R.B.ρ (bI l i (jC w h₀))).toContinuousLinearEquiv.toContinuousLinearMap, jC w (blockGLEmbedding l i h₀⁻¹) * x, fun g => ?_⟩
  have key : x * jC w (blockGLEmbedding l i g) = jC w (blockGLEmbedding l i (h₀ * g)) * (jC w (blockGLEmbedding l i h₀⁻¹) * x) := by
    rw [x_C x w, hh]; simp only [map_mul, mul_assoc]
  have e1 : bI l i (jC w (h₀ * g) : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) = bI l i (jC w h₀) * bI l i (jC w g) := by
    rw [MonoidHom.map_mul, bI_mul]
  have e3 : ∀ v, R.B.ρ (bI l i (jC w (h₀ * g))) v = R.B.ρ (bI l i (jC w h₀)) (R.B.ρ (bI l i (jC w g)) v) := fun v =>
    (congrArg (fun q => R.B.ρ q v) e1).trans (rep_mul_apply₂ R.B _ _ _)
  have e4 : ((‖(h₀ * g).val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) =
      ((‖h₀.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) * ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  exact (congrArg ℓ ((congrArg Φ key).trans ((lev_C hΦ w i (h₀ * g) _).trans (congrArg₂ (· • ·) e4 (e3 _))))).trans
    (fin2 ℓ _ _ _ _)
theorem smR (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.RP K) (ℓ : R.B.E →L[ℂ] ℂ)
    (hs : ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * jR w g))) (i : Fin l.β.r)
    (y : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℝ => ℓ (R.B.ρ (bI l i (jR w g)) (Φ y)) := by
  have h1 := AutomorphicRepresentationsGL.BadulescuRenardClassification.smoothG_comp_mul_right (hs (y * jR w (y.1.1 w)⁻¹)) (θ := blockGLEmbedding l i) (y.1.1 w) (blk_ent l i)
  have h2 := AutomorphicRepresentationsGL.Loc.smoothG_mul (AutomorphicRepresentationsGL.BadulescuRenardClassification.smoothG_nuCpow (𝕜 := ℝ) (n := l.m i) (-(z i + halfModulusExponent₃ l i))) h1
  have e : (⇑(AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (𝕜 := ℝ) (n := l.m i) (-(z i + halfModulusExponent₃ l i))) * fun g => ℓ (Φ (y * jR w (y.1.1 w)⁻¹ * jR w (blockGLEmbedding l i g * y.1.1 w)))) =
      fun g => ℓ (R.B.ρ (bI l i (jR w g)) (Φ y)) := funext fun g =>
    (congrArg (fun q => AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (-(z i + halfModulusExponent₃ l i)) g * ℓ q) ((congrArg Φ (a_R y w _)).trans (lev_R hΦ w i g y))).trans
      (fin3 ℓ _ _ (detPower_neg_mul_real _ g) _)
  exact (congrArg AutomorphicRepresentationsGL.SmoothG e).mp h2
theorem smC (hΦ : IsInducedRepresentationElement l z R Φ) (w : AutomorphicRepresentationsGL.CP K) (ℓ : R.B.E →L[ℂ] ℂ)
    (hs : ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * jC w g))) (i : Fin l.β.r)
    (y : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℂ => ℓ (R.B.ρ (bI l i (jC w g)) (Φ y)) := by
  have h1 := AutomorphicRepresentationsGL.BadulescuRenardClassification.smoothG_comp_mul_right (hs (y * jC w (y.1.2 w)⁻¹)) (θ := blockGLEmbedding l i) (y.1.2 w) (blk_ent l i)
  have h2 := AutomorphicRepresentationsGL.Loc.smoothG_mul (AutomorphicRepresentationsGL.BadulescuRenardClassification.smoothG_nuCpow (𝕜 := ℂ) (n := l.m i) (-(z i + halfModulusExponent₃ l i))) h1
  have e : (⇑(AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (𝕜 := ℂ) (n := l.m i) (-(z i + halfModulusExponent₃ l i))) * fun g => ℓ (Φ (y * jC w (y.1.2 w)⁻¹ * jC w (blockGLEmbedding l i g * y.1.2 w)))) =
      fun g => ℓ (R.B.ρ (bI l i (jC w g)) (Φ y)) := funext fun g =>
    (congrArg (fun q => AutomorphicRepresentationsGL.BadulescuRenardClassification.nuCpow (-(z i + halfModulusExponent₃ l i)) g * ℓ q) ((congrArg Φ (a_C y w _)).trans (lev_C hΦ w i g y))).trans
      (fin3 ℓ _ _ (detPower_neg_mul_complex _ g) _)
  exact (congrArg AutomorphicRepresentationsGL.SmoothG e).mp h2
end
end UnitaryTraceFormula.FiniteSmoothVectors
theorem TwistedTraceFormula.S.indLevV : TwistedTraceFormula.S.IndLevV := fun _ _ _ _ _ _ _ _ hΦ =>
  ⟨fun w i x ℓ hx => UnitaryTraceFormula.FiniteSmoothVectors.vR hΦ w i x ℓ hx, fun w i x ℓ hx => UnitaryTraceFormula.FiniteSmoothVectors.vC hΦ w i x ℓ hx⟩
theorem TwistedTraceFormula.S.indSm : TwistedTraceFormula.S.InducedSmooth := fun _ _ _ _ _ _ _ _ hΦ hR hC i y =>
  ⟨fun w ℓ => UnitaryTraceFormula.FiniteSmoothVectors.smR hΦ w ℓ (fun a => hR w a ℓ) i y, fun w ℓ => UnitaryTraceFormula.FiniteSmoothVectors.smC hΦ w ℓ (fun a => hC w a ℓ) i y⟩
end
end
section
open Finset Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.BlockDiagonalMatrices
open TwistedTraceFormula.S
theorem offdiag {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (c : GL (Fin n) 𝕜) (h : ∀ g, c * g = g * c) {a b : Fin n}
    (hab : a ≠ b) : c.val a b = 0 := by
  classical
  let v : Fin n → 𝕜 := fun x => if x = b then 2 else 1
  have hv : (diagonal v).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    intro x _
    by_cases e : x = b <;> simp [v, e]
  have h1 := congrArg (fun y : GL (Fin n) 𝕜 => y.val a b) (h (Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal v) hv))
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, mul_diagonal, diagonal_mul] at h1
  simp only [v, hab, if_true, if_false, one_mul] at h1
  linear_combination h1
theorem bd_mul {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (β : SymplecticTransfer.Blocks n) (c m : GL (Fin n) 𝕜)
    (h : ∀ g, c * g = g * c) (hm : m ∈ BlockDiagonalMatrices₃ β) : c * m ∈ BlockDiagonalMatrices₃ β := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases e : a = d
  · subst e; rw [hm a b hab, mul_zero]
  · rw [offdiag c h e, zero_mul]
theorem pw_shifted_block_apply {n m : ℕ} {H G : Type} [Group H] [Group G] (Op : Fin n → Fin n → (H → ℂ) → (H → ℂ))
    (Op' : Fin m → Fin m → (G → ℂ) → (G → ℂ)) {κ : Type} [LinearOrder κ] (blk : Fin n → κ) (i : κ) (N : ℂ)
    (X : Fin m → Fin n) (hX : Function.Injective X) (hb : ∀ c, blk c = i → c ∈ Set.range X)
    (hbX : ∀ a, blk (X a) = i) (ι : G → H)
    (hbr : ∀ a b (F : H → ℂ) g, Op (X a) (X b) F (ι g) = Op' a b (fun g' => F (ι g')) g) (F : H → ℂ) (t : ℕ) :
    ∀ a b g, pw (EbO Op blk i N) t (X a) (X b) F (ι g) = pw (shO Op' N) t a b (fun g' => F (ι g')) g := by
  induction t with
  | zero =>
    intro a b g
    simp only [pw, hX.eq_iff]
    split_ifs <;> rfl
  | succ t ih =>
    intro a b g
    have ih' : ∀ c, (fun g' => pw (EbO Op blk i N) t (X c) (X b) F (ι g')) =
        pw (shO Op' N) t c b (fun g' => F (ι g')) := fun c => funext fun g' => ih c b g'
    simp only [pw, Finset.sum_apply]
    symm
    refine Fintype.sum_of_injective X hX _ _ (fun c hc => ?_) (fun c => ?_)
    · have : blk c ≠ i := fun e => hc (hb c e)
      simp [EbO, this]
    · simp only [EbO, hbX, and_self, if_true, shO, Pi.add_apply, hbr, ih', hX.eq_iff]
      split_ifs with e
      · subst e
        simp only [Pi.smul_apply, ih a b g]
      · rfl
theorem sum_blk {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (f : Fin n → ℂ) :
    ∑ a ∈ univ.filter (fun a => l.β.blk a = i), f a = ∑ a, f (blockIndexEmbedding l i a) := by
  have : univ.filter (fun a => l.β.blk a = i) = univ.image (blockIndexEmbedding l i) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨l.e i ⟨a, h⟩, by simp [blockIndexEmbedding]⟩
    · rintro ⟨a', rfl⟩
      exact UnitaryTraceFormula.ArchimedeanBlockInduction.blk_blockIndexEmbedding a'
  rw [this, Finset.sum_image fun a _ b _ e => UnitaryTraceFormula.ArchimedeanBlockInduction.blockIndexEmbedding_injective e]
theorem blk_range {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (c : Fin n) (h : l.β.blk c = i) :
    c ∈ Set.range (blockIndexEmbedding l i) := ⟨l.e i ⟨c, h⟩, by simp [blockIndexEmbedding]⟩
end UnitaryTraceFormula.BlockDiagonalMatrices
end
end
section
open Finset
noncomputable section
theorem TwistedTraceFormula.S.parabolicEigenvalueBlock_holds : TwistedTraceFormula.S.ParabolicEigenvalueBlockStatement := by
  intro K _ n β
  refine ⟨?_, ?_⟩
  · rintro w x ⟨o, m, hm, rfl, ho⟩
    have hc : ∀ g, o.1.1 w * g = g * o.1.1 w := fun g => by
      have := congrArg (fun y : AutomorphicRepresentationsGL.GA K (Fin n) => y.1.1 w) (ho g)
      simpa [AutomorphicRepresentationsGL.jR] using this
    have e : (o * AutomorphicRepresentationsGL.jR w m).1.1 w = o.1.1 w * m := by simp [AutomorphicRepresentationsGL.jR]
    rw [e]
    exact UnitaryTraceFormula.BlockDiagonalMatrices.bd_mul β _ m hc hm
  · rintro w x ⟨o, m, hm, rfl, ho⟩
    have hc : ∀ g, o.1.2 w * g = g * o.1.2 w := fun g => by
      have := congrArg (fun y : AutomorphicRepresentationsGL.GA K (Fin n) => y.1.2 w) (ho g)
      simpa [AutomorphicRepresentationsGL.jC] using this
    have e : (o * AutomorphicRepresentationsGL.jC w m).1.2 w = o.1.2 w * m := by simp [AutomorphicRepresentationsGL.jC]
    rw [e]
    exact UnitaryTraceFormula.BlockDiagonalMatrices.bd_mul β _ m hc hm
theorem TwistedTraceFormula.S.blkPw : TwistedTraceFormula.S.BlockMatrixPowerRestriction := by
  intro n l i H _ N t
  refine ⟨fun j F x g => ?_, fun s j F x g => ?_⟩
  · rw [UnitaryTraceFormula.BlockDiagonalMatrices.sum_blk]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact UnitaryTraceFormula.BlockDiagonalMatrices.pw_shifted_block_apply (eR j) (eR (MonoidHom.id _)) l.β.blk i N (TwistedTraceFormula.S.blockIndexEmbedding l i) UnitaryTraceFormula.ArchimedeanBlockInduction.blockIndexEmbedding_injective
      (UnitaryTraceFormula.BlockDiagonalMatrices.blk_range l i) UnitaryTraceFormula.ArchimedeanBlockInduction.blk_blockIndexEmbedding (fun g => x * j (TwistedTraceFormula.S.blockGLEmbedding l i g))
      (fun a b F g => (TwistedTraceFormula.S.blkBr n l i H).1 j F x a b g) F t a a g
  · rw [UnitaryTraceFormula.BlockDiagonalMatrices.sum_blk]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact UnitaryTraceFormula.BlockDiagonalMatrices.pw_shifted_block_apply (eH s j) (eH s (MonoidHom.id _)) l.β.blk i N (TwistedTraceFormula.S.blockIndexEmbedding l i) UnitaryTraceFormula.ArchimedeanBlockInduction.blockIndexEmbedding_injective
      (UnitaryTraceFormula.BlockDiagonalMatrices.blk_range l i) UnitaryTraceFormula.ArchimedeanBlockInduction.blk_blockIndexEmbedding (fun g => x * j (TwistedTraceFormula.S.blockGLEmbedding l i g))
      (fun a b F g => (TwistedTraceFormula.S.blkBr n l i H).2 s j F x a b g) F t a a g
end
end
