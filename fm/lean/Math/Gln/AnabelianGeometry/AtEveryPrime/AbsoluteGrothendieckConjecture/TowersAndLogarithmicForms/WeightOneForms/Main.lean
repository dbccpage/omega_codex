import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.CoordinateChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ExistenceWithResidues

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem weightOneHomomorphisms_restrict_atEveryPrime {V V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : w ∈ WeightOneHomomorphismsAtEveryPrime A V' := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨S, S', hS, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (V'.isClosed_of_isOpen hV').isCompact (hV'.preimage A.cont) (by
      rintro ⟨u, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupNhds_atEveryPrime A S hS (h1 rfl)
  exact ⟨hc.mono hle, fun v hv v' hv' => ha v (hle hv) v' (hle hv'), U ⊓ W, hU.inter hW, fun u hu v hv =>
    ⟨h3 (Set.mk_mem_prod (hW1 u hu.2) (h2 hv)), (h u hu.1 v (hle hv)).2⟩⟩

theorem weightOneHomomorphisms_add_smul_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) (hw' : w' ∈ WeightOneHomomorphismsAtEveryPrime A V) (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphismsAtEveryPrime A V := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨hc', ha', U', hU', h'⟩ := hw'
  refine ⟨hc.add (continuousOn_const.mul hc'), fun v hv v' hv' => by
      beta_reduce; rw [ha v hv v' hv', ha' v hv v' hv']; ring,
    U ⊓ U' ⊓ MulAction.stabilizer (padicAbsGaloisGroup p) s, (hU.inter hU').inter (stabilizer_isOpen_of_isIntegral s),
    fun u hu v hv => ⟨(h u hu.1.1 v hv).1, ?_⟩⟩
  have hs : (u : padicAbsGaloisGroup p) s = s := hu.2
  beta_reduce
  rw [(h u hu.1.1 v hv).2, (h' u hu.1.2 v hv).2, absGalois_smul_add, absGalois_smul_mul, ← algebraMap_galois_apply_eq_smul, hs]
  ring

theorem differentialOfCharacter_of_inputs₂_atEveryPrime (hX : GenusZeroDataExistAtEveryPrime p) (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatementAtEveryPrime p)
    (hP : Pnt_Cut_atEveryPrime p) (hDe : DifferentialOfPadicHom₄AtEveryPrime p) : DifferentialOfCharacterAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates₄_atEveryPrime hX X V hV
  have key : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ g, T.IsFormOfHomomorphism V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := exists_form_simple_poles_residues_atEveryPrime hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := exists_form_simple_poles_residues_atEveryPrime hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsFormOfHomomorphism V w g → g = g0 := fun g hg => logFormPullbackAt_function_unique₄_atEveryPrime hP T.toPre0AtEveryPrime hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨weightOneHomomorphisms_restrict_atEveryPrime hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨weightOneHomomorphisms_add_smul_atEveryPrime hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (weightOneHomomorphisms_add_smul_atEveryPrime hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRelAtEveryPrime A e V V' w w' := fun v => hrel v (omKAtEveryPrime A e v) (conj_inl_eq_inl_kernelConj_atEveryPrime A e v).symm
      have hV' : ∀ v' ∈ V', (omKAtEveryPrime A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT_atEveryPrime hP T.toPre0AtEveryPrime _ Dx hDx (derivation_act_coordinate_ne_zero₄_atEveryPrime hP T.toPre0AtEveryPrime Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E_atEveryPrime hE hN T.toPre0AtEveryPrime e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨weightOne_of_conjugateCharacterRel_atEveryPrime A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_kernelConj_symm_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) V V' hV' _ (h1 i),
        fun v' hv' => ?_, H⟩
      rw [form_chi_mul_smul, ← h2 _ (hV' v' hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · have := (hG X A T.toPre0AtEveryPrime V hV).2.1
    have := isScalarTower_intermediate (k := Qb p) (T.M V)
    obtain ⟨D, hD⟩ := exists_derivation_extension_of_isSeparable (K := T.KK) (dx (Qb p) (T.M V))
    refine ⟨D, ?_, hD⟩
    have h1 := hD (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
    rw [extendsRatFuncDeriv_dx, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one, map_one,
      map_one, RatFunc.algebraMap_X] at h1
    exact h1

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
