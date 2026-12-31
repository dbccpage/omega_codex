import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugateTower

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem logFormPullbackAt_iff_dualCoordinates₃_atEveryPrime (hH : EtaExistsUnique p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F}
    {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {m0 : ℕ} {c0 : Fin R → ℂ_[p]} {a0 : Fin m0 → ℂ_[p]}
    {g0 : Fin m0 → T.KK} (h0 : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c0 P0 a0 g0) {w : X.F → ℂ_[p]} {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} (hP : ∀ i, IsHom p V fun v => P v i)
    (hw : ∀ v ∈ V, w v = form c (P v)) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g := by
  rw [show (fun j => w (b j)) = fun j => form c (P (b j)) from funext fun j => hw _ (hb.1 j)]
  exact logFormPullbackAt_matrix_iff hH (fun j => P (b j)) (fun v hv i => isHom_eq_sum_dualCoordinates_atEveryPrime hb _ (hP i) v hv.2) h0 c a g

theorem exists_open_lift_fixing_coord_and_forms_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {m : ℕ} (g : Fin m → T.KK)
    (U0 : Subgroup (padicAbsGaloisGroup p)) (hU0 : IsOpen (U0 : Set (padicAbsGaloisGroup p))) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E, omSAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) = σ ∧ σ ∈ U0 ∧
      (e : GroupCrossedProductAtEveryPrime A).left ∈ V ∧ T.act e T.x = T.x ∧ ∀ i, T.act e (g i) = g i := by
  choose N U hN hU hz using T.cont
  obtain ⟨U1, hU1, h1⟩ := T.img (V ⊓ N T.x ⊓ ⨅ i, N (g i)) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hV.inter (hN _)).inter (isOpen_iInter_of_finite fun i => hN _))
  refine ⟨U1 ⊓ U0 ⊓ U T.x ⊓ ⨅ i, U (g i), ?_, fun σ hσ => ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((hU1.inter hU0).inter (hU _)).inter (isOpen_iInter_of_finite fun i => hU _)
  · obtain ⟨e, he1, rfl⟩ := h1 σ hσ.1.1.1
    exact ⟨e, rfl, hσ.1.1.2, he1.1.1, hz _ e he1.1.2 hσ.1.2, fun i =>
      hz _ e (Subgroup.mem_iInf.1 he1.2 i) (Subgroup.mem_iInf.1 hσ.2 i)⟩

theorem logFormPullbackAt_coeff_algebraic₂_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) {m : ℕ} {a : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g)
    (i : Fin m) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a i := by
  obtain ⟨hc, ha, U0, hU0, h0⟩ := hw
  obtain ⟨Uc, hUc, -, hco⟩ := A.co_small V hV
  obtain ⟨U, hU, h1⟩ := exists_open_lift_fixing_coord_and_forms_atEveryPrime T hV g (U0 ⊓ Uc) (hU0.inter hUc)
  refine exists_algebraMap_eq_of_fixed_by_open U hU _ fun σ hσ => ?_
  obtain ⟨e, rfl, h2, h3, h4, h5⟩ := h1 σ hσ
  have hκ : ∀ v ∈ V, (omKAtEveryPrime A e).symm v ∈ V := fun v hv => by
    rw [kernelConjEquiv_symm_apply₃_atEveryPrime]
    have hh := hco (e : GroupCrossedProductAtEveryPrime A).right (e : GroupCrossedProductAtEveryPrime A).right⁻¹ h2.2 (Uc.inv_mem h2.2)
    exact (h0 (e : GroupCrossedProductAtEveryPrime A).right⁻¹ (U0.inv_mem h2.1) _ (V.mul_mem (V.mul_mem (V.inv_mem hh)
      (V.mul_mem (V.mul_mem (V.inv_mem h3) hv) h3)) hh)).1
  have H1 := om_logFormPullbackAt_E_atEveryPrime hE hN T e hκ H
  simp only [h4, h5] at H1
  have H2 := (logFormPullbackAt_iff_dualCoordinates₃_atEveryPrime hH T hb H (w := w) (fun j => isHom_comp_kernelConjEquiv_symm₂_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) V V hκ _ (hb.2.1 j)) (fun v hv => by
    obtain ⟨k1, k2⟩ := h0 (e : GroupCrossedProductAtEveryPrime A).right h2.1 _ (hκ v hv)
    rw [form_chi_mul_smul, ← hb.2.2 w hc ha _ (hκ v hv), ← k2, ← additive_conj_eq₃_atEveryPrime V w ha _ _ h3 k1, ← kernelConjEquiv_apply₃_atEveryPrime,
      MulEquiv.apply_symm_apply]) _ _).1 H1
  exact congrFun (logFormPullbackAt_coeff_unique₆_atEveryPrime hP T hV hg H2 H) i

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_form_residue_eq_character₂_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (hDe : HomomorphismFormsExist₂AtEveryPrime p) (T : PreAtEveryPrime A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logFormPullbackAt_coeff_algebraic₂_atEveryPrime hH hE hN hP T.toPre0AtEveryPrime hV hb hw hg' H
  rw [← funext hβ] at H
  refine ⟨∑ i, β i • g i, ?_, fun y O ν h1 h2 => ⟨neg_one_le_ordw_sum_smul y β g fun i => ho i y, ?_⟩⟩
  · have e : ((∑ i, β i • g i : T.M V) : T.KK) = ∑ i, β i • (g i : T.KK) := coe_sum_smul_intermediate (T.M V) β g
    rw [e]
    exact logFormPullbackAt_single_sum_smul H
  · have hν : ν ∈ V := ((h2.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).1
    have h3 : ∀ j, GaussFieldAbelConverse.zc p (P0 ν j) = ∑ i, a j i * algebraMap (Qb p) ℂ_[p] (placeResidue y (g i)) :=
      fun j => (hr j y O ν h1 h2).symm
    rw [resF_sum_smul, hb.2.2 w hw.1 hw.2.1 ν hν, form]
    simp only [map_sum, map_mul, hβ, h3, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_weightOneHoms_of_le₃_atEveryPrime {V V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) : w ∈ WeightOneHoms₄AtEveryPrime A V' := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨S, S', hS, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (V'.isClosed_of_isOpen hV').isCompact (hV'.preimage A.cont) (by
      rintro ⟨u, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupNhds_atEveryPrime A S hS (h1 rfl)
  exact ⟨hc.mono hle, fun v hv v' hv' => ha v (hle hv) v' (hle hv'), U ⊓ W, hU.inter hW, fun u hu v hv =>
    ⟨h3 (Set.mk_mem_prod (hW1 u hu.2) (h2 hv)), (h u hu.1 v (hle hv)).2⟩⟩

theorem add_mul_mem_weightOneHoms₃_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) (hw' : w' ∈ WeightOneHoms₄AtEveryPrime A V) (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₄AtEveryPrime A V := by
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

theorem differentialOfCharacter_of_homomorphismForms_atEveryPrime (hX : GaussPointExistence₃AtEveryPrime p) (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatementAtEveryPrime p)
    (hP : Pnt_Cut_atEveryPrime p) (hDe : HomomorphismFormsExist₂AtEveryPrime p) : DifferentialOfCharacterAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates₅_atEveryPrime hX X V hV
  have key : ∀ w ∈ WeightOneHoms₄AtEveryPrime A V, ∀ g, T.IsDifferentialFormOf₂ V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := exists_form_residue_eq_character₂_atEveryPrime hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates₃_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := exists_form_residue_eq_character₂_atEveryPrime hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsDifferentialFormOf₂ V w g → g = g0 := fun g hg => logFormPullbackAt_form_unique₂_atEveryPrime hP T.toPre0AtEveryPrime hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨mem_weightOneHoms_of_le₃_atEveryPrime hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨add_mul_mem_weightOneHoms₃_atEveryPrime hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates₃_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (add_mul_mem_weightOneHoms₃_atEveryPrime hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRelAtEveryPrime A e V V' w w' := fun v => hrel v (omKAtEveryPrime A e v) (conj_inl_eq_inl_kernelConjEquiv₃_atEveryPrime A e v).symm
      have hV' : ∀ v' ∈ V', (omKAtEveryPrime A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT_atEveryPrime hP T.toPre0AtEveryPrime _ Dx hDx (derivation_act_coord_ne_zero₂_atEveryPrime hP T.toPre0AtEveryPrime Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E_atEveryPrime hE hN T.toPre0AtEveryPrime e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨mem_weightOneHoms_of_conjugateCharacterRel₅_atEveryPrime A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_kernelConjEquiv_symm₂_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) V V' hV' _ (h1 i),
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

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM

end
