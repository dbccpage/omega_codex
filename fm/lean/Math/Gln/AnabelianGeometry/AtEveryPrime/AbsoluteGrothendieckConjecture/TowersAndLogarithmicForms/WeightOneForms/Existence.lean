import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Coordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Uniqueness

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime (hH : EtaExistsUnique p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F}
    {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {m0 : ℕ} {c0 : Fin R → ℂ_[p]} {a0 : Fin m0 → ℂ_[p]}
    {g0 : Fin m0 → T.KK} (h0 : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c0 P0 a0 g0) {w : X.F → ℂ_[p]} {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} (hP : ∀ i, IsHom p V fun v => P v i)
    (hw : ∀ v ∈ V, w v = form c (P v)) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g := by
  rw [show (fun j => w (b j)) = fun j => form c (P (b j)) from funext fun j => hw _ (hb.1 j)]
  exact logFormPullbackAt_matrix_iff hH (fun j => P (b j)) (fun v hv i => isHom_eq_sum_dualCoordinates_atEveryPrime hb _ (hP i) v hv.2) h0 c a g

theorem exists_lift_fixing_coordinate_and_forms_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {m : ℕ} (g : Fin m → T.KK)
    (U0 : Subgroup (padicAbsGaloisGroup p)) (hU0 : IsOpen (U0 : Set (padicAbsGaloisGroup p))) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E, omSAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = σ ∧ σ ∈ U0 ∧
      (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V ∧ T.act e T.x = T.x ∧ ∀ i, T.act e (g i) = g i := by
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

theorem logForm_coeff_mem_range_algebraMap_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {m : ℕ} {a : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g)
    (i : Fin m) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a i := by
  obtain ⟨hc, ha, U0, hU0, h0⟩ := hw
  obtain ⟨U, hU, h1⟩ := exists_lift_fixing_coordinate_and_forms_atEveryPrime T hV g U0 hU0
  refine exists_algebraMap_eq_of_fixed_by_open U hU _ fun σ hσ => ?_
  obtain ⟨e, rfl, h2, h3, h4, h5⟩ := h1 σ hσ
  have hκ : ∀ v ∈ V, (omKAtEveryPrime A e).symm v ∈ V := fun v hv => by
    rw [kernelConj_symm_apply_atEveryPrime]
    exact (h0 (e : ArithSemidirectProduct₂AtEveryPrime A).right⁻¹ (U0.inv_mem h2) _ (V.mul_mem (V.mul_mem (V.inv_mem h3) hv) h3)).1
  have H1 := om_logFormPullbackAt_E_atEveryPrime hE hN T e hκ H
  simp only [h4, h5] at H1
  have H2 := (logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime hH T hb H (w := w) (fun j => isHom_comp_kernelConj_symm_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) V V hκ _ (hb.2.1 j)) (fun v hv => by
    obtain ⟨k1, k2⟩ := h0 (e : ArithSemidirectProduct₂AtEveryPrime A).right h2 _ (hκ v hv)
    rw [form_chi_mul_smul, ← hb.2.2 w hc ha _ (hκ v hv), ← k2, ← additive_conj_eq₃_atEveryPrime V w ha _ _ h3 k1, ← kernelConj_apply_atEveryPrime,
      MulEquiv.apply_symm_apply]) _ _).1 H1
  exact congrFun (logFormPullbackAt_coeff_unique₅_atEveryPrime hP T hV hg H2 H) i

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
