import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Persistence.WeightZeroForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Persistence.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.DecompositionIndex


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem isHom_comp_conj_atEveryPrime {V : Subgroup X.F} (e : CrossedProductAtEveryPrime A) (he : ∀ v ∈ V, cjAtEveryPrime e v ∈ V) {l : X.F → ℤ_[p]} (hl : IsHom p V l) :
    IsHom p V fun v => l (cjAtEveryPrime e v) := by
  have hc : Continuous fun v => cjAtEveryPrime e v :=
    (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  refine ⟨hl.1.comp hc.continuousOn he, fun x hx y hy => ?_⟩
  rw [← hl.2 _ (he x hx) _ (he y hy)]
  congr 1
  simp [cjAtEveryPrime, mul_assoc]

theorem conj_conj_inv_apply_atEveryPrime (e : CrossedProductAtEveryPrime A) (v : X.F) : cjAtEveryPrime e (cjAtEveryPrime e⁻¹ v) = v := by
  rw [← crossed_conj_mul_atEveryPrime, mul_inv_cancel]
  simp [cjAtEveryPrime]
variable {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0}
  {q : (Φ.z 0).G.De → X.F}

theorem eta_section_equivariant_atEveryPrime (hI : InAtEveryPrime p) (hq : Φ.IsCrossedDecompositionLift T τ q) {V : Subgroup X.F} {h : ℕ} {b : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ i, IsHom p V fun v => π v i) (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (b i))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ V) (hG : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (γ : RingAut (Φ.C 0)) (e : T.E) (hγ : (Φ.z 0).G.IsIsometricAutomorphismOver γ (glAtEveryPrime (e : CrossedProductAtEveryPrime A))) (hτ : ∀ u, γ (τ u) = τ (T.act e u))
    (hV : ∀ v ∈ V, cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ v ∈ V) (φ : V → ℂ_[p]) (hφ : φ ∈ ContinuousPadicComplexHoms p V)
    (hw : ∀ v : V, glAtEveryPrime (e : CrossedProductAtEveryPrime A) • φ ⟨_, hV v v.2⟩ = φ v) (k : Φ.J 0) :
    γ (∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k) =
      (Φ.z 0).G.io (chi p (glAtEveryPrime (e : CrossedProductAtEveryPrime A))) * ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := by
  classical
  obtain ⟨⟨r, hr⟩, h2⟩ := hI.hyN _ _ h (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime (e : CrossedProductAtEveryPrime A)) 1 γ.toRingHom hγ.1 hγ.2.1 fun k => by
    simp [Matrix.one_apply, apply_ite, hγ.2.2]
  have h3 := fun s => (h2 r hr _ hG).2 s k
  have h4 : ∀ σ, Φ.Cov T τ σ (q σ) → q (r σ) = cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (q σ) := fun σ hσ => by
    have m1 : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (q σ)) ∈ T.E := by
      rw [inl_conj_eq_atEveryPrime]
      exact mul_mem (mul_mem (inv_mem e.2) hσ.1) (inv_mem (inv_mem e.2))
    have c1 : Φ.Cov T τ (r σ) (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (q σ)) := ⟨m1, fun u => γ.injective (by
      have e1 : e * ⟨_, m1⟩ = ⟨_, (hσ.1 : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (q σ) ∈ T.E)⟩ * e := Subtype.ext (by
        simp only [Subgroup.coe_mul, inl_conj_eq_atEveryPrime]
        group)
      refine (hr σ (τ u)).trans ?_
      change σ.1 (γ (τ u)) = _
      rw [hτ, hτ, hσ.2, tw_a_mem_atEveryPrime hσ.1, tw_a_mem_atEveryPrime (show _ ∈ T.D from m1), ← RingAut.mul_apply, ← RingAut.mul_apply,
        ← map_mul, ← map_mul, e1])⟩
    exact tw_cov_uniq_atEveryPrime Φ T τ (hq _ ⟨_, c1⟩) c1
  obtain ⟨S, s1, s2⟩ := hev
  have h5 := fun s => hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hG (fun σ => π (q (r σ)))
    (Matrix.of fun s s' => π (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (b s')) s) ⟨S, s1, fun σ hσ i => by
      rw [h4 σ (s2 σ hσ).1]
      exact isHom_eq_sum_basis_atEveryPrime hb (isHom_comp_conj_atEveryPrime _ hV (hπ i)) (s2 σ hσ).2⟩ s k
  have h6 : ∀ s, γ ((Φ.z 0).G.hy (fun σ => π (q σ)) s k) = (Φ.z 0).G.io (chi p (glAtEveryPrime (e : CrossedProductAtEveryPrime A))) *
      ∑ s', (Φ.z 0).G.zp (π (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k := fun s => by
    have := h3 s
    rw [h5 s] at this
    rw [show (∑ s', (Φ.z 0).G.zp (π (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k) = _ from rfl]
    refine Eq.trans ?_ this.symm
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, map_zero, mul_zero]) (by simp),
      Matrix.one_apply_eq, map_one, mul_one]
    rfl
  have h7 : ∀ s', φ (b s') = ∑ s, glAtEveryPrime (e : CrossedProductAtEveryPrime A) • φ (b s) * GaussFieldAbelConverse.zc p (π (cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ (b s')) s) := fun s' => by
    rw [← hw (b s'), hb φ hφ ⟨_, hV _ (b s').2⟩, padicAbsGalois_smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [padicAbsGalois_smul_mul₂, mul_comm]
    congr 1
    exact padicAbsGalois_smul_algebraMap _ _
  rw [map_sum]
  simp only [map_mul, h6, hγ.2.1]
  have h8 := fun s' => congrArg (Φ.z 0).G.io (h7 s')
  simp only [map_sum, map_mul] at h8
  rw [Finset.sum_congr rfl fun s' _ => congrArg (· * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k) (h8 s')]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    simp only [GF.zp, RingHom.comp_apply]
    ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Xx

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK}
  {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F}

def isConjEquivariant₅AtEveryPrime (V : Subgroup X.F) (φ : V → ℂ_[p]) (e : CrossedProductAtEveryPrime A) : Prop :=
  ∀ v ∈ V, ∃ h : cjAtEveryPrime e v ∈ V, ∀ hv : v ∈ V, φ ⟨_, h⟩ = glAtEveryPrime e • φ ⟨v, hv⟩

theorem isConjEquivariant_mul₄_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} {e e' : CrossedProductAtEveryPrime A} (h : isConjEquivariant₅AtEveryPrime V φ e) (h' : isConjEquivariant₅AtEveryPrime V φ e') :
    isConjEquivariant₅AtEveryPrime V φ (e * e') := fun v hv => by
  obtain ⟨a1, a2⟩ := h' v hv
  obtain ⟨a3, a4⟩ := h _ a1
  refine ⟨crossed_conj_mul_atEveryPrime e e' v ▸ a3, fun hv => ?_⟩
  rw [galoisPart_mul₂_atEveryPrime, padicAbsGalois_mul_smul₂, ← a2 hv, ← a4 a1]
  exact congrArg φ (Subtype.ext (crossed_conj_mul_atEveryPrime e e' v))

theorem isConjEquivariant_inv₄_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} {e : CrossedProductAtEveryPrime A} (h : isConjEquivariant₅AtEveryPrime V φ e) (hi : ∀ v ∈ V, cjAtEveryPrime e⁻¹ v ∈ V) :
    isConjEquivariant₅AtEveryPrime V φ e⁻¹ := fun v hv => by
  refine ⟨hi v hv, fun hv => ?_⟩
  obtain ⟨a1, a2⟩ := h _ (hi v hv)
  have : φ ⟨v, hv⟩ = glAtEveryPrime e • φ ⟨_, hi v hv⟩ := (congrArg φ (Subtype.ext (conj_conj_inv_apply_atEveryPrime e v).symm)).trans (a2 _)
  rw [this]
  exact (padicAbsGalois_inv_smul_smul _ _).symm

theorem sum_weightZero_mul_eta_eq_zero_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) (hT : Φ.IsGeneratedByEquivariantFamily T f) (hτ : Φ.CrossedMapsGeneratorsToChain a T f τ)
    (hq : Φ.IsCrossedDecompositionLift T τ q) (i : ℕ) {h : ℕ} {b : Fin h → Φ.V i} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ s, IsHom p (Φ.V i) fun v => π v s)
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p (Φ.V i), ∀ v : Φ.V i, ψ v = ∑ s, GaussFieldAbelConverse.zc p (π v s) * ψ (b s))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i) (hH : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (φ : Φ.V i → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.ρ (Φ.V i) 0) (k : Φ.J 0) :
    ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := by
  obtain ⟨H, hHo, hH0, hφc, hφe⟩ := hφ
  obtain ⟨U, hU, hUe⟩ := T.img (Φ.V i) (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M i)).1
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := X.hyp.1.1
    omega
  have hNL := levelMatricesCocycle_holds₅_atEveryPrime hI
  have hinv : ∀ e : T.E, ∀ v ∈ Φ.V i, cjAtEveryPrime (e : CrossedProductAtEveryPrime A)⁻¹ v ∈ Φ.V i := fun e v hv =>
    (Φ.N_eq i _ (inv_mem (hT.2.1 e.2)) v hv).1
  set c := ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k with hc
  refine inv_eq_zero.1 (hI.tw hp3 _ (Φ.z 0).G (H ⊓ U.comap (padicInertiaSubgroup p).subtype) c⁻¹ (Φ.M i).R
    (hHo.inter (hU.preimage continuous_subtype_val)) fun γ u hu => ?_)
  choose e he1 he2 using fun j => hUe (u j) (hu j).1.2
  have hEq : ∀ j, isConjEquivariant₅AtEveryPrime (Φ.V i) φ (e j : CrossedProductAtEveryPrime A) := fun j v hv => by
    have m1 := (Φ.N_eq i _ (hT.2.1 (e j).2) v hv).1
    have e1 : A.ρ1 (e j : CrossedProductAtEveryPrime A).right = X.ρ ⟨u j, hH0 (hu j).1.1⟩ := A.res _ _ (he2 j)
    have m2 : X.ρ ⟨u j, hH0 (hu j).1.1⟩ v ∈ Φ.V i := by
      have := mul_mem (mul_mem (inv_mem (he1 j)) m1) (he1 j)
      simpa [cjAtEveryPrime, mul_assoc, e1] using this
    refine ⟨m1, fun hv => ?_⟩
    have e2 := hφe ⟨u j, hH0 (hu j).1.1⟩ (hu j).1.1 ⟨v, hv⟩ m2
    rw [zpow_zero, Units.val_one, map_one, one_mul] at e2
    have e3 := homSpace_apply_conj_atEveryPrime hφc ⟨_, he1 j⟩ ⟨_, m2⟩
    rw [glAtEveryPrime, he2 j]
    exact ((congrArg φ (Subtype.ext (by simp [cjAtEveryPrime, e1]))).trans e3).trans e2
  let t : Fin ((Φ.M i).R + 1) → T.KK →+* Φ.C 0 := fun j =>
    ((γ j).toRingHom.comp τ).comp (T.act (e j)⁻¹).toRingHom
  have ht : ∀ j z, t j z = γ j (τ (T.act (e j)⁻¹ z)) := fun _ _ => rfl
  have hQ : ∀ j, Φ.IsEmbeddingOverAlgClosure (t j) := fun j s => by
    rw [ht, T.semi, hτ.1, (hu j).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans (congrArg _ ?_)
    rw [← he2 j]
    exact AlgEquiv.apply_symm_apply _ s
  have hf0 : ∀ (g : T.E) j, T.act g (f 0 j) = f 0 j := fun g j => τ.injective (by
    have := congrFun (hT.2.2.2.2.1 τ hτ.1 g 0) j
    rwa [show j = Φ.ι0 0 j from rfl, levelMatrix_action_base_index_atEveryPrime _ 0 (hT.2.1 g.2)] at this)
  have hι : ∀ m j, f m (Φ.ι0 m j) = f 0 j := fun m j => by
    induction m with
    | zero => rfl
    | succ m ih => exact (hT.2.2.1 m _).trans ih
  have hch : ∀ j, Φ.Chain a fun m l => t j (f m l) := fun j m => by
    refine ⟨?_, fun l => by simp only [hT.2.2.1 m l]⟩
    have h1 := (hyy X A hG Φ a m).2 _ (hτ.2.2 m).1
    have h2 := h1.1 1 (one_mem _) T.KK (f m) τ (t j) hτ.1 (fun _ => rfl) (hQ j) (by
      have := congrArg (γ j) h1.2.2.2.2.1
      rw [map_sum, map_zero] at this
      simpa only [map_mul, (hu j).2.2.2, hι, ht, hf0] using this)
    rwa [levelAction_one₃_atEveryPrime hNL] at h2
  have hcn := (hcnt X A hG Φ a).2.1 i _ (fun j m l => t j (f m l)) hch
  obtain ⟨j1, j2, v, hv, hvv, hne⟩ : ∃ j1 j2, ∃ v ∈ Φ.V i,
      (∀ m, (fun l => t j2 (f m l)) = Φ.nF m v fun l => t j1 (f m l)) ∧ j1 ≠ j2 := by
    by_contra hcon
    push Not at hcon
    exact absurd (hcn hcon) (by omega)
  obtain ⟨hD, hd⟩ := hT.2.2.2.2.2 v (scale_subgroup_le_zero_atEveryPrime _ i hv) (t j2) (t j1) (hQ j2) (hQ j1) fun m => (hvv m).symm
  let g : T.E := (e j2)⁻¹ * ⟨_, (hD : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v ∈ T.E)⟩ * e j1
  have hgl : glAtEveryPrime (g : CrossedProductAtEveryPrime A) = (u j2 : padicAbsGaloisGroup p)⁻¹ * u j1 := by
    rw [← he2 j1, ← he2 j2]
    simp [g, glAtEveryPrime]
  have hEg : isConjEquivariant₅AtEveryPrime (Φ.V i) φ (g : CrossedProductAtEveryPrime A) :=
    isConjEquivariant_mul₄_atEveryPrime (isConjEquivariant_mul₄_atEveryPrime (isConjEquivariant_inv₄_atEveryPrime (hEq j2) (hinv _)) fun w hw =>
      ⟨crossed_conj_inl_atEveryPrime (A := A) v w ▸ mul_mem (mul_mem hv hw) (inv_mem hv), fun hw =>
        ((congrArg φ (Subtype.ext (crossed_conj_inl_atEveryPrime v w))).trans (homSpace_apply_conj_atEveryPrime hφc ⟨v, hv⟩ ⟨w, hw⟩)).trans (padicAbsGalois_one_smul _).symm⟩) (hEq j1)
  have key := eta_section_equivariant_atEveryPrime hI hq hπ hb hev hH ((γ j2)⁻¹ * γ j1) g ⟨fun z => ?_, fun z => ?_, fun l => ?_⟩ (fun z => ?_)
    (hinv g) φ hφc (fun w => ?_) k
  · rw [← hc, hgl] at key
    have k2 := congrArg (γ j2) key
    rw [← RingAut.mul_apply, mul_inv_cancel_left, map_mul, (hu j2).2.2.1] at k2
    have k3 : chi p (u j1) = chi p (u j2) * chi p ((u j2 : padicAbsGaloisGroup p)⁻¹ * u j1) := by
      rw [← chi_mul_absGalois, mul_inv_cancel_left]
    have k4 : (u j2 : padicAbsGaloisGroup p) • chi p ((u j2 : padicAbsGaloisGroup p)⁻¹ * u j1) = _ := absGalois_smul_chi₂ _ _
    refine ⟨j1, j2, hne, ?_⟩
    rw [map_inv₀, map_inv₀, k2, k4, k3, map_mul, mul_inv, mul_assoc, mul_inv_cancel_left₀]
    exact (map_ne_zero _).2 (chi_absGalois_ne_zero _)
  · rw [RingAut.mul_apply, ← (hu j2).2.1, ← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply, (hu j1).2.1]
  · apply (γ j2).injective
    rw [← RingAut.mul_apply, mul_inv_cancel_left, (hu j1).2.2.1, (hu j2).2.2.1, hgl, ← padicAbsGalois_mul_smul₂, mul_inv_cancel_left]
  · apply (γ j2).injective
    rw [← RingAut.mul_apply, mul_inv_cancel_left, (hu j1).2.2.2, (hu j2).2.2.2]
  · apply (γ j2).injective
    have := hd (T.act (e j1) z)
    rw [ht, ht, tw_a_mem_atEveryPrime hD, ← RingAut.mul_apply (T.act _), ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at this
    rw [← RingAut.mul_apply, mul_inv_cancel_left, this]
    simp only [g, map_mul, RingAut.mul_apply]
  · obtain ⟨a1, a2⟩ := hEg _ (hinv g w w.2)
    exact (a2 _).symm.trans (congrArg φ (Subtype.ext (conj_conj_inv_apply_atEveryPrime _ _)))

theorem weightZeroFormsKillEta_of_hypotheses_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : Pp.CrossedWeightZeroFormsKillEtaAtEveryPrime p := by
  intro X A hG Φ a T f τ q hT hτ hq i ι _ μ l hl hmem k
  obtain ⟨h, b, π, hπ, hb⟩ := exists_basis_continuous_hom_expansion_atEveryPrime X (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M i)).1
  obtain ⟨W, h1, ⟨S, h2, h3⟩, -, -, h4⟩ := (hqw X A hG Φ a T f τ hT hτ).2.2.1 q hq i
  have hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i := ⟨S, h2, fun σ hσ => (h1 σ).1 (h3 σ hσ)⟩
  have hH := h4 h π hπ
  have z0 : ∀ φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0),
      ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem φ hφ => exact sum_weightZero_mul_eta_eq_zero_atEveryPrime hI hyy hcnt hG hT hτ hq i hπ hb hev hH φ hφ k
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul s x _ hx => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  have e1 : ∀ r, (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 k =
      ∑ s, (Φ.z 0).G.zp (l r (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := fun r =>
    hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hH (fun δ => ![l r (q δ)]) (Matrix.of fun _ s => l r (b s))
      ⟨S, h2, fun σ hσ j => by
        rw [Subsingleton.elim j 0]
        exact isHom_eq_sum_basis_atEveryPrime hb (hl r) ((h1 σ).1 (h3 σ hσ)).2⟩ 0 k
  rw [← z0 _ hmem]
  simp only [e1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    simp only [GF.zp, RingHom.comp_apply]
    ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Xx

end
