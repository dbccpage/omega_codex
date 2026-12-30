import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.DecompositionIndex

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
variable {X : Ctx p} {A : Arith X.toBase}

theorem exists_basis_continuous_hom_expansion (X : Ctx p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => π v i) ∧
      ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i) := by
  obtain ⟨h, a, π, h1, h2⟩ := Hi.hc_rep X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 hV
  exact ⟨h, a, fun v i => π i v, h1, h2⟩

theorem zc_comp_mem_homSpace {V : Subgroup X.F} {l : X.F → ℤ_[p]} (hl : IsHom p V l) : (fun v : V => GaussFieldAbelConverse.zc p (l v)) ∈ ContinuousPadicComplexHoms p V :=
  ⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp hl.1.domRestrict, fun v w => by
    simp only [Subgroup.coe_mul, hl.2 _ v.2 _ w.2, map_add]⟩

theorem isHom_eq_sum_basis {V : Subgroup X.F} {h : ℕ} {a : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i)) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {v : X.F} (hv : v ∈ V) : l v = ∑ i, l (a i) * π v i := by
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply hinj
  rw [hb _ (zc_comp_mem_homSpace hl) ⟨v, hv⟩, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

theorem isHom_comp_semidirect_conj {V : Subgroup X.F} (e : ArithSemidirectProduct A) (he : ∀ v ∈ V, cj e v ∈ V) {l : X.F → ℤ_[p]} (hl : IsHom p V l) :
    IsHom p V fun v => l (cj e v) := by
  have hc : Continuous fun v => cj e v :=
    (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  refine ⟨hl.1.comp hc.continuousOn he, fun x hx y hy => ?_⟩
  rw [← hl.2 _ (he x hx) _ (he y hy)]
  congr 1
  simp [cj, mul_assoc]

theorem semidirect_conj_conj_inv (e : ArithSemidirectProduct A) (v : X.F) : cj e (cj e⁻¹ v) = v := by
  rw [← semidirect_conj_mul, mul_inv_cancel]
  simp [cj]

variable {Φ : Fam A} {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0}
  {q : (Φ.z 0).G.De → X.F}

theorem eta_sum_equivariant_chi (hI : In p) (hq : Φ.IsDecompositionLift₂ T τ q) {V : Subgroup X.F} {h : ℕ} {b : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ i, IsHom p V fun v => π v i) (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (b i))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ V) (hG : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (γ : RingAut (Φ.C 0)) (e : T.E) (hγ : (Φ.z 0).G.IsIsometricAutomorphismOver γ (gl (e : ArithSemidirectProduct A))) (hτ : ∀ u, γ (τ u) = τ (T.act e u))
    (hV : ∀ v ∈ V, cj (e : ArithSemidirectProduct A)⁻¹ v ∈ V) (φ : V → ℂ_[p]) (hφ : φ ∈ ContinuousPadicComplexHoms p V)
    (hw : ∀ v : V, gl (e : ArithSemidirectProduct A) • φ ⟨_, hV v v.2⟩ = φ v) (k : Φ.J 0) :
    γ (∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k) =
      (Φ.z 0).G.io (chi p (gl (e : ArithSemidirectProduct A))) * ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := by
  classical
  obtain ⟨⟨r, hr⟩, h2⟩ := hI.hyN _ _ h (Φ.z 0).G (Φ.z 0).G (gl (e : ArithSemidirectProduct A)) 1 γ.toRingHom hγ.1 hγ.2.1 fun k => by
    simp [Matrix.one_apply, apply_ite, hγ.2.2]
  have h3 := fun s => (h2 r hr _ hG).2 s k
  have h4 : ∀ σ, Φ.Cov T τ σ (q σ) → q (r σ) = cj (e : ArithSemidirectProduct A)⁻¹ (q σ) := fun σ hσ => by
    have m1 : SemidirectProduct.inl (cj (e : ArithSemidirectProduct A)⁻¹ (q σ)) ∈ T.E := by
      rw [inl_conj_eq_mul_inl_mul_inv]
      exact mul_mem (mul_mem (inv_mem e.2) hσ.1) (inv_mem (inv_mem e.2))
    have c1 : Φ.Cov T τ (r σ) (cj (e : ArithSemidirectProduct A)⁻¹ (q σ)) := ⟨m1, fun u => γ.injective (by
      have e1 : e * ⟨_, m1⟩ = ⟨_, (hσ.1 : SemidirectProduct.inl (q σ) ∈ T.E)⟩ * e := Subtype.ext (by
        simp only [Subgroup.coe_mul, inl_conj_eq_mul_inl_mul_inv]
        group)
      refine (hr σ (τ u)).trans ?_
      change σ.1 (γ (τ u)) = _
      rw [hτ, hτ, hσ.2, tw_a_mem hσ.1, tw_a_mem (show _ ∈ T.D from m1), ← RingAut.mul_apply, ← RingAut.mul_apply,
        ← map_mul, ← map_mul, e1])⟩
    exact tw_cov_uniq Φ T τ (hq _ ⟨_, c1⟩) c1
  obtain ⟨S, s1, s2⟩ := hev
  have h5 := fun s => hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hG (fun σ => π (q (r σ)))
    (Matrix.of fun s s' => π (cj (e : ArithSemidirectProduct A)⁻¹ (b s')) s) ⟨S, s1, fun σ hσ i => by
      rw [h4 σ (s2 σ hσ).1]
      exact isHom_eq_sum_basis hb (isHom_comp_semidirect_conj _ hV (hπ i)) (s2 σ hσ).2⟩ s k
  have h6 : ∀ s, γ ((Φ.z 0).G.hy (fun σ => π (q σ)) s k) = (Φ.z 0).G.io (chi p (gl (e : ArithSemidirectProduct A))) *
      ∑ s', (Φ.z 0).G.zp (π (cj (e : ArithSemidirectProduct A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k := fun s => by
    have := h3 s
    rw [h5 s] at this
    rw [show (∑ s', (Φ.z 0).G.zp (π (cj (e : ArithSemidirectProduct A)⁻¹ (b s')) s) * (Φ.z 0).G.hy (fun σ => π (q σ)) s' k) = _ from rfl]
    refine Eq.trans ?_ this.symm
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, map_zero, mul_zero]) (by simp),
      Matrix.one_apply_eq, map_one, mul_one]
    rfl
  have h7 : ∀ s', φ (b s') = ∑ s, gl (e : ArithSemidirectProduct A) • φ (b s) * GaussFieldAbelConverse.zc p (π (cj (e : ArithSemidirectProduct A)⁻¹ (b s')) s) := fun s' => by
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
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
variable {X : Ctx p} {A : Arith X.toBase} {Φ : Fam A} {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK}
  {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F}

def IsConjEquivariant₄ (V : Subgroup X.F) (φ : V → ℂ_[p]) (e : ArithSemidirectProduct A) : Prop :=
  ∀ v ∈ V, ∃ h : cj e v ∈ V, ∀ hv : v ∈ V, φ ⟨_, h⟩ = gl e • φ ⟨v, hv⟩

theorem isConjEquivariant_mul₃ {V : Subgroup X.F} {φ : V → ℂ_[p]} {e e' : ArithSemidirectProduct A} (h : IsConjEquivariant₄ V φ e) (h' : IsConjEquivariant₄ V φ e') :
    IsConjEquivariant₄ V φ (e * e') := fun v hv => by
  obtain ⟨a1, a2⟩ := h' v hv
  obtain ⟨a3, a4⟩ := h _ a1
  refine ⟨semidirect_conj_mul e e' v ▸ a3, fun hv => ?_⟩
  rw [galoisPart_mul, padicAbsGalois_mul_smul₂, ← a2 hv, ← a4 a1]
  exact congrArg φ (Subtype.ext (semidirect_conj_mul e e' v))

theorem isConjEquivariant_inv₃ {V : Subgroup X.F} {φ : V → ℂ_[p]} {e : ArithSemidirectProduct A} (h : IsConjEquivariant₄ V φ e) (hi : ∀ v ∈ V, cj e⁻¹ v ∈ V) :
    IsConjEquivariant₄ V φ e⁻¹ := fun v hv => by
  refine ⟨hi v hv, fun hv => ?_⟩
  obtain ⟨a1, a2⟩ := h _ (hi v hv)
  have : φ ⟨v, hv⟩ = gl e • φ ⟨_, hi v hv⟩ := (congrArg φ (Subtype.ext (semidirect_conj_conj_inv e v).symm)).trans (a2 _)
  rw [this]
  exact (padicAbsGalois_inv_smul_smul _ _).symm

theorem homSpace_apply_conj {V : Subgroup X.F} {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) (v w : V) : φ (v * w * v⁻¹) = φ w := by
  have h1 : φ 1 = 0 := by simpa using hφ.2 1 1
  have h2 := hφ.2 v v⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hφ.2, hφ.2, add_right_comm, ← h2, zero_add]

theorem sum_weight_zero_mul_eta_eq_zero (hI : In p) (hyy : LimitPointProperties p) (hcnt : OrbitCountBound p) (hG : G0 X) (hT : Φ.IsClosedTowerGeneratedByMatrixFamily T f) (hτ : Φ.MapsGeneratorsToChain₃ a T f τ)
    (hq : Φ.IsDecompositionLift₂ T τ q) (i : ℕ) {h : ℕ} {b : Fin h → Φ.V i} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ s, IsHom p (Φ.V i) fun v => π v s)
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p (Φ.V i), ∀ v : Φ.V i, ψ v = ∑ s, GaussFieldAbelConverse.zc p (π v s) * ψ (b s))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i) (hH : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (φ : Φ.V i → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.ρ (Φ.V i) 0) (k : Φ.J 0) :
    ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := by
  obtain ⟨H, hHo, hH0, hφc, hφe⟩ := hφ
  obtain ⟨U, hU, hUe⟩ := T.img (Φ.V i) (exists_pair_foxDerivationMatrix₂ (Φ.M i)).1
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := X.hyp.1.1
    omega
  have hNL := levelMatricesCocycle_holds₄ hI
  have hinv : ∀ e : T.E, ∀ v ∈ Φ.V i, cj (e : ArithSemidirectProduct A)⁻¹ v ∈ Φ.V i := fun e v hv =>
    (Φ.N_eq i _ (inv_mem (hT.2.1 e.2)) v hv).1
  set c := ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k with hc
  refine inv_eq_zero.1 (hI.tw hp3 _ (Φ.z 0).G (H ⊓ U.comap (padicInertiaSubgroup p).subtype) c⁻¹ (Φ.M i).R
    (hHo.inter (hU.preimage continuous_subtype_val)) fun γ u hu => ?_)
  choose e he1 he2 using fun j => hUe (u j) (hu j).1.2
  have hEq : ∀ j, IsConjEquivariant₄ (Φ.V i) φ (e j : ArithSemidirectProduct A) := fun j v hv => by
    have m1 := (Φ.N_eq i _ (hT.2.1 (e j).2) v hv).1
    have e1 : A.ρ1 (e j : ArithSemidirectProduct A).right = X.ρ ⟨u j, hH0 (hu j).1.1⟩ := A.res _ _ (he2 j)
    have m2 : X.ρ ⟨u j, hH0 (hu j).1.1⟩ v ∈ Φ.V i := by
      have := mul_mem (mul_mem (inv_mem (he1 j)) m1) (he1 j)
      simpa [cj, mul_assoc, e1] using this
    refine ⟨m1, fun hv => ?_⟩
    have e2 := hφe ⟨u j, hH0 (hu j).1.1⟩ (hu j).1.1 ⟨v, hv⟩ m2
    rw [zpow_zero, Units.val_one, map_one, one_mul] at e2
    have e3 := homSpace_apply_conj hφc ⟨_, he1 j⟩ ⟨_, m2⟩
    rw [gl, he2 j]
    exact ((congrArg φ (Subtype.ext (by simp [cj, e1]))).trans e3).trans e2
  let t : Fin ((Φ.M i).R + 1) → T.KK →+* Φ.C 0 := fun j =>
    ((γ j).toRingHom.comp τ).comp (T.act (e j)⁻¹).toRingHom
  have ht : ∀ j z, t j z = γ j (τ (T.act (e j)⁻¹ z)) := fun _ _ => rfl
  have hQ : ∀ j, Φ.IsEmbeddingOverPadicAlgClosure₂ (t j) := fun j s => by
    rw [ht, T.semi, hτ.1, (hu j).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans (congrArg _ ?_)
    rw [← he2 j]
    exact AlgEquiv.apply_symm_apply _ s
  have hf0 : ∀ (g : T.E) j, T.act g (f 0 j) = f 0 j := fun g j => τ.injective (by
    have := congrFun (hT.2.2.2.2.1 τ hτ.1 g 0) j
    rwa [show j = Φ.ι0 0 j from rfl, levelMatrixAction_baseEmbedding _ 0 (hT.2.1 g.2)] at this)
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
    rwa [levelMatrixAction_one hNL] at h2
  have hcn := (hcnt X A hG Φ a).2.1 i _ (fun j m l => t j (f m l)) hch
  obtain ⟨j1, j2, v, hv, hvv, hne⟩ : ∃ j1 j2, ∃ v ∈ Φ.V i,
      (∀ m, (fun l => t j2 (f m l)) = Φ.nF m v fun l => t j1 (f m l)) ∧ j1 ≠ j2 := by
    by_contra hcon
    push Not at hcon
    exact absurd (hcn hcon) (by omega)
  obtain ⟨hD, hd⟩ := hT.2.2.2.2.2 v (levelSubgroup_le_zero₃ _ i hv) (t j2) (t j1) (hQ j2) (hQ j1) fun m => (hvv m).symm
  let g : T.E := (e j2)⁻¹ * ⟨_, (hD : SemidirectProduct.inl v ∈ T.E)⟩ * e j1
  have hgl : gl (g : ArithSemidirectProduct A) = (u j2 : padicAbsGaloisGroup p)⁻¹ * u j1 := by
    rw [← he2 j1, ← he2 j2]
    simp [g, gl]
  have hEg : IsConjEquivariant₄ (Φ.V i) φ (g : ArithSemidirectProduct A) :=
    isConjEquivariant_mul₃ (isConjEquivariant_mul₃ (isConjEquivariant_inv₃ (hEq j2) (hinv _)) fun w hw =>
      ⟨semidirect_conj_inl (A := A) v w ▸ mul_mem (mul_mem hv hw) (inv_mem hv), fun hw =>
        ((congrArg φ (Subtype.ext (semidirect_conj_inl v w))).trans (homSpace_apply_conj hφc ⟨v, hv⟩ ⟨w, hw⟩)).trans (padicAbsGalois_one_smul _).symm⟩) (hEq j1)
  have key := eta_sum_equivariant_chi hI hq hπ hb hev hH ((γ j2)⁻¹ * γ j1) g ⟨fun z => ?_, fun z => ?_, fun l => ?_⟩ (fun z => ?_)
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
    rw [ht, ht, tw_a_mem hD, ← RingAut.mul_apply (T.act _), ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at this
    rw [← RingAut.mul_apply, mul_inv_cancel_left, this]
    simp only [g, map_mul, RingAut.mul_apply]
  · obtain ⟨a1, a2⟩ := hEg _ (hinv g w w.2)
    exact (a2 _).symm.trans (congrArg φ (Subtype.ext (semidirect_conj_conj_inv _ _)))

theorem weightZeroFormsKillEta_of_towerStabiliserGroup₂ (hI : In p) (hyy : LimitPointProperties p) (hcnt : OrbitCountBound p) (hqw : TowerStabiliserGroup p) : Pp.WeightZeroFormsKillEta₃ p := by
  intro X A hG Φ a T f τ q hT hτ hq i ι _ μ l hl hmem k
  obtain ⟨h, b, π, hπ, hb⟩ := exists_basis_continuous_hom_expansion X (exists_pair_foxDerivationMatrix₂ (Φ.M i)).1
  obtain ⟨W, h1, ⟨S, h2, h3⟩, -, -, h4⟩ := (hqw X A hG Φ a T f τ hT hτ).2.2.1 q hq i
  have hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i := ⟨S, h2, fun σ hσ => (h1 σ).1 (h3 σ hσ)⟩
  have hH := h4 h π hπ
  have z0 : ∀ φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0),
      ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem φ hφ => exact sum_weight_zero_mul_eta_eq_zero hI hyy hcnt hG hT hτ hq i hπ hb hev hH φ hφ k
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul s x _ hx => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  have e1 : ∀ r, (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 k =
      ∑ s, (Φ.z 0).G.zp (l r (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := fun r =>
    hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hH (fun δ => ![l r (q δ)]) (Matrix.of fun _ s => l r (b s))
      ⟨S, h2, fun σ hσ j => by
        rw [Subsingleton.elim j 0]
        exact isHom_eq_sum_basis hb (hl r) ((h1 σ).1 (h3 σ hσ)).2⟩ 0 k
  rw [← z0 _ hmem]
  simp only [e1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    simp only [GF.zp, RingHom.comp_apply]
    ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
end
