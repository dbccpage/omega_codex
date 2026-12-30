import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateChain02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Equivariance


namespace AbsoluteGrothendieck.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK}
  {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F}

def isConjEquivariant₉AtEveryPrime (V : Subgroup X.F) (φ : V → ℂ_[p]) (e : ArithSemidirectProduct₂AtEveryPrime A) : Prop :=
  ∀ v ∈ V, ∃ h : cjAtEveryPrime e v ∈ V, ∀ hv : v ∈ V, φ ⟨_, h⟩ = glAtEveryPrime e • φ ⟨v, hv⟩

theorem isConjEquivariant_mul₈_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} {e e' : ArithSemidirectProduct₂AtEveryPrime A} (h : isConjEquivariant₉AtEveryPrime V φ e) (h' : isConjEquivariant₉AtEveryPrime V φ e') :
    isConjEquivariant₉AtEveryPrime V φ (e * e') := fun v hv => by
  obtain ⟨a1, a2⟩ := h' v hv
  obtain ⟨a3, a4⟩ := h _ a1
  refine ⟨cj_mul_apply₃_atEveryPrime e e' v ▸ a3, fun hv => ?_⟩
  rw [gl_mul_semidirect_atEveryPrime, padicAbsGalois_mul_smul₂, ← a2 hv, ← a4 a1]
  exact congrArg φ (Subtype.ext (cj_mul_apply₃_atEveryPrime e e' v))

theorem isConjEquivariant_inv₈_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} {e : ArithSemidirectProduct₂AtEveryPrime A} (h : isConjEquivariant₉AtEveryPrime V φ e) (hi : ∀ v ∈ V, cjAtEveryPrime e⁻¹ v ∈ V) :
    isConjEquivariant₉AtEveryPrime V φ e⁻¹ := fun v hv => by
  refine ⟨hi v hv, fun hv => ?_⟩
  obtain ⟨a1, a2⟩ := h _ (hi v hv)
  have : φ ⟨v, hv⟩ = glAtEveryPrime e • φ ⟨_, hi v hv⟩ := (congrArg φ (Subtype.ext (cj_cj_inv_apply_atEveryPrime e v).symm)).trans (a2 _)
  rw [this]
  exact (padicAbsGalois_inv_smul_smul _ _).symm

theorem HC_apply_conj₂_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) (v w : V) : φ (v * w * v⁻¹) = φ w := by
  have h1 : φ 1 = 0 := by simpa using hφ.2 1 1
  have h2 := hφ.2 v v⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hφ.2, hφ.2, add_right_comm, ← h2, zero_add]

theorem sum_weightZero_mul_hy_eq_zero_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) (hT : Φ.GeneratedWithMatrixAction T f) (hτ : Φ.SendsGeneratorsToChain a T f τ)
    (hq : Φ.IsLiftingSection T τ q) (i : ℕ) {h : ℕ} {b : Fin h → Φ.V i} {π : X.F → Fin h → ℤ_[p]}
    (hπ : ∀ s, IsHom p (Φ.V i) fun v => π v s)
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p (Φ.V i), ∀ v : Φ.V i, ψ v = ∑ s, GaussFieldAbelConverse.zc p (π v s) * ψ (b s))
    (hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i) (hH : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => π (q σ))
    (φ : Φ.V i → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.ρ (Φ.V i) 0) (k : Φ.J 0) :
    ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := by
  obtain ⟨H, hHo, hH0, hφc, hφe⟩ := hφ
  obtain ⟨U, hU, hUe⟩ := T.img (Φ.V i) (Φ.M i).ex.1
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := X.hyp.1.1
    omega
  have hNL := levelMatricesCocycle_holds₉_atEveryPrime hI
  have hinv : ∀ e : T.E, ∀ v ∈ Φ.V i, cjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹ v ∈ Φ.V i := fun e v hv =>
    (Φ.N_eq i _ (inv_mem (hT.2.1 e.2)) v hv).1
  set c := ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k with hc
  refine inv_eq_zero.1 (hI.tw hp3 _ (Φ.z 0).G (H ⊓ U.comap (padicInertiaSubgroup p).subtype) c⁻¹ (Φ.M i).R
    (hHo.inter (hU.preimage continuous_subtype_val)) fun γ u hu => ?_)
  choose e he1 he2 using fun j => hUe (u j) (hu j).1.2
  have hEq : ∀ j, isConjEquivariant₉AtEveryPrime (Φ.V i) φ (e j : ArithSemidirectProduct₂AtEveryPrime A) := fun j v hv => by
    have m1 := (Φ.N_eq i _ (hT.2.1 (e j).2) v hv).1
    have e1 : A.ρ1 (e j : ArithSemidirectProduct₂AtEveryPrime A).right = X.ρ ⟨u j, hH0 (hu j).1.1⟩ := A.res _ _ (he2 j)
    have m2 : X.ρ ⟨u j, hH0 (hu j).1.1⟩ v ∈ Φ.V i := by
      have := mul_mem (mul_mem (inv_mem (he1 j)) m1) (he1 j)
      simpa [cjAtEveryPrime, mul_assoc, e1] using this
    refine ⟨m1, fun hv => ?_⟩
    have e2 := hφe ⟨u j, hH0 (hu j).1.1⟩ (hu j).1.1 ⟨v, hv⟩ m2
    rw [zpow_zero, Units.val_one, map_one, one_mul] at e2
    have e3 := HC_apply_conj₂_atEveryPrime hφc ⟨_, he1 j⟩ ⟨_, m2⟩
    rw [glAtEveryPrime, he2 j]
    exact ((congrArg φ (Subtype.ext (by simp [cjAtEveryPrime, e1]))).trans e3).trans e2
  let t : Fin ((Φ.M i).R + 1) → T.KK →+* Φ.C 0 := fun j =>
    ((γ j).toRingHom.comp τ).comp (T.act (e j)⁻¹).toRingHom
  have ht : ∀ j z, t j z = γ j (τ (T.act (e j)⁻¹ z)) := fun _ _ => rfl
  have hQ : ∀ j, Φ.IsOverPadicAlgClosure (t j) := fun j s => by
    rw [ht, T.semi, hτ.1, (hu j).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans (congrArg _ ?_)
    rw [← he2 j]
    exact AlgEquiv.apply_symm_apply _ s
  have hf0 : ∀ (g : T.E) j, T.act g (f 0 j) = f 0 j := fun g j => τ.injective (by
    have := congrFun (hT.2.2.2.2.1 τ hτ.1 g 0) j
    rwa [show j = Φ.ι0 0 j from rfl, nv_apply_iota0₂_atEveryPrime _ 0 (hT.2.1 g.2)] at this)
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
    rwa [nv_one_apply₃_atEveryPrime hNL] at h2
  have hcn := (hcnt X A hG Φ a).2.1 i _ (fun j m l => t j (f m l)) hch
  obtain ⟨j1, j2, v, hv, hvv, hne⟩ : ∃ j1 j2, ∃ v ∈ Φ.V i,
      (∀ m, (fun l => t j2 (f m l)) = Φ.nF m v fun l => t j1 (f m l)) ∧ j1 ≠ j2 := by
    by_contra hcon
    push Not at hcon
    exact absurd (hcn hcon) (by omega)
  obtain ⟨hD, hd⟩ := hT.2.2.2.2.2 v (levelSubgroup_le_zero₇_atEveryPrime _ i hv) (t j2) (t j1) (hQ j2) (hQ j1) fun m => (hvv m).symm
  let g : T.E := (e j2)⁻¹ * ⟨_, (hD : SemidirectProduct.inl v ∈ T.E)⟩ * e j1
  have hgl : glAtEveryPrime (g : ArithSemidirectProduct₂AtEveryPrime A) = (u j2 : padicAbsGaloisGroup p)⁻¹ * u j1 := by
    rw [← he2 j1, ← he2 j2]
    simp [g, glAtEveryPrime]
  have hEg : isConjEquivariant₉AtEveryPrime (Φ.V i) φ (g : ArithSemidirectProduct₂AtEveryPrime A) :=
    isConjEquivariant_mul₈_atEveryPrime (isConjEquivariant_mul₈_atEveryPrime (isConjEquivariant_inv₈_atEveryPrime (hEq j2) (hinv _)) fun w hw =>
      ⟨cj_inl_eq_conj₂_atEveryPrime (A := A) v w ▸ mul_mem (mul_mem hv hw) (inv_mem hv), fun hw =>
        ((congrArg φ (Subtype.ext (cj_inl_eq_conj₂_atEveryPrime v w))).trans (HC_apply_conj₂_atEveryPrime hφc ⟨v, hv⟩ ⟨w, hw⟩)).trans (padicAbsGalois_one_smul _).symm⟩) (hEq j1)
  have key := eta_cocycle_chi_equivariant_atEveryPrime hI hq hπ hb hev hH ((γ j2)⁻¹ * γ j1) g ⟨fun z => ?_, fun z => ?_, fun l => ?_⟩ (fun z => ?_)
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
    exact (a2 _).symm.trans (congrArg φ (Subtype.ext (cj_cj_inv_apply_atEveryPrime _ _)))

theorem weightZeroFormsKillEta_of_limitPointProperties₂_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : Pp.WeightZeroFormsKillEta₇AtEveryPrime p := by
  intro X A hG Φ a T f τ q hT hτ hq i ι _ μ l hl hmem k
  obtain ⟨h, b, π, hπ, hb⟩ := exists_basis_expansion_HC_atEveryPrime X (Φ.M i).ex.1
  obtain ⟨W, h1, ⟨S, h2, h3⟩, -, -, h4⟩ := (hqw X A hG Φ a T f τ hT hτ).2.2.1 q hq i
  have hev : (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V i := ⟨S, h2, fun σ hσ => (h1 σ).1 (h3 σ hσ)⟩
  have hH := h4 h π hπ
  have z0 : ∀ φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0),
      ∑ s, (Φ.z 0).G.io (φ (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k = 0 := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem φ hφ => exact sum_weightZero_mul_hy_eq_zero_atEveryPrime hI hyy hcnt hG hT hτ hq i hπ hb hev hH φ hφ k
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul s x _ hx => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  have e1 : ∀ r, (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 k =
      ∑ s, (Φ.z 0).G.zp (l r (b s)) * (Φ.z 0).G.hy (fun σ => π (q σ)) s k := fun r =>
    hy_eq_sum_of_linear_relation hI.hy (Φ.z 0).G _ hH (fun δ => ![l r (q δ)]) (Matrix.of fun _ s => l r (b s))
      ⟨S, h2, fun σ hσ j => by
        rw [Subsingleton.elim j 0]
        exact isHom_eq_sum_basis₂_atEveryPrime hb (hl r) ((h1 σ).1 (h3 σ hσ)).2⟩ 0 k
  rw [← z0 _ hmem]
  simp only [e1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    simp only [GaussField₂.zp, RingHom.comp_apply]
    ring

end

end AbsoluteGrothendieck.LevelTower.Xx
