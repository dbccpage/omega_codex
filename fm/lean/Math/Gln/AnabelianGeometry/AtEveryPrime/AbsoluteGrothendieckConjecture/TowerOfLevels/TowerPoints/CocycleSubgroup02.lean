import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_a_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ u := by
  simp only [Pre0AtEveryPrime.a, dif_pos (show SemidirectProduct.inl d ∈ T.E from hd)]

theorem tw_a_mul_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (u : T.KK) :
    T.a (d * d') u = T.a d (T.a d' u) := by
  rw [tw_a_mem_atEveryPrime (T.D.mul_mem hd hd'), tw_a_mem_atEveryPrime hd, tw_a_mem_atEveryPrime hd']
  have : (⟨SemidirectProduct.inl (d * d'), (T.D.mul_mem hd hd' : SemidirectProduct.inl (d * d') ∈ T.E)⟩ : T.E) =
      ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ * ⟨_, (hd' : SemidirectProduct.inl d' ∈ T.E)⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]; rfl

theorem tw_a_eq_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ u, T.a d u = T.a d' u) :
    d = d' := by
  have h1 : T.act ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ = T.act ⟨_, (hd' : SemidirectProduct.inl d' ∈ T.E)⟩ := by
    ext u; rw [← tw_a_mem_atEveryPrime hd, ← tw_a_mem_atEveryPrime hd', h u]
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2
variable (Φ : FamAtEveryPrime A) (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0)

theorem tw_cov_uniq_atEveryPrime {σ : (Φ.z 0).G.De} {d d' : X.F} (h : Φ.Cov T τ σ d) (h' : Φ.Cov T τ σ d') : d = d' :=
  tw_a_eq_atEveryPrime h.1 h'.1 fun u => τ.injective (by rw [← h.2, ← h'.2])

theorem tw_cov_mul_atEveryPrime {σ σ' : (Φ.z 0).G.De} {d d' : X.F} (h : Φ.Cov T τ σ d) (h' : Φ.Cov T τ σ' d') :
    Φ.Cov T τ (σ * σ') (d * d') := by
  refine ⟨T.D.mul_mem h.1 h'.1, fun u => ?_⟩
  rw [tw_a_mul_atEveryPrime h.1 h'.1, ← h.2, ← h'.2]; rfl

theorem tw_cov_one_atEveryPrime : Φ.Cov T τ 1 1 := by
  refine ⟨T.D.one_mem, fun u => ?_⟩
  rw [tw_a_mem_atEveryPrime T.D.one_mem]
  have : (⟨SemidirectProduct.inl 1, (T.D.one_mem : SemidirectProduct.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
    Subtype.ext (map_one _)
  rw [this, map_one]; rfl

theorem tw_cov_inv_atEveryPrime {σ : (Φ.z 0).G.De} {d : X.F} (h : Φ.Cov T τ σ d) : Φ.Cov T τ σ⁻¹ d⁻¹ := by
  refine ⟨T.D.inv_mem h.1, fun u => ?_⟩
  have h1 : σ.1 (τ (T.a d⁻¹ u)) = τ u := by
    rw [h.2, ← tw_a_mul_atEveryPrime h.1 (T.D.inv_mem h.1), mul_inv_cancel, tw_a_mem_atEveryPrime T.D.one_mem]
    have : (⟨SemidirectProduct.inl 1, (T.D.one_mem : SemidirectProduct.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
      Subtype.ext (map_one _)
    rw [this, map_one]; rfl
  rw [← h1]
  change (σ.1⁻¹) (σ.1 _) = _
  simp

theorem tw_q_mul_atEveryPrime {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsLiftingSection T τ q) {σ σ' : (Φ.z 0).G.De}
    (h : Φ.Cov T τ σ (q σ)) (h' : Φ.Cov T τ σ' (q σ')) :
    Φ.Cov T τ (σ * σ') (q (σ * σ')) ∧ q (σ * σ') = q σ * q σ' := by
  have hm := tw_cov_mul_atEveryPrime Φ T τ h h'
  have hq' := hq _ ⟨_, hm⟩
  exact ⟨hq', tw_cov_uniq_atEveryPrime Φ T τ hq' hm⟩

def twWAtEveryPrime {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsLiftingSection T τ q) (V : Subgroup X.F) : Subgroup (Φ.z 0).G.De where
  carrier := {σ | Φ.Cov T τ σ (q σ) ∧ q σ ∈ V}
  mul_mem' := fun {σ σ'} h h' => by
    obtain ⟨h1, h2⟩ := tw_q_mul_atEveryPrime Φ T τ hq h.1 h'.1
    exact ⟨h1, h2 ▸ V.mul_mem h.2 h'.2⟩
  one_mem' := by
    have h1 := hq 1 ⟨_, tw_cov_one_atEveryPrime Φ T τ⟩
    have h2 := tw_cov_uniq_atEveryPrime Φ T τ h1 (tw_cov_one_atEveryPrime Φ T τ)
    exact ⟨h1, h2 ▸ V.one_mem⟩
  inv_mem' := fun {σ} h => by
    have hi := tw_cov_inv_atEveryPrime Φ T τ h.1
    have h1 := hq _ ⟨_, hi⟩
    have h2 := tw_cov_uniq_atEveryPrime Φ T τ h1 hi
    exact ⟨h1, h2 ▸ V.inv_mem h.2⟩

end

end AbsoluteGrothendieck.LevelTower.Tw
