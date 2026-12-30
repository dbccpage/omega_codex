import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.DecompositionIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_act_one_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (T : Pre0AtEveryPrime A) (v : X.F) (hv : v ∈ T.D)
    (h : ∀ u, T.a v u = u) : v = 1 := by
  have hE : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v ∈ T.E := hv
  have h1 : T.act ⟨_, hE⟩ = T.act 1 := by
    ext u
    have := h u
    simp only [Pre0AtEveryPrime.a, dif_pos hE] at this
    simpa using this
  have h2 := congrArg Subtype.val (T.faith h1)
  simp only [OneMemClass.coe_one] at h2
  exact AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_injective (by simpa using h2)

theorem tw_free_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (hT : Φ.IsGeneratedByEquivariantFamily T f) (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) :
    FreeAtEveryPrime Φ (fun l j => τ (f l j)) := by
  intro v hv hfix
  obtain ⟨hD, hu⟩ := hT.2.2.2.2.2 v hv τ τ hP.1 hP.1 hfix
  exact tw_act_one_atEveryPrime T v hD fun u => τ.injective (hu u).symm

open Classical in
theorem exists_isQ₃_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A) (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0) :
    ∃ q, Φ.IsCrossedDecompositionLift T τ q :=
  ⟨fun σ => if h : ∃ d, Φ.Cov T τ σ d then h.choose else 1, fun σ h => by
    simp only [dif_pos h]; exact h.choose_spec⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem tw_a_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E)⟩ u := by
  simp only [Pre0AtEveryPrime.a, dif_pos (show AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E from hd)]

theorem tw_a_mul_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (u : T.KK) :
    T.a (d * d') u = T.a d (T.a d' u) := by
  rw [tw_a_mem_atEveryPrime (T.D.mul_mem hd hd'), tw_a_mem_atEveryPrime hd, tw_a_mem_atEveryPrime hd']
  have : (⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (d * d'), (T.D.mul_mem hd hd' : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (d * d') ∈ T.E)⟩ : T.E) =
      ⟨_, (hd : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E)⟩ * ⟨_, (hd' : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d' ∈ T.E)⟩ :=
    Subtype.ext (map_mul AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d d')
  rw [this, map_mul]; rfl

theorem tw_a_eq_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ u, T.a d u = T.a d' u) :
    d = d' := by
  have h1 : T.act ⟨_, (hd : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E)⟩ = T.act ⟨_, (hd' : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d' ∈ T.E)⟩ := by
    ext u; rw [← tw_a_mem_atEveryPrime hd, ← tw_a_mem_atEveryPrime hd', h u]
  have h2 := congrArg Subtype.val (T.faith h1)
  exact AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_injective h2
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
  have : (⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl 1, (T.D.one_mem : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
    Subtype.ext (map_one _)
  rw [this, map_one]; rfl

theorem tw_cov_inv_atEveryPrime {σ : (Φ.z 0).G.De} {d : X.F} (h : Φ.Cov T τ σ d) : Φ.Cov T τ σ⁻¹ d⁻¹ := by
  refine ⟨T.D.inv_mem h.1, fun u => ?_⟩
  have h1 : σ.1 (τ (T.a d⁻¹ u)) = τ u := by
    rw [h.2, ← tw_a_mul_atEveryPrime h.1 (T.D.inv_mem h.1), mul_inv_cancel, tw_a_mem_atEveryPrime T.D.one_mem]
    have : (⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl 1, (T.D.one_mem : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
      Subtype.ext (map_one _)
    rw [this, map_one]; rfl
  rw [← h1]
  change (σ.1⁻¹) (σ.1 _) = _
  simp

theorem tw_q_mul_atEveryPrime {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsCrossedDecompositionLift T τ q) {σ σ' : (Φ.z 0).G.De}
    (h : Φ.Cov T τ σ (q σ)) (h' : Φ.Cov T τ σ' (q σ')) :
    Φ.Cov T τ (σ * σ') (q (σ * σ')) ∧ q (σ * σ') = q σ * q σ' := by
  have hm := tw_cov_mul_atEveryPrime Φ T τ h h'
  have hq' := hq _ ⟨_, hm⟩
  exact ⟨hq', tw_cov_uniq_atEveryPrime Φ T τ hq' hm⟩

def twWAtEveryPrime {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsCrossedDecompositionLift T τ q) (V : Subgroup X.F) : Subgroup (Φ.z 0).G.De where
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

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem tw_fix_fin_atEveryPrime (T : Pre0AtEveryPrime A) (S : Set T.KK) (hS : S.Finite) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : CrossedProductAtEveryPrime A).left ∈ N → glAtEveryPrime (e : CrossedProductAtEveryPrime A) ∈ U → ∀ z ∈ S, T.act e z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, ⊤, by simp, by simp, fun _ _ _ z hz => hz.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨N, U, hN, hU, h⟩ := ih
    obtain ⟨N', U', hN', hU', h'⟩ := T.cont z
    refine ⟨N ⊓ N', U ⊓ U', hN.inter hN', hU.inter hU', fun e h1 h2 w hw => ?_⟩
    rcases hw with rfl | hw
    · exact h' e h1.2 h2.2
    · exact h e h1.1 h2.1 w hw

theorem tw_fix_place_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : CrossedProductAtEveryPrime A).left ∈ N → glAtEveryPrime (e : CrossedProductAtEveryPrime A) ∈ U → ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ T.act e z ∈ O.1 := by
  classical
  have hg := hI.gal X A T ⊤ (by simp)
  have := hg.1
  obtain ⟨t, htM, ht0, htv, -⟩ := (hg.2.2.2.2.2.1 O).1
  have hs : t⁻¹ ∉ O.1 := fun h => by
    have h1 := (O.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))] at h1
    exact absurd htv (not_lt.2 h1)
  let t' : T.M ⊤ := ⟨t, htM⟩
  have ht' : t' ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hfin := AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.geo_fin_small (k := Qb p) (G := T.M ⊤)
    (fun _ hp hirr => finite_liesOver_thm (F := T.M ⊤) hp hirr) (finite_liesOverInfty_thm (F := T.M ⊤)) t' ht'
  let sep : Place (Qb p) (T.M ⊤) → T.KK := fun b =>
    if h : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) then (h.choose : T.M ⊤) else 0
  obtain ⟨N, U, hN, hU, h⟩ := tw_fix_fin_atEveryPrime T (insert t (sep '' _)) ((hfin.image sep).insert t)
  refine ⟨N, U, hN, hU, fun e h1 h2 => ?_⟩
  have het : T.act e t = t := h e h1 h2 t (Or.inl rfl)
  let V : ValuationSubring (T.M ⊤) := O.1.comap ((T.act e).toRingHom.comp (algebraMap (T.M ⊤) T.KK))
  have hV : ∀ z : T.M ⊤, z ∈ V ↔ T.act e z ∈ O.1 := fun z => Iff.rfl
  have hVt : t'⁻¹ ∉ V := by
    rw [hV]
    change T.act e t⁻¹ ∉ O.1
    rw [map_inv₀, het]; exact hs
  let b : Place (Qb p) (T.M ⊤) := ⟨V, fun c => by
    rw [hV]
    change T.act e (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [T.semi]; exact O.2.1 _, fun h => hVt (h ▸ trivial)⟩
  have hb : b.1.valuation t' < 1 := by
    refine not_le.1 fun h1 => hVt ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  by_contra hn
  have hex : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) := by
    by_contra hx
    exact hn fun z hz => not_not.1 fun h' => hx ⟨⟨z, hz⟩, h'⟩
  have h3 := h e h1 h2 (sep b) (Or.inr ⟨b, hb, rfl⟩)
  simp only [sep, dif_pos hex] at h3
  exact hex.choose_spec (by rw [show (hex.choose ∈ b.1) = (T.act e hex.choose ∈ O.1) from rfl, h3])

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def semidirectConjHomAtEveryPrime (e : CrossedProductAtEveryPrime A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem inl_semidirectConjHom₃_atEveryPrime (e : CrossedProductAtEveryPrime A) (v : X.F) :
    (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (semidirectConjHomAtEveryPrime e v) : CrossedProductAtEveryPrime A) = e * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v * e⁻¹ := by
  rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.conj_inl]; rfl

theorem continuous_semidirectConjHom₄_atEveryPrime (e : CrossedProductAtEveryPrime A) : Continuous (semidirectConjHomAtEveryPrime e) := by
  have h : Continuous fun v : X.F => A.ρ1 e.right v := A.cont.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.mul h).mul continuous_const

theorem semidirectConjHom_apply_inv₂_atEveryPrime (e : CrossedProductAtEveryPrime A) (v : X.F) : semidirectConjHomAtEveryPrime e (semidirectConjHomAtEveryPrime e⁻¹ v) = v :=
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl_injective (A := A) (by rw [inl_semidirectConjHom₃_atEveryPrime, inl_semidirectConjHom₃_atEveryPrime]; group)

theorem semidirectConjHom_stabilises_place₂_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) (he : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1)
    {d : X.F} (hd : T.MapsPlaceTo₂ d O O) : T.MapsPlaceTo₂ (semidirectConjHomAtEveryPrime (e : CrossedProductAtEveryPrime A) d) O O := by
  have hE : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
  have hD : semidirectConjHomAtEveryPrime (e : CrossedProductAtEveryPrime A) d ∈ T.D := by
    change AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl _ ∈ T.E
    rw [inl_semidirectConjHom₃_atEveryPrime]; exact T.E.mul_mem (T.E.mul_mem e.2 hE) (T.E.inv_mem e.2)
  refine ⟨hD, fun z => ?_⟩
  have h1 : (⟨_, (hD : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl _ ∈ T.E)⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₃_atEveryPrime _ _)
  rw [tw_a_mem_atEveryPrime hD, h1, map_mul, map_mul]
  change _ ↔ T.act e (T.act ⟨_, hE⟩ (T.act e⁻¹ z)) ∈ O.1
  rw [← he, ← tw_a_mem_atEveryPrime hd.1, ← hd.2, he (T.act e⁻¹ z), map_inv]
  simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem tw_alg_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f) (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) :
    isAlgebraicOverSubfield (Φ.z 0).G.FF (τ T.x) := by
  obtain ⟨j, hj⟩ := hT.2.2.2.1
  have h1 := ((hYY X A hG Φ a 0).2 _ (hP.2.2 0).1).2.2.2.2.2.1 j
  rw [hj]; exact h1

theorem tw_gal_ev_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f) (hP : Φ.CrossedMapsGeneratorsToChain a T f τ)
    {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsCrossedDecompositionLift T τ q) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ V := by
  obtain ⟨q', S, hS, hq'⟩ :=
    (hI.gal X A T V hV).2.2.2.2.2.2.2 _ (Φ.z 0).G τ hP.1 (tw_alg_atEveryPrime hYY hG hT hP)
  refine ⟨S, hS, fun σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hq' σ hσ
  have hc : Φ.Cov T τ σ (q' σ) := ⟨(Subgroup.mem_inf.1 h1).1, h2⟩
  have hc' := hq σ ⟨_, hc⟩
  exact ⟨hc', (tw_cov_uniq_atEveryPrime Φ T τ hc' hc) ▸ (Subgroup.mem_inf.1 h1).2⟩

theorem levelAction_one₃_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) (y : Φ.J l → Φ.C 0) : Φ.nv l 1 y = y := by
  have h1 : Φ.N l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl 1) = 1 := (hNL X A Φ.toScAtEveryPrime l).2.1 1 (Φ.V l).one_mem
  rw [map_one] at h1
  simp only [ScAtEveryPrime.nv, h1]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem overQ_comp_automorphism₂_atEveryPrime {Φ : FamAtEveryPrime A} {T : Pre0AtEveryPrime A} {τ : T.KK →+* Φ.C 0} (hτ : Φ.IsEmbeddingOverAlgClosure τ) (σ : (Φ.z 0).G.De) :
    Φ.IsEmbeddingOverAlgClosure (σ.1.toRingHom.comp τ) := fun s => by
  change σ.1 (τ _) = _
  rw [hτ s]; exact gaussGalois_apply_io _ σ _

theorem tw_chain_sig_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f) (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) (σ : (Φ.z 0).G.De) :
    Φ.Chain a fun m j => σ.1 (τ (f m j)) := by
  intro m
  refine ⟨?_, fun j => by simp only [hT.2.2.1 m j]⟩
  have hc := (hYY X A hG Φ a m).2 _ (hP.2.2 m).1
  have hS : ∀ s : Qb p, (σ.1.toRingHom.comp τ) (algebraMap (Qb p) T.KK s) =
      (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime (1 : CrossedProductAtEveryPrime A) s)) := fun s => by
    rw [overQ_comp_automorphism₂_atEveryPrime hP.1 σ s]
    simp [glAtEveryPrime]
  have hsum : ∑ j, (Φ.z 0).G.θ j * (σ.1.toRingHom.comp τ) (f m (Φ.ι0 m j)) = 0 := by
    have h0 := hc.2.2.2.2.1
    have h1 := congrArg σ.1 h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, tw_fix_θ]; rfl
  have h := hc.1 1 Φ.E0.one_mem T.KK (f m) τ (σ.1.toRingHom.comp τ) hP.1 (fun j => rfl) hS hsum
  rw [levelAction_one₃_atEveryPrime hNL] at h
  exact h

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_Cusp_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p := by
  intro X A hns T O
  have hg := hI.gal X A T ⊤ (by simp)
  obtain ⟨ν, ⟨hν, -⟩, -⟩ := (hg.2.2.2.2.2.1 O).2
  have hst : ∀ e : T.E, (e : CrossedProductAtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : CrossedProductAtEveryPrime A).left ∈ Cyc ν := by
    intro e h1 h2
    have he : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl (e : CrossedProductAtEveryPrime A).left = (e : CrossedProductAtEveryPrime A) := by ext1 <;> simp [h1]
    have hD : (e : CrossedProductAtEveryPrime A).left ∈ T.D := by
      change AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl _ ∈ T.E
      rw [he]; exact e.2
    refine (hν _).2 ⟨trivial, hD, fun z => ?_⟩
    rw [tw_a_mem_atEveryPrime hD, show (⟨_, (hD : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl _ ∈ T.E)⟩ : T.E) = e from Subtype.ext he]
    exact h2 z
  by_cases h1 : ν = 1
  · intro e a b
    have h2 := hst e a b
    rw [h1] at h2
    exact Subtype.ext (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.ext (tw_cyc_one h2) a)
  obtain ⟨-, c, hc, -, hmax⟩ := hI.gi X.F ⟨X.hyp.1.2.2.1, Or.inl X.hyp.1.2.2.2.1⟩ ν h1
  have hνc : ν ∈ Cyc c := hc ▸ Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hm : MaxCyc c := ⟨fun h => h1 (tw_cyc_one (h ▸ hνc)), fun c' h => hmax c' (h hνc)⟩
  have hle : ∀ e : T.E, (∀ z, z ∈ O.1 ↔ T.act e⁻¹ z ∈ O.1) → semidirectConjHomAtEveryPrime (e : CrossedProductAtEveryPrime A) c ∈ Cyc c := fun e he => by
    have h2 := (hν _).2 ⟨trivial, semidirectConjHom_stabilises_place₂_atEveryPrime T O e⁻¹ he ((hν ν).1 (tw_cyc_self ν)).2⟩
    have h3 := tw_cyc_map _ (continuous_semidirectConjHom₄_atEveryPrime (e : CrossedProductAtEveryPrime A)) (tw_cyc_le hνc h2)
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₂_atEveryPrime] at h3
    exact hmax _ h3 (tw_cyc_self _)
  have hcu : c ∈ Cusp X.x := by
    by_contra hn
    obtain ⟨N, U, hN, hU, hfix⟩ := tw_fix_place_atEveryPrime hI T O
    obtain ⟨U', hU', him⟩ := T.img N hN
    refine hns c hm hn ⟨(U ⊓ U').comap (padicInertiaSubgroup p).subtype ⊓ X.H0,
      ((hU.inter hU').preimage continuous_subtype_val).inter X.hyp.1.2.1, inf_le_right, fun σ hσ => ?_⟩
    obtain ⟨e, he1, he2⟩ := him _ hσ.1.2
    have h2 := hfix e he1 (by rw [glAtEveryPrime, he2]; exact hσ.1.1)
    let O' : Place (Qb p) T.KK := ⟨O.1.comap (T.act e).toRingHom, fun s => by
      change T.act e _ ∈ O.1
      rw [T.semi]; exact O.2.1 _, fun h => O.2.2 (top_unique fun z _ => by
        have : (T.act e).symm z ∈ O.1.comap (T.act e).toRingHom := by rw [h]; exact ValuationSubring.mem_top _
        simpa using this)⟩
    obtain ⟨d, -, hd, hd'⟩ := (hg.2.2.2.2.2.2.1 O O').1 h2
    let e' : T.E := e * ⟨_, (hd : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d ∈ T.E)⟩
    have h3 : ∀ z, z ∈ O.1 ↔ T.act e' z ∈ O.1 := fun z => by
      rw [hd', tw_a_mem_atEveryPrime hd, map_mul]; rfl
    have h4 : ∀ z, z ∈ O.1 ↔ T.act e'⁻¹ z ∈ O.1 := fun z => by
      rw [h3 (T.act e'⁻¹ z), map_inv]; simp
    have h5 := hle e' h4
    have h6 := tw_cyc_map _ (continuous_semidirectConjHom₄_atEveryPrime (e' : CrossedProductAtEveryPrime A)) (hle e'⁻¹ (by rw [inv_inv]; exact h3))
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₂_atEveryPrime] at h6
    have hρ : A.ρ1 (e' : CrossedProductAtEveryPrime A).right = X.ρ σ := A.res σ _ (Eq.trans (by simp [e']) he2)
    let θ : X.F →* X.F := (MulAut.conj (e' : CrossedProductAtEveryPrime A).left⁻¹).toMonoidHom
    have hθ : Continuous θ := (continuous_const.mul continuous_id).mul continuous_const
    have h7 : θ (semidirectConjHomAtEveryPrime (e' : CrossedProductAtEveryPrime A) c) = X.ρ σ c := by simp [θ, semidirectConjHomAtEveryPrime, hρ, mul_assoc]
    have h8 := tw_cyc_map θ hθ h5
    have h9 := tw_cyc_map θ hθ h6
    rw [h7] at h8 h9
    exact ⟨(e' : CrossedProductAtEveryPrime A).left⁻¹, le_antisymm (tw_cyc_le h8) (tw_cyc_le h9)⟩
  exact hcu.choose.elim0

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem tw_index_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f)
    (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsCrossedDecompositionLift T τ q) (l : ℕ) :
    (twWAtEveryPrime Φ T τ hq (Φ.V l)).index < (Φ.M l).R := by
  set W := twWAtEveryPrime Φ T τ hq (Φ.V l)
  have key : ∀ (n : ℕ) (r : Fin n → (Φ.z 0).G.De),
      (∀ i j, (QuotientGroup.mk (r i) : (Φ.z 0).G.De ⧸ W) = QuotientGroup.mk (r j) → i = j) →
      n < (Φ.M l).R := by
    intro n r hr
    refine (hCnt X A hG Φ a).2.1 l n (fun i m j => (r i).1 (τ (f m j)))
      (fun i => tw_chain_sig_atEveryPrime hYY hNL hG hT hP (r i)) fun i j v hv hvv => ?_
    have hV0 : v ∈ Φ.V 0 := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.1 hv
    obtain ⟨hD, hu⟩ := hT.2.2.2.2.2 v hV0 ((r j).1.toRingHom.comp τ) ((r i).1.toRingHom.comp τ)
      (overQ_comp_automorphism₂_atEveryPrime hP.1 _) (overQ_comp_automorphism₂_atEveryPrime hP.1 _) fun m => (hvv m).symm
    have hc : Φ.Cov T τ ((r j)⁻¹ * r i) v := by
      refine ⟨hD, fun u => ?_⟩
      have h1 : (r i).1 (τ u) = (r j).1 (τ (T.a v u)) := hu u
      change ((r j).1⁻¹) ((r i).1 (τ u)) = _
      rw [h1]; simp
    have hc' := hq _ ⟨_, hc⟩
    have hW : (r j)⁻¹ * r i ∈ W := ⟨hc', (tw_cov_uniq_atEveryPrime Φ T τ hc' hc) ▸ hv⟩
    exact (hr j i (QuotientGroup.eq.2 hW)).symm
  have h1 : 1 < (Φ.M l).R := key 1 (fun _ => 1) fun i j _ => Subsingleton.elim i j
  by_cases hfin : Finite ((Φ.z 0).G.De ⧸ W)
  · let e := Finite.equivFin ((Φ.z 0).G.De ⧸ W)
    have := key _ (fun i => (e.symm i).out) fun i j hij => by
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hij
      exact e.symm.injective hij
    exact this
  · have : Infinite ((Φ.z 0).G.De ⧸ W) := not_finite_iff_infinite.1 hfin
    rw [Subgroup.index, Nat.card_eq_zero_of_infinite]
    omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end
