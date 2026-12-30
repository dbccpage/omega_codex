import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalModel

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}

theorem baseLayerConj_mem_inertiaOff (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (g : D.GK) (x : B'.U.toSubgroup)
    (hx : x ∈ inertiaOff _ (pPlaces p ∪ primes B'.U.toSubgroup fun w : B'.Places Q' => B'.marked w.1 w.2)) :
    baseLayerConj hB g x ∈ inertiaOff _ (pPlaces p ∪ primes B.U.toSubgroup fun w : B.Places Q => B.marked w.1 w.2) := by
  obtain ⟨w, hw, hx⟩ := hx
  refine ⟨(g : 𝔾 p)⁻¹ • w, fun e => hw (e.imp Place.smul_mem_pPlaces.1 fun e => ?_), Place.mem_I_smul.2 (by simpa [baseLayerConj, mul_assoc])⟩
  obtain ⟨i, k, hk, e⟩ := Set.mem_iUnion.1 e
  refine Set.mem_iUnion.2 (h'.isReps.surj w ⟨i.1, hQ i.1.2, g * k * B.lift i.2, mul_mem (mul_mem g.2 (B.le_K hk)) (B.lift _).2, ?_⟩)
  rw [mul_smul, mul_smul]; exact eq_inv_smul_iff.1 e

theorem baseLayerConj_one_smul (hB : B' ≤ B) (x : B'.U.toSubgroup) (z : Place p) : baseLayerConj hB 1 x • z = x • z := by
  simp [baseLayerConj, Subgroup.smul_def]

theorem Small.pull_τ (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (g : D.GK) {M : Type} [AddCommGroup M]
    [Module V.R M] {b} (hb : b ∈ (V.residualModelX h).T.F M) (w' : B'.Places Q') :
    mvec (V.ρ g) (b (baseLayerConj hB g (inK _ (B'.marked w'.1 w'.2).τ))) = along M (V.ρ (B'.lift w'.2) *ᵥ Pi.single 0 1)
      (mvec (pullMat Q Q' V.R hB g) (fun w => dot (V.ρ (B.lift w.2)⁻¹ 0) (b (inK _ (B.marked w.1 w.2).τ))) w') := by
  have hc : IsContCocycle V.R ((V.res B).tensor M)
    (inertiaOff _ (pPlaces p ∪ primes B.U.toSubgroup fun w : B.Places Q => B.marked w.1 w.2)) b := hb.1
  have hτ : (baseLayerConj hB g (inK _ (B'.marked w'.1 w'.2).τ)).1 = g.1⁻¹ * ((B'.lift w'.2).1 * w'.1.1.τ * (B'.lift w'.2).1⁻¹) * g :=
    congrArg (g.1⁻¹ * · * g.1) ((V.fixed h').coe_τ w')
  by_cases hq : w'.1.1 ∈ Q
  · obtain ⟨w, h1, h2⟩ : ∃ w : B.Places Q, w.1.1 = w'.1.1 ∧ w.2 = (B.toGal g)⁻¹ * Layer.res hB w'.2 := ⟨(⟨_, hq⟩, _), rfl, rfl⟩
    have hs (s : B.Places Q → M) : mvec (pullMat Q Q' V.R hB g) s w' = s w := by
      simp only [mvec, pullMat, of_apply, ← h1, ← h2, ← Subtype.ext_iff, ← Prod.ext_iff]; simp
    obtain ⟨m, hm⟩ : ∃ m, along M (V.ρ (B.lift w.2) *ᵥ Pi.single 0 1) m = b (inK _ (B.marked w.1 w.2).τ) := hb.2 w
    let k : B.U.toSubgroup := ⟨(g⁻¹ * B'.lift w'.2 * (B.lift w.2)⁻¹ : D.GK), B.toGal_eq_one.1 (by
      rw [map_mul, map_mul, map_inv, map_inv, ← Layer.res_toGal hB (B'.lift _), Layer.toGal_lift, Layer.toGal_lift, ← h2, mul_inv_cancel])⟩
    have e : baseLayerConj hB g (inK _ (B'.marked w'.1 w'.2).τ) = k * inK _ (B.marked w.1 w.2).τ * k⁻¹ := by
      have : (inK B.U.toSubgroup (B.marked w.1 w.2).τ).1 = (B.lift w.2).1 * w.1.1.τ * (B.lift w.2).1⁻¹ := (V.fixed h).coe_τ w
      ext; rw [hτ, Subgroup.coe_mul, Subgroup.coe_mul, this, h1]; simp [k, mul_assoc]
    rw [hs, e, hc.conj k fun v => by rw [MatRep.tensor_apply, (V.fixed h).ρ_τ w, matVec_one], ← hm, dot_along, (V.fixed h).one w,
      one_smul, MatRep.tensor_apply, mv_along, mv_along, mulVec_mulVec, mulVec_mulVec,
      show V.res B k = V.ρ (g⁻¹ * B'.lift w'.2 * (B.lift w.2)⁻¹) from rfl, ← map_mul, ← map_mul]
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
  · have hn (w : B.Places Q) : w.1.1 ≠ w'.1.1 := fun e => hq (e ▸ w.1.2)
    rw [hc.unr _ ⟨(g.1⁻¹ * B'.lift w'.2) • w'.1.1.w, ?_, ?_⟩, mv_zero]
    · simp [mvec, pullMat, hn]
    · rintro (e | e)
      · exact w'.1.1.notMem_pPlaces (Place.smul_mem_pPlaces.1 e)
      obtain ⟨i, k, hk, e⟩ := Set.mem_iUnion.1 e
      refine hn i (h'.distinct _ (hQ i.1.2) _ w'.1.2 ⟨(g.1⁻¹ * B'.lift w'.2)⁻¹ * k * B.lift i.2,
        mul_mem (mul_mem (g⁻¹ * B'.lift w'.2)⁻¹.2 (B.le_K hk)) (B.lift _).2, ?_⟩)
      rw [mul_smul, mul_smul]; exact inv_smul_eq_iff.2 e
    · rw [hτ, Place.mem_I_smul]; simpa [mul_assoc] using w'.1.1.isDeep.isTau.1.1

def Small.cocycleModelHom (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (g : D.GK) :
    (V.residualModelX h).T.Hom (V.residualModelX h').T where
  θ := baseLayerConj hB g
  A _ := V.ρ g
  φ0 := V.ρ g
  α := pullMat Q Q' V.R hB g
  mem M _ _ b hb := ⟨IsContCocycle.transport hb.1 (.mk' (baseLayerConj hB g) fun _ _ => Subtype.ext (by simp [baseLayerConj, mul_assoc]))
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _) (baseLayerConj_mem_inertiaOff h h' hB hQ g)
    (matVecLin M (V.ρ g)) fun x y => by
      have := congrArg (mvec · y) (V.rho_mul_res_baseLayerConj hB g x)
      simp only [matVec_mul] at this
      exact this, fun w => ⟨_, (V.pull_τ h h' hB hQ g hb w).symm⟩⟩
  comm0 x := by
    change (V.res B' x - 1) * V.ρ g = V.ρ g * (V.res B (baseLayerConj hB g x) - 1)
    rw [sub_mul, mul_sub, one_mul, mul_one, V.rho_mul_res_baseLayerConj]
  comm1 M _ _ b hb w := by
    have := congrArg (dot (V.ρ (B'.lift w.2)⁻¹ 0)) (V.pull_τ h h' hB hQ g hb w)
    rw [dot_along, (V.fixed h').one w, one_smul] at this
    exact this

theorem Small.pull_τS (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (t : Bool) {M : Type} [AddCommGroup M]
    [Module V.R M] {b} (hb : b ∈ (V.residualModelS h t).T.F M) (w' : B'.Places Q') :
    b ((V.residualModelS h' t).T.τ w') = along M (V.ρ (B'.lift w'.2) *ᵥ Pi.single 0 1)
      (mvec (pullMat Q Q' V.R hB 1) (fun w => dot ((V.residualModelS h t).T.ℓ w) (b ((V.residualModelS h t).T.τ w))) w') := by
  have := V.pull_τ h h' hB hQ 1 ((V.residualModelS h t).mem b hb).1 w'
  rw [map_one, matVec_one] at this
  exact (congrArg (fun z => b (_, z)) (baseLayerConj_one_smul hB _ _)).symm.trans this

def Small.symbolModelHom (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (t : Bool) :
    (V.residualModelS h t).T.Hom (V.residualModelS h' t).T where
  θ z := z
  A _ := 1
  φ0 := 0
  α := pullMat Q Q' V.R hB 1
  mem M _ _ b hb := by
    simp only [matVec_one]
    have s : IsSymbol V.R ((V.res B).tensor M) _ (D.side t).ConjugatePlaces b := hb.1
    exact ⟨⟨s.zero, s.add, fun g => s.equiv ⟨g, hB g.2⟩,
      fun z hz g hg => baseLayerConj_one_smul hB g z ▸ s.unr z hz _ (baseLayerConj_mem_inertiaOff h h' hB hQ 1 g hg),
      fun z hz => (s.cont z hz).comp (f := fun g : B'.U.toSubgroup => ⟨g, hB g.2⟩) (continuous_subtype_val.subtype_mk _)⟩,
      fun w => ⟨_, (V.pull_τS h h' hB hQ t hb w).symm⟩⟩
  comm0 _ := Subsingleton.elim _ _
  comm1 M _ _ b hb w := by
    rw [matVec_one, V.pull_τS h h' hB hQ t hb, dot_along, (V.residualModelS h' t).ℓ_eq, (V.fixed h').one w, one_smul]

end ArtinSoluble.R.ModelComparison₂
