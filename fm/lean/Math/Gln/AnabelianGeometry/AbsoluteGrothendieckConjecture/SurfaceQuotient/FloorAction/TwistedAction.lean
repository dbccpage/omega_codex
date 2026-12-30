import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Conjugations

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

def ac_T (κ : W → L.P) (e : MulAut W) (t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h) :
    L.P →ₛₗ[(t : padicIntMvPowerSeries p L.h →+* padicIntMvPowerSeries p L.h)] L.P where
  toFun k := ∑ j, t (k j) • κ (e (L.s j))
  map_add' a b := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum, RingHom.coe_coe]

theorem ac_T_apply (κ : W → L.P) (e : MulAut W) (t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h) (k : L.P) :
    ac_T κ e t k = ∑ j, t (k j) • κ (e (L.s j)) := rfl

theorem ac_T_dot {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y)) (e : MulAut W) (t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h)
    (k : L.P) {φ : W → padicIntMvPowerSeries p L.h} (hφ : ProPSurfaceGroupDuality.IsCoc L.ψ φ) :
    (φ ∘ L.s) ⬝ᵥ ac_T κ e t k = ∑ j, φ (e (L.s j)) * t (k j) := by
  rw [ac_T_apply, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, ← hκ _ φ hφ, smul_eq_mul, mul_comm]

theorem ac_tw {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y)) {e : MulAut W} (he : Continuous e)
    {t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h} (ht : Continuous t.symm)
    (hψ : ∀ y : W, t (L.ψ y) = L.ψ (e y)) {y : W} {k : L.P} (h : L.IsCrossedHomChain y k) : L.IsCrossedHomChain (e y) (ac_T κ e t k) := by
  intro φ hφ
  have h1 := h (fun v => t.symm (φ (e v))) ⟨ht.comp (hφ.1.comp he), fun v w => by
    simp only [map_mul, hφ.2, map_add, ← hψ, RingEquiv.symm_apply_apply]⟩
  have h2 := congrArg t h1
  rw [ac_T_dot hκ e t k hφ]
  simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply] using h2

theorem ac_T_d {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y)) {e : MulAut W}
    {t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h} (hψ : ∀ y : W, t (L.ψ y) = L.ψ (e y)) (k : L.P) :
    L.d (ac_T κ e t k) = t (L.d k) := by
  have h := ac_T_dot hκ e t k (φ := fun v => (L.ψ v : padicIntMvPowerSeries p L.h) - 1)
    ⟨(ac_psi_cont L).sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩
  refine h.trans ?_
  simp only [SurfaceTowerFloor.d, dotProduct, map_sum, map_mul, ProPSurfaceGroupDuality.bd, map_sub, map_one, ← hψ]
  rfl

theorem ac_ext {M : Type} [AddCommGroup M] [Module (padicIntMvPowerSeries p L.h) M] (f g : TT L →+ M)
    (σ : padicIntMvPowerSeries p L.h → padicIntMvPowerSeries p L.h) (hf : ∀ a x, f (a • x) = σ a • f x) (hg : ∀ a x, g (a • x) = σ a • g x)
    (h : ∀ j, f (cl L (Pi.single j 1)) = g (cl L (Pi.single j 1))) (x : TT L) : f x = g x := by
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [pi_eq_sum_univ' k]
  simp only [map_sum, map_smul, hf, hg]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (h j)

theorem ac_d_rel (L : SurfaceTowerFloor p ρ W) : L.d L.rel = 0 := (ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (floor_surfaceRelator_eq_one L)).2.1

section
variable {ι : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h} (hι : ∀ a, ι a = UniformWeightSurfaceGroups.inv p L.h a)
  (hth : ∀ a : Fin L.h → ℤ_[p], ι (th p a) = th p (-a))
include hth

theorem ac_ι_psi (y : W) : ι (L.ψ y) = ((L.ψ y)⁻¹ : (padicIntMvPowerSeries p L.h)ˣ) := by
  rw [← map_inv, L.ψ_eq, L.ψ_eq, hth, Subgroup.coe_inv, ac_ab_inv]

theorem ac_ι_d (w : L.P) : ProPSurfaceGroupDuality.bd L.u⁻¹ ⬝ᵥ (ι ∘ w) = ι (L.d w) := by
  simp only [SurfaceTowerFloor.d, dotProduct, map_sum, map_mul, ProPSurfaceGroupDuality.bd, map_sub, map_one, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ι (L.u j) = _ from ac_ι_psi hth (L.s j)]
  rfl

include hι
omit hth in
theorem ac_b_eq (z w : L.P) : L.b z w = ProPSurfaceGroupDuality.bf L.u z (ι ∘ w) := by
  unfold SurfaceTowerFloor.b
  congr 1
  funext j
  exact (hι _).symm

theorem ac_b_rel (z w : L.P) (hz : L.d z = 0) (hw : L.d w = 0) (c c' : padicIntMvPowerSeries p L.h) :
    L.b (z + c • L.rel) (w + c' • L.rel) = L.b z w := by
  obtain ⟨-, f2, -, -, -, f6, f7, -⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (floor_surfaceRelator_eq_one L)
  have e1 : ProPSurfaceGroupDuality.rho L.u⁻¹ = ι ∘ L.rel := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 _ _ (ι : padicIntMvPowerSeries p L.h →+* padicIntMvPowerSeries p L.h) L.g 0 L.u L.u⁻¹
    (floor_surfaceRelator_eq_one L) fun j => ac_ι_psi hth (L.s j)).1
  have e2 : ι ∘ (w + c' • L.rel) = ι ∘ w + ι c' • (ι ∘ L.rel) := by
    funext j; simp
  have g1 : ProPSurfaceGroupDuality.bf L.u L.rel (ι ∘ w) = 0 := by
    refine (f6 _).trans ?_
    rw [ac_ι_d hth, hw, map_zero]
  have g2 : ProPSurfaceGroupDuality.bf L.u z (ι ∘ L.rel) = 0 := by
    rw [← e1, f7]; exact neg_eq_zero.2 hz
  have g3 : ProPSurfaceGroupDuality.bf L.u L.rel (ι ∘ L.rel) = 0 := by
    rw [← e1, f7]; exact neg_eq_zero.2 f2
  rw [ac_b_eq hι, ac_b_eq hι, e2]
  unfold ProPSurfaceGroupDuality.bf at g1 g2 g3 ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, g1, g2, g3]
  simp

theorem ac_T_b (hy : FloorHypotheses L) (hc : Continuous ι) (hii : ∀ a, ι (ι a) = a) {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y))
    {e : MulAut W} (he : Continuous e) {t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h}
    (hψ : ∀ y : W, t (L.ψ y) = L.ψ (e y)) (hti : ∀ a, t (ι a) = ι (t a))
    (hO : ProPSurfaceGroupDuality.Over p L.s (e ∘ L.s) 1 (Equiv.refl (Fin 0)) (fun _ => 1) Fin.elim0)
    (z w : L.P) (hz : L.d z = 0) (hw : L.d w = 0) : L.b (ac_T κ e t z) (ac_T κ e t w) = t (L.b z w) := by
  have := ac_cpt hy.op
  have key := (ProPSurfaceGroupDuality.surfaceDuality_naturality p W L.g 0 L.s e 1 (Equiv.refl (Fin 0)) Fin.elim0 (proP_of_isOpen_subgroup₃ hy.pro hy.op) (ac_pres L) he
    isUnit_one hO (padicIntMvPowerSeries p L.h) ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 L.h).1 L.ψ (ac_psi_cont L) (padicIntMvPowerSeries p L.h)
    (t : padicIntMvPowerSeries p L.h →+* padicIntMvPowerSeries p L.h) L.u (floor_surfaceRelator_eq_one L) (fun j => hψ (L.s j)) z (ι ∘ w) hz
    (by rw [ac_ι_d hth, hw, map_zero])).2 (ac_T κ e t z) (ι ∘ ac_T κ e t w)
    (fun φ hφ => (ac_T_dot hκ e t z hφ).symm) (fun φ hφ => by
      have h1 := ac_T_dot hκ e t w (φ := fun v => ι (φ v)) ⟨hc.comp hφ.1, fun v v' => by
        simp only [hφ.2, map_add, map_mul, MonoidHom.inv_apply, ← ac_ι_psi hth, hii]⟩
      have h2 := congrArg ι h1
      simp only [dotProduct, map_sum, map_mul, Function.comp_apply, hii, ← hti] at h2
      exact h2.symm)
  rw [ac_b_eq hι, ac_b_eq hι]
  exact key.2.trans (one_smul _ _)
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
