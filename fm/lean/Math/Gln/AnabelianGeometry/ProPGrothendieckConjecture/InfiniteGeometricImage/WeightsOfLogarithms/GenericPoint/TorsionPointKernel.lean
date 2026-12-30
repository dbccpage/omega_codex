import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.VirtuallySolubleAction
open scoped MvPowerSeries.WithPiTopology Classical
def TorsionPointKernelLifts : Prop := VirtuallySolubleAction.ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ (n J : Type) [Fintype n] [Fintype J] (c : J → ℂ_[p]) (M : J → Matrix n n (MvPowerSeries I ℤ_[p])), VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p] =>
  ∀ ε : MvPowerSeries I ℤ_[p] →+* PowerSeries ℂ_[p], Continuous ε → (∀ i, 1 + PowerSeries.constantCoeff (ε (MvPowerSeries.X i)) = ψ (.ofAdd (Pi.single i 1))) → ∀ v₀ : n → ℂ_[p],
    (∑ j, c j • (M j).map fun f => PowerSeries.constantCoeff (ε f)).mulVec v₀ = 0 → ∃ v : n → PowerSeries ℂ_[p], (∀ a, PowerSeries.constantCoeff (v a) = v₀ a) ∧ (∑ j, c j • (M j).map ε).mulVec v = 0
open Matrix
theorem exists_maximal_minor_map_ne_zero {A R n : Type} [CommRing A] [CommRing R] [Nontrivial R] [Fintype n] (Φ : A →+* R) (M : Matrix n n A) : ∃ (κ : Type) (_ : Fintype κ) (r c : κ → n), Φ (M.submatrix r c).det ≠ 0 ∧
    ∀ i j, Φ (M.submatrix (Sum.elim (fun _ : Unit => i) r) (Sum.elim (fun _ => j) c)).det = 0 := by
  by_contra! h
  have : ∀ m, ∃ (κ : Type) (_ : Fintype κ) (r c : κ → n), Fintype.card κ = m ∧ Φ (M.submatrix r c).det ≠ 0 := fun m => by
    induction m with
    | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, rfl, by simp⟩
    | succ m a =>
      obtain ⟨κ, _, r, c, rfl, a⟩ := a
      obtain ⟨i, j, b⟩ := h κ _ r c a
      exact ⟨Unit ⊕ κ, inferInstance, _, _, by simp [add_comm], by convert b⟩
  obtain ⟨κ, _, r, c, e, a⟩ := this (Fintype.card n + 1)
  obtain ⟨x, y, d, f⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by omega)
  exact a (by rw [det_zero_of_row_eq d (funext fun _ => by simp [f]), map_zero])
theorem exists_kernel_lift_of_bordered_minors_eq_zero {R k n κ : Type} [CommRing R] [CommRing k] [Fintype n] [Fintype κ] (π : R →+* k) (M : Matrix n n R) (r c : κ → n) (u : IsUnit (M.submatrix r c).det)
    (h : ∀ i j, (M.submatrix (Sum.elim (fun _ : Unit => i) r) (Sum.elim (fun _ => j) c)).det = 0) (w : n → R) (o : π ∘ (M *ᵥ w) = 0) : ∃ v, π ∘ v = π ∘ w ∧ M *ᵥ v = 0 := by
  let := invertibleOfIsUnitDet _ u
  have e : M = M * (1 : Matrix n n R).submatrix id c * ⅟(M.submatrix r c) * M.submatrix r id := ext fun i j => by
    have := h i j
    rw [show M.submatrix _ _ = fromBlocks (of fun _ _ => M i j) (of fun _ a => M i (c a)) (of fun b _ => M (r b) j) (M.submatrix r c) from ext (by rintro (_ | _) (_ | _) <;> rfl), det_fromBlocks₂₂, u.mul_right_eq_zero, det_unique] at this
    simpa [mul_apply, one_apply] using sub_eq_zero.1 this
  refine ⟨w - ((1 : Matrix n n R).submatrix id c * ⅟(M.submatrix r c)) *ᵥ (M.submatrix r id *ᵥ w), funext fun a => ?_, by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← e, sub_self]⟩
  rw [Function.comp, Pi.sub_apply, map_sub, π.map_mulVec, show π ∘ (M.submatrix r id *ᵥ w) = 0 from funext fun b => congrFun o (r b), mulVec_zero]
  exact sub_zero _
theorem rk_holds : TorsionPointKernelLifts := by
  intro p _ I _ n J _ _ c M
  let L {R : Type} [CommRing R] [Algebra ℂ_[p] R] (f : MvPowerSeries I ℤ_[p] →+* R) := (MonoidAlgebra.lift ℂ_[p] R _ f.toMonoidHom).toRingHom
  have hL : ∀ {R : Type} [CommRing R] [Algebra ℂ_[p] R] (f : MvPowerSeries I ℤ_[p] →+* R) G, L f G = ∑ j : G.coeff.support, G.coeff j • f j := fun f G => (MonoidAlgebra.lift_apply ..).trans (Finset.sum_coe_sort _ fun j => G.coeff j • f j).symm
  obtain ⟨κ, _, r, s, a, b⟩ := exists_maximal_minor_map_ne_zero (L (MvPowerSeries.map (zC p))) (∑ j, c j • (M j).map (MonoidAlgebra.of ℂ_[p] _))
  have co : ∀ G d, MvPowerSeries.coeff d (L (MvPowerSeries.map (zC p)) G) = ∑ j : G.coeff.support, G.coeff j * zC p (MvPowerSeries.coeff d j.1) := fun G d => by rw [hL, map_sum]; rfl
  obtain ⟨d, a⟩ := not_forall.1 (mt MvPowerSeries.ext a)
  obtain ⟨S, s1, s2⟩ := mk_holds p I _ _ _ d ((co _ d).symm.trans_ne a)
  refine ⟨S, s1, fun ψ m u v ε ce e v₀ z => ?_⟩
  have k : ∀ G, L (MvPowerSeries.map (zC p)) G = 0 → L ε G = 0 := fun G o => by
    have ec : ε ∘ MvPowerSeries.C = fun x => zC p x • 1 := PadicInt.denseRange_natCast.equalizer (ce.comp MvPowerSeries.WithPiTopology.continuous_C) (SurfaceActionWeightCriterion.continuous_zC.smul continuous_const) (funext fun x => by simp [← Algebra.algebraMap_eq_smul_one])
    have := hasSum_sum (s := .univ) fun (j : G.coeff.support) _ => ((MvPowerSeries.WithPiTopology.hasSum_of_monomials_self j.1).map ε ce).const_smul (G.coeff j)
    refine (hL ε G).trans (this.unique (hasSum_zero.congr_fun fun d => ?_))
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((Finset.sum_smul (x := ε (MvPowerSeries.monomial d 1))).symm.trans (by rw [← co G d, o, map_zero, zero_smul]))
    rw [Function.comp, ← mul_one (MvPowerSeries.coeff d j.1), ← smul_eq_mul, map_smul, MvPowerSeries.smul_eq_C_mul (MvPowerSeries.monomial d 1), map_mul ε, show ε _ = _ from congrFun ec _, smul_eq_mul, mul_one, smul_one_mul, mul_smul]
  have mp : (∑ j, c j • (M j).map (MonoidAlgebra.of ℂ_[p] _)).map (L ε) = ∑ j, c j • (M j).map ε := ext fun _ _ => by simp [L, Matrix.sum_apply]
  obtain ⟨w, w1, w2⟩ := exists_kernel_lift_of_bordered_minors_eq_zero PowerSeries.constantCoeff (∑ j, c j • (M j).map ε) r s (PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ (by
      rw [← mp, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hL, map_sum]
      exact s2 ψ m u v (PowerSeries.constantCoeff.comp ε) ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp ce) e)))
    (fun i j => by rw [← mp, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, k _ (b i j)]) (PowerSeries.C ∘ v₀) (funext fun a => (RingHom.map_mulVec ..).trans (Eq.trans (by
      congr 1
      ext
      simp [Matrix.sum_apply]) (congrFun z a)))
  exact ⟨w, congrFun w1, w2⟩
end ProPGrothendieck.SO.F
