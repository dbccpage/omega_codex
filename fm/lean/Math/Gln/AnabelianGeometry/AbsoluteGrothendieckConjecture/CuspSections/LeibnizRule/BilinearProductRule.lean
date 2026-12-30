import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeUnique
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main

namespace AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def leib_bil (c : K → I → J → ℤ) (x : I → ℂ_[p]) (y : J → ℂ_[p]) : K → ℂ_[p] :=
  fun k => ∑ i, ∑ j, (c k i j : ℂ_[p]) * (x i * y j)

theorem leib_bil_add_left (c : K → I → J → ℤ) (x x' : I → ℂ_[p]) (y : J → ℂ_[p]) :
    leib_bil p c (x + x') y = leib_bil p c x y + leib_bil p c x' y := by
  funext k
  simp only [leib_bil, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem leib_bil_add_right (c : K → I → J → ℤ) (x : I → ℂ_[p]) (y y' : J → ℂ_[p]) :
    leib_bil p c x (y + y') = leib_bil p c x y + leib_bil p c x y' := by
  funext k
  simp only [leib_bil, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem leib_bil_smul_left (c : K → I → J → ℤ) (a : ℂ_[p]) (x : I → ℂ_[p]) (y : J → ℂ_[p]) :
    leib_bil p c (a • x) y = a • leib_bil p c x y := by
  funext k
  simp only [leib_bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem leib_bil_smul_right (c : K → I → J → ℤ) (a : ℂ_[p]) (x : I → ℂ_[p]) (y : J → ℂ_[p]) :
    leib_bil p c x (a • y) = a • leib_bil p c x y := by
  funext k
  simp only [leib_bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem leib_smul_bil (σ : padicInertiaSubgroup p) (c : K → I → J → ℤ) (x : I → ℂ_[p]) (y : J → ℂ_[p]) :
    (fun k => σ • leib_bil p c x y k) =
      leib_bil p c (fun i => σ • x i) (fun j => σ • y j) := by
  funext k
  show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (∑ i, ∑ j, (c k i j : ℂ_[p]) * (x i * y j)) = _
  simp only [map_sum, map_mul, map_intCast]
  rfl

theorem leib_diff (H H1 H2 H3 : Subgroup (padicInertiaSubgroup p)) (V1 : padicInertiaSubgroup p → I → I → ℂ_[p])
    (V2 : padicInertiaSubgroup p → J → J → ℂ_[p]) (V3 : padicInertiaSubgroup p → K → K → ℂ_[p]) (c : K → I → J → ℤ)
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH3 : H ≤ H3)
    (hM : ∀ σ ∈ H, ∀ x y, infiniteMatrixMulVec p (V3 σ) (leib_bil p c x y) =
      leib_bil p c (infiniteMatrixMulVec p (V1 σ) x) (infiniteMatrixMulVec p (V2 σ) y))
    {x wx : I → ℂ_[p]} {y wy : J → ℂ_[p]} (hx : hasSenDerivAt p H1 V1 x wx)
    (hy : hasSenDerivAt p H2 V2 y wy) :
    hasSenDerivAt p H3 V3 (leib_bil p c x y) (leib_bil p c wx y + leib_bil p c x wy) := by
  obtain ⟨-, Hx, hxo, hxH, hxf, hxt⟩ := hx
  obtain ⟨-, Hy, hyo, hyH, hyf, hyt⟩ := hy
  have hr : ∀ σ ∈ H, ∀ x y, semilinearMatrixAction p V3 σ (leib_bil p c x y) =
      leib_bil p c (semilinearMatrixAction p V1 σ x) (semilinearMatrixAction p V2 σ y) := by
    intro σ hσ x y
    show infiniteMatrixMulVec p (V3 σ) (fun k => σ • leib_bil p c x y k) = _
    rw [leib_smul_bil, hM σ hσ]
    rfl
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hx ⊓ Hy ⊓ H, ?_, inf_le_right.trans hH3, fun σ hσ h1 => ?_, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hxo.inter hyo).inter hHo
  · obtain ⟨hσxy, hσH⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨hσx, hσy⟩ := Subgroup.mem_inf.1 hσxy
    rw [hr σ hσH x y, hxf σ hσx h1, hyf σ hσy h1]
  · set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hx ⊓ Hy ⊓ H ∧ inertiaCyclotomicChar p σ ≠ 1} with hS
    have tx : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V1 σ x i - x i))
        (𝓝[S] 1) (𝓝 wx) :=
      (tendsto_vectorSupNorm_sub_iff p _ _).1
        (hxt.mono_left (nhdsWithin_mono _ fun σ h =>
          ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 h.1).1).1, h.2⟩))
    have ty : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V2 σ y i - y i))
        (𝓝[S] 1) (𝓝 wy) :=
      (tendsto_vectorSupNorm_sub_iff p _ _).1
        (hyt.mono_left (nhdsWithin_mono _ fun σ h =>
          ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 h.1).1).2, h.2⟩))
    have tr : Tendsto (fun σ => semilinearMatrixAction p V2 σ y) (𝓝[S] 1) (𝓝 y) := by
      have t0 : Tendsto (fun σ => y + (cyclotomicCharCp p σ - 1) •
          fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V2 σ y i - y i))
          (𝓝[S] 1) (𝓝 (y + ((1 : ℂ_[p]) - 1) • wy)) :=
        tendsto_const_nhds.add (((chiC_tendsto p S).sub_const 1).smul ty)
      rw [sub_self, zero_smul, add_zero] at t0
      refine t0.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (cyclotomicCharCp_sub_one_ne_zero p hσ.2), one_mul]
      ring
    have hB : Continuous fun q : (I → ℂ_[p]) × (J → ℂ_[p]) => leib_bil p c q.1 q.2 := by
      unfold leib_bil
      fun_prop
    have t1 := (hB.tendsto (wx, y)).comp (tx.prodMk_nhds tr)
    have t2 := (hB.tendsto (x, wy)).comp ((tendsto_const_nhds (x := x)).prodMk_nhds ty)
    refine (tendsto_vectorSupNorm_sub_iff p _ _).2
      ((t1.add t2).congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_))
    funext k
    simp only [Function.comp, Pi.add_apply]
    rw [hr σ (Subgroup.mem_inf.1 hσ.1).2]
    simp only [leib_bil, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem leib_rule (H H1 H2 H3 : Subgroup (padicInertiaSubgroup p)) (V1 : padicInertiaSubgroup p → I → I → ℂ_[p])
    (V2 : padicInertiaSubgroup p → J → J → ℂ_[p]) (V3 : padicInertiaSubgroup p → K → K → ℂ_[p]) (c : K → I → J → ℤ)
    (Θ1 : I → I → ℂ_[p]) (Θ2 : J → J → ℂ_[p]) (Θ3 : K → K → ℂ_[p])
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH3 : H ≤ H3)
    (hM : ∀ σ ∈ H, ∀ x y, infiniteMatrixMulVec p (V3 σ) (leib_bil p c x y) =
      leib_bil p c (infiniteMatrixMulVec p (V1 σ) x) (infiniteMatrixMulVec p (V2 σ) y))
    (hD1 : isSenDerivMatrix p H1 V1 Θ1) (hD2 : isSenDerivMatrix p H2 V2 Θ2)
    (hD3 : isSenDerivMatrix p H3 V3 Θ3) (x : I → ℂ_[p]) (y : J → ℂ_[p]) :
    infiniteMatrixMulVec p Θ3 (leib_bil p c x y) =
      leib_bil p c (infiniteMatrixMulVec p Θ1 x) y + leib_bil p c x (infiniteMatrixMulVec p Θ2 y) := by
  let P1 : (I → ℂ_[p]) → Prop := fun u => ∃ w, hasSenDerivAt p H1 V1 u w
  let P2 : (J → ℂ_[p]) → Prop := fun u => ∃ w, hasSenDerivAt p H2 V2 u w
  have hd1 : ∀ v : I → ℂ_[p], ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p])
      (u : Fin k → I → ℂ_[p]), (∀ l, P1 (u l)) ∧ vectorSupNorm p (v - ∑ l, a l • u l) < ε := by
    intro v ε hε
    obtain ⟨k, a, u, hu, hlt⟩ := hD1.2 v (tendsto_cofinite_zero_of_finite p v) ε hε
    exact ⟨k, a, u, fun l => (hu l).2, hlt⟩
  have hd2 : ∀ v : J → ℂ_[p], ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p])
      (u : Fin k → J → ℂ_[p]), (∀ l, P2 (u l)) ∧ vectorSupNorm p (v - ∑ l, a l • u l) < ε := by
    intro v ε hε
    obtain ⟨k, a, u, hu, hlt⟩ := hD2.2 v (tendsto_cofinite_zero_of_finite p v) ε hε
    exact ⟨k, a, u, fun l => (hu l).2, hlt⟩
  let F : (I → ℂ_[p]) → (J → ℂ_[p]) → K → ℂ_[p] := fun x y =>
    infiniteMatrixMulVec p Θ3 (leib_bil p c x y) -
      (leib_bil p c (infiniteMatrixMulVec p Θ1 x) y + leib_bil p c x (infiniteMatrixMulVec p Θ2 y))
  have h0 : ∀ x y, P1 x → P2 y → F x y = 0 := by
    rintro x y ⟨wx, hx⟩ ⟨wy, hy⟩
    have e := hD3.1 _ _ (tendsto_cofinite_zero_of_finite p _) (leib_diff p H H1 H2 H3 V1 V2 V3 c hHo hH3 hM hx hy)
    simp only [F]
    rw [← e, ← hD1.1 _ _ (tendsto_cofinite_zero_of_finite p _) hx, ← hD2.1 _ _ (tendsto_cofinite_zero_of_finite p _) hy, sub_self]
  let Lx : (J → ℂ_[p]) → K → (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun y k =>
    { toFun := fun x => F x y k
      map_add' := fun x x' => by
        simp only [F, leib_bil_add_left, infiniteMatrixMulVec_add, Pi.add_apply, Pi.sub_apply]
        abel
      map_smul' := fun a x => by
        simp only [F, leib_bil_smul_left, infiniteMatrixMulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let Ly : (I → ℂ_[p]) → K → (J → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun x k =>
    { toFun := fun y => F x y k
      map_add' := fun y y' => by
        simp only [F, leib_bil_add_right, infiniteMatrixMulVec_add, Pi.add_apply, Pi.sub_apply]
        abel
      map_smul' := fun a y => by
        simp only [F, leib_bil_smul_right, infiniteMatrixMulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hA : ∀ y, P2 y → ∀ x, F x y = 0 := by
    intro y hy x
    funext k
    exact linearMap_eq_zero_of_dense_span p P1 hd1 (Lx y k) (fun u hu => congrFun (h0 u y hu hy) k) x
  have hB : F x y = 0 := by
    funext k
    exact linearMap_eq_zero_of_dense_span p P2 hd2 (Ly x k) (fun u hu => congrFun (hA u hu x) k) y
  exact sub_eq_zero.1 hB

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule
