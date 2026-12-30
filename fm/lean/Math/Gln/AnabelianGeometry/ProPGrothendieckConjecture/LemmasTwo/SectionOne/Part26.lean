import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] {S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P} {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] [Pf D]
  {Y : LeafData₃ S (l + 2) D} {O : Subgroup P} {d : AbsoluteGenusZero.Cusp₂ S}
omit [Pf P] [Pf D] in
theorem dv_eq_ite (A : Y.LeafInLayer O) (hd : Y.IsLeafCusp O d) (j j' : Fin (l + 2)) : AbsoluteGenusZero.dv O (Y.a j) d (Y.a j') = if j' = j then 1 else 0 := by
  rw [AbsoluteGenusZero.dv, if_neg fun h : AbsoluteGenusZero.SameCuspClass O (Y.a j') d => hd j' h.symm, sub_zero]
  exact if_congr ⟨A.2.2.2.1 j' j, fun e => by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl⟩ rfl rfl
theorem ps_leaf_mark_eq (A : Y.LeafInLayer O) (hd : Y.IsLeafCusp O d) (K : AbsoluteGenusZero.LayerProperties S O) (tw : ∀ e ψ, AbsoluteGenusZero.IsCuspCharacter O e ψ → ψ (Y.i (Y.T.c Y.z (ofAdd Y.u.1))) = -∑ j, e (Y.a j)) (j : Fin (l + 2)) (k : Fin (l + 2 + 1)) (τ : ℤ_[p]) :
    AbsoluteGenusZero.ps O (Y.a j) d (Y.i (Y.T.c k (ofAdd τ))) = τ * (Y.u⁻¹ : ℤ_[p]ˣ) * (if k = Y.z then -1 else if k = Y.z.succAbove j then 1 else 0) := by
  have s := K.ps (Y.a j) d
  refine (continuous_additive_padicInt_linear (f := fun τ => AbsoluteGenusZero.ps O (Y.a j) d (Y.i (Y.T.c k (ofAdd τ)))) (s.1.comp_continuous (Y.i.continuous.comp ((Y.T.c k).continuous.comp continuous_ofAdd)) fun _ => A.2.1 _)
    (fun a b => by rw [ofAdd_add, map_mul, map_mul, s.2.1 _ (A.2.1 _) _ (A.2.1 _)]) Y.u τ).trans ?_
  congr 1
  show AbsoluteGenusZero.ps O (Y.a j) d (Y.i (Y.T.c k (ofAdd Y.u.1))) = _
  by_cases kz : k = Y.z
  · rw [if_pos kz, kz, tw _ _ s]
    simp only [dv_eq_ite A hd]
    simp
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq kz
    rw [if_neg kz, ← A.2.2.1 j', s.2.2, dv_eq_ite A hd]
    exact if_congr ⟨fun e => by rw [e], fun e => Fin.succAbove_right_injective e⟩ rfl rfl
end
theorem retractionAndMarks_of_stepOffLeaf (tw : StepOffLeaf) : RetractionAndMarks := by
  intro p _ n P _ _ _ S l D _ _ _ Y O A d hd
  obtain ⟨-, K, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P S O A.1
  obtain ⟨T, ρ, R⟩ := exists_isTransversalRetraction A hd
  have hk := ker_rho_eq_closure A R
  have tw2 := (tw p n P S l D Y O A).2
  refine ⟨ρ, ⟨R.ct, rho_eq_of_eq_i A R, hk⟩, fun β kp x y hy hx => rho_eq_one_of_kp R hk β kp x y hy hx, fun y w hw ⟨j₀, u₀⟩ => ?_⟩
  have s := fun j => K.ps (Y.a j) d
  have fa : ∀ j, w j = AbsoluteGenusZero.ps O (Y.a j) d (Y.i (ρ y)) := fun j => by
    rw [hw, apply_i_rho_eq_of_ps A K R (s j) fun c oc cd => by simp [AbsoluteGenusZero.dv, oc j, cd]]
  refine ⟨maxCyc_of_isUnit_character Y.T.pro (φ := fun x => AbsoluteGenusZero.ps O (Y.a j₀) d (Y.i x)) ((s j₀).1.comp_continuous Y.i.continuous A.2.1) (fun a b => by rw [map_mul, (s j₀).2.1 _ (A.2.1 _) _ (A.2.1 _)])
    (show IsUnit (AbsoluteGenusZero.ps O (Y.a j₀) d (Y.i (ρ y))) from fa j₀ ▸ u₀), fun hm => ?_⟩
  obtain ⟨H, hH, yH⟩ := Set.mem_sUnion.1 hm
  rcases Set.mem_insert_iff.1 hH with rfl | ⟨k, q, rfl⟩
  · exfalso
    have y1 : ρ y = 1 := yH
    rw [fa, y1, map_one, (s j₀).one] at u₀
    exact not_isUnit_zero u₀
  obtain ⟨τ, hτ⟩ := yH
  have hτ' : ρ y = q * Y.T.c k τ * q⁻¹ := hτ.symm
  have W : ∀ j, w j = toAdd τ * (Y.u⁻¹ : ℤ_[p]ˣ) * (if k = Y.z then -1 else if k = Y.z.succAbove j then 1 else 0) := fun j => by
    rw [fa, hτ', map_mul, map_mul, map_inv, (s j).cj (A.2.1 _) (A.2.1 _)]
    exact ps_leaf_mark_eq A hd K tw2 j k (toAdd τ)
  have g1 : (y : P) = AbsoluteGenusZero.gn O d → ∀ j, w j = -1 := fun e j => by
    rw [hw, e, (s j).2.2]
    simp [AbsoluteGenusZero.dv, hd j, show AbsoluteGenusZero.SameCuspClass O d d from AbsoluteGenusZero.SameCuspClass.rfl]
  by_cases kz : k = Y.z
  · refine ⟨Or.inl fun j j' => by rw [W, W, if_pos kz, if_pos kz], fun e y' hy' => ?_⟩
    have ey : y' = y := Subtype.ext (hy'.trans e.symm)
    have h1 := (W j₀).symm.trans (g1 e j₀)
    rw [if_pos kz] at h1
    have h3 : toAdd τ * (Y.u⁻¹ : ℤ_[p]ˣ) = 1 := by linear_combination -h1
    have h2 : toAdd τ = Y.u.1 := by
      calc toAdd τ = toAdd τ * (Y.u⁻¹ : ℤ_[p]ˣ) * Y.u.1 := by rw [mul_assoc, Units.inv_mul, mul_one]
        _ = _ := by rw [h3, one_mul]
    rw [ey, hτ', kz]
    exact (isConj_iff.2 ⟨q, by rw [← h2]; rfl⟩).symm
  · obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq kz
    have z0 : ∀ j' ≠ j₁, w j' = 0 := fun j' hj => by rw [W, if_neg kz, if_neg fun e => hj (Fin.succAbove_right_injective e).symm, mul_zero]
    refine ⟨Or.inr ⟨j₁, z0⟩, fun e => ?_⟩
    obtain ⟨j', hj⟩ := exists_ne j₁
    exact absurd ((z0 j' hj).symm.trans (g1 e j')) (by simp)
end ProPGrothendieck.MotivicMarkedExtensions
