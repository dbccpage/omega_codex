import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.AlternatingUncurry

set_option autoImplicit false
open Equiv
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.OmegaLeibnizWedge

variable {E F1 F2 G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup F2] [NormedSpace ℝ F2]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {d q : ℕ}

theorem update_castAdd_comp_castAdd [DecidableEq (Fin (d + q))] (m : Fin (d + q) → E) (i : Fin d) (z : E) :
    (fun k => Function.update m (Fin.castAdd q i) z (Fin.castAdd q k)) =
      Function.update (fun k => m (Fin.castAdd q k)) i z := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne]
    exact fun h => hk (Fin.castAdd_injective _ _ h)

theorem update_castAdd_comp_natAdd [DecidableEq (Fin (d + q))] (m : Fin (d + q) → E) (i : Fin d) (z : E) :
    (fun k => Function.update m (Fin.castAdd q i) z (Fin.natAdd d k)) =
      fun k => m (Fin.natAdd d k) := by
  funext k
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem update_natAdd_comp_natAdd [DecidableEq (Fin (d + q))] (m : Fin (d + q) → E) (i : Fin q) (z : E) :
    (fun k => Function.update m (Fin.natAdd d i) z (Fin.natAdd d k)) =
      Function.update (fun k => m (Fin.natAdd d k)) i z := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne]
    exact fun h => hk (Fin.natAdd_injective _ _ h)

theorem update_natAdd_comp_castAdd [DecidableEq (Fin (d + q))] (m : Fin (d + q) → E) (i : Fin q) (z : E) :
    (fun k => Function.update m (Fin.natAdd d i) z (Fin.castAdd q k)) =
      fun k => m (Fin.castAdd q k) := by
  funext k
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

def prodML (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1) (C : E [⋀^Fin q]→L[ℝ] F2) :
    MultilinearMap ℝ (fun _ : Fin (d + q) => E) G where
  toFun v := Bp (A (fun i => v (Fin.castAdd q i))) (C (fun j => v (Fin.natAdd d j)))
  map_update_add' m i x y := by
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · simp [update_castAdd_comp_castAdd, update_castAdd_comp_natAdd, map_add]
    · simp [update_natAdd_comp_natAdd, update_natAdd_comp_castAdd, map_add]
  map_update_smul' m i c x := by
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · simp [update_castAdd_comp_castAdd, update_castAdd_comp_natAdd, map_smul]
    · simp [update_natAdd_comp_natAdd, update_natAdd_comp_castAdd, map_smul]

def wedgeAlternation (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1) (C : E [⋀^Fin q]→L[ℝ] F2) :
    E [⋀^Fin (d + q)]→ₗ[ℝ] G :=
  MultilinearMap.alternatization (prodML Bp A C)

theorem wedgeAlternation_apply (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1)
    (C : E [⋀^Fin q]→L[ℝ] F2) (v : Fin (d + q) → E) :
    wedgeAlternation Bp A C v = ∑ σ : Perm (Fin (d + q)), Perm.sign σ •
      Bp (A (fun i => v (σ (Fin.castAdd q i)))) (C (fun j => v (σ (Fin.natAdd d j)))) := by
  simp [wedgeAlternation, MultilinearMap.alternatization_apply, prodML]

theorem wedgeAlternation_bound (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1)
    (C : E [⋀^Fin q]→L[ℝ] F2) (v : Fin (d + q) → E) :
    ‖wedgeAlternation Bp A C v‖ ≤ ((d + q).factorial * ‖Bp‖ * ‖A‖ * ‖C‖) * ∏ i, ‖v i‖ := by
  rw [wedgeAlternation_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Perm (Fin (d + q)), ‖Perm.sign σ •
      Bp (A (fun i => v (σ (Fin.castAdd q i)))) (C (fun j => v (σ (Fin.natAdd d j))))‖ ≤
      ‖Bp‖ * ‖A‖ * ‖C‖ * ∏ i, ‖v i‖ := by
    intro σ
    have hs : ∀ x : G, ‖Perm.sign σ • x‖ = ‖x‖ := by
      intro x
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [hs]
    calc _ ≤ ‖Bp‖ * ‖A (fun i => v (σ (Fin.castAdd q i)))‖ * ‖C (fun j => v (σ (Fin.natAdd d j)))‖ :=
          Bp.le_opNorm₂ _ _
      _ ≤ ‖Bp‖ * (‖A‖ * ∏ i, ‖v (σ (Fin.castAdd q i))‖) * (‖C‖ * ∏ j, ‖v (σ (Fin.natAdd d j))‖) := by
          gcongr
          · exact A.le_opNorm _
          · exact C.le_opNorm _
      _ = ‖Bp‖ * ‖A‖ * ‖C‖ * ∏ k, ‖v (σ k)‖ := by
          rw [Fin.prod_univ_add]; ring
      _ = ‖Bp‖ * ‖A‖ * ‖C‖ * ∏ i, ‖v i‖ := by
          rw [Equiv.prod_comp σ (fun k => ‖v k‖)]
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

def wedge (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1) (C : E [⋀^Fin q]→L[ℝ] F2) :
    E [⋀^Fin (d + q)]→L[ℝ] G :=
  (wedgeAlternation Bp A C).mkContinuous _ (wedgeAlternation_bound Bp A C)

theorem wedge_apply (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1)
    (C : E [⋀^Fin q]→L[ℝ] F2) (v : Fin (d + q) → E) :
    wedge Bp A C v = ∑ σ : Perm (Fin (d + q)), Perm.sign σ •
      Bp (A (fun i => v (σ (Fin.castAdd q i)))) (C (fun j => v (σ (Fin.natAdd d j)))) :=
  wedgeAlternation_apply Bp A C v

theorem wedge_bilin (Bp : F1 →L[ℝ] F2 →L[ℝ] G) :
    IsBoundedBilinearMap ℝ (fun x : (E [⋀^Fin d]→L[ℝ] F1) × (E [⋀^Fin q]→L[ℝ] F2) =>
      wedge Bp x.1 x.2) where
  add_left A A' C := by
    ext v; simp [wedge_apply, Finset.sum_add_distrib, smul_add]
  smul_left c A C := by
    ext v; simp [wedge_apply, Finset.smul_sum, smul_comm c]
  add_right A C C' := by
    ext v; simp [wedge_apply, Finset.sum_add_distrib, smul_add]
  smul_right c A C := by
    ext v; simp [wedge_apply, Finset.smul_sum, smul_comm c]
  bound := by
    refine ⟨(d + q).factorial * ‖Bp‖ + 1, by positivity, fun A C => ?_⟩
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (wedgeAlternation_bound Bp A C v).trans ?_
    gcongr
    linarith

theorem wedge_contDiffOn {U : Set E} (Bp : F1 →L[ℝ] F2 →L[ℝ] G)
    {T : E → E [⋀^Fin d]→L[ℝ] F1} {η : E → E [⋀^Fin q]→L[ℝ] F2}
    (hT : ContDiffOn ℝ ∞ T U) (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (fun p => wedge Bp (T p) (η p)) U := by
  have h := (wedge_bilin (E := E) (d := d) (q := q) Bp).contDiff.comp_contDiffOn (hT.prodMk hη)
  exact h

end ArtinGaloisProofs.OmegaLeibnizWedge

end
