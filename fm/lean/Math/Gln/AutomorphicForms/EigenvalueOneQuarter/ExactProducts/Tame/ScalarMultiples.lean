import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.RayLatticesBalls

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

section Helpers

variable {P : PlaceModule O}

private theorem colDiag_apply (a : ρ → O) (x : ι × ρ → P.Carrier) (y) :
    (colDiag ι a).onTuples _ x y = a y.2 • x y := by
  simp [colDiag, onTuples_apply, diagonal_apply, ite_smul]

private theorem smul_mem_sub {D : P.Sub ι} (a : O) {x} (hx : x ∈ D) : a • x ∈ D :=
  (points D).smul_mem a hx

private theorem relVal_colPi (E E' : ρ → P.Sub ι) :
    relVal (colPi E) (colPi E') = ∑ j, relVal (E j) (E' j) := by
  simp only [relVal, colPi, Sub.pi_inf_pi, val_pi, Finset.sum_sub_distrib]

private theorem switch_ge {D Y : P.Sub ι} {Λ : P.Sub (ι × ρ)} (le : Λ ≤ colPi fun _ : ρ => Y)
    {a : ρ → O} (unit : ∀ j, IsUnit (a j)) :
    val Λ + card ρ * relVal D Y ≤ val ((colPi fun _ : ρ => D).mapSup (colDiag ι a) Λ) := by
  choose b hb using fun j => (unit j).exists_right_inv
  have below : (colPi fun _ : ρ => D) ≤ (colPi fun _ : ρ => D).mapSup (colDiag ι a) Λ := by
    refine Sub.le_def.2 fun x hx => Sub.mem_mapSup.2
      ⟨fun z => b z.2 • x z, mem_colPi.2 fun j => smul_mem_sub (b j) (mem_colPi.1 hx j), 0,
        zero_mem _, ?_⟩
    funext z
    rw [add_zero, colDiag_apply, smul_smul, hb, one_smul]
  have h₁ := val_mono (sup_le below (Sub.right_le_mapSup ..))
  have h₂ := relVal_mono (le_refl (colPi fun _ : ρ => D)) le
  rw [relVal_colPi, relVal_eq_val_sup_sub _ Λ, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h₂
  linarith

private theorem switch_le {D Y : P.Sub ι} {D' : ρ → P.Sub ι} {Λ : P.Sub (ι × ρ)}
    (le : (colPi fun _ : ρ => Y) ≤ Λ) {a : ρ → O} (maps : ∀ j, ∀ x ∈ D, a j • x ∈ D' j) :
    val ((colPi fun _ : ρ => D).mapSup (colDiag ι a) Λ) ≤ val Λ + ∑ j, relVal (D' j) Y := by
  have above : (colPi fun _ : ρ => D).mapSup (colDiag ι a) Λ ≤ colPi D' ⊔ Λ := by
    refine Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left ?_, le_sup_right⟩
    refine Sub.mem_hom.2 fun x hx => mem_colPi.2 fun j => ?_
    simp only [colDiag_apply]
    exact maps j _ (mem_colPi.1 hx j)
  have h₁ := val_mono above
  have h₂ := relVal_mono (le_refl (colPi D')) le
  rw [relVal_colPi, relVal_eq_val_sup_sub _ Λ] at h₂
  linarith

private theorem pow_mem_Icc {φ ψ : ℝ} {U : P.Sub Unit}
    (mem : U ∈ Set.Icc (P.ball φ Unit) (P.ball ψ Unit)) :
    U.pow ι ∈ Set.Icc (P.ball φ ι) (P.ball ψ ι) := by
  rw [ball_eq_box (ι := ι), ball_eq_box (ι := ι)]
  exact ⟨Sub.box_mono fun _ => mem.1, Sub.box_mono fun _ => mem.2⟩

private theorem smul_mem_ball {a : O} {e : ℝ} (order : HasOrderGE f a e) {φ : ℝ} {x}
    (hx : x ∈ hf.place.ball φ ι) : a • x ∈ hf.place.ball (φ + e) ι := by
  have maps := smul_mem_lattice_hom hf order (0, -φ)
  rw [show ((0 : PartitionProfile), -φ).2 - e = -(φ + e) by ring, hf.lattice_zero_neg,
    hf.lattice_zero_neg] at maps
  rw [ball_eq_box, Sub.mem_box] at hx ⊢
  intro i
  have := Sub.mem_hom.1 maps _ (Sub.mem_toSubmodule.1 (hx i))
  rw [onTuples_smul, onTuples_one] at this
  exact this

end Helpers

variable (s : Bool) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {c : ℕ} (t : ℕ)
  {A : κ → hf.place.Sub Unit}
  (mem : ∀ i, A i ∈ Set.Icc (hf.place.ball c Unit) (hf.place.ball (-(c : ℝ)) Unit)) {a : ρ → O}
include hv mem

private theorem arr_true_rayLattice_mem_Icc : arr true (evenSiteLattice hf S (c + t)) v A ∈ Set.Icc
    (colPi fun _ : ρ => evenSiteLattice hf S (c + t)) (colPi fun _ : ρ => hf.place.ball (-(c + t)) ι) :=
  img_colPi_mem_Icc hv fun i => ⟨le_sup_left, sup_le
    (by simpa only [Nat.cast_add] using (rayLattice_mem_Icc_ball hf S (c + t)).2)
    ((pow_mem_Icc (mem i)).2.trans (ball_antitone (by simp)))⟩

private theorem arr_false_rayLattice_mem_Icc : arr false (evenSiteLattice hf S (c + t)) v A ∈ Set.Icc
    (colPi fun _ : ρ => evenSiteLattice hf S (c + t) ⊓ hf.place.ball c ι)
    (colPi fun _ : ρ => evenSiteLattice hf S (c + t)) :=
  img_colPi_mem_Icc hv fun i => ⟨inf_le_inf_left _ (pow_mem_Icc (mem i)).1, inf_le_left⟩

theorem le_val_filler (unit : ∀ j, IsUnit (a j)) :
    val (arr s (evenSiteLattice hf S (c + t)) v A) + mass S (!s) * (card ρ * t) ≤
      val ((colPi fun _ : ρ => filler hf S s c t).mapSup (colDiag ι a)
        (arr s (evenSiteLattice hf S (c + t)) v A)) := by
  cases s
  · refine le_of_eq_of_le ?_ (switch_ge (arr_false_rayLattice_mem_Icc hf S hv t mem).2 unit)
    have h := logVolume_rayLattice_sup_ball hf S (m := c + t) (k := c) (by rw [abs_le]; omega)
    simp only [filler, mass, cond_false, cond_true, Bool.not_false, relVal_eq_val_sup_sub]
    rw [Int.cast_natCast, sup_comm] at h
    rw [h, logVolume_rayLattice]
    push_cast
    ring
  · refine le_of_eq_of_le ?_ (switch_ge (arr_true_rayLattice_mem_Icc hf S hv t mem).2 unit)
    have h := logVolume_rayLattice_inf_ball hf S (m := c + t + t) (k := -(c + t)) (by rw [abs_le]; omega)
    simp only [filler, mass, cond_false, cond_true, Bool.not_true, relVal]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast] at h
    rw [h, logVolume_rayLattice]
    push_cast
    ring

theorem val_filler_le {e : ρ → ℕ} (order : ∀ j, HasOrderGE f (a j) (e j)) (le : ∀ j, e j ≤ t) :
    val ((colPi fun _ : ρ => filler hf S s c t).mapSup (colDiag ι a)
        (arr s (evenSiteLattice hf S (c + t)) v A)) ≤
      val (arr s (evenSiteLattice hf S (c + t)) v A) + mass S (!s) * (card ρ * t - ∑ j, (e j : ℝ)) := by
  have total : mass S (!s) * (card ρ * t - ∑ j, (e j : ℝ)) = ∑ j, mass S (!s) * (t - e j) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [total]
  cases s
  · refine (switch_le (D' := fun j => hf.place.ball (c + e j) ι) (arr_false_rayLattice_mem_Icc hf S hv t mem).1
      fun j x hx => smul_mem_ball hf (order j) hx).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    have hj := le j
    have h := logVolume_rayLattice_sup_ball hf S (m := c + t) (k := c + e j) (by rw [abs_le]; omega)
    simp only [Int.cast_add, Int.cast_natCast] at h
    rw [relVal_inf_eq_of_le (ball_antitone (by simp)), relVal_eq_val_sup_sub, sup_comm, h,
      logVolume_rayLattice]
    simp only [mass, cond_true, Bool.not_false]
    push_cast
    ring
  · refine (switch_le
      (D' := fun j => evenSiteLattice hf S (c + t + t) ⊓ hf.place.ball (-((c + t + t : ℕ) : ℝ) + e j) ι)
      (arr_true_rayLattice_mem_Icc hf S hv t mem).1 fun j x hx => Sub.mem_inf.2 ⟨smul_mem_sub _ hx,
        smul_mem_ball hf (order j) (Sub.le_def.1 (rayLattice_mem_Icc_ball hf S _).2 x hx)⟩).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    have hj := le j
    have hj' : (e j : ℝ) ≤ t := mod_cast hj
    have h := logVolume_rayLattice_inf_ball hf S (m := c + t + t) (k := -(c + t + t : ℕ) + e j)
      (by rw [abs_le]; omega)
    have h' := logVolume_rayLattice_inf_ball hf S (m := c + t + t) (k := -(c + t : ℕ)) (by rw [abs_le]; omega)
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast] at h h'
    have below : evenSiteLattice hf S (c + t + t) ⊓ hf.place.ball (-((c + t : ℕ) : ℝ)) ι ≤ evenSiteLattice hf S (c + t) :=
      ((inf_comm ..).trans_le le_sup_left).trans_eq (clamp_rayLattice hf S le_self_add)
    refine (relVal_mono le_rfl below).trans_eq ?_
    rw [relVal_of_ge (inf_le_inf_left _ (ball_antitone (by push_cast; linarith))), h, h']
    simp only [mass, cond_false, Bool.not_true]
    push_cast
    ring

end ExactProducts
