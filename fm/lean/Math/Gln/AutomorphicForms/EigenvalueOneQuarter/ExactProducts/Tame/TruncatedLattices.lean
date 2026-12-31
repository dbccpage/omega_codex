import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.RayLatticesBalls

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] {P : PlaceModule O}

private theorem colPi_sup (E E' : κ → P.Sub ι) :
    colPi E ⊔ colPi E' = colPi fun j => E j ⊔ E' j := Sub.pi_sup_pi

private theorem colPi_inf (E E' : κ → P.Sub ι) :
    colPi E ⊓ colPi E' = colPi fun j => E j ⊓ E' j := Sub.pi_inf_pi

private theorem val_colPi_const (Z : P.Sub ι) : val (colPi fun _ : κ => Z) = card κ * val Z := by
  rw [colPi_const, val_cols]

private theorem val_clamp_sup {c : ℕ} (Y : P.Sub ι) {R : P.Sub ι}
    (mem : R ∈ Set.Icc (P.ball c ι) (P.ball (-(c : ℝ)) ι)) :
    val (clamp c Y ⊔ R) + val (Y ⊔ P.ball (-(c : ℝ)) ι) = val (Y ⊔ R) + c * card ι := by
  have modular := val_sup_add_val_inf (P.ball (-(c : ℝ)) ι) (Y ⊔ R)
  rw [← inf_sup_assoc_of_le Y mem.2, sup_comm, sup_assoc, sup_eq_right.2 mem.2, val_ball] at modular
  rw [clamp, sup_assoc, sup_eq_right.2 mem.1]
  linarith

private theorem clamp_inf {c : ℕ} (Y : P.Sub ι) {R : P.Sub ι}
    (mem : R ∈ Set.Icc (P.ball c ι) (P.ball (-(c : ℝ)) ι)) :
    clamp c Y ⊓ R = Y ⊓ R ⊔ P.ball c ι := by
  rw [clamp, inf_comm, ← inf_sup_assoc_of_le _ mem.1, ← inf_assoc, inf_eq_left.2 mem.2, inf_comm]

private theorem img_sup_ball {t : Matrix ρ κ O} (ht : t.mulVec.Surjective) (X : P.Sub κ) (φ : ℝ) :
    img t (X ⊔ P.ball φ κ) = img t X ⊔ P.ball φ ρ := by
  rw [img_sup ht, ← sup_ball_mapSup X t le_rfl, ← img_sup ht]
  exact (sup_eq_left.2 ((img_ball ht φ).ge.trans (img_mono t le_sup_right))).symm

theorem relativeLogVolume_clamp (s : Bool) (Z : P.Sub ι) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {c : ℕ}
    {A : κ → P.Sub Unit} (mem : ∀ i, A i ∈ Set.Icc (P.ball c Unit) (P.ball (-(c : ℝ)) Unit)) :
    relativeLogVolume s (clamp c Z) v A = relativeLogVolume s Z v A := by
  have pow (i) : (A i).pow ι ∈ Set.Icc (P.ball c ι) (P.ball (-(c : ℝ)) ι) := by
    rw [ball_eq_box (ι := ι), ball_eq_box (ι := ι)]
    exact ⟨Sub.box_mono fun _ => (mem i).1, Sub.box_mono fun _ => (mem i).2⟩
  have base : P.ball 0 ι ∈ Set.Icc (P.ball c ι) (P.ball (-(c : ℝ)) ι) :=
    ⟨ball_antitone c.cast_nonneg, ball_antitone (neg_nonpos.2 c.cast_nonneg)⟩
  cases s
  · let X := img (onRows ι v) (colPi fun i => Z ⊓ (A i).pow ι)
    have hX : X ∈ Set.Icc (colPi fun _ : ρ => Z ⊓ P.ball c ι) (colPi fun _ : ρ => Z) :=
      img_colPi_mem_Icc hv fun i => ⟨inf_le_inf_left _ (pow i).1, inf_le_left⟩
    have sup : img (onRows ι v) (colPi fun i => clamp c Z ⊓ (A i).pow ι) =
        X ⊔ P.ball c (ι × ρ) := by
      rw [← img_sup_ball (onRows_surjective hv), ← colPi_ball, colPi_sup]
      simp only [clamp_inf Z (pow _)]
    have inf : X ⊓ P.ball c (ι × ρ) = colPi fun _ : ρ => Z ⊓ P.ball c ι := by
      rw [← colPi_ball]
      refine le_antisymm ((inf_le_inf_right _ hX.2).trans_eq (colPi_inf _ _)) (le_inf hX.1 ?_)
      exact Sub.pi_mono fun _ => inf_le_right
    have h₁ := val_sup_add_val_inf X (P.ball c (ι × ρ))
    have h₂ := val_sup_add_val_inf (Z ⊓ P.ball 0 ι) (P.ball c ι)
    rw [inf, val_colPi_const, val_ball, Fintype.card_prod, Nat.cast_mul] at h₁
    rw [inf_assoc, inf_eq_right.2 base.1, val_ball] at h₂
    show val (img (onRows ι v) (colPi fun i => clamp c Z ⊓ (A i).pow ι)) -
      card ρ * val (clamp c Z ⊓ P.ball 0 ι) = val X - card ρ * val (Z ⊓ P.ball 0 ι)
    rw [sup, clamp_inf Z base]
    linear_combination h₁ - card ρ * h₂
  · let R := img (onRows ι v) (colPi fun i => (A i).pow ι)
    have hR : R ∈ Set.Icc (P.ball c (ι × ρ)) (P.ball (-(c : ℝ)) (ι × ρ)) := by
      rw [← colPi_ball, ← colPi_ball]
      exact img_colPi_mem_Icc hv pow
    have sup (Y : P.Sub ι) : arr true Y v A = (colPi fun _ : ρ => Y) ⊔ R := by
      rw [arr, colPi_op, colPi_const]
      refine (img_cols_sup_rows hv Y _).trans ?_
      rw [← img_rows hv, rows_box, ← colPi_pow]
    have cl : (colPi fun _ : ρ => clamp c Z) = clamp c (colPi fun _ : ρ => Z) := by
      rw [clamp, clamp, ← colPi_ball, ← colPi_ball, colPi_inf, colPi_sup]
    have h₁ := val_clamp_sup (colPi fun _ : ρ => Z) hR
    have h₂ := val_clamp_sup Z base
    rw [← colPi_ball, colPi_sup, val_colPi_const, Fintype.card_prod, Nat.cast_mul] at h₁
    show val (arr true (clamp c Z) v A) - card ρ * val (clamp c Z ⊔ P.ball 0 ι) =
      val (arr true Z v A) - card ρ * val (Z ⊔ P.ball 0 ι)
    rw [sup, sup, cl]
    linear_combination h₁ - card ρ * h₂

end ExactProducts
