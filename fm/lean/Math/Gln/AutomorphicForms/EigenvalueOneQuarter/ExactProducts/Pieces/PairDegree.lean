import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Parts

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem val_pair_exchange {L : Type*} [Lattice L] [ValuedLattice L] (Z : L) {A A' o H : L}
    (le : o ≤ H) (opposite : (o ⊔ A) ⊓ (o ⊔ A') ≤ o) :
    val (A ⊔ o) - val ((Z ⊔ A) ⊔ (Z ⊔ o)) + val (Z ⊓ H) - val (Z ⊓ A' ⊔ Z ⊓ H) ≤
      val (A ⊔ H) - val ((Z ⊔ A) ⊔ (Z ⊔ H)) + val (Z ⊓ o) - val (Z ⊓ A' ⊔ Z ⊓ o) := by
  have upper : Z ⊓ (A ⊔ o ⊔ A' ⊓ H) ≤ Z ⊓ (A ⊔ H) :=
    inf_le_inf_left _ (sup_le (sup_le_sup_left le _) (inf_le_right.trans le_sup_right))
  have lower : Z ⊓ ((A ⊔ o) ⊓ (A' ⊓ H)) ≤ Z ⊓ (A' ⊓ o) :=
    inf_le_inf_left _ (le_inf (inf_le_right.trans inf_le_left) (le_trans
      (inf_le_inf (sup_comm A o).le (inf_le_left.trans le_sup_right)) opposite))
  have h₁ := val_sup_add_val_inf (Z ⊓ A') (Z ⊓ H)
  have h₂ := val_sup_add_val_inf (Z ⊓ A') (Z ⊓ o)
  rw [← inf_inf_distrib_left] at h₁ h₂
  rw [← sup_sup_distrib_left, ← sup_sup_distrib_left]
  linarith [val_inf_supermodular Z (A ⊔ o) (A' ⊓ H), val_mono upper, val_mono lower,
    val_sup_add_val_inf Z (A ⊔ o), val_sup_add_val_inf Z (A ⊔ H)]

theorem le_of_increments {P Q : ℝ → ℝ} {C d : ℝ}
    (step : ∀ h, 0 < h → ∀ β, P β - Q (β + h) ≤ P (β - h) - Q β) (nonneg : ∀ β, 0 ≤ Q β)
    (bound : ∀ β, P β ≤ C * Real.exp β) (slope : ∀ h, 0 < h → ∀ β, Q (β + h) ≤ Q β + d * h)
    (β : ℝ) : P β ≤ Q β := by
  have near (h) (pos : 0 < h) : P β ≤ Q β + d * h := by
    have chain (n : ℕ) : P β - Q (β + h) ≤ P (β - n * h) - Q (β - n * h + h) := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans ((step h pos _).trans_eq ?_)
        push_cast
        congr 2 <;> ring
    have far : Tendsto (fun n : ℕ => β - n * h) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pos))
    have limit := (Real.tendsto_exp_atBot.comp far).const_mul C
    have le : P β - Q (β + h) ≤ C * 0 := ge_of_tendsto' limit fun n => by
      have := bound (β - n * h)
      have := nonneg (β - n * h + h)
      simp only [Function.comp]
      linarith [chain n]
    linarith [slope h pos β]
  have limit : Tendsto (fun h : ℝ => Q β + d * h) (𝓝[>] 0) (𝓝 (Q β + d * 0)) :=
    ((by fun_prop : Continuous fun h : ℝ => Q β + d * h).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto limit (eventually_nhdsWithin_of_forall near)

include hf in
theorem pairDegree_add_height_le (x : PartitionProfile) (β : ℝ) {h : ℝ} (pos : 0 ≤ h) :
    pairDegree f (x, β + h) 0 ≤ pairDegree f (x, β) 0 + h := by
  rw [← pairDegree_raise hf (x, β) 0 h, ← hf.val_lattice_sup_lattice, ← hf.val_lattice_sup_lattice]
  exact val_mono (sup_le_sup_left (hf.lattice_mono 0 (le_add_of_nonneg_right pos)) _)

theorem pairDegree_piece_eq {s : Bool} (pos : 0 < mass S s) (p q : ProfileWithHeight) :
    pairDegree (piece hf S s) p q = mass S s * pairDegree (part hf S s) p q :=
  (mul_div_cancel₀ _ pos.ne').symm

theorem pairDegree_piece_exchange (tail : Tail 1 f) (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) {h : ℝ}
    (pos : 0 ≤ h) :
    card ι * pairDegree f (frame g a) 0 - pairDegree (piece hf S true) (frame g a) 0 +
        mass S false * h - pairDegree (piece hf S false) (frame g (-a)) (0, h) ≤
      card ι * pairDegree f (frame g a) (0, h) - pairDegree (piece hf S true) (frame g a) (0, h) -
        pairDegree (piece hf S false) (frame g (-a)) 0 := by
  let c (U : hf.place.Sub Unit) := (cp hf 1 U).pow ι
  have sup (U U') : c U ⊔ c U' = c (U ⊔ U') :=
    (Sub.box_sup_box ..).trans (congrArg (Sub.pow · ι) (Hom.app_sup _ U U').symm)
  have inf (U U') : c U ⊓ c U' = c (U ⊓ U') :=
    (Sub.box_inf_box ..).trans (congrArg (Sub.pow · ι) (Hom.app_inf _ U U').symm)
  have mono {U U'} (le : U ≤ U') : c U ≤ c U' := by rw [← inf_eq_left, inf, inf_of_le_left le]
  have value (p q) : val (c (hf.lattice p) ⊔ c (hf.lattice q)) = card ι * pairDegree f p q := by
    rw [sup, val_pow, val_copy₂, hf.val_lattice_sup_lattice]
  have opposite : (c (hf.lattice 0) ⊔ c (hf.lattice (frame g a))) ⊓
      (c (hf.lattice 0) ⊔ c (hf.lattice (frame g (-a)))) ≤ c (hf.lattice 0) := by
    rw [sup, sup, inf]
    have mem : 0 ∈ segment ℝ a (-a) := by simpa using mem_segment_add_sub (𝕜 := ℝ) 0 a
    exact mono (by simpa using hf.sup_inf_sup_le_of_mem_segment g 0 mem)
  have T := tendsto_pairDegree_piece hf S
  refine le_of_tendsto_of_tendsto'
    ((((T true _ _).const_sub _).add (tendsto_val_side hf S tail false (0, h))).sub (T false _ _))
    (((T true _ _).const_sub _).sub (T false _ _)) fun m => ?_
  have key := val_pair_exchange (evenSiteLattice hf S m) (mono (hf.lattice_mono 0 pos)) opposite
  have first := value (frame g a) 0
  have second := value (frame g a) (0, h)
  linarith!

theorem pairDegree_piece_add (tail : Tail 1 f) (pos : ∀ s, 0 < mass S s) (p) :
    pairDegree (piece hf S true) p 0 + pairDegree (piece hf S false) p 0 =
      card ι * pairDegree f p 0 := by
  refine le_antisymm (piece_add_piece_le hf S (bordered_mulVec_surjective _) _) ?_
  obtain ⟨g, ⟨ξ, β⟩, rfl⟩ := exists_frame p
  have convex (s) := isConvexDegree_part hf S tail s (pos s)
  have eq (s) := pairDegree_piece_eq hf S (pos s)
  have nonneg (s p) : 0 ≤ pairDegree (piece hf S s) p 0 := by
    rw [eq]
    exact mul_nonneg (pos s).le (snd_le_pairDegree (convex s) p 0)
  have shift (s a b) : pairDegree (piece hf S s) (frame g a) (frame g b) =
      pairDegree (piece hf S s) (frame g (a - b)) 0 + mass S s * b.2 := by
    rw [eq, eq, pairDegree_frame (convex s), mul_add]
  have comm (s p q) : pairDegree (piece hf S s) p q = pairDegree (piece hf S s) q p := by
    rw [eq, eq, pairDegree_comm (convex s)]
  rw [← sub_le_iff_le_add']
  refine le_of_increments (C := card ι * Real.exp (siteVariance ξ / 2)) (d := mass S false)
    (P := fun β => card ι * pairDegree f (frame g (ξ, β)) 0 -
      pairDegree (piece hf S true) (frame g (ξ, β)) 0)
    (Q := fun β => pairDegree (piece hf S false) (frame g (ξ, β)) 0)
    (fun h hh β => ?_) (fun _ => nonneg ..) (fun β => ?_) (fun h hh β => ?_) β
  · have key := pairDegree_piece_exchange hf S tail g (ξ, β) hh.le
    have h₁ := pairDegree_frame hf g (ξ, β) (0, h)
    have h₂ := shift true (ξ, β) (0, h)
    have h₃ := shift false (0, h) (-(ξ, β))
    have h₄ := shift false 0 (-(ξ, β))
    simp only [frame_zero, frame_origin, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add, Prod.mk_add_mk,
      zero_add, add_comm h β] at h₁ h₂ h₃ h₄
    rw [comm false _ (0, h), comm false (frame g (-(ξ, β))), h₁, h₂, h₃, h₄,
      ← mass_add_mass hf S] at key
    rw [← mass_add_mass hf S]
    linarith
  · have le := mul_le_mul_of_nonneg_left (tail g (ξ, β)) (Nat.cast_nonneg (card ι))
    rw [laplace, Real.exp_add] at le
    linarith [nonneg true (frame g (ξ, β))]
  · rw [eq, eq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pairDegree_add_height_le (convex false) _ β hh.le)
      (pos false).le

end ExactProducts
