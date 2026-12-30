import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Realization
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.ProductFormula.Defs
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Continuity

noncomputable section

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  NumberField IsDedekindDomain

namespace ExactProducts

section Convex

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {f : LabelledMatrixFun O (PartitionProfile × ℝ)}

open Label in
theorem le_bordered [DecidableEq ρ] (hf : IsConvexDegree f) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → PartitionProfile × ℝ) (q : ρ → PartitionProfile × ℝ) :
    f v p ≤ f v.bordered (Sum.elim p q) := by
  classical
  have eq : v.bordered * fromRows (1 : Matrix κ κ O) (0 : Matrix ρ κ O) = v := by
    simp [fromCols_mul_fromRows]
  refine hf.vol_le_of_ker_mul_le_ker (fromRows 1 0) ?_ (by rwa [eq]) hv ?_ rfl
  · simp +contextual [RespectsLabels, Matrix.one_apply]
  · intro x hx
    rwa [mulVec_mulVec, eq] at hx

theorem le_sum_pairDegree (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → PartitionProfile × ℝ) : f v p ≤ ∑ i, pairDegree f (p i) 0 := by
  classical
  let X := Sub.box (hf.lattice ∘ p)
  let o (ι : Type) [Fintype ι] := Sub.box (hf.lattice ∘ (0 : ι → PartitionProfile × ℝ))
  have ball (ι : Type) [Fintype ι] : o ι = hf.place.ball 0 ι := by
    rw [ball_eq_box (ι := ι), ← hf.lattice_zero_neg, neg_zero]
    rfl
  have zero : val (o ρ) = 0 := (hf.val_box 0).trans (by simp)
  have maps : X ⊓ o κ ≤ X.infComap v (o ρ) := by
    rw [ball, ball]
    exact Sub.le_infComap_iff.2
      ⟨inf_le_left, Sub.hom_mono inf_le_right le_rfl (mem_ball_hom_ball v 0)⟩
  calc f v p ≤ f v.bordered (Sum.elim p 0) := le_bordered hf hv p 0
    _ = val (X.mapSup v (o ρ)) := (hf.val_bordered v p 0).symm
    _ = val X - val (X.infComap v (o ρ)) := by
        linarith [val_mapSup_add_val_infComap X v (o ρ)]
    _ ≤ relVal X (o κ) := sub_le_sub_left (val_mono maps) _
    _ ≤ ∑ i, relVal (hf.lattice (p i)) (hf.lattice 0) := relVal_pi_le ..
    _ = _ := by
        simp [relVal_eq_val_sup_sub, hf.val_lattice_sup_lattice, hf.val_lattice]

theorem le_sum_laplace (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ) :
    f v (frames g a) ≤ ∑ i, laplace (a i) :=
  (le_sum_pairDegree hf hv _).trans (Finset.sum_le_sum fun i _ => tail (g i) (a i))

theorem exists_bound (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (β : κ → ℝ) (S : ℝ) :
    ∃ B : ℝ, ∀ (g : κ → LocalPerm) (ξ : κ → Site →₀ ℝ), (∀ i, siteVariance (ξ i) ≤ S) →
      f v (frames g fun i => (ξ i, β i)) ≤ B := by
  refine ⟨∑ i, Real.exp (β i + S / 2), fun g ξ hξ => (le_sum_laplace hf tail hv g _).trans ?_⟩
  refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 ?_
  have := hξ i
  linarith

end Convex

section Family

variable {K : Type} [Field K] [NumberField K] {J : LabelledMatrixFun K (PartitionProfile × ℝ)}
  {Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K)) (PartitionProfile × ℝ)}

theorem pairDegree_local_le (h : IsLocalDegreeFamily J Δ) (𝔭 : HeightOneSpectrum (𝓞 K))
    (p q : PartitionProfile × ℝ) : pairDegree (Δ 𝔭) p q ≤ pairDegree J p q := by
  simpa [pairDegree, fromCols_map] using
    h.le 𝔭 (1 : Matrix Unit Unit (𝓞 K)).bordered_mulVec_surjective (Sum.elim (fun _ => p) fun _ => q)

theorem tail_global (h : IsLocalDegreeFamily J Δ) :
    ∀ g a, pairDegree J (frame g a) 0 ≤ laplace a := h.pairDegree_zero_le

theorem tail_local (h : IsLocalDegreeFamily J Δ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∀ g a, pairDegree (Δ 𝔭) (frame g a) 0 ≤ laplace a :=
  fun g a => (pairDegree_local_le h 𝔭 _ _).trans (h.pairDegree_zero_le g a)

end Family

end ExactProducts
