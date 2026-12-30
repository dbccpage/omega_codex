import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.SplittingDefs

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T

theorem exists_embedding_linearIndependent_of_finrank {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι] (v : ι → V)
    (n : ℕ) (hn : Module.finrank k (Submodule.span k (Set.range v)) = n) :
    ∃ b : Fin n ↪ ι, LinearIndependent k (v ∘ b) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
      Submodule.span k (Set.range (v ∘ a)) = Submodule.span k (Set.range v) ∧
      LinearIndependent k (v ∘ a) := exists_linearIndependent' k v
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = n := by rw [← hn, ← hsp, finrank_span_eq_card hli]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨a ∘ e, ha.comp e.injective⟩, hli.comp e e.injective⟩

theorem det_mem_ideal_pow_of_cols_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (I : Ideal R)
    (M : Matrix ι ι R) (T : Finset ι) (h : ∀ j ∈ T, ∀ i, M i j ∈ I) : M.det ∈ I ^ T.card := by
  rw [Matrix.det_apply']
  refine Ideal.sum_mem _ fun σ _ => Ideal.mul_mem_left _ _ ?_
  rw [← Finset.prod_mul_prod_compl T]
  refine Ideal.mul_mem_right _ _ ?_
  have := Ideal.prod_mem_prod (s := T) (I := fun _ => I) (x := fun i => M (σ i) i)
    (fun i hi => h i hi (σ i))
  rwa [Finset.prod_const] at this

theorem det_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (I : Ideal R) (hI : I.IsMaximal) (A : Matrix ι ι R) :
    A.det ∈ I ^ (card ι - rkI I A) := by
  classical
  haveI := hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  let Ab : Matrix ι ι (R ⧸ I) := A.map π
  obtain ⟨b, hb⟩ := exists_embedding_linearIndependent_of_finrank Ab.col (rkI I A) (rank_eq_finrank_span_cols Ab).symm
  have hspan : Submodule.span (R ⧸ I) (Set.range (Ab.col ∘ b)) =
      Submodule.span (R ⧸ I) (Set.range Ab.col) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.range_comp_subset_range _ _)) ?_
    rw [finrank_span_eq_card hb, Fintype.card_fin, ← rank_eq_finrank_span_cols]
    rfl
  have hex : ∀ j, ∃ l : Fin (rkI I A) → R ⧸ I, ∑ t, l t • (Ab.col ∘ b) t = Ab.col j := by
    intro j
    rw [← Submodule.mem_span_range_iff_exists_fun, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose lam hlam using hex
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  let μ : ι → Fin (rkI I A) → R := fun j t => s (lam j t)
  have hμ : ∀ j t, π (μ j t) = lam j t := fun j t => Function.surjInv_eq _ _
  let S : Finset ι := Finset.univ.map b
  have hbS : ∀ t, b t ∈ S := fun t => Finset.mem_map_of_mem _ (Finset.mem_univ t)
  let N : Matrix ι ι R := Matrix.of fun m j => if j ∈ S then 0 else ∑ t, if m = b t then μ j t else 0
  have hNN : N * N = 0 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m ∈ S
    · simp [N, hm]
    · have hne : ∀ t, m ≠ b t := fun t h => hm (h ▸ hbS t)
      simp [N, hne]
  let P : Matrix ι ι R := 1 - N
  have hP : P * (1 + N) = 1 := by
    simp only [P]
    rw [sub_mul, one_mul, mul_add, mul_one, hNN, add_zero, add_sub_cancel_right]
  have hu : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hP
  have hcol : ∀ j ∈ Sᶜ, ∀ i, (A * P) i j ∈ I := by
    intro j hj i
    rw [Finset.mem_compl] at hj
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : (A * P) i j = A i j - ∑ t, A i (b t) * μ j t := by
      rw [show P = 1 - N from rfl, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
      simp only [N, Matrix.of_apply, hj, if_false, Finset.mul_sum, mul_ite, mul_zero]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Finset.sum_ite_eq']
    have h2 : π (A i j) = ∑ t, lam j t * π (A i (b t)) := by
      have := congrFun (hlam j) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this
      exact this.symm
    change π ((A * P) i j) = 0
    rw [h1, map_sub, map_sum, sub_eq_zero, h2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hμ, mul_comm]
  have hdet := det_mem_ideal_pow_of_cols_mem I (A * P) Sᶜ hcol
  have hcard : Sᶜ.card = card ι - rkI I A := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Matrix.det_mul] at hdet
  obtain ⟨u, hu⟩ := hu
  have : A.det = A.det * P.det * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ hdet

theorem exists_minor {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (A : Matrix κ ι k) :
    ∃ (a : Fin A.rank ↪ κ) (b : Fin A.rank ↪ ι), (A.submatrix a b).det ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_embedding_linearIndependent_of_finrank A.col A.rank (rank_eq_finrank_span_cols A).symm
  have hB : (A.submatrix id b).col = A.col ∘ b := by ext j i; rfl
  obtain ⟨a, ha⟩ := exists_embedding_linearIndependent_of_finrank (A.submatrix id b).row A.rank (by
    rw [← rank_eq_finrank_span_row, rank_eq_finrank_span_cols, hB, finrank_span_eq_card hb,
      Fintype.card_fin])
  refine ⟨a, b, ?_⟩
  have h1 : (A.submatrix a b).row = (A.submatrix id b).row ∘ a := by ext i j; rfl
  have hu : IsUnit (A.submatrix a b) := by
    rw [← linearIndependent_rows_iff_isUnit, h1]; exact ha
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem rankModIdeal_le_rank_map {R k ι κ : Type} [CommRing R] [Field k] [Fintype ι] [Fintype κ] (f : R →+* k) (hf : Function.Injective f)
    (I : Ideal R) (hI : I.IsMaximal) (A : Matrix κ ι R) : rkI I A ≤ (A.map f).rank := by
  classical
  haveI := hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  obtain ⟨a, b, h⟩ := exists_minor (A.map (Ideal.Quotient.mk I))
  have h1 : (A.submatrix a b).det ∉ I := by
    intro hm
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hm
    apply h
    calc _ = Ideal.Quotient.mk I (A.submatrix a b).det := by rw [RingHom.map_det]; rfl
      _ = 0 := hm
  have h2 : ((A.map f).submatrix a b).det ≠ 0 := by
    have : ((A.map f).submatrix a b).det = f (A.submatrix a b).det := by rw [RingHom.map_det]; rfl
    rw [this]
    intro h0
    apply h1
    rw [(map_eq_zero_iff f hf).mp h0]
    exact I.zero_mem
  have h3 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h2))
  have h4 := Matrix.rank_submatrix_le (A.map f) a b
  rw [h3, Fintype.card_fin] at h4
  exact h4

end MumfordTateTateForms.N
