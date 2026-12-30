import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix

namespace ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent

section
variable {R : Type} [CommRing R]

theorem det_mul_sum_maps {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ f : ι → κ, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring

theorem det_submatrix_of_not_injective {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ R) {f : ι → κ} (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hab]

theorem det_mul_minors {n i : ℕ} (P : Matrix (Fin i) (Fin n) R) (Q : Matrix (Fin n) (Fin i) R) :
    (P * Q).det = ∑ u : {u : Finset (Fin n) // u.card = i},
      (P.submatrix id (u.1.orderEmbOfFin u.2)).det * (Q.submatrix (u.1.orderEmbOfFin u.2) id).det := by
  classical
  let g : (Fin i → Fin n) → R := fun f => (∏ j, Q (f j) j) * (P.submatrix id f).det
  have hR : ∀ u : {u : Finset (Fin n) // u.card = i},
      (P.submatrix id (u.1.orderEmbOfFin u.2)).det * (Q.submatrix (u.1.orderEmbOfFin u.2) id).det =
      ∑ σ : Equiv.Perm (Fin i), g (fun j => u.1.orderEmbOfFin u.2 (σ j)) := by
    intro u
    rw [Matrix.det_apply (Q.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    show _ = (∏ j, Q (u.1.orderEmbOfFin u.2 (σ j)) j) *
      ((P.submatrix id (u.1.orderEmbOfFin u.2)).submatrix id σ).det
    rw [Matrix.det_permute']
    simp only [Matrix.submatrix_apply, id, Units.smul_def, zsmul_eq_mul]
    ring
  have hz : ∀ f ∈ (Finset.univ : Finset (Fin i → Fin n)), g f ≠ 0 → Function.Injective f := by
    intro f _ hf
    by_contra hinj
    exact hf (by simp only [g, det_submatrix_of_not_injective P hinj, mul_zero])
  rw [det_mul_sum_maps, Finset.sum_congr rfl fun u _ => hR u, ← Fintype.sum_prod_type']
  show ∑ f, g f = _
  rw [← Finset.sum_filter_of_ne hz]
  symm
  refine Finset.sum_bij (fun x _ => fun j => x.1.1.orderEmbOfFin x.1.2 (x.2 j)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective
  · intro x _ y _ hxy
    have hmem : ∀ z : {u : Finset (Fin n) // u.card = i} × Equiv.Perm (Fin i), ∀ a : Fin n,
        a ∈ z.1.1 ↔ ∃ j, z.1.1.orderEmbOfFin z.1.2 (z.2 j) = a := by
      intro z a
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin z.1.1 z.1.2]
      exact ⟨fun ⟨k, hk⟩ => ⟨z.2.symm k, by simpa using hk⟩, fun ⟨j, hj⟩ => ⟨z.2 j, hj⟩⟩
    have hu : x.1 = y.1 := by
      apply Subtype.ext
      ext a
      rw [hmem x a, hmem y a]
      exact exists_congr fun j => by rw [congrFun hxy j]
    obtain ⟨⟨u, hu'⟩, σ⟩ := x
    obtain ⟨⟨v, hv'⟩, τ⟩ := y
    obtain rfl : u = v := congrArg Subtype.val hu
    have hστ : σ = τ := Equiv.ext fun j => (u.orderEmbOfFin hu').injective (congrFun hxy j)
    subst hστ
    rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hc : (Finset.univ.image f).card = i := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let gf : Fin i → Fin i := fun j =>
      ((Finset.univ.image f).orderIsoOfFin hc).symm ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
    have hgf : Function.Injective gf := fun a b h => hf (by
      have := congrArg (fun k => (((Finset.univ.image f).orderIsoOfFin hc) k : Fin n)) h
      simpa [gf] using this)
    refine ⟨(⟨_, hc⟩, Equiv.ofBijective gf (Finite.injective_iff_bijective.mp hgf)), Finset.mem_univ _, ?_⟩
    funext j
    show (Finset.univ.image f).orderEmbOfFin hc (gf j) = f j
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [gf]
  · intro x _
    rfl

end

theorem list_prod_telescoping {M : Type} [Monoid M] (P Q R : ℕ → M) (h : ∀ k, R k * P k = 1) (h0 : P 0 * R 0 = 1) :
    ∀ L : ℕ, ((List.range L).map fun k => P k * Q k * R (k + 1)).prod =
      P 0 * ((List.range L).map Q).prod * R L
  | 0 => by simp [h0]
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      list_prod_telescoping P Q R h h0 L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [← mul_assoc (R L) (P L), h L, one_mul]

theorem isNilpotent_conj {M : Type} [MonoidWithZero M] (P W Q : M) (h : Q * P = 1) (hW : IsNilpotent W) :
    IsNilpotent (P * W * Q) := by
  have key : ∀ m : ℕ, (P * W * Q) ^ (m + 1) = P * W ^ (m + 1) * Q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ W (m + 1)]
      simp only [mul_assoc]
      rw [← mul_assoc Q P, h, one_mul]
  obtain ⟨m, hm⟩ := hW
  exact ⟨m + 1, by rw [key, pow_succ, hm, zero_mul, mul_zero, zero_mul]⟩

end ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent
