import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.TriangularCharpoly
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.ExteriorPower

namespace PadicSections
namespace G
namespace CompoundMatrixTriangularRoots

open Matrix Polynomial PadicSections.G.CompoundMatrix

variable {k : Type*} [Field k]

def wt {m i : ℕ} (b : Fin m → ℕ) (S : Set.powersetCard (Fin m) i) : ℕ :=
  ∑ a : Fin i, b (Set.powersetCard.ofFinEmbEquiv.symm S a)

noncomputable def key {m i : ℕ} (b : Fin m → ℕ) (S : Set.powersetCard (Fin m) i) :
    Lex (ℕ × Fin (Fintype.card (Set.powersetCard (Fin m) i))) :=
  toLex (wt b S, Fintype.equivFin _ S)

theorem key_inj {m i : ℕ} (b : Fin m → ℕ) : Function.Injective (key (i := i) b) := by
  intro S R h
  have h2 := congrArg (fun z => (ofLex z).2) h
  exact (Fintype.equivFin _).injective h2

theorem compound_blockTriangular {m i : ℕ} (T : Matrix (Fin m) (Fin m) k) (b : Fin m → ℕ)
    (hb : Function.Injective b) (hT : T.BlockTriangular b) :
    (cmp m i T).BlockTriangular (key b) := by
  intro R S hlt
  rw [cmp_apply, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices hp : ∏ a, T (Set.powersetCard.ofFinEmbEquiv.symm R a)
      (Set.powersetCard.ofFinEmbEquiv.symm S (σ a)) = 0 by
    rw [hp, smul_zero]
  by_contra hne
  have hall := Finset.prod_ne_zero_iff.1 hne
  have hle : ∀ a, b (Set.powersetCard.ofFinEmbEquiv.symm R a) ≤
      b (Set.powersetCard.ofFinEmbEquiv.symm S (σ a)) :=
    fun a => not_lt.1 (fun h => hall a (Finset.mem_univ a) (hT h))
  have hperm : ∑ a, b (Set.powersetCard.ofFinEmbEquiv.symm S (σ a)) = wt b S :=
    Equiv.sum_comp σ (fun a => b (Set.powersetCard.ofFinEmbEquiv.symm S a))
  have hsum : wt b R ≤ wt b S := by
    rw [← hperm]
    exact Finset.sum_le_sum (fun a _ => hle a)
  rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, h'⟩
  · exact absurd hsum (not_le.2 h)
  · have heqs : ∑ a, b (Set.powersetCard.ofFinEmbEquiv.symm R a) =
        ∑ a, b (Set.powersetCard.ofFinEmbEquiv.symm S (σ a)) := by
      rw [hperm]; exact h.symm
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 heqs
    have hRS : R = S := by
      rw [Set.powersetCard.eq_iff_subset]
      intro x hx
      obtain ⟨a, rfl⟩ :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem R x).2 hx
      rw [hb (hpt a (Finset.mem_univ a))]
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨σ a, rfl⟩
    subst hRS
    exact lt_irrefl _ h'

theorem cmp_diag {m i : ℕ} (T : Matrix (Fin m) (Fin m) k) (b : Fin m → ℕ)
    (hb : Function.Injective b) (hT : T.BlockTriangular b) (S : Set.powersetCard (Fin m) i) :
    cmp m i T S S = ∏ a, T (Set.powersetCard.ofFinEmbEquiv.symm S a)
      (Set.powersetCard.ofFinEmbEquiv.symm S a) := by
  rw [cmp_apply, BlockTriangularCharpoly.det_blockTriangular_of_injective _
    (fun a => OrderDual.toDual (b (Set.powersetCard.ofFinEmbEquiv.symm S a)))]
  · simp
  · intro a c h
    exact (Set.powersetCard.ofFinEmbEquiv.symm S).injective (hb (OrderDual.toDual_inj.1 h))
  · intro a c h
    simp only [Matrix.of_apply]
    exact hT (OrderDual.toDual_lt_toDual.1 h)

theorem prod_enum {m i : ℕ} (d : Fin m → k) (S : Set.powersetCard (Fin m) i) :
    ∏ a, d (Set.powersetCard.ofFinEmbEquiv.symm S a) = ∏ j ∈ S.val, d j := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S.val S.prop]
  rw [Finset.prod_map]
  rfl

theorem cmp_roots_tri {m i : ℕ} (T : Matrix (Fin m) (Fin m) k) (b : Fin m → ℕ)
    (hb : Function.Injective b) (hT : T.BlockTriangular b) :
    (cmp m i T).charpoly.roots = (T.charpoly.roots.powersetCard i).map Multiset.prod := by
  rw [BlockTriangularCharpoly.roots_charpoly_blockTriangular_of_injective T b hb hT, BlockTriangularCharpoly.charpoly_blockTriangular_of_injective _ (key b) (key_inj b) (compound_blockTriangular T b hb hT)]
  simp_rw [cmp_diag T b hb hT, prod_enum (fun j => T j j)]
  set d : Fin m → k := fun j => T j j
  have hpoly : (∏ S : Set.powersetCard (Fin m) i, (X - C (∏ j ∈ S.val, d j))) =
      ((((Finset.univ.val.map d).powersetCard i).map Multiset.prod).map (fun a => X - C a)).prod := by
    rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map,
      ← Finset.map_val_val_powersetCard, Multiset.map_map]
    rw [← Finset.prod_eq_multiset_prod]
    rw [Finset.prod_subtype (Finset.univ.powersetCard i)
      (p := fun s => s ∈ Set.powersetCard (Fin m) i)
      (by intro s; simp [Set.powersetCard.mem_iff])]
    rfl
  rw [hpoly, roots_multiset_prod_X_sub_C]

end CompoundMatrixTriangularRoots
end G
end PadicSections
