import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace MatrixPowerEigenvalues

open Polynomial Matrix CharpolyRootsOfUnityProduct CharpolyOfMatrixPower RootsOfUnityModPrimePower HR

variable {N : Type} [Field N] {n : ℕ} (ι : Qb →+* AlgebraicClosure N)

theorem map_eq (A : Multiset Qb) :
    (A.map fun a => X - C (ι a)) = (A.map ι).map fun b => X - C b := by
  rw [Multiset.map_map]; rfl

theorem eig_unique {M : Matrix (Fin n) (Fin n) N} {A A' : Multiset Qb} (h : EigIs ι M A)
    (h' : EigIs ι M A') : A = A' := by
  unfold EigIs at h h'
  have := congrArg Polynomial.roots (h.symm.trans h')
  rw [map_eq, map_eq, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective ι.injective this

theorem eig_pow_fwd {M : Matrix (Fin n) (Fin n) N} {A : Multiset Qb} (h : EigIs ι M A) {k : ℕ}
    (hk : 0 < k) : EigIs ι (M ^ k) (A.map (· ^ k)) := by
  unfold EigIs at *
  rw [← charpoly_map, Matrix.map_pow]
  rw [← charpoly_map, map_eq] at h
  obtain ⟨ζ, hζ⟩ := exists_prim k hk
  rw [charpoly_pow _ _ h k hk (ι ζ) (roots_map ι (roots_field hk hζ)), Multiset.map_map,
    Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp [map_pow]

theorem exists_multiset_map_eq_of_forall_exists {α β : Type} (f : α → β) (B : Multiset β) (h : ∀ b ∈ B, ∃ a, f a = b) :
    ∃ A : Multiset α, A.map f = B := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b B ih =>
    obtain ⟨a, ha⟩ := h b (Multiset.mem_cons_self b B)
    obtain ⟨A, hA⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact ⟨a ::ₘ A, by rw [Multiset.map_cons, ha, hA]⟩

theorem root_in_range {b : AlgebraicClosure N} {a : Qb} {k : ℕ} (hk : 0 < k) (h : b ^ k = ι a) :
    ∃ c, ι c = b := by
  have hmon : (X ^ k - C a : Qb[X]).Monic := monic_X_pow_sub_C a hk.ne'
  have hs := (IsAlgClosed.splits (X ^ k - C a : Qb[X])).eq_prod_roots_of_monic hmon
  have h2 := congrArg (fun q => (q.map ι).eval b) hs
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, h, sub_self, Polynomial.map_multiset_prod, Multiset.map_map, eval_multiset_prod] at h2
  obtain ⟨x, _, hx0⟩ := Multiset.mem_map.1 ((Multiset.prod_eq_zero_iff).1 h2.symm)
  refine ⟨x, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hx0
  exact (sub_eq_zero.1 hx0).symm

theorem eig_pow_back {M : Matrix (Fin n) (Fin n) N} {A : Multiset Qb} {k : ℕ} (hk : 0 < k)
    (h : EigIs ι (M ^ k) A) : ∃ B : Multiset Qb, EigIs ι M B ∧ A = B.map (· ^ k) := by
  set M' := M.map (algebraMap N (AlgebraicClosure N)) with hM'
  have hspl : M'.charpoly = (M'.charpoly.roots.map fun b => X - C b).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic M')
  obtain ⟨ζ, hζ⟩ := exists_prim k hk
  have hp := charpoly_pow M' _ hspl k hk (ι ζ) (roots_map ι (roots_field hk hζ))
  unfold EigIs at h
  rw [← charpoly_map, Matrix.map_pow, ← hM', hp, map_eq] at h
  have hE : M'.charpoly.roots.map (· ^ k) = A.map ι := by
    have e : (M'.charpoly.roots.map fun b => X - C (b ^ k)) =
        (M'.charpoly.roots.map (· ^ k)).map fun b => X - C b := by rw [Multiset.map_map]; rfl
    have := congrArg Polynomial.roots h
    rw [roots_multiset_prod_X_sub_C, e, roots_multiset_prod_X_sub_C] at this
    exact this
  have hr : ∀ b ∈ M'.charpoly.roots, ∃ c, ι c = b := by
    intro b hb
    have : b ^ k ∈ A.map ι := by rw [← hE]; exact Multiset.mem_map_of_mem _ hb
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 this
    exact root_in_range ι hk ha.symm
  obtain ⟨B, hB⟩ := exists_multiset_map_eq_of_forall_exists ι _ hr
  refine ⟨B, ?_, ?_⟩
  · unfold EigIs
    rw [← charpoly_map, ← hM', hspl, ← hB, map_eq]
  · apply Multiset.map_injective ι.injective
    rw [← hE, ← hB, Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    simp [map_pow]

end MatrixPowerEigenvalues
end G
end PadicSections
