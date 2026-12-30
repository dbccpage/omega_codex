import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FineRelationKey
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K}

theorem tri_diag {s : Fin n → (Af K)ˣ} (hs : ∀ v (i : Fin n), B.Has v i → Par.nv X v (s i) = 1) : B.IsTri X (X.nat (diag s)) 1 s := by
  refine Par.isTri_iff.2 fun v => ⟨fun i j l => ?_, ?_, fun i => ?_⟩
  · have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ l
    rw [Lc.val_evalGL, Matrix.map_apply, Par.ev_nat, if_neg hij]
  · unfold Par.bl; split_ifs with hv
    · ext k l
      rw [map_one, Units.val_one, Matrix.submatrix_apply, Lc.val_evalGL, Matrix.map_apply, Par.ev_nat]
      by_cases e : k = l
      · subst e; rw [if_pos rfl, hs v _ (Par.has_idx hv k), Matrix.one_apply_eq]
      · rw [if_neg ((Par.idx_mono B v).injective.ne e), Matrix.one_apply_ne e]
    · simp
  · unfold Par.dl; split_ifs with k
    · exact hs v i k
    · rw [Lc.val_evalGL, Matrix.map_apply, Par.ev_nat, if_pos rfl]

def levi (fin : B.V.Finite) : GA K M →* GA K n := (Par.exists_levi X fin).choose

theorem levi_spec (fin : B.V.Finite) : Continuous (levi X fin) ∧ ∀ g, levi X fin (part B.V g) = levi X fin g ∧ B.IsTri X (levi X fin g) (part B.V g) 1 :=
  (Par.exists_levi X fin).choose_spec

variable (S : Set (Pl K))

def sect (fin : B.V.Finite) (c : GroupTimesTorus n M K) : GA K n := part S (levi X fin c.1 * X.nat (diag (cut S B c).2))

theorem tri_sect (fin : B.V.Finite) (le : B.V ⊆ S) (c : GroupTimesTorus n M K) : B.IsTri X (part S (sect X S fin c)) (cut S B c).1 (cut S B c).2 := by
  have hs : ∀ v (i : Fin n), B.Has v i → Par.nv X v ((cut S B c).2 i) = 1 := fun v i h => by
    simp only [cut, Par.localValue_part, Set.mem_ofPred_eq, h, not_true_eq_false, and_false, if_false]
  have k := Par.tri_on (Par.tri_mul ((levi_spec X fin).2 c.1).2 (tri_diag X hs)) le
  rw [mul_one, one_mul] at k
  have e : (fun i => part S ((cut S B c).2 i)) = (cut S B c).2 := funext fun i => by
    simp only [cut, part_part]; rw [Set.inter_eq_right.2 (Set.sep_subset _ _)]
  rw [e] at k
  simpa only [sect, part_part, Set.inter_self, cut] using k

end ArtinAllFieldsProofs.StepFrameModP
