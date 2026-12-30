import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
noncomputable section
open Matrix Filter Function
namespace ArtinAllFields.EF.Op.Tm
variable {k B B' : Type} [CommRing B] [CommRing B'] {a b p : ℕ} (l l' : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (w w' : Matrix (Fin a) (Fin b) B)

theorem tri_add : tri l w + tri l' w' = tri (l + l') (w + w') := by simp [tri, ← map_add, fromBlocks_add]

theorem tri_smul [Monoid k] [DistribMulAction k B] (c : k) : c • tri l w = tri (c • l) (c • w) :=
  congrArg blk (show c • fromBlocks l.1 w 0 l.2 = _ by simp [fromBlocks_smul])

@[simp] theorem tri_zero : tri (0 : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) 0 = 0 := by simp [tri]

theorem tri_map (f : B →+* B') : (tri l w).map f = tri (l.1.map f, l.2.map f) (w.map f) :=
  congrArg blk (show (fromBlocks l.1 w 0 l.2).map f = _ by simp [fromBlocks_map])

theorem det_tri : (tri l w).det = l.1.det * l.2.det := (det_reindex_self ..).trans (det_fromBlocks_zero₂₁ ..)

theorem continuous_tri [TopologicalSpace B] : Continuous fun x : (SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) × _ => tri x.1 x.2 :=
  (continuous_fst.fst.matrix_fromBlocks continuous_snd continuous_const continuous_fst.snd).matrix_submatrix _ _

variable (B a b) in
def dg : SquareMatrix₁₃ (a + b) B →+ SquareMatrix₁₃ a B × SquareMatrix₁₃ b B := .mk' (fun x => ((blk.symm x).toBlocks₁₁, (blk.symm x).toBlocks₂₂)) fun _ _ => rfl

variable (B a b) in
def ur : SquareMatrix₁₃ (a + b) B →+ Matrix (Fin a) (Fin b) B := .mk' (fun x => (blk.symm x).toBlocks₁₂) fun _ _ => rfl

@[simp] theorem diagonalBlocks_blockTriangular : dg B a b (tri l w) = l := show ((blk.symm (blk _)).toBlocks₁₁, (blk.symm (blk _)).toBlocks₂₂) = _ by simp
@[simp] theorem ur_tri_eq_self : ur B a b (tri l w) = w := show (blk.symm (blk _)).toBlocks₁₂ = _ by simp

variable (k B a b) in
def blockTriangularLinear [Semiring k] [Module k B] : (SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) × Matrix (Fin a) (Fin b) B →ₗ[k] SquareMatrix₁₃ (a + b) B :=
  ⟨⟨fun x => tri x.1 x.2, fun _ _ => (tri_add ..).symm⟩, fun _ _ => (tri_smul ..).symm⟩

variable {K L : Type} [Field k] [Field K] [Algebra k K] {E E' : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)}

theorem mem_above {x} : x ∈ above k E ↔ ∃ l ∈ Submodule.span k E, ∃ w, tri l w = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, m, e⟩ := (Submodule.span_le (p := ((Submodule.span k E).prod ⊤).map (blockTriangularLinear k K a b))).2
      (Set.image2_subset_iff.2 fun l m w _ => ⟨(l, w), ⟨Submodule.span_insert_zero.le (Submodule.subset_span m), trivial⟩, rfl⟩) h
    exact ⟨_, m.1, _, e⟩
  · rintro ⟨l, m, w, rfl⟩
    have : tri l 0 + tri 0 w ∈ above k E := add_mem ((Submodule.span_le (p := (above k E).comap (blockTriangularLinear k K a b ∘ₗ .inl ..))).2
      (fun l m => Submodule.subset_span ⟨l, .inr m, 0, trivial, rfl⟩) m) (Submodule.subset_span ⟨0, .inl rfl, w, trivial, rfl⟩)
    simpa [tri_add] using this

theorem above_le : above k E ≤ above k E' ↔ Submodule.span k E ≤ .span k E' := by
  simp only [SetLike.le_def, mem_above]
  refine ⟨fun h l m => ?_, fun h _ => .imp fun _ => .imp_left (h ·)⟩
  obtain ⟨l', m, w, e⟩ := h ⟨l, m, 0, rfl⟩
  rwa [← diagonalBlocks_blockTriangular l 0, ← e, diagonalBlocks_blockTriangular]

theorem span_le_span {V : Type} [AddCommGroup V] [Module k V] (e : Module.Basis L k V) {T T'} : Submodule.span k (e '' T) ≤ .span k (e '' T') ↔ T ⊆ T' := by
  simp [Submodule.span_le, Set.subset_def]

variable (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {T : Set L}

theorem above_empty : above k (e '' T) = above k ∅ ↔ T = ∅ := by
  rw [← Set.image_empty e]; simp only [le_antisymm_iff, above_le, span_le_span]

theorem above_univ : above k (e '' T) = above k .univ ↔ T = .univ := by
  simp only [le_antisymm_iff, above_le, Submodule.span_univ, ← e.span_eq, ← Set.image_univ, span_le_span]

theorem big_dvd {m : ℕ} (h : ¬ p ∣ m) : ∀ᶠ n in big p, m ∣ n ∧ ¬ p ∣ n := mem_iInf_of_mem m (mem_iInf_of_mem h (mem_principal_self _))

end ArtinAllFields.EF.Op.Tm
