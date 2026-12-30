import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.LeviSubspaces
noncomputable section
open scoped Classical
open Matrix Module
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
variable {a b : ℕ} {k K B B' : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [CommRing B] [CommRing B']

theorem tri_eq {x : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B} {w l} : tri x w = l ↔ (∀ r, (∀ c, x.1 r c = l (r.castAdd b) (c.castAdd b)) ∧ ∀ c, w r c = l (r.castAdd b) (c.natAdd a)) ∧
    ∀ r : Fin b, (∀ c : Fin a, l (r.natAdd a) (c.castAdd b) = 0) ∧ ∀ c, x.2 r c = l (r.natAdd a) (c.natAdd a) := by
  rw [← Matrix.ext_iff]; simp [Fin.forall_fin_add, tri, blk, eq_comm (a := (0 : B))]

theorem tri_add (x y : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (v w) : tri (x + y) (v + w) = tri x v + tri y w := tri_eq.2 (by simp [tri, blk])

theorem rad_val (w : Matrix (Fin a) (Fin b) B) : (Op.rad w).val = 1 + tri 0 w := by rw [← tri_one, ← tri_add]; simp [Op.rad]

theorem tri_map (f : B →+* B') (x : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (w) : (tri x w).map f = tri (x.1.map f, x.2.map f) (w.map f) := (tri_eq.2 (by simp [tri, blk])).symm

theorem continuous_tri [TopologicalSpace B] : Continuous fun x : (SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) × _ => tri x.1 x.2 :=
  (Continuous.matrix_fromBlocks continuous_fst.fst continuous_snd continuous_const continuous_fst.snd).matrix_submatrix _ _

variable (k) in
def dg : SquareMatrix₁₃ (a + b) K →ₗ[k] SquareMatrix₁₃ a K × SquareMatrix₁₃ b K :=
  ⟨⟨fun l => (l.submatrix (Fin.castAdd b) (Fin.castAdd b), l.submatrix (Fin.natAdd a) (Fin.natAdd a)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem diagBlocks_apply (l : SquareMatrix₁₃ (a + b) K) : dg k l = (l.submatrix (Fin.castAdd b) (Fin.castAdd b), l.submatrix (Fin.natAdd a) (Fin.natAdd a)) := rfl

@[simp] theorem diagBlocks_tri (x : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (w) : dg k (tri x w) = x := by ext <;> simp [diagBlocks_apply, tri, blk]

theorem parab_tri {l} : l ∈ parab (st (a + b) K a) ↔ ∃ x w, tri x w = l := by
  refine .trans (b := ∀ (r : Fin b) (c : Fin a), l (r.natAdd a) (c.castAdd b) = 0) (by simp [st, mem_parab, Fin.forall_fin_add, (Fin.is_lt _).not_ge]) ?_
  exact ⟨fun h => ⟨dg K l, l.submatrix (Fin.castAdd b) (Fin.natAdd a), tri_eq.2 (by simp [diagBlocks_apply, h])⟩, fun ⟨_, _, e⟩ r => ((tri_eq.1 e).2 r).1⟩

theorem tri_nil (w) : tri 0 w ∈ nilrad (st (a + b) K a) := by simp [mem_nilrad, Fin.forall_fin_add, tri, blk]

theorem above_eq (E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) : above k E = parabolicSubmodule k (st (a + b) K a) ⊓ (Submodule.span k E).comap (dg k) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun l ⟨u, m⟩ => ?_
  · rintro _ ⟨x, m, w, -, rfl⟩
    exact ⟨parab_tri.2 ⟨_, _, rfl⟩, by simpa using Submodule.subset_span (R := k) m⟩
  obtain ⟨x, w, rfl⟩ := parab_tri.1 u
  let f : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K →ₗ[k] SquareMatrix₁₃ (a + b) K := ⟨⟨(tri · 0), by simp [← tri_add]⟩, fun _ _ => tri_eq.2 (by simp [tri, blk])⟩
  have h : tri x 0 ∈ above k E := (Submodule.span_le (p := (above k E).comap f) (s := E)).2 (fun x m => Submodule.subset_span ⟨x, .inr m, 0, trivial, rfl⟩) (by simpa using m)
  simpa [← tri_add] using add_mem h (Submodule.subset_span ⟨0, .inl rfl, w, trivial, rfl⟩)

theorem mem_parSet {γ} : γ ∈ parSet K a b ↔ γ.val ∈ parab (st (a + b) K a) := by
  rw [parab_tri]
  refine ⟨by rintro ⟨m, l, rfl⟩; exact ⟨_, _, (tri_mul 1 (l.1.val, l.2.val) m 0).symm⟩, fun ⟨⟨x, y⟩, w, e⟩ => ?_⟩
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ : IsUnit x ∧ IsUnit y := by
    have := γ.isUnit
    rwa [← e, tri, isUnit_map_iff, isUnit_fromBlocks_zero₂₁] at this
  exact ⟨w * y⁻¹.val, (x, y), Units.ext (.trans (by simp [← e, Matrix.mul_assoc, -coe_units_inv]) (tri_mul 1 (x.val, y.val) _ 0).symm)⟩

theorem dense_mat {m n : ℕ} : DenseRange fun l : Matrix (Fin m) (Fin n) K => l.map (algebraMap K (Af K)) :=
  .piMap fun _ => .piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap

theorem near_tri (T x w) : Near T (parab (st (a + b) K a)) (tri x w) := by
  have d := ((dense_mat (K := K) (m := a) (n := a)).prodMap (dense_mat (K := K) (m := b) (n := b))).prodMap (dense_mat (K := K) (m := a) (n := b))
  have c := (MayerVietoris₅.isClosed_near (T := T) (U := parab (st (a + b) K a))).preimage (continuous_tri (a := a) (b := b) (B := Af K))
  have := c.closure_subset_iff.2 (Set.range_subset_iff.2 fun x => by
    simp only [Set.mem_preimage, Set.mem_setOf, Prod.map, ← tri_map]
    exact subset_closure ⟨_, parab_tri.2 ⟨x.1, x.2, rfl⟩, rfl⟩) (d (x, w))
  simpa only [Set.mem_preimage, Set.mem_setOf] using this

variable (a b k K)

def faceBlocks : Blocks (a + b) a k K (SquareMatrix₁₃ a K) (SquareMatrix₁₃ b K) ∅ where
  θ := dg k
  onto z := ⟨tri z 0, mem_upper.2 (by simpa using parab_tri.2 ⟨z, 0, rfl⟩), by simp⟩
  fst l := by simp [← Matrix.ext_iff, diagBlocks_apply, Root, Fin.forall_fin_add]
  snd l := by simp [← Matrix.ext_iff, diagBlocks_apply, Root, Fin.forall_fin_add, (Fin.is_lt _).not_ge]

def openBlocks : Blocks (a + b) 0 k K Unit (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (insert a ∅) where
  θ := .prod 0 (dg k)
  onto z := ⟨tri z.2 0, mem_upper.2 (Set.forall_mem_insert.2 ⟨mem_parab.2 (by simp), by simpa using parab_tri.2 ⟨z.2, 0, rfl⟩⟩), Prod.ext rfl (diagBlocks_tri (k := k) ..)⟩
  fst l := by simp
  snd l := by simp [← Matrix.ext_iff, diagBlocks_apply, Root, Fin.forall_fin_add, (Fin.is_lt _).not_ge]

end ArtinAllFields.EF.Op.StandardFlagCohomology
