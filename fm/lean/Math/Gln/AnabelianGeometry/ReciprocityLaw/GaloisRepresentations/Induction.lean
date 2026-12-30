import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Induction
open Matrix Polynomial Topology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {f : H →* G}

theorem mem_range_iff (g : G) (a b : G ⧸ f.range) : a.out⁻¹ * g * b.out ∈ f.range ↔ a = g • b := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
    MulAction.Quotient.coe_smul_out]

section blocks
variable {A : Type} [Ring A]

variable (f) in
def blocks (s : H → A) (g : G) : Matrix (G ⧸ f.range) (G ⧸ f.range) A :=
  of fun a b => Function.extend f s 0 (a.out⁻¹ * g * b.out)

theorem blocks_of_ne (s : H → A) {g : G} {a b : G ⧸ f.range} (h : a ≠ g • b) :
    blocks f s g a b = 0 :=
  Function.extend_apply' _ _ _ (mt (mem_range_iff g a b).1 h)

theorem blocks_of_eq (hf : Function.Injective f) (s : H → A) {g : G} {a b : G ⧸ f.range} {x : H}
    (h : f x = a.out⁻¹ * g * b.out) : blocks f s g a b = s x := by
  rw [blocks, of_apply, ← h, hf.extend_apply]

theorem blocks_eq_diagonal (hf : Function.Injective f) (s : H → A) {g : G} {x : G → H}
    (h : ∀ c, f (x c) = c⁻¹ * g * c) : blocks f s g = diagonal fun a => s (x a.out) := by
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · rw [diagonal_apply_eq, blocks_of_eq hf s (h _)]
  · rw [diagonal_apply_ne _ hab, blocks_of_ne]
    rwa [← (mem_range_iff g b b).1 ⟨_, h _⟩]

def blocksHom [Fintype (G ⧸ f.range)] (hf : Function.Injective f) (s : H →* A) :
    G →* Matrix (G ⧸ f.range) (G ⧸ f.range) A where
  toFun := blocks f s
  map_one' := by rw [blocks_eq_diagonal hf s (x := 1) (by simp)]; simp
  map_mul' g g' := by
    ext a b
    rw [mul_apply, Fintype.sum_eq_single (g' • b) fun c hc => by rw [blocks_of_ne s hc, mul_zero]]
    by_cases h : a = g • g' • b
    · obtain ⟨x, hx⟩ := (mem_range_iff _ _ _).2 h
      obtain ⟨y, hy⟩ := (mem_range_iff g' _ b).2 rfl
      rw [blocks_of_eq hf s hx, blocks_of_eq hf s hy, ← map_mul]
      exact blocks_of_eq hf s (by rw [map_mul, hx, hy]; group)
    · rw [blocks_of_ne s h, zero_mul, blocks_of_ne s (by rwa [mul_smul])]

end blocks

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] (hf : IsOpenEmbedding f)

include hf in
theorem continuous_extend {A : Type} [Zero A] [TopologicalSpace A] {s : H → A} (hs : Continuous s) :
    Continuous (Function.extend f s 0) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases h : g ∈ f.range
  · obtain ⟨x, rfl⟩ := h
    rw [← hf.continuousAt_iff, Function.extend_comp hf.injective]
    exact hs.continuousAt
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [(f.range.isClosed_of_isOpen hf.isOpen_range).isOpen_compl.mem_nhds h] with y hy
    exact (Function.extend_apply' s (0 : G → A) y hy).symm

variable [Fintype (G ⧸ f.range)] {k : Type} [Field k] [TopologicalSpace k] {N : ℕ}
  (s : H →ₜ* GL (Fin N) k)

def induced : G →ₜ* GL (Fin (Fintype.card ((G ⧸ f.range) × Fin N))) k :=
  let F := (((compAlgEquiv (G ⧸ f.range) (Fin N) k k).trans
    (reindexAlgEquiv k k (Fintype.equivFin _))).toMulEquiv.toMonoidHom).comp
      (blocksHom hf.injective ((Units.coeHom _).comp s.toMonoidHom))
  have hF : Continuous F := continuous_matrix fun _ _ =>
    ((continuous_extend hf (Units.continuous_val.comp s.continuous)).comp
      ((continuous_const.mul continuous_id).mul continuous_const)).matrix_elem _ _
  ⟨F.toHomUnits, Units.continuous_iff.2 ⟨hF, hF.comp continuous_inv⟩⟩

theorem induced_apply (g : G) : (induced hf s g).val = reindex (Fintype.equivFin _)
    (Fintype.equivFin _) (comp _ _ _ _ k (blocks f (fun x => (s x).val) g)) := rfl

theorem trace_induced (g : G) : (induced hf s g).val.trace =
    ∑ a : G ⧸ f.range, Function.extend f (fun x => (s x).val.trace) 0 (a.out⁻¹ * g * a.out) := by
  rw [induced_apply, trace, ← (Fintype.equivFin _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (blocks f (fun x => (s x).val) g a a).trace
  · simp [trace]
  rw [blocks, of_apply, Function.apply_extend trace]
  simp only [Function.comp_def, Pi.zero_def, trace_zero]

theorem induced_eq_one {g : G} (h : ∀ c, ∃ x, f x = c⁻¹ * g * c ∧ s x = 1) : induced hf s g = 1 := by
  choose x hx hs using h
  ext1
  rw [induced_apply, blocks_eq_diagonal hf.injective _ hx]
  simp only [hs, Units.val_one, diagonal_one, Matrix.comp_one, reindex_apply, submatrix_one_equiv]

theorem exists_mem_roots {g : G} (hg : g ∈ f.range.normalCore) {α : k}
    (h : α ∈ (induced hf s g).val.charpoly.roots) :
    ∃ c x, f x = c⁻¹ * g * c ∧ α ∈ (s x).val.charpoly.roots := by
  have hx (c : G) : ∃ x, f x = c⁻¹ * g * c := by simpa using hg c⁻¹
  choose x hx using hx
  rw [induced_apply, charpoly_reindex, blocks_eq_diagonal hf.injective _ hx, comp_diagonal,
    charpoly_reindex, mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly, scalar_apply,
    ← blockDiagonal_diagonal fun _ _ => α, ← blockDiagonal_sub, det_blockDiagonal] at h
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h
  exact ⟨_, _, hx a.out, (mem_roots (charpoly_monic _).ne_zero).2 ((eval_charpoly _ _).trans ha)⟩

theorem exists_surjective (t : G →* GL (Fin N) k) (h : ∀ x, s x = t (f x)) :
    ∃ π : (Fin (Fintype.card ((G ⧸ f.range) × Fin N)) → k) →ₗ[k] (Fin N → k),
      Function.Surjective π ∧ ∀ g y, π ((induced hf s g).val *ᵥ y) = (t g).val *ᵥ π y := by
  let e := Fintype.equivFin ((G ⧸ f.range) × Fin N)
  let P : Matrix (Fin N) _ k := of fun i j => (t (e.symm j).1.out).val i (e.symm j).2
  refine ⟨P.mulVecLin, fun y => ?_, fun g y => ?_⟩
  · obtain ⟨a⟩ : Nonempty (G ⧸ f.range) := inferInstance
    obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 (t a.out).isUnit y
    refine ⟨fun j => if (e.symm j).1 = a then z (e.symm j).2 else 0, funext fun i => ?_⟩
    rw [mulVecLin_apply, mulVec, dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]
    simp [P, mulVec, dotProduct]
  simp only [mulVecLin_apply, mulVec_mulVec]
  congr 1
  ext i j
  obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
  have key : ∑ a : G ⧸ f.range, (t a.out).val * blocks f (fun x => (s x).val) g a b =
      (t g).val * (t b.out).val := by
    obtain ⟨x, hx⟩ := (mem_range_iff g _ b).2 rfl
    rw [Fintype.sum_eq_single (g • b) fun c hc => by rw [blocks_of_ne _ hc, mul_zero],
      blocks_of_eq hf.injective _ hx, h, hx]
    simp only [← Units.val_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  rw [mul_apply, ← e.sum_comp, Fintype.sum_prod_type, induced_apply]
  simpa [P, e, Matrix.sum_apply, mul_apply] using congrFun₂ key i j

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Induction
