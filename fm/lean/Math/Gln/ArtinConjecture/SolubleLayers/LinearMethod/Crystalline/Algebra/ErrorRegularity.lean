import Mathlib
open Matrix
namespace ArtinSoluble.L.Crys
variable {F B J J' κ : Type} [CommRing F] [CommRing B]

variable (J) in
def forms (O : Subring F) : Submodule O ((J → F) →ₗ[F] F) := .span O (.range fun j => LinearMap.proj j)

variable {O O' : Subring F} {P : Subring B} {α : (J → F) →ₗ[F] F}

theorem proj_mem_forms (j : J) : LinearMap.proj j ∈ forms J O := Submodule.subset_span ⟨j, rfl⟩
theorem smul_mem_forms {a : F} (h : a ∈ O) (k : α ∈ forms J O) : a • α ∈ forms J O := Submodule.smul_mem _ (⟨a, h⟩ : O) k

theorem comp_mem_forms (le : O ≤ O') (h : α ∈ forms J O) (π : (J' → F) →ₗ[F] J → F)
    (k : ∀ j, LinearMap.proj j ∘ₗ π ∈ forms J' O') : α ∘ₗ π ∈ forms J' O' := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact k j
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul a _ _ b => exact smul_mem_forms (le a.2) b

theorem forms_mono (le : O ≤ O') (h : α ∈ forms J O) : α ∈ forms J O' := comp_mem_forms le h .id proj_mem_forms

theorem apply_mem_of_forms (h : α ∈ forms J O) {c : J → F} (k : ∀ j, c j ∈ O) : α c ∈ O := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact k j
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul a _ _ b => exact mul_mem a.2 b

theorem exists_lift_form (r : B →+* F) (hr : O ≤ P.map r) (h : α ∈ forms J O) : ∃ β ∈ forms J P,
    ∀ (μ : B →+ F) D E, (∀ j a, μ (a * D j) = r a * E j) → ∀ a, μ (a * β D) = r a * α E := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact ⟨_, proj_mem_forms j, fun _ _ _ h => h j⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨x, hx, a⟩, y, hy, b⟩ := And.intro a b
    exact ⟨x + y, add_mem hx hy, fun μ D E h c => by simp [mul_add, a μ D E h, b μ D E h]⟩
  | smul a _ _ b =>
    obtain ⟨y, hy, b⟩ := b
    obtain ⟨x, hx, e⟩ := hr a.2
    exact ⟨x • y, smul_mem_forms hx hy, fun μ D E h c => by simp [← mul_assoc, b μ D E h, e, Subring.smul_def]⟩

variable [Fintype κ] [DecidableEq κ]

theorem det_mem {M : Matrix κ κ F} (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

theorem adjugate_mem {M : Matrix κ κ F} (h : ∀ i j, M i j ∈ O) (i j) : M.adjugate i j ∈ O := by
  rw [adjugate_apply]
  refine det_mem fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]; split_ifs <;> simp [h]

theorem det_forms_mem {u : F} {y : κ → J → F} (h : ∀ x : κ → J, u * (of fun l k => y k (x l)).det ∈ O)
    {ξ : κ → (J → F) →ₗ[F] F} (hξ : ∀ l, ξ l ∈ forms J O) : u * (of fun l k => ξ l (y k)).det ∈ O := by
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (hξ l)
  have : (of fun l k => ξ l (y k)).det = (detRowAlternating (R := F)).toMultilinearMap
      fun l => ∑ j ∈ (c l).support, (c l j : F) • fun k => y k j :=
    congrArg det (by ext l k; simp [← hc, Finsupp.sum, Subring.smul_def])
  rw [this, MultilinearMap.map_sum_finset, Finset.mul_sum]
  refine sum_mem fun x _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_left_comm]
  exact mul_mem (prod_mem fun _ _ => Subtype.prop _) (h x)

theorem error_mem (r : B →+* F) (hr : O ≤ P.map r) (μ : B →+ F) (hμ : ∀ x ∈ P, μ x ∈ O) {u : B} (hu : r u = 1)
    {y N : κ → J → B} {w E : κ → J → F} (hy : ∀ k j, r (y k j) = w k j) (hN : ∀ k j, r (N k j) = w k j)
    (rN : ∀ k j, N k j ∈ P) (ry : ∀ x : κ → J, u * (of fun l k => y k (x l)).det ∈ P)
    (π : (J → B) →ₗ[B] J → B) (hπ : ∀ j, LinearMap.proj j ∘ₗ π ∈ forms J P) (g : κ → B)
    (hE : ∀ k j a, μ (a * (π (y k) - g k • N k) j) = r a * E k j)
    {ξ : κ → (J → F) →ₗ[F] F} (hξ : ∀ l, ξ l ∈ forms J O) (dual : ∀ l k, ξ l (w k) = if l = k then 1 else 0)
    (hα : α ∈ forms J O) (kill : ∀ k, α (w k) = 0) (k₀ : κ) : α (E k₀) ∈ O := by
  obtain ⟨β, hβ, eβ⟩ := exists_lift_form r hr hα
  choose ζ hζ eζ using fun l => exists_lift_form r hr (hξ l)
  have one {z : κ → J → B} (h : ∀ k j, r (z k j) = w k j) : r.mapMatrix (of fun l k => ζ l (z k)) = 1 := by
    ext l k; simpa [dual, one_apply] using eζ l r (z k) (w k) (by simp [h]) 1
  let Q : Matrix κ κ B := of fun l k => ζ l (N k)
  have hQ (l k) : Q l k ∈ P := apply_mem_of_forms (hζ l) (rN k)
  let c : κ → B := (fun k => β (N k)) ᵥ* Q.adjugate
  have rc (l) : r (c l) = 0 := by
    have (k : κ) : r (β (N k)) = 0 := by simpa [kill] using eβ r (N k) (w k) (by simp [hN]) 1
    simp [c, vecMul, dotProduct, this]
  have rQ : r Q.det = 1 := by rw [RingHom.map_det, one hN, det_one]
  let γ := Q.det • β - ∑ l, c l • ζ l
  have hγ : γ ∈ forms J P := Submodule.sub_mem _ (smul_mem_forms (det_mem hQ) hβ) (sum_mem fun l _ =>
    smul_mem_forms (sum_mem fun k _ => mul_mem (apply_mem_of_forms hβ (rN k)) (adjugate_mem hQ _ _)) (hζ l))
  have γN (k) : γ (N k) = 0 := by
    have : (c ᵥ* Q) k = Q.det * β (N k) := by simp [c, adjugate_mul, vecMul_smul]
    simp only [γ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, sub_eq_zero]
    exact this.symm
  have γy (k a) : μ (a * γ (π (y k))) = r a * α (E k) := by
    rw [show γ (π (y k)) = γ (π (y k) - g k • N k) by simp [γN]]
    have := hE k
    generalize π (y k) - g k • N k = D at this
    simp [γ, mul_sub, Finset.mul_sum, ← mul_assoc, eβ μ D _ this, eζ _ μ D _ this, rc, rQ]
  have key := hμ _ (det_forms_mem ry (ξ := Function.update ζ k₀ (γ ∘ₗ π)) fun l => by
    rw [Function.update_apply]; split_ifs; exacts [comp_mem_forms le_rfl hγ π hπ, hζ l])
  let Y : Matrix κ κ B := of fun l k => ζ l (y k)
  have e : (of fun l k => Function.update ζ k₀ (γ ∘ₗ π) l (y k)) = Y.updateRow k₀ fun k => γ (π (y k)) := by
    ext l k; by_cases h : l = k₀ <;> simp [h, Y]
  have rY (k) : r (Y.adjugate k k₀) = (1 : Matrix κ κ F) k k₀ := by
    rw [← adjugate_one, ← one hy, ← RingHom.map_adjugate]; rfl
  rw [e, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose] at key
  simpa [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, γy, hu, rY, one_apply] using key

end ArtinSoluble.L.Crys
