import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
section
variable {K : Type} [Field K] {N : ℕ}
theorem dotProductBilin_nondegenerate : LinearMap.BilinForm.Nondegenerate (dotProductBilin K K : (Fin N → K) →ₗ[K] _ →ₗ[K] K) :=
  ⟨fun _ h => dotProduct_eq_zero _ h, fun _ h => dotProduct_eq_zero _ fun w => (dotProduct_comm _ _).trans (h w)⟩
theorem mem_span_of_dotProduct_eq_zero {I : Type} (y : I → Fin N → K) {v : Fin N → K} (h : ∀ w, (∀ i, y i ⬝ᵥ w = 0) → v ⬝ᵥ w = 0) : v ∈ Submodule.span K (Set.range y) := by
  rw [← LinearMap.BilinForm.orthogonal_orthogonal dotProductBilin_nondegenerate (fun a b o => (dotProduct_comm b a).trans o) (Submodule.span K _)]
  exact fun w o => (dotProduct_comm w v).trans (h w fun i => o _ (Submodule.subset_span ⟨i, rfl⟩))
theorem mulVec_mem_of_orthogonal_of_finrank (M : Matrix (Fin N) (Fin N) K) (β : Fin N → K) (F F' : Submodule K (Fin N → K)) (d : N + 1 ≤ finrank K F + finrank K F')
    (h : ∀ v, v ⬝ᵥ β = 0 → M *ᵥ v ∈ F → ∀ w ∈ F', v ⬝ᵥ w = 0) {v : Fin N → K} (o : ∀ w ∈ F', v ⬝ᵥ w = 0) : M *ᵥ v ∈ F := by
  let L := (dotProductBilin K K β).prod (F.mkQ ∘ₗ M.mulVecLin)
  have m : ∀ v, v ∈ LinearMap.ker L ↔ v ⬝ᵥ β = 0 ∧ M *ᵥ v ∈ F := fun v => by simp [L, dotProduct_comm β]
  have l : LinearMap.ker L ≤ LinearMap.BilinForm.orthogonal (dotProductBilin K K) F' := fun v a w b => (dotProduct_comm w v).trans (h v ((m v).1 a).1 ((m v).1 a).2 w b)
  have e1 := L.finrank_range_add_finrank_ker
  have e2 := (LinearMap.range L).finrank_le
  have e3 := F.finrank_quotient_add_finrank
  have e4 := LinearMap.BilinForm.finrank_orthogonal dotProductBilin_nondegenerate F'
  rw [finrank_prod, finrank_self] at e2
  rw [finrank_fin_fun] at e1 e3 e4
  refine ((m v).1 ((Submodule.eq_of_le_of_finrank_le l (by omega)).ge fun w b => (dotProduct_comm w v).trans (o w b))).2
end
section
variable {Q R : Type} [Group Q] [CommMonoid R] {O : Subgroup Q} {f : Q → R} (o : f 1 = 1) (m : ∀ a ∈ O, ∀ b ∈ O, f (a * b) = f a * f b)
include o m
theorem map_list_prod_of_mem (l : List Q) (h : ∀ u ∈ l, u ∈ O) : f l.prod = (l.map f).prod := by
  induction l with
  | nil => exact o
  | cons a l i =>
    have k := List.forall_mem_cons.1 h
    rw [List.prod_cons, m a k.1 _ (O.list_prod_mem k.2), i k.2]; rfl
theorem prod_cusp_values_eq_one_of_relation {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (h : ∀ i, Fin.append (Fin.append a b) (y ∘ .succ) i ∈ O) (e : rel a b * (List.ofFn y).prod = 1) :
    (∀ k, y k ∈ O) ∧ ∏ k, f (y k) = 1 := by
  have ha : ∀ i, a i ∈ O := fun i => by simpa using h (.castAdd n (.castAdd g i))
  have hb : ∀ i, b i ∈ O := fun i => by simpa only [Fin.append_left, Fin.append_right] using h (.castAdd n (.natAdd g i))
  have hy : ∀ i : Fin n, y i.succ ∈ O := fun i => by simpa using h (.natAdd _ i)
  have c : ∀ u ∈ List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹, u ∈ O := List.forall_mem_ofFn_iff.2 fun i => mul_mem (mul_mem (mul_mem (ha i) (hb i)) (inv_mem (ha i))) (inv_mem (hb i))
  have r : rel a b ∈ O := O.list_prod_mem c
  have q : (List.ofFn y).prod ∈ O := (O.mul_mem_cancel_left r).1 (e ▸ one_mem O)
  have y0 : ∀ k, y k ∈ O := Fin.cases ((O.mul_mem_cancel_right (O.list_prod_mem (List.forall_mem_ofFn_iff.2 hy))).1 (by simpa [List.ofFn_succ] using q)) hy
  have i : ∀ u ∈ O, f u * f u⁻¹ = 1 := fun u k => by rw [← m u k _ (inv_mem k), mul_inv_cancel, o]
  have r1 : f (rel a b) = 1 := by
    rw [rel, map_list_prod_of_mem o m _ c, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Function.comp, m _ (mul_mem (mul_mem (ha j) (hb j)) (inv_mem (ha j))) _ (inv_mem (hb j)), m _ (mul_mem (ha j) (hb j)) _ (inv_mem (ha j)), m _ (ha j) _ (hb j),
      mul_right_comm (f (a j)), i _ (ha j), one_mul, i _ (hb j)]
  refine ⟨y0, ?_⟩
  have := congrArg f e
  rwa [m _ r _ q, r1, one_mul, o, map_list_prod_of_mem o m _ (List.forall_mem_ofFn_iff.2 y0), List.map_ofFn, List.prod_ofFn] at this
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem cocycle_congr_character {ψ c ψ' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, ψ' u = ψ u) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c :=
  ⟨z.1.congr e, z.2.1, (e 1 O.one_mem).trans z.2.2.1, fun a ha b hb => by
    rw [e a ha, e b hb, e _ (mul_mem ha hb)]; exact z.2.2.2 a ha b hb⟩
theorem duality_isCocycle_aux : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
theorem exists_character_inv (ζ : CharacterSpace₂ p O) : ∃ ξ : CharacterSpace₂ p O, ξ.1 = ζ.1⁻¹ := by
  obtain ⟨ψ, z, k⟩ := ζ
  have n : ∀ u ∈ O, ψ u ≠ 0 := fun u h => left_ne_zero_of_mul_eq_one (by rw [← (z.2.2.2 u h _ (inv_mem h)).1, mul_inv_cancel, z.2.2.1])
  exact ⟨⟨ψ⁻¹, ⟨z.1.inv₀ n, z.2.1, by simp [z.2.2.1], fun a ha b hb => by simp [(z.2.2.2 a ha b hb).1, mul_comm]⟩, fun u h => by simp [k u h]⟩, rfl⟩
omit [Fact p.Prime] in
theorem isFreeProPOn_generator_mem {n : ℕ} {x : Fin n → Q} (h : Fr p O x) (i) : x i ∈ O := by
  obtain ⟨-, -, z, e, -⟩ := h
  exact e i ▸ (z i).2
end ProPGrothendieck.HyperbolicCurves
