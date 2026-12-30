import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Drinfeld.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
open Function SurfaceGroup

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] {B : Aut P} {γ u v : P} {φ : Aut Tripod} {f : Tripod}
  {m : Completion (Multiplicative ℤ)}

theorem exists_mappingClass {n : ℕ} (w w' δ : Fin (n + 1) → SurfaceGroup 0 (n + 1))
    (e : Equiv.Perm (Fin (n + 1))) (h : AnabelianReciprocityLaw.surfaceWord ![] ![] w = 1) (h' : AnabelianReciprocityLaw.surfaceWord ![] ![] w' = 1)
    (hw : ∀ i, lift _ _ w h (w' i) = c i ∧ lift _ _ w' h' (w i) = c i ∧ δ i * c (e i) * (δ i)⁻¹ = w i) :
    ∃ A : Aut (ProSurface 0 (n + 1)), Extends A 1 ∧ PermutesCusps A ∧ ∀ i, A (η (c i)) = η (w i) := by
  let A : MulAut (SurfaceGroup 0 (n + 1)) := (lift _ _ w h).toMulEquiv (lift _ _ w' h')
    (hom_ext (by simp) (by simp) (by simp [hw])) (hom_ext (by simp) (by simp) (by simp [hw]))
  have hA (i) : IsConj (c (e i)) (A (c i)) := isConj_iff.2 ⟨δ i, by simp [A, hw]⟩
  exact ⟨hatAut A, extends_hatAut A e hA, ⟨e, fun i => mapsCusp_hatAut (hA i)⟩, by simp [A]⟩

theorem exists_swap : ∃ A : Aut Tripod, Extends A 1 ∧ PermutesCusps A ∧ A x = y ∧ A y = x := by
  obtain ⟨A, h, h', e⟩ := exists_mappingClass (n := 2) ![c 1, c 0, (c 1 * c 0)⁻¹] ![c 1, c 0, (c 1 * c 0)⁻¹]
    ![1, 1, c 1] (.swap 0 1) (by simp [AnabelianReciprocityLaw.surfaceWord]) (by simp [AnabelianReciprocityLaw.surfaceWord])
    fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, Tripod.c_two]
  exact ⟨A, h, h', e 0, e 1⟩

theorem exists_halfTwist : ∃ A : Aut Tripod, Extends A 1 ∧ PermutesCusps A ∧ A x = x ∧ A y = (y * x)⁻¹ := by
  obtain ⟨A, h, h', e⟩ := exists_mappingClass (n := 2) ![c 0, (c 1 * c 0)⁻¹, c 1]
    ![c 0, (c 0 * c 1)⁻¹, c 0 * c 1 * (c 0)⁻¹] ![1, c 1, 1] (.swap 1 2) (by simp [AnabelianReciprocityLaw.surfaceWord])
    (by simp [AnabelianReciprocityLaw.surfaceWord, mul_assoc])
    fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, Tripod.c_two, mul_assoc]
  exact ⟨A, h, h', e 0, by simpa using e 1⟩

theorem exists_power_eq (φ : Aut Tripod) {i : Fin 3} {δ ε : Tripod} {k l}
    (hk : inn ε (φ (η (c i))) = power (η (c i)) k) (hl : δ * power (η (c i)) k * δ⁻¹ = power (η (c i)) l) :
    ∃ m, power (η (c i)) m = δ := by
  refine mem_inertia.1 (inertia_malnormal (by simp) ?_ (mem_inertia.2 ⟨k, rfl⟩) (mem_inertia.2 ⟨l, hl.symm⟩)).2
  rw [← hk, EmbeddingLike.map_ne_one_iff, EmbeddingLike.map_ne_one_iff, map_ne_one_iff _ (η_injective (n := 2))]
  intro h
  have := congr(lift (G := Multiplicative (ZMod 3)) ![] ![] (fun _ : Fin 3 => .ofAdd 1) (by decide) $h)
  simp at this

def Acts (B : Aut P) (γ u v : P) (φ : Aut Tripod) : Prop := ∀ w, γ * B (word u v w) * γ⁻¹ = word u v (φ w)

theorem Acts.subst (h : Acts B γ u v φ) {δ r s : Tripod} (h' : Acts φ δ r s φ) :
    Acts B (word u v δ * γ) (word u v r) (word u v s) φ := fun w => by
  rw [← map_word (word u v), ← map_word (word u v), ← h' w, map_mul, map_mul, ← h, map_inv]
  group

theorem Acts.acts_of_innerAut_mul {δ : P} (h : Acts (inn δ * B) γ u v φ) : Acts B (γ * δ) u v φ := fun w => by
  rw [← h w, Aut.mul_apply, innerAut_apply]
  group

theorem Acts.conj (h : Acts B γ u v φ) (A : Aut P) : Acts (A * B * A⁻¹) (A γ) (A u) (A v) φ := fun w => by
  rw [← map_word A, ← map_word A, ← h w]
  simp [-map_word]

theorem Acts.mul (h : Acts B γ u v φ) {A : Aut P} (hγ : A γ = γ) (hu : A u = inn γ u) (hv : A v = inn γ v) :
    Acts (A * B) 1 u v φ := fun w => by
  have := congr(A $(h w))
  rw [map_word A, hu, hv, ← map_word (inn γ), innerAut_apply] at this
  simpa [hγ, -map_word] using this

theorem Acts.eq_one {δ : Tripod} (h : Acts φ δ x y φ) : δ = 1 :=
  innerAut_injective (by simp) <| Aut.ext <| (EquivLike.surjective φ).forall.2 fun w => by simpa using h w

theorem acts_self (φ : Aut Tripod) : Acts φ 1 x y φ := by simp [Acts]

theorem exists_acts (h : Extends φ φ) (hc : KeepsCusps φ) {A : Aut Tripod} (hA : Extends A 1)
    (he : PermutesCusps A) : ∃ δ, Acts φ δ (A x) (A y) φ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨δ, hδ⟩ := outer_eq_outer.1 <| ((hA.mul h).mul hA.inv).outer_eq <|
    e.surjective.forall.2 fun i => ((he i).mul (hc i)).mul (he i).inv
  have := (acts_self φ).conj A
  rw [hδ] at this
  exact ⟨_, by simpa using this.acts_of_innerAut_mul⟩

structure IsSymmetric (φ : Aut Tripod) (f : Tripod) (m : Completion (Multiplicative ℤ)) : Prop where
  commutator : f ∈ (commutator Tripod).topologicalClosure
  acts_swap : Acts φ f y x φ
  acts_halfTwist : Acts φ (power x m) x (y * x)⁻¹ φ

theorem exists_isSymmetric (h : Extends φ φ) (hc : KeepsCusps φ) :
    ∃ ψ f m, outer ψ = outer φ ∧ IsSymmetric ψ f m := by
  have key (δ : Tripod) {A} := exists_acts (A := A) (φ := inn δ * φ) (h.congr (by simp) (by simp))
    fun i => (mapsCusp_innerAut δ i).mul (hc i)
  obtain ⟨δ, l, hl⟩ := (mapsCusp_iff (by simp)).1 (hc 0)
  obtain ⟨A, hA, hA', hx, hy⟩ := exists_swap
  obtain ⟨f₀, hf₀⟩ := key δ⁻¹ hA hA'
  rw [hx, hy] at hf₀
  obtain ⟨k, hk⟩ := mem_inertia.1 <| word_mem (S := inertia 0 0) (u := x) (Subgroup.isClosed_topologicalClosure _)
    (mem_inertia.2 ⟨η (.ofAdd 1), by simp⟩) (one_mem _) f₀
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = inn (power x k * δ⁻¹) * φ := ⟨_, rfl⟩
  have hψx : ψ x = power x l := by
    simpa [hψ, hl, mul_assoc, -map_power] using (commute_power_power x k l).mul_inv_cancel
  obtain ⟨f, hf, hf₁⟩ : ∃ f, Acts ψ f y x ψ ∧ word x 1 f = 1 := by
    refine ⟨power y k * f₀ * (power x k)⁻¹, fun w => ?_, by simp [← hk]⟩
    simpa [hψ, mul_assoc, -map_word] using congr(power y k * $(hf₀ w) * (power y k)⁻¹)
  have two : word y x f * f = 1 := Acts.eq_one (φ := ψ) (by simpa using hf.subst hf)
  obtain ⟨A, hA, hA', hx, hy⟩ := exists_halfTwist
  obtain ⟨ε, hε⟩ := key (power x k * δ⁻¹) hA hA'
  rw [hx, hy, ← hψ] at hε
  obtain ⟨m, rfl⟩ := exists_power_eq ψ (i := 0) (ε := 1) (δ := ε) (k := l) (l := l) (by simpa)
    (by simpa [hψx] using hε x)
  have : word y 1 f = 1 := by simpa using congr(word y x $hf₁)
  exact ⟨ψ, f, m, by simp [hψ], mem_commutator hf₁ (by simpa [this] using congr(word 1 y $two)), hf, hε⟩

namespace IsSymmetric
variable (S : IsSymmetric φ f m)
include S

theorem swap (h : Acts B γ u v φ) : Acts B (word u v f * γ) v u φ := by simpa using h.subst S.acts_swap

theorem halfTwist (h : Acts B γ u v φ) : Acts B (power u m * γ) u (v * u)⁻¹ φ := by
  simpa using h.subst S.acts_halfTwist

theorem twoCycle (u v : P) : word v u f = (word u v f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa using congr(word u v $((S.swap S.acts_swap).eq_one)))

theorem hexagon (u v w : P) (h : u * v * w = 1) :
    word w u f * power w m * word v w f * power v m * word u v f * power u m = 1 := by
  have e := S.halfTwist <| S.swap <| S.halfTwist <| S.swap <| S.halfTwist S.acts_swap
  simp only [mul_inv_rev, mul_inv_cancel_left, inv_inv, inv_mul_cancel_right] at e
  rw [mul_eq_one_comm, eq_inv_of_mul_eq_one_right h]
  simpa [mul_assoc] using congr(word u v $(e.eq_one))

theorem apply_x : φ x = power x m ^ 2 * x := by
  have e := S.halfTwist S.acts_halfTwist
  have hw (w) : word x ((y * x)⁻¹ * x)⁻¹ w = x⁻¹ * w * x := by
    simpa [mul_assoc, -map_word] using (map_word (inn x⁻¹) x y w).symm
  rw [← ((commute_power (.refl x) m).pow_right 2).eq, eq_comm, ← mul_inv_eq_one]
  refine Acts.eq_one (φ := φ) fun w => ?_
  have := congr(x * $(e w) * x⁻¹)
  rw [hw, hw] at this
  simpa [sq, mul_assoc] using this

theorem apply_left (h : Acts B γ u v φ) : γ * B u * γ⁻¹ = power u (m ^ 2 * η (.ofAdd 1)) := by
  simpa [S.apply_x] using h x

theorem apply_y : φ y = f⁻¹ * (power y m ^ 2 * y) * f := by
  simpa [mul_assoc] using congr(f⁻¹ * $(S.apply_left S.acts_swap) * f)

end IsSymmetric

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
