import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Nakayama

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Charts
open Matrix MvPolynomial

section Linear
variable {T σ : Type} [CommRing T] [Fintype σ]

def IsLinearForm (L : ∀ (k : Type) [Field k], (T →+* k) → (σ → k) → k) : Prop :=
  ∃ w : σ → T, ∀ (k : Type) [Field k] (f : T →+* k) (v : σ → k), L k f v = ∑ i, f (w i) * v i

variable {L L' : ∀ (k : Type) [Field k], (T →+* k) → (σ → k) → k}

theorem IsLinearForm.add (h : IsLinearForm L) (h' : IsLinearForm L') :
    IsLinearForm fun k _ f v => L k f v + L' k f v := by
  obtain ⟨w, h⟩ := h
  obtain ⟨w', h'⟩ := h'
  exact ⟨w + w', fun k _ f v => by simp [h, h', add_mul, Finset.sum_add_distrib]⟩

theorem isLinearForm_apply (i : σ) : IsLinearForm (T := T) fun _ _ _ v => v i := by
  classical
  exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

def IsLinearSystem (Q : ∀ (k : Type) [Field k], (T →+* k) → (σ → k) → Prop) : Prop :=
  ∃ W : Set (σ → T), ∀ (k : Type) [Field k] (f : T →+* k) (v : σ → k),
    Q k f v ↔ ∀ w ∈ W, ∑ i, f (w i) * v i = 0

variable {Q Q' : ∀ (k : Type) [Field k], (T →+* k) → (σ → k) → Prop}

theorem IsLinearForm.eq (h : IsLinearForm L) (h' : IsLinearForm L') :
    IsLinearSystem fun k _ f v => L k f v = L' k f v := by
  obtain ⟨w, h⟩ := h
  obtain ⟨w', h'⟩ := h'
  exact ⟨{w - w'}, fun k _ f v => by simp [h, h', sub_mul, sub_eq_zero]⟩

theorem isLinearSystem_sum (w : σ → T) : IsLinearSystem fun k _ (f : T →+* k) v =>
    ∑ i, f (w i) * v i = 0 := ⟨{w}, by simp⟩

theorem IsLinearSystem.and (h : IsLinearSystem Q) (h' : IsLinearSystem Q') :
    IsLinearSystem fun k _ f v => Q k f v ∧ Q' k f v := by
  obtain ⟨W, h⟩ := h
  obtain ⟨W', h'⟩ := h'
  exact ⟨W ∪ W', fun k _ f v => by simp [h, h', or_imp, forall_and]⟩

theorem IsLinearSystem.all {τ : Sort*} {Q : τ → ∀ (k : Type) [Field k], (T →+* k) → (σ → k) → Prop}
    (h : ∀ j, IsLinearSystem (Q j)) : IsLinearSystem fun k _ f v => ∀ j, Q j k f v := by
  choose W h using h
  exact ⟨⋃ j, W j, fun k _ f v => by simpa [h] using forall_comm⟩

theorem IsLinearSystem.exists_open (hQ : IsLinearSystem Q) {k : Type} [Field k] (π : T →+* k)
    (h : ∀ v, Q k π v → v = 0) :
    ∃ d, π d ≠ 0 ∧ ∀ (k : Type) [Field k] (f : T →+* k), f d ≠ 0 → ∀ v, Q k f v → v = 0 := by
  classical
  obtain ⟨W, hW⟩ := hQ
  obtain ⟨d, hd, hI⟩ := exists_smul_single_mem (π := π) (Submodule.span T W)
    fun v hv => h v ((hW ..).2 fun w hw => hv w (Submodule.subset_span hw))
  refine ⟨d, hd, fun k _ f hf v hv => funext fun i => ?_⟩
  let := f.toAlgebra
  have : Submodule.span T W ≤ LinearMap.ker (Fintype.linearCombination T v) :=
    Submodule.span_le.2 ((hW ..).1 hv)
  have : d • v i = 0 := by simpa using this (hI i)
  exact (mul_eq_zero_iff_left hf).1 this

end Linear

variable {g : ℕ} {R k : Type} [CommRing R] [Field k]

theorem isLinearForm_riemannSum (θ : Level g 16 → R) (a : Fin 4 → Level g 16) :
    (IsLinearForm fun k _ (f : R →+* k) v => riemannSum ![v, f ∘ θ, f ∘ θ, f ∘ θ] a) ∧
    (IsLinearForm fun k _ (f : R →+* k) v => riemannSum ![f ∘ θ, v, f ∘ θ, f ∘ θ] a) ∧
    (IsLinearForm fun k _ (f : R →+* k) v => riemannSum ![f ∘ θ, f ∘ θ, v, f ∘ θ] a) ∧
    (IsLinearForm fun k _ (f : R →+* k) v => riemannSum ![f ∘ θ, f ∘ θ, f ∘ θ, v] a) := by
  refine ⟨⟨fun i => riemannSum ![Pi.single i 1, θ, θ, θ] a, ?_⟩,
    ⟨fun i => riemannSum ![θ, Pi.single i 1, θ, θ] a, ?_⟩,
    ⟨fun i => riemannSum ![θ, θ, Pi.single i 1, θ] a, ?_⟩,
    ⟨fun i => riemannSum ![θ, θ, θ, Pi.single i 1] a, ?_⟩⟩
  all_goals
    intro k _ f v
    simp only [riemannSum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp [Fin.prod_univ_four, Pi.single_apply, apply_ite f]
    try ring

theorem isLinearSystem_isTangent (θ : Level g 16 → R) :
    IsLinearSystem fun k _ (f : R →+* k) v => IsTangent (f ∘ θ) v :=
  have h := isLinearForm_riemannSum θ
  IsLinearSystem.all fun a => .all fun m => .all fun _ =>
    ((h a).1.add (h a).2.1).eq ((h fun j => m - a j).2.2.1.add (h fun j => m - a j).2.2.2)

theorem isLinearSystem_isDeformation (θ : Level g 16 → R) :
    IsLinearSystem fun k _ (f : R →+* k) v => IsDeformation (f ∘ θ) v :=
  have h := isLinearForm_riemannSum θ
  have s a := (((h a).1.add (h a).2.1).add (h a).2.2.1).add (h a).2.2.2
  IsLinearSystem.and (.all fun a => (isLinearForm_apply (-a)).eq (isLinearForm_apply a))
    (IsLinearSystem.all fun a => .all fun m => .all fun _ => (s a).eq (s fun j => m - a j))

theorem exists_open_unramified {F : Frame g R} {ρ : R →+* k} {θ : Level g 16 → k}
    (h : F.IsUnramifiedAt ρ θ) : ∃ d : MvPolynomial (Level g 16) R, eval₂ ρ θ d ≠ 0 ∧
      ∀ (k : Type) [Field k] (f : R →+* k) θ, eval₂ f θ d ≠ 0 → F.IsUnramifiedAt f θ := by
  let x : Level g 16 → MvPolynomial (Level g 16) R := X
  have hx {k : Type} [Field k] (f : R →+* k) θ : eval₂Hom f θ ∘ x = θ := by ext; simp [x]
  have hc {k : Type} [Field k] (f : R →+* k) θ c χ a :
      eval₂ f θ (classPart x c χ a) = classPart θ c χ a := by
    rw [← coe_eval₂Hom, ← classPart_map, hx]
  obtain ⟨d₁, hd₁, h₁⟩ := ((isLinearSystem_isTangent x).and ((isLinearSystem_sum (C ∘ F.e)).and
    (.all fun j => isLinearSystem_sum (C ∘ F.o j)))).exists_open (eval₂Hom ρ θ) <| by
      rw [hx]
      simpa [dotProduct] using h.tangent
  obtain ⟨d₂, hd₂, h₂⟩ := ((isLinearSystem_isDeformation x).and ((isLinearSystem_sum (C ∘ F.e)).and
    (.all fun j => isLinearSystem_sum (pderiv · (F.t j))))).exists_open (eval₂Hom ρ θ) <| by
      rw [hx]
      simpa [dotProduct] using h.deformation
  choose a ha using isNondegenerate_iff.1 h.nondegenerate
  refine ⟨d₁ * d₂ * ∏ c, ∏ χ, classPart x c χ (a c χ), ?_⟩
  simp only [eval₂_mul, eval₂_prod, hc, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_imp_iff]
  refine ⟨⟨⟨hd₁, hd₂⟩, ha⟩, fun k _ f θ ⟨⟨hd₁, hd₂⟩, ha⟩ =>
    ⟨isNondegenerate_iff.2 fun c χ => ⟨_, ha c χ⟩, ?_, ?_⟩⟩
  · have := h₁ k (eval₂Hom f θ) hd₁
    rw [hx] at this
    simpa [dotProduct] using this
  · have := h₂ k (eval₂Hom f θ) hd₂
    rw [hx] at this
    simpa [dotProduct] using this

open TrivSqZeroExt in
theorem isDeformation_of_pderiv {θ q : Level g 16 → k} (hθ : IsNull θ)
    (h : ∀ P ∈ nullIdeal g 16, ∑ i, aeval θ (pderiv i P) * q i = 0) : IsDeformation θ q := by
  obtain ⟨x, h₁, h₂⟩ : ∃ x : Level g 16 → DualNumber k, (∀ i, fst (x i) = θ i) ∧
    ∀ i, snd (x i) = q i := ⟨fun i => (θ i, q i), fun _ => rfl, fun _ => rfl⟩
  have key (P : MvPolynomial (Level g 16) ℤ) :
      fst (aeval x P) = aeval θ P ∧ snd (aeval x P) = ∑ i, aeval θ (pderiv i P) * q i := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
    | mul_X P i hP =>
      simp [hP, h₁, h₂, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval θ),
        mul_assoc, ← Finset.mul_sum, mul_comm (θ i) (∑ _, _)]
  have hx : IsNull x := isNull_iff.2 fun P hP =>
    TrivSqZeroExt.ext ((key P).1.trans (isNull_iff.1 hθ P hP)) ((key P).2.trans (h P hP))
  refine ⟨fun a => by rw [← h₂, hx.even, h₂], fun a m e => ?_⟩
  convert congrArg snd (hx.riemann a m e) using 1
  all_goals
    simp only [Pi.add_apply, riemannSum, snd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp [Fin.prod_univ_four, h₁, h₂]
    ring

end MainClauses.AnabelianReciprocity.ProP.Family.Charts
