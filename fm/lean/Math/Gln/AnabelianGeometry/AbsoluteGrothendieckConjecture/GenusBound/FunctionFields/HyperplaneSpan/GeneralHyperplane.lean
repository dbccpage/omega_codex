import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.HyperplaneSpan.SpanDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.HyperplaneSection

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

theorem hyperplane_points_span_of_linearIndependent (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ}
    (f : Fin m → M) (θ' : Fin m → Ω) (hf : LinearIndependent k f) (hθ' : AlgebraicIndependent k θ')
    (u : Fin m → Ω) (hu : ∑ i, θ' i * u i = 0) :
    u ∈ Submodule.span Ω {v : Fin m → Ω | ∃ φ : M →ₐ[k] Ω, ∑ i, θ' i * φ (f i) = 0 ∧ v = fun i => φ (f i)} := by
  have hθne : ∀ i, θ' i ≠ 0 := fun i => hθ'.ne_zero i
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have : u = 0 := by
      funext i
      have hsum : ∑ j, θ' j * u j = θ' i * u i :=
        Finset.sum_eq_single i (fun j _ hj => absurd (Fin.ext (by have := j.2; have := i.2; omega)) hj)
          (by simp)
      rw [hsum] at hu
      exact (mul_eq_zero.mp hu).resolve_left (hθne i)
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  obtain ⟨M', _, _, _, _, _, ι, hι⟩ := constantClassDimensionBound_holds₃ k M Ω
  set θ'' : Fin (r + 2) → Ω := fun i => θ' i / θ' 0 with hθ''def
  let τ : Fin 1 → Ω := fun _ => θ' 0
  let x : Fin (r + 1) ⊕ Fin 1 → Ω := Sum.elim (fun i => θ' i.succ) τ
  let y : Fin (r + 1) ⊕ Fin 1 → Ω := Sum.elim (fun i => θ'' i.succ) τ
  have he : Function.Injective (Sum.elim Fin.succ (fun _ : Fin 1 => (0 : Fin (r + 2)))) := by
    intro s t h
    rcases s with i | i <;> rcases t with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [Fin.succ_inj.1 h]
    · exact absurd h (Fin.succ_ne_zero i)
    · exact absurd h.symm (Fin.succ_ne_zero j)
    · rw [Subsingleton.elim i j]
  have hx : AlgebraicIndependent k x := by
    have h := hθ'.comp _ he
    convert h using 1
    funext s
    rcases s with i | i <;> rfl
  have hθ0 := hθne 0
  have hind : AlgebraicIndependent k y := by
    refine indep_gen x y hx (fun s => ?_) (fun s => ?_)
    · rcases s with i | i
      · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨Sum.inr 0, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    · rcases s with i | i
      · have e : x (Sum.inl i) = y (Sum.inl i) * y (Sum.inr 0) := by
          simp only [x, y, τ, θ'', Sum.elim_inl, Sum.elim_inr, div_mul_cancel₀ _ hθ0]
        rw [e]
        exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨Sum.inr 0, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  obtain ⟨-, -, -, -, -, -, hlast⟩ := generalMemberSimpleZeros_holds k M Ω M' ι hι r 1 f θ'' τ _
    {φ | ∑ i, θ'' i * φ (f i) = 0} hf (div_self hθ0) hind rfl rfl
  have e : ∀ φ : M →ₐ[k] Ω, ∑ i, θ' i * φ (f i) = θ' 0 * ∑ i, θ'' i * φ (f i) := fun φ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hθ''def]; field_simp
  refine mem_span_of_annihilator_multiple _ θ' (fun w hw => ?_) u hu
  obtain ⟨c, hc⟩ := hlast w (fun φ hφ => by
    have h1 : ∑ i, θ'' i * φ (f i) = 0 := hφ
    exact hw _ ⟨φ, by rw [e, h1, mul_zero], rfl⟩)
  exact ⟨c / θ' 0, fun i => by rw [hc i, hθ''def]; field_simp⟩

end AbsoluteGrothendieck.W83.GenusFunctionFields
