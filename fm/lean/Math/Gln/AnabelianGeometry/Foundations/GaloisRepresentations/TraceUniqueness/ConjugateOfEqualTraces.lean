import Mathlib
noncomputable section
namespace PadicSections.G.PurityGeneralLinear
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}

theorem map_eq_zero_of_trace_eq_of_surjective (φ ψ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hs : Function.Surjective φ)
    (ht : ∀ x, (φ x).trace = (ψ x).trace) (x : A) (hx : ψ x = 0) : φ x = 0 := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro y
  obtain ⟨z, rfl⟩ := hs y
  rw [← map_mul, ht, map_mul, hx]
  simp

theorem surjective_of_trace_eq_of_surjective (φ ψ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hs : Function.Surjective φ)
    (ht : ∀ x, (φ x).trace = (ψ x).trace) : Function.Surjective ψ := by
  have hle : LinearMap.ker ψ.toLinearMap ≤ LinearMap.ker φ.toLinearMap :=
    fun x hx => map_eq_zero_of_trace_eq_of_surjective φ ψ hs ht x hx
  let f := ((LinearMap.ker ψ.toLinearMap).liftQ φ.toLinearMap hle).comp
    ψ.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨ψ.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk z), by simp [f]⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective hf
  have h2 := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le (LinearMap.range ψ.toLinearMap)) h1)
  exact LinearMap.range_eq_top.1 h2

theorem matrix_algEquiv_eq_conj (e : Matrix (Fin n) (Fin n) k ≃ₐ[k] Matrix (Fin n) (Fin n) k) :
    ∃ Q : GL (Fin n) k, ∀ x, e x = Q.val * x * (Q⁻¹).val := by
  let t := Matrix.toLinAlgEquiv' (R := k) (n := Fin n)
  obtain ⟨T, hT⟩ := ((t.symm.trans e).trans t).eq_linearEquivConjAlgEquiv
  refine ⟨⟨t.symm T.toLinearMap, t.symm T.symm.toLinearMap, ?_, ?_⟩, fun x => ?_⟩
  · rw [← map_mul, ← map_one t.symm]; congr 1; ext1; ext; simp
  · rw [← map_mul, ← map_one t.symm]; congr 1; ext1; ext; simp
  · have := congrArg (fun F => F (t x)) hT
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, LinearEquiv.conjAlgEquiv_apply] at this
    apply t.injective
    rw [this]
    simp only [Units.inv_mk, map_mul, AlgEquiv.apply_symm_apply]
    rfl

theorem exists_conj_of_surjective_of_trace_eq (φ ψ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hs : Function.Surjective φ)
    (ht : ∀ x, (φ x).trace = (ψ x).trace) :
    ∃ Q : GL (Fin n) k, ∀ x, ψ x = Q.val * φ x * (Q⁻¹).val := by
  have hs' := surjective_of_trace_eq_of_surjective φ ψ hs ht
  have hk : RingHom.ker φ = RingHom.ker ψ := by
    ext x
    exact ⟨map_eq_zero_of_trace_eq_of_surjective ψ φ hs' (fun x => (ht x).symm) x, map_eq_zero_of_trace_eq_of_surjective φ ψ hs ht x⟩
  let e := ((Ideal.quotientKerAlgEquivOfSurjective hs).symm.trans
    (Ideal.quotientEquivAlgOfEq k hk)).trans (Ideal.quotientKerAlgEquivOfSurjective hs')
  obtain ⟨Q, hQ⟩ := matrix_algEquiv_eq_conj e
  refine ⟨Q, fun x => ?_⟩
  rw [← hQ]
  have : (Ideal.quotientKerAlgEquivOfSurjective hs).symm (φ x) = Ideal.Quotient.mk _ x := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [e, AlgEquiv.trans_apply, this]
  rfl

theorem exists_conj_of_span_eq_top_of_trace_eq {G : Type} [Group G] (a b : G →* GL (Fin n) k)
    (hs : Submodule.span k (Set.range fun g => (a g).val) = ⊤)
    (ht : ∀ g, (a g).val.trace = (b g).val.trace) : ∃ Q : GL (Fin n) k, ∀ g, b g = Q * a g * Q⁻¹ := by
  let φ := MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G ((Units.coeHom _).comp a)
  let ψ := MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G ((Units.coeHom _).comp b)
  have h1 : ∀ g, φ (MonoidAlgebra.of k G g) = (a g).val := fun g => by simp [φ]
  have h2 : ∀ g, ψ (MonoidAlgebra.of k G g) = (b g).val := fun g => by simp [ψ]
  obtain ⟨Q, hQ⟩ := exists_conj_of_surjective_of_trace_eq φ ψ (by
    apply (LinearMap.range_eq_top (f := φ.toLinearMap)).1
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, h1 g⟩) (by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [h1, h2, ht]
    | add x y hx hy => simp only [map_add, Matrix.trace_add, hx, hy]
    | smul c x hx => simp only [map_smul, Matrix.trace_smul, hx])
  refine ⟨Q, fun g => Units.ext ?_⟩
  rw [← h2, hQ, h1]; rfl
end PadicSections.G.PurityGeneralLinear
