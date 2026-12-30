import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.SubAndQuotientRepresentationsLemmas
theorem exists_sub_quotient_representations_kernel_comm {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (inj : Function.Injective ρ) (W : Submodule k V)
    (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) : ∃ (σ : Representation k G W) (τ : Representation k G (V ⧸ W)), ∀ a b, σ a = 1 → τ a = 1 → σ b = 1 → τ b = 1 → a * b = b * a := by
  let σ : Representation k G W :=
    { toFun := fun g => (ρ g).restrict (h g)
      map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp) }
  let τ : Representation k G (V ⧸ W) :=
    { toFun := fun g => W.mapQ W (ρ g) (h g)
      map_one' := LinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := W.mkQ_surjective w
        simp
      map_mul' := fun a b => LinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := W.mkQ_surjective w
        simp }
  have key : ∀ a b, σ a = 1 → τ b = 1 → ∀ v, ρ (a * b) v = ρ a v + ρ b v - v := fun a b p q v => by
    have m : ρ b v - v ∈ W := (Submodule.Quotient.eq W).1 (LinearMap.congr_fun q (W.mkQ v))
    have e : ρ a (ρ b v - v) = ρ b v - v := congrArg Subtype.val (LinearMap.congr_fun p ⟨_, m⟩)
    rw [map_sub, sub_eq_iff_eq_add] at e
    rw [map_mul, Module.End.mul_apply, e]
    abel
  exact ⟨σ, τ, fun a b p q r s => inj (LinearMap.ext fun v => by rw [key a b p s, key b a r q, add_comm])⟩
theorem exists_injective_representation_quotient_ker {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (σ : Representation k G V) :
    ∃ σ' : Representation k (G ⧸ MonoidHom.ker σ) V, Function.Injective σ' :=
  ⟨QuotientGroup.lift _ σ le_rfl, (injective_iff_map_eq_one _).2 fun q h => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).2 h⟩
theorem finrank_le_and_finrank_quotient_le {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {W : Submodule k V} (b : W ≠ ⊥) (t : W ≠ ⊤) {n : ℕ}
    (h : Module.finrank k V ≤ n + 1) : Module.finrank k W ≤ n ∧ Module.finrank k (V ⧸ W) ≤ n := by
  have p := Submodule.finrank_lt t
  have q := W.finrank_quotient_add_finrank
  have r : Module.finrank k W ≠ 0 := mt Submodule.finrank_eq_zero.1 b
  omega
end HilbertianFields.HilbertianProofs.SubAndQuotientRepresentationsLemmas
