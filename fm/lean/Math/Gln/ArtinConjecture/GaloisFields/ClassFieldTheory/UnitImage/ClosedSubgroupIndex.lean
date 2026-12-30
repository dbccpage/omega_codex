import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteIndex

section la
variable {p : ℕ} [Fact p.Prime]

theorem finite_quot {x : ℤ_[p]} (hx : x ≠ 0) : Finite (ℤ_[p] ⧸ Ideal.span {x}) := by
  have hspan : Ideal.span {x} = Ideal.span {(p : ℤ_[p]) ^ x.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hx).isUnit _
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) x.valuation) := by
    intro z
    refine ⟨(z.val : ℤ_[p]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hspan, ← PadicInt.ker_toZModPow]
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hsurj).symm.toEquiv

theorem smul_mem_of_closed {d : ℕ} (H : Subgroup (Multiplicative (Fin d → ℤ_[p]))) (hc : IsClosed (H : Set (Multiplicative (Fin d → ℤ_[p]))))
    {x : Fin d → ℤ_[p]} (hx : Multiplicative.ofAdd x ∈ H) (z : ℤ_[p]) : Multiplicative.ofAdd (z • x) ∈ H := by
  let f : ℤ_[p] → Multiplicative (Fin d → ℤ_[p]) := fun z => Multiplicative.ofAdd (z • x)
  have hf : Continuous f := continuous_ofAdd.comp (continuous_id.smul continuous_const)
  have hC : IsClosed (f ⁻¹' (H : Set _)) := hc.preimage hf
  have hr : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ f ⁻¹' (H : Set _) := by
    rintro _ ⟨n, rfl⟩
    show Multiplicative.ofAdd ((n : ℤ_[p]) • x) ∈ H
    rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul]
    exact H.pow_mem hx n
  have hcl := closure_minimal hr hC
  rw [PadicInt.denseRange_natCast.closure_range] at hcl
  exact hcl (Set.mem_univ z)

theorem finiteIndex_of_closed {d : ℕ} (H : Subgroup (Multiplicative (Fin d → ℤ_[p]))) (hc : IsClosed (H : Set (Multiplicative (Fin d → ℤ_[p]))))
    (hl : ∀ ℓ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], (∀ y ∈ H, ℓ (Multiplicative.toAdd y) = 0) → ℓ = 0) :
    H.FiniteIndex := by
  let N : Submodule ℤ_[p] (Fin d → ℤ_[p]) :=
    { carrier := {x | Multiplicative.ofAdd x ∈ H}
      add_mem' := fun {a b} ha hb => H.mul_mem ha hb
      zero_mem' := H.one_mem
      smul_mem' := fun z x hx => smul_mem_of_closed H hc hx z }
  have hN : ∀ x, x ∈ N ↔ Multiplicative.ofAdd x ∈ H := fun x => Iff.rfl
  have hfin : Finite ((Fin d → ℤ_[p]) ⧸ N) := by
    obtain ⟨n, ι, _, q, hq, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ_[p]) (M := (Fin d → ℤ_[p]) ⧸ N)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ∀ i, Finite (ℤ_[p] ⧸ ℤ_[p] ∙ q i ^ e i) := fun i => finite_quot (pow_ne_zero _ (hq i).ne_zero)
      have : Finite (DirectSum ι fun i => ℤ_[p] ⧸ ℤ_[p] ∙ q i ^ e i) :=
        Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ_[p] ι _).symm.toEquiv
      have : Subsingleton (Fin 0 →₀ ℤ_[p]) := inferInstance
      have : Finite (Fin 0 →₀ ℤ_[p]) := Finite.of_subsingleton
      exact Finite.of_equiv _ φ.symm.toEquiv
    · exfalso
      let ℓ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] :=
        (Finsupp.lapply (⟨0, hn⟩ : Fin n)) ∘ₗ (LinearMap.fst _ _ _) ∘ₗ φ.toLinearMap ∘ₗ N.mkQ
      have h0 : ℓ = 0 := hl ℓ (fun y hy => by
        have : N.mkQ (Multiplicative.toAdd y) = 0 := (Submodule.Quotient.mk_eq_zero N).2 hy
        simp only [ℓ, LinearMap.comp_apply, this, map_zero])
      obtain ⟨m, hm⟩ := N.mkQ_surjective (φ.symm (Finsupp.single (⟨0, hn⟩ : Fin n) 1, 0))
      have := LinearMap.congr_fun h0 m
      simp only [ℓ, LinearMap.comp_apply, hm, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.fst_apply, Finsupp.lapply_apply, Finsupp.single_eq_same, LinearMap.zero_apply] at this
      exact one_ne_zero this
  let f : Multiplicative (Fin d → ℤ_[p]) →* Multiplicative ((Fin d → ℤ_[p]) ⧸ N) :=
    AddMonoidHom.toMultiplicative N.mkQ.toAddMonoidHom
  have hker : f.ker = H := by
    ext y
    rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd (N.mkQ (Multiplicative.toAdd y)) = 1 ↔ y ∈ H
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have : Finite (Multiplicative ((Fin d → ℤ_[p]) ⧸ N)) := hfin
  rw [← hker]
  infer_instance
end la

end ArtinGaloisProofs.InertiaFiniteIndex
