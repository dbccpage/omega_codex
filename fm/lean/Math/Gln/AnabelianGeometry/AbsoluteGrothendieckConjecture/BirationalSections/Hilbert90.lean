import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.IntermediateStatements
namespace AbsoluteGrothendieck.BirationalSectionLocalPoints.Km
noncomputable section

theorem hilbert90_of_trivial_on_fixingSubgroup {k L : Type} [Field k] [Field L] [Algebra k L] [IsGalois k L]
    (F : IntermediateField k L) [FiniteDimensional k F] (f : (L ≃ₐ[k] L) → L)
    (hf0 : ∀ g, f g ≠ 0) (hf1 : ∀ g ∈ F.fixingSubgroup, f g = 1)
    (hfc : ∀ σ τ, f (σ * τ) = f σ * σ (f τ)) : ∃ b : L, b ≠ 0 ∧ ∀ g, g b = f g * b := by
  classical
  let H : Subgroup (L ≃ₐ[k] L) := F.fixingSubgroup
  have hfaith : ∀ g : L ≃ₐ[k] L, (∀ x : L, (∀ σ ∈ H, σ x = x) → g x = x) → g ∈ H := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact hg x (fun σ hσ => by rw [IntermediateField.mem_fixingSubgroup_iff] at hσ; exact hσ x hx)
  have : Finite ((L ≃ₐ[k] L) ⧸ H) := Subgroup.quotient_finite_of_isOpen H F.fixingSubgroup_isOpen
  have : Fintype ((L ≃ₐ[k] L) ⧸ H) := Fintype.ofFinite _
  let M : Submonoid L :=
    { carrier := {x | ∀ σ ∈ H, σ x = x}
      mul_mem' := fun {x y} hx hy σ hσ => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, hx σ hσ, hy σ hσ]
      one_mem' := fun σ _ => map_one _ }
  let r : (L ≃ₐ[k] L) ⧸ H → (L ≃ₐ[k] L) := fun q => q.out
  let χ : ((L ≃ₐ[k] L) ⧸ H) → (M →* L) := fun q =>
    { toFun := fun x => (r q) (x : L)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hχ : Function.Injective χ := by
    intro q1 q2 h12
    have hx : ∀ x : L, (∀ σ ∈ H, σ x = x) → r q2 x = r q1 x := by
      intro x hx
      have := congrArg (fun φ : M →* L => φ ⟨x, hx⟩) h12
      exact this.symm
    have hmem : (r q1)⁻¹ * r q2 ∈ H := by
      apply hfaith
      intro x hx'
      rw [AlgEquiv.mul_apply, hx x hx', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have := (QuotientGroup.eq (s := H)).2 hmem
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  have hli := (linearIndependent_monoidHom M L).comp χ hχ
  obtain ⟨c, hc⟩ : ∃ c : M, ∑ q, f (r q) * χ q c ≠ 0 := by
    by_contra h
    have h' : ∀ c : M, ∑ q, f (r q) * χ q c = 0 := fun c => by_contra fun hc => h ⟨c, hc⟩
    have h0 := Fintype.linearIndependent_iff.1 hli (fun q => f (r q)) (by
      funext c
      simpa [Finset.sum_apply] using h' c)
    exact hf0 _ (h0 (QuotientGroup.mk 1))
  let Ef : (L ≃ₐ[k] L) → L := fun g => f g * g (c : L)
  have hE : ∀ g, ∀ h ∈ H, Ef (g * h) = Ef g := by
    intro g h hh
    simp only [Ef]
    rw [hfc g h, hf1 h hh, map_one, mul_one, AlgEquiv.mul_apply, c.2 h hh]
  have hEq : ∀ g, Ef (r (QuotientGroup.mk g)) = Ef g := by
    intro g
    have h1 : g⁻¹ * (QuotientGroup.mk g : (L ≃ₐ[k] L) ⧸ H).out ∈ H := by
      apply (QuotientGroup.eq (s := H)).1
      rw [QuotientGroup.out_eq']
    have h2 : r (QuotientGroup.mk g) = g * (g⁻¹ * (QuotientGroup.mk g : (L ≃ₐ[k] L) ⧸ H).out) := by
      simp [r]
    rw [h2, hE _ _ h1]
  have hτ : ∀ τ g, τ (Ef g) = (f τ)⁻¹ * Ef (τ * g) := by
    intro τ g
    simp only [Ef]
    rw [hfc τ g, AlgEquiv.mul_apply, map_mul]
    have := hf0 τ
    field_simp
  set γ0 : L := ∑ q, Ef (r q) with hγ0
  have hγ0ne : γ0 ≠ 0 := by simpa [γ0, Ef, χ] using hc
  have hact : ∀ τ, τ γ0 = (f τ)⁻¹ * γ0 := by
    intro τ
    rw [hγ0, map_sum, Finset.mul_sum]
    have h1 : ∀ q : (L ≃ₐ[k] L) ⧸ H, τ (Ef (r q)) = (f τ)⁻¹ * Ef (r (τ • q)) := by
      intro q
      rw [hτ τ _]
      congr 1
      have h3 : (τ • q) = QuotientGroup.mk (τ * q.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [h3, hEq]
    simp_rw [h1]
    exact Fintype.sum_equiv (MulAction.toPerm τ) _ _ (fun q => rfl)
  refine ⟨γ0⁻¹, inv_ne_zero hγ0ne, fun g => ?_⟩
  rw [map_inv₀, hact g, mul_inv, inv_inv]

end
end AbsoluteGrothendieck.BirationalSectionLocalPoints.Km
