import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mem_inertiaFixed_iff {H : Subgroup (padicInertiaSubgroup p)} {x : PadicAlgebraicClosure p} :
    x ∈ InertiaFixedElements₂ p H ↔ ∀ σ ∈ H, (σ : padicAbsGaloisGroup p) x = x := Iff.rfl

theorem mem_of_fixes_inertia_fixed_field (H'' : Subgroup (padicInertiaSubgroup p)) (hO : IsOpen (H'' : Set (padicInertiaSubgroup p)))
    (g : padicInertiaSubgroup p) (hg : ∀ x ∈ InertiaFixedElements₂ p H'', (g : padicAbsGaloisGroup p) x = x) : g ∈ H'' := by
  classical
  let K : Subgroup (padicAbsGaloisGroup p) := H''.map (padicInertiaSubgroup p).subtype
  have hKc : IsClosed (K : Set (padicAbsGaloisGroup p)) := by
    have h1 : IsCompact (H'' : Set (padicInertiaSubgroup p)) := (H''.isClosed_of_isOpen hO).isCompact
    have h2 := h1.image (continuous_subtype_val (p := fun x => x ∈ padicInertiaSubgroup p))
    have h3 : (K : Set (padicAbsGaloisGroup p)) = Subtype.val '' (H'' : Set (padicInertiaSubgroup p)) := by
      simp [K, Subgroup.coe_map]
    rw [h3]; exact h2.isClosed
  have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hKc⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
  have hmem : (g : padicAbsGaloisGroup p) ∈ (IntermediateField.fixedField K).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply hg
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx _ ⟨σ, hσ, rfl⟩
  rw [hfix] at hmem
  obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.1 hmem
  have : x = g := Subtype.ext hxg
  rw [← this]; exact hx

variable (p) in
theorem inertiaHilbert90_holds : InertiaHilbert90 p := by
  intro H' H'' hO hle _hN f hf hf1 hfc
  classical
  have hO' : IsOpen (H' : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono hle hO
  let K : Subgroup H' := H''.subgroupOf H'
  have hKo : IsOpen (K : Set H') := hO.preimage continuous_subtype_val
  have : Finite (H' ⧸ K) := Subgroup.quotient_finite_of_isOpen' H' K hO' hKo
  haveI : Fintype (H' ⧸ K) := Fintype.ofFinite _
  let M : Submonoid (PadicAlgebraicClosure p) :=
    { carrier := InertiaFixedElements₂ p H''
      mul_mem' := fun {x y} hx hy σ hσ => by
        rw [map_mul, mem_inertiaFixed_iff.1 hx σ hσ, mem_inertiaFixed_iff.1 hy σ hσ]
      one_mem' := fun σ _ => map_one _ }
  let r : H' ⧸ K → padicInertiaSubgroup p := fun q => ((q.out : H') : padicInertiaSubgroup p)
  have hr : ∀ q, r q ∈ H' := fun q => (q.out : H').2
  let χ : (H' ⧸ K) → (M →* PadicAlgebraicClosure p) := fun q =>
    { toFun := fun x => (r q : padicAbsGaloisGroup p) (x : PadicAlgebraicClosure p)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hχ : Function.Injective χ := by
    intro q1 q2 h12
    have hx : ∀ x ∈ InertiaFixedElements₂ p H'', (r q2 : padicAbsGaloisGroup p) x = (r q1 : padicAbsGaloisGroup p) x := by
      intro x hx
      have := congrArg (fun φ : M →* PadicAlgebraicClosure p => φ ⟨x, hx⟩) h12
      exact this.symm
    have hmem : (r q1)⁻¹ * r q2 ∈ H'' := by
      apply mem_of_fixes_inertia_fixed_field H'' hO
      intro x hx'
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hx x hx', Subgroup.coe_inv, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have hK : (q1.out : H')⁻¹ * q2.out ∈ K := by
      rw [Subgroup.mem_subgroupOf]; exact hmem
    have := (QuotientGroup.eq (s := K)).2 hK
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  have hli := (linearIndependent_monoidHom M (PadicAlgebraicClosure p)).comp χ hχ
  obtain ⟨c, hc⟩ : ∃ c : M, ∑ q, f (r q) * χ q c ≠ 0 := by
    by_contra h
    have h' : ∀ c : M, ∑ q, f (r q) * χ q c = 0 := fun c => by_contra fun hc => h ⟨c, hc⟩
    have h0 := Fintype.linearIndependent_iff.1 hli (fun q => f (r q)) (by
      funext c
      simpa [Finset.sum_apply] using h' c)
    exact (hf _ (hr (QuotientGroup.mk 1 : H' ⧸ K))).2 (h0 _)
  let E : padicInertiaSubgroup p → PadicAlgebraicClosure p := fun g => f g * (g : padicAbsGaloisGroup p) (c : PadicAlgebraicClosure p)
  have hE : ∀ g ∈ H', ∀ h ∈ H'', E (g * h) = E g := by
    intro g hg h hh
    simp only [E]
    rw [hfc g hg h (hle hh), hf1 h hh, map_one, mul_one, Subgroup.coe_mul, AlgEquiv.mul_apply,
      mem_inertiaFixed_iff.1 c.2 h hh]
  have hEq : ∀ (g : H'), E (r (QuotientGroup.mk g)) = E g := by
    intro g
    have h1 : (g : H')⁻¹ * (QuotientGroup.mk g : H' ⧸ K).out ∈ K := by
      apply (QuotientGroup.eq (s := K)).1
      rw [QuotientGroup.out_eq']
    rw [Subgroup.mem_subgroupOf] at h1
    have h2 : r (QuotientGroup.mk g) = (g : padicInertiaSubgroup p) * (((g : H')⁻¹ * (QuotientGroup.mk g : H' ⧸ K).out : H') : padicInertiaSubgroup p) := by
      simp [r]
    rw [h2, hE _ g.2 _ h1]
  have hτ : ∀ τ ∈ H', ∀ g ∈ H', (τ : padicAbsGaloisGroup p) (E g) = (f τ)⁻¹ * E (τ * g) := by
    intro τ hτ g hg
    simp only [E]
    rw [hfc τ hτ g hg, Subgroup.coe_mul, AlgEquiv.mul_apply, map_mul]
    have := (hf τ hτ).2
    field_simp
  set γ0 : PadicAlgebraicClosure p := ∑ q, E (r q) with hγ0
  have hγ0ne : γ0 ≠ 0 := by simpa [γ0, E, χ] using hc
  have hact : ∀ τ ∈ H', (τ : padicAbsGaloisGroup p) γ0 = (f τ)⁻¹ * γ0 := by
    intro τ hτ'
    rw [hγ0, map_sum, Finset.mul_sum]
    have h1 : ∀ q : H' ⧸ K, (τ : padicAbsGaloisGroup p) (E (r q)) = (f τ)⁻¹ * E (r ((⟨τ, hτ'⟩ : H') • q)) := by
      intro q
      rw [hτ τ hτ' _ (hr q)]
      congr 1
      have h3 : ((⟨τ, hτ'⟩ : H') • q) = QuotientGroup.mk (⟨τ, hτ'⟩ * (q.out : H')) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [h3, hEq]
      rfl
    simp_rw [h1]
    exact Fintype.sum_equiv (MulAction.toPerm (⟨τ, hτ'⟩ : H')) _ _ (fun q => rfl)
  refine ⟨γ0⁻¹, ?_, inv_ne_zero hγ0ne, ?_⟩
  · intro h hh
    rw [map_inv₀, hact h (hle hh), hf1 h hh, inv_one, one_mul]
  · intro g hg
    rw [map_inv₀, hact g hg, mul_inv, inv_inv]

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
