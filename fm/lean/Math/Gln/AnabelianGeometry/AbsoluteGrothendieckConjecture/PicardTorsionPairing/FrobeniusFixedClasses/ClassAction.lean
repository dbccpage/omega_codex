import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FrobeniusFixedClasses.Invariant

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem mem_Pr_iff_exists_eq_dv (E : Dv k X.F) : E ∈ PrincipalDivisors₂ X ↔ ∃ y : X.F, y ≠ 0 ∧ E = C.dv k y := by
  simp only [mem_Pr_iff_exists_isDiv, isDiv_iff_ne_zero_and_eq_div]

theorem exists_end_rep_of_place_perm {σ : X.F ≃+* X.F} {τ : Equiv.Perm (Place k X.F)}
    (hτ : ∀ (V : Place k X.F) (y : X.F), ord (τ V) (σ y) = ord V y) : ∃ φ : AddMonoid.End (J X),
    ∀ (x : J X) (D D' : Dv k X.F), Rep x D → (∀ V : Place k X.F, D' (τ V) = D V) → Rep (φ x) D' := by
  let A : Dv k X.F →+ Dv k X.F := (Finsupp.domCongr τ).toAddMonoidHom
  have hA : ∀ (D : Dv k X.F) (V : Place k X.F), A D (τ V) = D V := fun D V =>
    congrArg D (τ.symm_apply_apply V)
  have hz : ∀ D : Dv k X.F, D ∈ DegreeZeroDivisors₂ X → A D ∈ DegreeZeroDivisors₂ X := fun D hD => by
    rw [mem_Dz_iff_deg_eq_zero] at hD ⊢
    exact (Finsupp.sum_equivMapDomain τ D fun _ n => n).trans hD
  refine ⟨QuotientAddGroup.map ((PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) ((PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))
    ((A.comp (DegreeZeroDivisors₂ X).subtype).codRestrict (DegreeZeroDivisors₂ X) fun E => hz E E.2) fun E hE => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv _).1 (AddSubgroup.mem_addSubgroupOf.1 hE)
    refine AddSubgroup.mem_addSubgroupOf.2 ((mem_Pr_iff_exists_isDiv _).2 ⟨σ f, (map_ne_zero σ).2 hf.1, fun V => ?_⟩)
    obtain ⟨U, rfl⟩ := τ.surjective V
    rw [hτ, ← hf.2 U]
    exact hA E U
  · rintro x D D' ⟨hD, rfl⟩ h
    obtain rfl : D' = A D := Finsupp.ext fun V => by
      obtain ⟨U, rfl⟩ := τ.surjective V
      rw [h, hA]
    exact ⟨hz D hD, rfl⟩

theorem exists_divisor_apply_perm_eq (τ : Equiv.Perm (Place k X.F)) (D : Dv k X.F) :
    ∃ D' : Dv k X.F, ∀ V : Place k X.F, D' (τ V) = D V :=
  ⟨Finsupp.equivMapDomain τ D, fun V => congrArg D (τ.symm_apply_apply V)⟩

theorem rep_end_pow_of_place_perm_pow {τ : Equiv.Perm (Place k X.F)} {φ : AddMonoid.End (J X)}
    (h : ∀ (x : J X) (D D' : Dv k X.F), Rep x D → (∀ V : Place k X.F, D' (τ V) = D V) → Rep (φ x) D') (r : ℕ) :
    ∀ (x : J X) (D D' : Dv k X.F), Rep x D → (∀ V : Place k X.F, D' ((τ ^ r) V) = D V) → Rep ((φ ^ r) x) D' := by
  induction r with
  | zero =>
    intro x D D' hx e
    obtain rfl : D' = D := Finsupp.ext e
    exact hx
  | succ r ih =>
    intro x D D' hx e
    obtain ⟨E, hE⟩ := exists_divisor_apply_perm_eq (τ ^ r) D
    rw [pow_succ']
    refine h _ E D' (ih x D E hx hE) fun V => ?_
    obtain ⟨U, rfl⟩ := (τ ^ r).surjective V
    rw [hE, ← e, pow_succ', Equiv.Perm.mul_apply]

theorem fixed_classes_finite_and_ncard_eq {τ : Equiv.Perm (Place k X.F)} {ψ : J X → J X}
    (h : ∀ (x : J X) (D D' : Dv k X.F), Rep x D → (∀ V : Place k X.F, D' (τ V) = D V) → Rep (ψ x) D')
    (hi : ∀ (D : Dv k X.F) (f : X.F), f ≠ 0 → (∀ V : Place k X.F, ord (τ V) f = D V - D (τ V)) →
      ∃ b : X.F, b ≠ 0 ∧ Inv τ (D + C.dv k b)) (hf : Finite (InvariantDegreeZeroClasses τ (PrincipalDivisors₂ X))) :
    {x : J X | ψ x = x}.Finite ∧ {x : J X | ψ x = x}.ncard = Nat.card (InvariantDegreeZeroClasses τ (PrincipalDivisors₂ X)) := by
  let ι : J X → Dv k X.F ⧸ PrincipalDivisors₂ X := fun x => QuotientAddGroup.mk' (PrincipalDivisors₂ X) (exists_divisorClass_rep x).choose
  have h1 : ∀ (x : J X) (D : Dv k X.F), Rep x D → ι x = QuotientAddGroup.mk' (PrincipalDivisors₂ X) D := fun x D hx =>
    QuotientAddGroup.eq_iff_sub_mem.2 ((mem_Pr_iff_exists_isDiv _).2 ((divisorClass_eq_iff_isDiv_sub_of_rep (exists_divisorClass_rep x).choose_spec hx).1 rfl))
  have h2 : Function.Injective ι := fun x y e =>
    (divisorClass_eq_iff_isDiv_sub_of_rep (exists_divisorClass_rep x).choose_spec (exists_divisorClass_rep y).choose_spec).2
      ((mem_Pr_iff_exists_isDiv _).1 (QuotientAddGroup.eq_iff_sub_mem.1 e))
  have h3 : ι '' {x : J X | ψ x = x} = (InvariantDegreeZeroClasses τ (PrincipalDivisors₂ X) : Set (Dv k X.F ⧸ PrincipalDivisors₂ X)) := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨D, hD⟩ := exists_divisorClass_rep x
      obtain ⟨E, hE⟩ := exists_divisor_apply_perm_eq τ D
      obtain ⟨f, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep (h x D E hD hE) hD).1 hx
      obtain ⟨b, hb, hI⟩ := hi D f hf.1 fun V => by rw [← hf.2, Finsupp.sub_apply, hE]
      have h4 : deg (D + C.dv k b) = 0 := by
        rw [C.deg_add, C.deg_principal_divisor_eq_zero₃, (mem_Dz_iff_deg_eq_zero D).1 hD.1, add_zero]
      refine ⟨D + C.dv k b, ⟨hI, h4⟩, ?_⟩
      rw [h1 x D hD]
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((mem_Pr_iff_exists_eq_dv _).2 ⟨b, hb, add_sub_cancel_left _ _⟩)
    · rintro ⟨D, ⟨hI, hd⟩, rfl⟩
      have hD : Rep (degreeZeroDivisorClass ⟨D, (mem_Dz_iff_deg_eq_zero D).2 hd⟩) D := ⟨_, rfl⟩
      exact ⟨_, divisorClass_eq_of_rep_of_rep (h _ D D hD hI) hD, h1 _ D hD⟩
  refine ⟨Set.Finite.of_finite_image (h3 ▸ Set.toFinite _) h2.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ h2, h3]
  rfl

end
end AbsoluteGrothendieck.PicTorsionPairing
