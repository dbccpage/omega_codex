import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.ArithmeticGroup.GaloisGroupQuotient

namespace AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def ringAutFixedSubfield {M Γ : Type} [Field M] [Group Γ] (a : Γ →* RingAut M) : Subfield M where
  carrier := {z | ∀ σ : Γ, a σ z = z}
  mul_mem' := fun h h' σ => by rw [map_mul, h σ, h' σ]
  one_mem' := fun σ => map_one _
  add_mem' := fun h h' σ => by rw [map_add, h σ, h' σ]
  zero_mem' := fun σ => map_zero _
  neg_mem' := fun h σ => by rw [map_neg, h σ]
  inv_mem' := fun _ h σ => by rw [map_inv₀, h σ]

theorem arithmeticGroupExists_statement (p : ℕ) [Fact p.Prime] : Ex_Cut p := by
  intro Γ M _ _ _ _ _ n b S a hΓ hL hM
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hΓ).isCompact
  have hi : Function.Injective a := (injective_iff_map_eq_one a).2 fun σ h =>
    Subtype.ext (AlgEquiv.ext fun s => (algebraMap (Qb p) M).injective (by
      rw [← (hM.1 σ).1 s, h]
      rfl))
  have hF : ∀ z : M, (∀ σ : Γ, a σ z = z) → z ∈ Set.range (algebraMap (ringAutFixedSubfield a) M) := fun z h => ⟨⟨z, h⟩, rfl⟩
  have : IsGalois (ringAutFixedSubfield a) M := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hM.2 hF
  have : Algebra.IsAlgebraic (ringAutFixedSubfield a) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans (ringAutFixedSubfield a) M _
  have : IsAlgClosure (ringAutFixedSubfield a) (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (ringAutFixedSubfield a) (AlgebraicClosure M)
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  obtain ⟨r, r1, r2, r3⟩ := exists_continuous_surjective_restriction (M0 := ringAutFixedSubfield a) (Ω := AlgebraicClosure M) a hi hM.2 hF fun σ m => m.2 σ
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_profinite_extension_galoisQuotient a hi (fun m σ => m.2 σ) r r1 r2 r3 (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I S) (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I_closed S) fun T γ γ' h hγ =>
      mem_inertiaClosure_of_semilinear_conj S (MulSemiringAction.toRingAut _ (AlgebraicClosure M)) (a.comp r) r3
        (fun T c => ⟨_, (hM.1 (r T)).1 c⟩) (fun V hV T z => by
          obtain ⟨c, rfl⟩ := (hL.2 V).1 hV
          exact (hM.1 (r T)).2 c z) T γ γ' h hγ
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, ρ, Φ,
    h1, h2, ⟨h3, h4, h5⟩, fun x ε hε hx =>
      ⟨rfl, hL.1, hL.2, h3, h4, fun γ h => (h5 γ).2 h, hM.1, h6, h7, h8, h9, h10, hε, hx⟩⟩

end
end AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
