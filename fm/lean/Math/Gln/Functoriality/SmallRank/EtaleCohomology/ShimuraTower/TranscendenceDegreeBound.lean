import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
section
noncomputable section
namespace EtaleCohomologyTheory
open Cardinal in
theorem trdeg_le_of_surjectiveOnStalks {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (m : ℕ)
    (ψ : MvPolynomial (Fin m) κ →ₐ[κ] Ω) (h : (ψ : MvPolynomial (Fin m) κ →+* Ω).SurjectiveOnStalks) :
    Algebra.trdeg κ Ω ≤ m := by
  let s : Set Ω := Set.range fun i => ψ (MvPolynomial.X i)
  have hmem : ∀ p, ψ p ∈ Algebra.adjoin κ s := by
    intro p
    have : ψ.range = Algebra.adjoin κ s := by
      rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    exact this ▸ ψ.mem_range_self p
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ s) Ω := by
    refine ⟨fun w => ?_⟩
    obtain ⟨x, r, c, hc, hr, e⟩ := RingHom.surjectiveOnStalks_iff_forall_ideal.1 h ⊥ bot_ne_top w
    simp only [Ideal.mem_bot] at hc hr
    have hw : w = ψ x * (ψ r)⁻¹ := by
      have e' : ψ r * w = ψ x := mul_left_cancel₀ hc (by simpa [mul_assoc] using e)
      have hr' : ψ r ≠ 0 := by simpa using hr
      field_simp
      rw [← e']; ring
    rw [hw]
    exact (isAlgebraic_algebraMap (⟨ψ x, hmem x⟩ : Algebra.adjoin κ s)).mul
      (isAlgebraic_algebraMap (⟨ψ r, hmem r⟩ : Algebra.adjoin κ s)).inv
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk κ s
  refine h1.trans ?_
  simpa using Cardinal.mk_range_le (f := fun i : Fin m => ψ (MvPolynomial.X i))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z S : SmallScheme₂}

theorem pullbackFunction_comp (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp [fn]; rfl

theorem pullbackFunction_id (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]

theorem IsAff.affineSpace_hom_ext₂ {A T : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {a b : T ⟶ A}
    (h1 : a ≫ f = b ≫ f) (h2 : ∀ i, fn a (t i) = fn b (t i)) : a = b :=
  (h T (b ≫ f) fun i => fn b (t i)).unique ⟨h1, h2⟩ ⟨rfl, fun _ => rfl⟩

theorem IsAff.isAffineSpace_of_iso {A A' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (e : A ≅ A')
    {f' : A' ⟶ S} (hf : e.hom ≫ f' = f) {t' : ι → Γ(A', ⊤)} (ht : ∀ i, fn e.hom (t' i) = t i) :
    IsAff f' t' := by
  intro T g s
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T g s
  refine ⟨a ≫ e.hom, ⟨by rw [Category.assoc, hf, ha1], fun i => by rw [pullbackFunction_comp, ht, ha2]⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  have : b ≫ e.inv = a := hu _ ⟨by rw [Category.assoc, ← hf, e.inv_hom_id_assoc, hb1], fun i => by
      have := pullbackFunction_comp (b ≫ e.inv) e.hom (t' i)
      rw [Category.assoc, e.inv_hom_id, Category.comp_id] at this
      rw [← ht, ← this, hb2]⟩
  rw [← this, Category.assoc, e.inv_hom_id, Category.comp_id]

theorem IsAff.exists_iso_of_isAffineSpace {A A' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} {f' : A' ⟶ S}
    {t' : ι → Γ(A', ⊤)} (h : IsAff f t) (h' : IsAff f' t') :
    ∃ e : A ≅ A', e.hom ≫ f' = f ∧ ∀ i, fn e.hom (t' i) = t i := by
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := h' A f t
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := h A' f' t'
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ1, hφ2⟩
  · refine h.affineSpace_hom_ext₂ (by rw [Category.assoc, hψ1, hφ1, Category.id_comp]) fun i => ?_
    rw [pullbackFunction_comp, hψ2, hφ2, pullbackFunction_id]
  · refine h'.affineSpace_hom_ext₂ (by rw [Category.assoc, hφ1, hψ1, Category.id_comp]) fun i => ?_
    rw [pullbackFunction_comp, hφ2, hψ2, pullbackFunction_id]

theorem isAffineSpace_affineSpace (S : SmallScheme₂) (ι : Type) : IsAff (𝔸(ι; S) ↘ S) (AffineSpace.coord S) := by
  intro T g s
  refine ⟨AffineSpace.homOfVector g s, ⟨AffineSpace.homOfVector_over g s,
    fun i => AffineSpace.homOfVector_appTop_coord g s i⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  exact AffineSpace.hom_ext (by rw [hb1, AffineSpace.homOfVector_over])
    (fun i => by rw [AffineSpace.homOfVector_appTop_coord]; exact hb2 i)

theorem isAffineSpace_spec_mvPolynomial (R : Type) [CommRing R] (ι : Type) : IsAff (specMapOfRingHom₂ (algebraMap R (MvPolynomial ι R)))
    fun i => (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i) := by
  refine (isAffineSpace_affineSpace (Sp R) ι).isAffineSpace_of_iso (AffineSpace.SpecIso ι (CommRingCat.of R)) ?_ ?_
  · rw [← cancel_epi (AffineSpace.SpecIso ι (CommRingCat.of R)).inv, Iso.inv_hom_id_assoc,
      AffineSpace.SpecIso_inv_over]
    rfl
  · intro i
    have h1 := AffineSpace.SpecIso_inv_appTop_coord (n := ι) (CommRingCat.of R) i
    have h2 := pullbackFunction_comp (AffineSpace.SpecIso ι (CommRingCat.of R)).hom
      (AffineSpace.SpecIso ι (CommRingCat.of R)).inv (AffineSpace.coord (Sp R) i)
    rw [Iso.hom_inv_id, pullbackFunction_id] at h2
    rw [h2]
    exact congrArg _ h1.symm

theorem affSt : AffSt := by
  intro κ _ A m a t h
  let R := MvPolynomial (Fin m) κ
  obtain ⟨e, he, -⟩ := h.exists_iso_of_isAffineSpace (isAffineSpace_spec_mvPolynomial κ (Fin m))
  have hlft : LocallyOfFiniteType (specMapOfRingHom₂ (algebraMap κ R)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    simpa [RingHom.finiteType_algebraMap] using (inferInstance : Algebra.FiniteType κ R)
  refine ⟨.of_isIso e.hom, ?_, ?_⟩
  · rw [← he]
    infer_instance
  · intro Ω _ _ x hx hp
    have hy : IsPreimmersion (x ≫ e.hom) := inferInstance
    let φ : CommRingCat.of R ⟶ CommRingCat.of Ω := Spec.preimage (x ≫ e.hom)
    have hφ : Spec.map φ = x ≫ e.hom := Spec.map_preimage _
    have hc : φ.hom.comp (algebraMap κ R) = algebraMap κ Ω := by
      have h1 : specMapOfRingHom₂ φ.hom ≫ specMapOfRingHom₂ (algebraMap κ R) = specMapOfRingHom₂ (algebraMap κ Ω) := by
        change Spec.map φ ≫ _ = _
        rw [hφ, Category.assoc, he, hx]
      have h2 : CommRingCat.ofHom (algebraMap κ R) ≫ φ = CommRingCat.ofHom (algebraMap κ Ω) :=
        Spec.map_injective (by rw [Spec.map_comp]; exact h1)
      exact congrArg CommRingCat.Hom.hom h2
    let ψ : R →ₐ[κ] Ω := { φ.hom with commutes' := fun r => congrArg (· r) hc }
    rw [← hφ] at hy
    exact trdeg_le_of_surjectiveOnStalks m ψ ((IsPreimmersion.SpecMap_iff φ).1 hy).2

end EtaleCohomologyTheory
end
end
