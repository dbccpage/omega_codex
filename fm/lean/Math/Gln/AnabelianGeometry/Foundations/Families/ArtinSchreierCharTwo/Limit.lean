import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.PicardTorsion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Limit
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.ResidueField

noncomputable section

namespace PadicSections
namespace G

theorem kloostermanTateLimit_of_parts (hS : DivisiblePrimaryStructureCard) (hE : PruferEndEqSmul)
    (hT : PruferDualTraceReduction) (hL : PruferDualLatticeFreeFinite) : KloostermanTateLimit := by
  intro l _ hl2 F _ _ _ hF c d hd hG
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, _, ρ, τ, io, hprim, hdiv, hfin, hcomm, hcio, hiot, hopen, hin, htf⟩ := hG
  obtain ⟨hfree, hfinM⟩ := hL l J hprim hdiv hfin
  haveI := neZero_prime_ratFunc_of_ne_char 2 l F Nat.prime_two hl2
  refine ⟨J →+ PadicQuotientInt l, inferInstance, inferInstance, hfree, hfinM, cyclotomicTwistedPruferDualRep l F ρ,
    (pruferDualContragredient l J).comp τ, pruferDualContragredient l J io, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    ext φ x
    show cyclotomicTwistedPruferDualRep l F ρ g (pruferDualContragredient l J (τ h) φ) x = pruferDualContragredient l J (τ h) (cyclotomicTwistedPruferDualRep l F ρ g φ) x
    rw [cyclotomicTwistedPruferDualRep_apply, pruferDualContragredient_apply, pruferDualContragredient_apply, cyclotomicTwistedPruferDualRep_apply]
    congr 2
    have e := congrArg (fun u : (AddMonoid.End J)ˣ => (↑u⁻¹ : AddMonoid.End J) x) (hcomm g h)
    simp only [mul_inv_rev] at e
    exact e
  · intro g
    ext φ x
    show cyclotomicTwistedPruferDualRep l F ρ g (pruferDualContragredient l J io φ) x = pruferDualContragredient l J io (cyclotomicTwistedPruferDualRep l F ρ g φ) x
    rw [cyclotomicTwistedPruferDualRep_apply, pruferDualContragredient_apply, pruferDualContragredient_apply, cyclotomicTwistedPruferDualRep_apply]
    congr 2
    have e := congrArg (fun u : (AddMonoid.End J)ˣ => (↑u⁻¹ : AddMonoid.End J) x) (hcio g)
    simp only [mul_inv_rev] at e
    exact e
  · intro h
    show pruferDualContragredient l J io * pruferDualContragredient l J (τ h) =
      pruferDualContragredient l J (τ (h.1, h.2⁻¹)) * pruferDualContragredient l J io
    rw [← map_mul, ← map_mul, hiot h]
  · intro n
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc F)) (l ^ n)
    have hSf := pruferDualContragredient_fin l hfin n
    let U : Subgroup (HE.GK (RatFunc F)) :=
      { carrier := {g | (∀ x ∈ {x : J | (l ^ n) • x = 0}, (ρ g : AddMonoid.End J) x = x) ∧ g ζ = ζ}
        mul_mem' := by
          rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
          refine ⟨fun x hx => ?_, ?_⟩
          · rw [ρ.map_mul, pruferDualContragredient_mulApp, hb1 x hx, ha1 x hx]
          · show a (b ζ) = ζ
            rw [hb2, ha2]
        one_mem' := ⟨fun x _ => by rw [ρ.map_one]; rfl, rfl⟩
        inv_mem' := by
          rintro a ⟨ha1, ha2⟩
          refine ⟨fun x hx => ?_, ?_⟩
          · rw [ρ.map_inv]
            calc (↑(ρ a)⁻¹ : AddMonoid.End J) x
                = (↑(ρ a)⁻¹ : AddMonoid.End J) ((ρ a : AddMonoid.End J) x) := by rw [ha1 x hx]
              _ = x := pruferDualContragredient_invApp _ x
          · show a.symm ζ = ζ
            rw [AlgEquiv.symm_apply_eq]; exact ha2.symm }
    refine ⟨U, ?_, ?_⟩
    · exact (pruferDualContragredient_open ρ hopen _ hSf).inter (isOpen_setOf_galois_apply_eq_ratFunc F ζ)
    · rintro g ⟨hJ, hz⟩ φ
      obtain ⟨u, hu⟩ := ratFuncCyclotomicCharacter_eq_one_add_pow_mul 2 l F Nat.prime_two hl2 n g ζ hζ hz
      have hB : ∀ x : J, (l ^ n) • x = 0 → (↑(ρ g)⁻¹ : AddMonoid.End J) x = x := by
        intro x hx
        calc (↑(ρ g)⁻¹ : AddMonoid.End J) x
            = (↑(ρ g)⁻¹ : AddMonoid.End J) ((ρ g : AddMonoid.End J) x) := by rw [hJ x hx]
          _ = x := pruferDualContragredient_invApp _ x
      obtain ⟨ψ, hψ⟩ := pruferDualContragredient_cont l n _ hdiv hB φ
      refine ⟨ψ + u • PruferDualPrecomp l (↑(ρ g)⁻¹ : AddMonoid.End J) φ, ?_⟩
      have e1 : cyclotomicTwistedPruferDualRep l F ρ g φ =
          (ratFuncCyclotomicCharacter l F g : ℤ_[l]) • PruferDualPrecomp l (↑(ρ g)⁻¹ : AddMonoid.End J) φ := rfl
      rw [e1, hu, add_smul, one_smul, smul_add, ← hψ, mul_smul]
      abel
  · intro w hw hz g hg φ
    have h1 := hin w hw hz g hg
    have h2 : (ratFuncCyclotomicCharacter l F g : ℤ_[l]) = 1 := by
      have := ratFuncCyclotomicCharacter_eq_of_apply_eq_pow 2 l F Nat.prime_two hl2 1 g
        (fun t n ht => inertAt_apply_rootOfUnity_eq_pow_one 2 l F hl2 w g hg t n ht)
      rw [this, Nat.cast_one]
    ext x
    show pruferDualContragredient l J io (cyclotomicTwistedPruferDualRep l F ρ g φ - φ) x + (cyclotomicTwistedPruferDualRep l F ρ g φ - φ) x = 0
    rw [pruferDualContragredient_apply]
    simp only [AddMonoidHom.sub_apply, cyclotomicTwistedPruferDualRep_apply, h2, one_smul]
    have hy := h1 ((↑io⁻¹ : AddMonoid.End J) x)
    rw [pruferDualContragredient_appInv] at hy
    have hB : (↑(ρ g)⁻¹ : AddMonoid.End J) ((↑io⁻¹ : AddMonoid.End J) x + x) =
        (↑io⁻¹ : AddMonoid.End J) x + x := by
      calc _ = (↑(ρ g)⁻¹ : AddMonoid.End J)
            ((ρ g : AddMonoid.End J) ((↑io⁻¹ : AddMonoid.End J) x + x)) := by rw [hy]
        _ = _ := pruferDualContragredient_invApp _ _
    have e := congrArg φ hB
    rw [map_add, map_add, map_add] at e
    rw [sub_add_sub_comm, e, sub_self]
  · intro t₀ ht0 w hw hwt g hg m hm h
    have hQ := rationalPlace_residueField_card F t₀ w hwt
    have hpow : ∀ (k : ℕ) (t : HE.Cl (RatFunc F)) (n : ℕ), t ^ (l ^ n) = 1 →
        (g ^ k) t = t ^ (Fintype.card F ^ k) := by
      intro k
      induction k with
      | zero => intro t n _; simp
      | succ k ih =>
        intro t n ht
        rw [pow_succ', AlgEquiv.mul_apply, ih t n ht, map_pow,
          frobenius_apply_rootOfUnity_eq_pow_card 2 l F hl2 w g hg t n ht, hQ, ← pow_mul, ← pow_succ']
    have hχ : (ratFuncCyclotomicCharacter l F (g ^ m) : ℤ_[l]) = ((Fintype.card F ^ m : ℕ) : ℤ_[l]) :=
      ratFuncCyclotomicCharacter_eq_of_apply_eq_pow 2 l F Nat.prime_two hl2 _ (g ^ m) (fun t n ht => hpow m t n ht)
    have hop : ((cyclotomicTwistedPruferDualRep l F ρ g ^ m * ((pruferDualContragredient l J).comp τ) h :
        (J →+ PadicQuotientInt l) ≃ₗ[ℤ_[l]] (J →+ PadicQuotientInt l)) : (J →+ PadicQuotientInt l) →ₗ[ℤ_[l]] (J →+ PadicQuotientInt l)) =
        PruferDualPrecomp l (nsmulAddMonoidEnd (Fintype.card F ^ m) (↑(ρ g ^ m * τ h)⁻¹ : AddMonoid.End J)) := by
      rw [← map_pow]
      ext φ x
      show cyclotomicTwistedPruferDualRep l F ρ (g ^ m) (pruferDualContragredient l J (τ h) φ) x =
        φ (nsmulAddMonoidEnd (Fintype.card F ^ m) (↑(ρ g ^ m * τ h)⁻¹ : AddMonoid.End J) x)
      rw [cyclotomicTwistedPruferDualRep_apply, hχ, pruferDualContragredient_apply, nsmulAddMonoidEnd_apply, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℤ_[l], mul_inv_rev, ρ.map_pow]
      rfl
    rw [hop]
    set B : J →+ J := nsmulAddMonoidEnd (Fintype.card F ^ m) (↑(ρ g ^ m * τ h)⁻¹ : AddMonoid.End J)
      with hBdef
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      haveI : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    letI : Module (ZMod (l ^ n)) (NsmulTorsion J (l ^ n)) :=
      AddCommGroup.zmodModule (fun x => Subtype.ext (show (l ^ n) • (x : J) = 0 from x.2))
    let R : NsmulTorsion J (l ^ n) →+ NsmulTorsion J (l ^ n) :=
      { toFun := fun y => ⟨B y, by
          show (l ^ n) • B (y : J) = 0
          rw [← map_nsmul, show (l ^ n) • (y : J) = 0 from y.2, map_zero]⟩
        map_zero' := by apply Subtype.ext; exact map_zero B
        map_add' := fun a b => by apply Subtype.ext; exact map_add B (a : J) (b : J) }
    let T : NsmulTorsion J (l ^ n) →ₗ[ZMod (l ^ n)] NsmulTorsion J (l ^ n) := R.toZModLinearMap (l ^ n)
    have htr := hT hS hE l J hprim hdiv hfin B n (NsmulTorsion J (l ^ n)) (AddEquiv.refl _) T
      (fun x => rfl)
    have hgeo := htf t₀ ht0 w hw hwt g hg m hm h n hn (NsmulTorsion J (l ^ n)) (AddEquiv.refl _) T (by
        intro x y hxy
        have hxy' : (y : J) = (↑(ρ g ^ m * τ h) : AddMonoid.End J) (x : J) := hxy
        apply Subtype.ext
        show B (y : J) = (Fintype.card F ^ m) • (x : J)
        rw [hBdef, nsmulAddMonoidEnd_apply, hxy']
        congr 1
        exact pruferDualContragredient_invApp _ _)
    rw [htr, map_sub, map_sub]
    simp only [map_natCast, map_one]
    push_cast at hgeo ⊢
    linear_combination hgeo

end G
end PadicSections
