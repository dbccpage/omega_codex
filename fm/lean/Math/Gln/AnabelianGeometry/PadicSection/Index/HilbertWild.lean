import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProduct.Symbol
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.MooreUniqueness.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.LocalSteinbergForms

variable {p : ℕ} [Fact p.Prime]

namespace HilbertWild

theorem card_mul_card_le {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (b : V →+ V →+ ZMod p) (hb : ∀ x, (∀ y, b x y = 0) → x = 0) (U U' : AddSubgroup V)
    (h : ∀ x ∈ U, ∀ y ∈ U', b x y = 0) : Nat.card U * Nat.card U' ≤ Nat.card V := by
  let W := AddSubgroup.toZModSubmodule p U'
  have : Finite (Module.Dual (ZMod p) V) := Module.finite_of_finite (ZMod p)
  have hU : Nat.card U ≤ Nat.card W.dualAnnihilator := by
    refine Nat.card_le_card_of_injective (fun x => ⟨(b x).toZModLinearMap p,
      (Submodule.mem_dualAnnihilator _).2 (h x x.2)⟩) fun x x' e => ?_
    refine Subtype.ext (sub_eq_zero.1 (hb _ fun y => ?_))
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun (congrArg Subtype.val e) y
  calc Nat.card U * Nat.card U' ≤ Nat.card W.dualAnnihilator * Nat.card W :=
        Nat.mul_le_mul_right _ hU
    _ = Nat.card V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W.dualAnnihilator),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := W),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), ← pow_add, add_comm,
        Subspace.finrank_add_finrank_dualAnnihilator_eq]

variable {Γ : Subgroup (AbsGalois p)} {ζ : PadicAlgCl p}

theorem pow_val_add (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]

theorem pow_val_pow (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) : (ζ ^ a.val) ^ p = 1 := by
  rw [pow_right_comm, hζ.pow_eq_one, one_pow]

theorem pow_val_injective (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective fun a : ZMod p => ζ ^ a.val :=
  fun a b h => ZMod.val_injective p (hζ.pow_inj a.val_lt b.val_lt h)

theorem isLocallyConstant_apply (x : PadicAlgCl p) : IsLocallyConstant fun σ : Γ => σ.1 x := by
  refine IsLocallyConstant.comp_continuous (g := fun σ : AbsGalois p => σ x) ?_
    continuous_subtype_val
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨_,
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).preimage (continuous_const_mul σ⁻¹),
    by simp, fun τ hτ => ?_⟩
  exact σ.symm_apply_eq.1 hτ

theorem exists_cochain (hΓ : IsOpen (Γ : Set (AbsGalois p))) (hζ : IsPrimitiveRoot ζ p)
    (hfix : ∀ σ ∈ Γ, σ ζ = ζ) {c : Γ → Γ → ZMod p}
    (hc : IsCoboundary Γ fun σ τ => ζ ^ (c σ τ).val) :
    ∃ T : Γ → ZMod p, IsLocallyConstant T ∧ ∀ σ τ, T (σ * τ) = T σ + T τ + c σ τ := by
  obtain ⟨t, ht, h0, hc⟩ := hc
  obtain ⟨γ, hγ, hγt⟩ := CupProductNonvanishing.hilbertNinetyOpenSubgroups_holds p Γ hΓ (fun σ => t σ ^ p) (ht.comp (· ^ p))
    (fun σ => pow_ne_zero _ (h0 σ)) fun σ τ => by
      rw [map_pow, ← mul_pow, ← hc, mul_pow, pow_val_pow hζ, one_mul]
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq γ (NeZero.pos p)
  have hne (σ : Γ) : t σ * δ ≠ 0 := mul_ne_zero (h0 σ) (ne_zero_pow (NeZero.ne p) hγ)
  have hex (σ : Γ) : ∃ a : ZMod p, ζ ^ a.val = σ.1 δ / (t σ * δ) := by
    obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ.1 δ / (t σ * δ)) <| by
      rw [div_pow, ← map_pow, hγt, ← mul_pow, div_self (pow_ne_zero _ (hne σ))]
    exact ⟨i, by rw [ZMod.val_cast_of_lt hi, h]⟩
  choose T hT using hex
  refine ⟨T, IsLocallyConstant.desc T _ ?_ (pow_val_injective hζ), fun σ τ =>
    pow_val_injective hζ (mul_right_cancel₀ (hne (σ * τ)) ?_)⟩
  · simp only [Function.comp_def, hT]
    exact (isLocallyConstant_apply δ).comp₂ ht fun x y => x / (y * δ)
  · have e (σ : Γ) : σ.1 δ = ζ ^ (T σ).val * (t σ * δ) := by rw [hT, div_mul_cancel₀ _ (hne σ)]
    have h : (σ * τ).1 δ = σ.1 (τ.1 δ) := rfl
    rw [e τ, map_mul, map_mul, map_pow, hfix _ σ.2, e, e] at h
    simp only [h, pow_val_add hζ]
    linear_combination (-(ζ ^ (T σ).val * ζ ^ (T τ).val * δ)) * hc σ τ

theorem mem_range_of_isCharacter {E : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] E] {ζ : E} (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) p)
    {A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)} (hA : IsKummerCharacterMod p E p ζ A)
    {a : E.fixingSubgroup → ZMod p} (ha : IsCharacter a) : ∃ x, A x = a := by
  obtain ⟨α, hα, h⟩ := CupProductNonvanishing.hilbertNinetyOpenSubgroups_holds p E.fixingSubgroup E.fixingSubgroup_isOpen
    (fun σ => (ζ : PadicAlgCl p) ^ (a σ).val) (ha.1.comp fun i => (ζ : PadicAlgCl p) ^ i.val)
    (fun σ => pow_ne_zero _ (hζ.ne_zero (NeZero.ne p))) fun σ τ => by
      rw [ha.2, pow_val_add hζ, map_pow, show σ.1 ζ = ζ from σ.2 ζ]
  have hE : α ^ p ∈ E := (InfiniteGalois.fixedField_fixingSubgroup E).le fun σ => by
    change σ.1 _ = _
    rw [map_pow, h, mul_pow, pow_val_pow hζ, one_mul]
  exact ⟨cls p (Units.mk0 (⟨_, hE⟩ : E) fun e => pow_ne_zero p hα (congrArg Subtype.val e)),
    funext fun σ => (hA.uniq _ α σ _ rfl (h σ)).symm⟩

end HilbertWild

open HilbertWild in
theorem hilbertSymbolBound_self (hp : p ≠ 2) (h : PowerClassBound p) : HilbertSymbolBound p p := by
  intro Γ ζ Z Z' hΓ hζ hfix hZ hZ' horth
  obtain ⟨E, rfl⟩ : ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), E.fixingSubgroup = Γ :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen hΓ⟩⟩
  have : FiniteDimensional ℚ_[p] E := (InfiniteGalois.isOpen_iff_finite E).1 hΓ
  lift ζ to E using (InfiniteGalois.fixedField_fixingSubgroup E).le fun σ => hfix σ σ.2
  have hζE : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have filtration : ExistsFiltration p := FiltrationPartA.existsFiltration_of_filtrationPartBOfBase p FilB.filtrationPartBOfBase_holds
  have moore : MooreSteinbergUniqueness p := MooreSteinbergUniqueness₂.moore_of filtration
  obtain ⟨b, hb, hb0, cupProductCompat⟩ := Cup.of_existsFiltration_of_moore_of_cupProductNonzero filtration moore (CupProductNonvanishing.nz_of p Cup.kummerCharacters_holds) hp E ζ hζE
  obtain ⟨A, hA⟩ := Cup.kummerCharacters_holds E p ζ (NeZero.pos p) hζE
  obtain ⟨hfin, hcard⟩ := h E ζ hζE
  have key (Z : AddSubgroup (E.fixingSubgroup → ZMod p)) (hZ : ∀ a ∈ Z, IsCharacter a) :
      Finite Z ∧ Nat.card Z ≤ Nat.card (Z.comap A) := by
    have hs : Function.Surjective (A.addSubgroupComap Z) := by
      rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := mem_range_of_isCharacter hζ hA (hZ a ha)
      exact ⟨⟨x, ha⟩, rfl⟩
    exact ⟨.of_surjective _ hs, Nat.card_le_card_of_surjective _ hs⟩
  refine ⟨(key Z hZ).1, (key Z' hZ').1, (Nat.mul_le_mul (key Z hZ).2 (key Z' hZ').2).trans ?_⟩
  let _ : Module (ZMod p) (UnitsModPowers E p) := AddCommGroup.zmodModule SteinbergSymbolBasics.nsmul_self
  refine (card_mul_card_le b (moore hp E ζ hζE b hb hb0).1 _ _ fun x hx y hy => ?_).trans ?_
  · exact (cupProductCompat x y).2 ((hA.cup x y).2 (exists_cochain hΓ hζ hfix (horth _ hx _ hy)))
  · rw [wildDegree, if_pos rfl, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact hcard

end MainClauses.AnabelianReciprocity.PadicSection.Index
