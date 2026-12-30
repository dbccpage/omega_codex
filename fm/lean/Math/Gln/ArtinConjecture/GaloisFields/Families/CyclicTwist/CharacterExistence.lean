import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.Statement
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.HeckeAlgebraTwist
open ArtinGalois.Fam ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld AbsGaloisRat Gal Qb)

abbrev RelativeGaloisSubgroup₂ (K1 K2 : Fld) : Subgroup (Gal K1) := (Gal K2).subgroupOf (Gal K1)

lemma invariantPart_normal {K1 K2 : Fld} (hst : ∀ g ∈ Gal K1, ∀ x ∈ K2, g x ∈ K2) : (RelativeGaloisSubgroup₂ K1 K2).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hn' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hn
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hx' : (g.1⁻¹) x ∈ K2 := hst _ (inv_mem g.2) x hx
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
  rw [hn' _ hx', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

def res (K2 : Fld) (g : AbsGaloisRat) : K2 →ₐ[ℚ] Qb := (g : Qb ≃ₐ[ℚ] Qb).toAlgHom.comp K2.val

lemma fin_q {K1 K2 : Fld} [NumberField K2] : Finite (Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2) := by
  classical
  have hw : ∀ a b : Gal K1, QuotientGroup.leftRel (RelativeGaloisSubgroup₂ K1 K2) a b → res K2 a.1 = res K2 b.1 := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hab
    ext x
    have hx := h x x.2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply] at hx
    show a.1 x = b.1 x
    calc a.1 x = a.1 ((a.1⁻¹) (b.1 x)) := by rw [hx]
      _ = b.1 x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine Finite.of_injective (fun q : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2 => Quotient.liftOn' q (fun g : Gal K1 => res K2 g.1) hw) ?_
  intro q q' h
  induction q using QuotientGroup.induction_on with | H a =>
  induction q' using QuotientGroup.induction_on with | H b =>
  have h' : res K2 a.1 = res K2 b.1 := h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have e : a.1 x = b.1 x := by
    have := congrArg (fun f : K2 →ₐ[ℚ] Qb => f ⟨x, hx⟩) h'
    exact this
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
  rw [← e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem etaEx : EtaEx := by
  intro K1 K2 K _ _ _ l h12 h2K _ hcyc
  obtain ⟨_, _, _, hst, σ, hσ, hgen⟩ := hcyc
  have hN := invariantPart_normal hst
  have hF := fin_q (K1 := K1) (K2 := K2)
  let q : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2 := QuotientGroup.mk ⟨σ, hσ⟩
  have hq : ∀ x : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2, x ∈ Subgroup.zpowers q := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    obtain ⟨m, hm⟩ := hgen g.1 g.2
    refine ⟨(m : ℤ), ?_⟩
    show (QuotientGroup.mk ⟨σ, hσ⟩ : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2) ^ (m : ℤ) = QuotientGroup.mk g
    rw [zpow_natCast, ← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, AlgEquiv.mul_apply]
    rw [hm x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hm0 : 0 < orderOf q := orderOf_pos q
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (orderOf q : ℕ))) (orderOf q) :=
    Complex.isPrimitiveRoot_exp _ hm0.ne'
  let u : ℂˣ := (hprim.isUnit hm0.ne').unit
  have hu : IsPrimitiveRoot u (orderOf q) := IsPrimitiveRoot.coe_units_iff.mp hprim
  have hou : orderOf u = orderOf q := hu.eq_orderOf.symm
  let η0 : (Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2) →* ℂˣ := monoidHomOfForallMemZpowers hq (g' := u) (by rw [hou])
  have hinj : ∀ x, η0 x = 1 → x = 1 := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hq x)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen] at hx
    rw [← orderOf_dvd_iff_zpow_eq_one, hou] at hx
    exact orderOf_dvd_iff_zpow_eq_one.mp hx
  let η : Gal K1 →* ℂˣ := η0.comp (QuotientGroup.mk' (RelativeGaloisSubgroup₂ K1 K2))
  have hker : ∀ g : Gal K1, η g = 1 ↔ g.1 ∈ Gal K2 := by
    intro g
    constructor
    · intro h
      have h1 : (QuotientGroup.mk g : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2) = 1 := hinj _ h
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      exact h1
    · intro h
      have h1 : (QuotientGroup.mk g : Gal K1 ⧸ RelativeGaloisSubgroup₂ K1 K2) = 1 := by
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact h
      show η0 (QuotientGroup.mk g) = 1
      rw [h1, map_one]
  refine ⟨η, ?_, hker, ?_⟩
  · have hs : (η.ker : Set (Gal K1)) = Subtype.val ⁻¹' ((Gal K2 : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage]
      exact hker g
    rw [hs]
    exact (IntermediateField.fixingSubgroup_isOpen K2).preimage continuous_subtype_val
  · intro g
    have hKK2 : Gal K ≤ Gal K2 := IntermediateField.fixingSubgroup_antitone h2K
    have hK2K1 : Gal K2 ≤ Gal K1 := IntermediateField.fixingSubgroup_antitone h12
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ hKK2 hK2K1, mul_comm, pow_mul, ← map_pow]
    have hmem : g ^ (RelativeGaloisSubgroup₂ K1 K2).index ∈ RelativeGaloisSubgroup₂ K1 K2 := Subgroup.pow_index_mem _ g
    rw [Subgroup.mem_subgroupOf] at hmem
    have : η (g ^ (Gal K2).relIndex (Gal K1)) = 1 := (hker _).2 hmem
    rw [this, one_pow]
end ArtinGaloisProofs.HeckeAlgebraTwist
