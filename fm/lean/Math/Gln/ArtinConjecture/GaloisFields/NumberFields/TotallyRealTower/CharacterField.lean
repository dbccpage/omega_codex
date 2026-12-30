import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions

noncomputable section
namespace ArtinGaloisProofs.b1_b21

section
variable {F0 : Fld} {l : ℕ} {ψ : G → ZMod l} (hadd : ∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b)
include hadd

lemma psi_one : ψ 1 = 0 := by
  have := hadd 1 (Gal F0).one_mem 1 (Gal F0).one_mem
  simp only [mul_one] at this
  exact (add_eq_left.1 this.symm)

lemma psi_inv {g : G} (hg : g ∈ Gal F0) : ψ g⁻¹ = -ψ g := by
  have := hadd g hg g⁻¹ ((Gal F0).inv_mem hg)
  rw [mul_inv_cancel, psi_one hadd] at this
  exact eq_neg_of_add_eq_zero_right this.symm

lemma psi_pow {g : G} (hg : g ∈ Gal F0) (n : ℕ) : ψ (g ^ n) = n * ψ g := by
  induction n with
  | zero => simp [psi_one hadd]
  | succ n ih => rw [pow_succ, hadd _ ((Gal F0).pow_mem hg n) _ hg, ih]; push_cast; ring

def additiveCharacterKer : Subgroup G where
  carrier := {g | g ∈ Gal F0 ∧ ψ g = 0}
  mul_mem' {a b} ha hb := ⟨(Gal F0).mul_mem ha.1 hb.1, by rw [hadd a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
  one_mem' := ⟨(Gal F0).one_mem, psi_one hadd⟩
  inv_mem' {a} ha := ⟨(Gal F0).inv_mem ha.1, by rw [psi_inv hadd ha.1, ha.2, neg_zero]⟩

lemma mem_additiveCharacterKer {g : G} : g ∈ additiveCharacterKer hadd ↔ g ∈ Gal F0 ∧ ψ g = 0 := Iff.rfl
end

lemma fd_of_le {K L : Fld} [FiniteDimensional ℚ L] (h : K ≤ L) : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

theorem cut (F0 : Fld) [FiniteDimensional ℚ F0] (l : ℕ) (hl : l.Prime) (ψ : G → ZMod l)
    (hadd : ∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b) (F1 : Fld) [FiniteDimensional ℚ F1]
    (hc : ∀ a ∈ Gal F0, ∀ h ∈ Gal F0 ⊓ Gal F1, ψ (a * h) = ψ a) (hne : ∃ g ∈ Gal F0, ψ g ≠ 0) :
    ∃ F' : Fld, F0 ≤ F' ∧ FiniteDimensional ℚ F' ∧ Module.finrank ℚ F' = l * Module.finrank ℚ F0 ∧
      (∀ g ∈ Gal F0, ψ g = 0 ↔ g ∈ Gal F') ∧ (∀ g ∈ Gal F0, ∀ x ∈ F', g x ∈ F') ∧
      ∃ σ ∈ Gal F0, ∀ g ∈ Gal F0, ∃ m : ℕ, ∀ x ∈ F', g x = (σ ^ m) x := by
  have : Fact l.Prime := ⟨hl⟩
  set H := additiveCharacterKer hadd
  have hsub : Gal (F0 ⊔ F1) ≤ H := by
    intro h hh
    rw [Gal, IntermediateField.fixingSubgroup_sup] at hh
    refine ⟨hh.1, ?_⟩
    have := hc 1 (Gal F0).one_mem h hh
    rwa [one_mul, psi_one hadd] at this
  have hopen : IsOpen (H : Set G) := Subgroup.isOpen_mono hsub (IntermediateField.fixingSubgroup_isOpen _)
  set F' : Fld := IntermediateField.fixedField H
  have e : Gal F' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  have hmem : ∀ g, g ∈ Gal F' ↔ g ∈ Gal F0 ∧ ψ g = 0 := fun g => by rw [e]; rfl
  have h0 : F0 ≤ F' := fun x hx => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg =>
    (mem_Gal.1 hg.1) x hx
  have h1 : F' ≤ F0 ⊔ F1 := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 ((e ▸ hsub) hg) x hx
  have : FiniteDimensional ℚ F' := fd_of_le h1
  obtain ⟨g, hg, hψg⟩ := hne
  have hpow : ∀ a : ZMod l, ∃ n : ℕ, ψ (g ^ n) = a := fun a =>
    ⟨(a / ψ g).val, by rw [psi_pow hadd hg, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hψg]⟩
  obtain ⟨n1, hn1⟩ := hpow 1
  set σ := g ^ n1
  have hσ : σ ∈ Gal F0 := (Gal F0).pow_mem hg n1
  let Φ : Gal F0 →* Multiplicative (ZMod l) :=
    { toFun := fun a => Multiplicative.ofAdd (ψ a)
      map_one' := by simp [psi_one hadd]
      map_mul' := fun a b => by simp [hadd a a.2 b b.2] }
  have hsurj : Function.Surjective Φ := fun a => by
    obtain ⟨n, hn⟩ := hpow (Multiplicative.toAdd a)
    exact ⟨⟨g ^ n, (Gal F0).pow_mem hg n⟩, by simp [Φ, hn]⟩
  have hker : H.subgroupOf (Gal F0) = Φ.ker := by
    ext a
    simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Φ, H, mem_additiveCharacterKer, a.2]
  have hrel : H.relIndex (Gal F0) = l := by
    rw [Subgroup.relIndex, hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    simp
  have hle : H ≤ Gal F0 := fun a ha => ha.1
  have hfr := Subgroup.relIndex_mul_index hle
  rw [hrel, ← e, Gal, Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    ← IntermediateField.finrank_eq_fixingSubgroup_index] at hfr
  refine ⟨F', h0, this, hfr.symm, fun a ha => by rw [hmem]; exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩,
    fun a ha x hx => ?_, σ, hσ, fun a ha => ?_⟩
  · refine (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_
    have hc' : a⁻¹ * h * a ∈ Gal F' := by
      rw [hmem]
      refine ⟨(Gal F0).mul_mem ((Gal F0).mul_mem ((Gal F0).inv_mem ha) hh.1) ha, ?_⟩
      rw [hadd _ ((Gal F0).mul_mem ((Gal F0).inv_mem ha) hh.1) _ ha, hadd _ ((Gal F0).inv_mem ha) _ hh.1,
        psi_inv hadd ha, hh.2]
      ring
    have := mem_Gal.1 hc' x hx
    simp only [AlgEquiv.mul_apply] at this
    have := congrArg a this
    simpa using this
  · refine ⟨(ψ a).val, fun x hx => ?_⟩
    have hm : ψ (σ ^ (ψ a).val) = ψ a := by
      rw [psi_pow hadd hσ, hn1, mul_one, ZMod.natCast_zmod_val]
    have hsm : σ ^ (ψ a).val ∈ Gal F0 := (Gal F0).pow_mem hσ _
    have hk : (σ ^ (ψ a).val)⁻¹ * a ∈ Gal F' := by
      rw [hmem]
      refine ⟨(Gal F0).mul_mem ((Gal F0).inv_mem hsm) ha, ?_⟩
      rw [hadd _ ((Gal F0).inv_mem hsm) _ ha, psi_inv hadd hsm, hm, neg_add_cancel]
    have := mem_Gal.1 hk x hx
    rw [AlgEquiv.mul_apply] at this
    have := congrArg (σ ^ (ψ a).val) this
    simpa using this

end ArtinGaloisProofs.b1_b21
