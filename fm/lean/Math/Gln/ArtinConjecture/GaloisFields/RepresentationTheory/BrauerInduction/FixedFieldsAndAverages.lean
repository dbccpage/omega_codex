import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BrauerInductionData
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)

theorem avg {Γ : Type} [Group Γ] [Finite Γ] (H : Subgroup Γ) [Fintype (Γ ⧸ H)] (ξ : H →* ℂˣ) (g : Γ) :
    (∑ᶠ y : Γ, if h : y⁻¹ * g * y ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0) / (Nat.card H : ℂ) =
      ∑ x : Γ ⧸ H, if h : x.out⁻¹ * g * x.out ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0 := by
  let f : Γ → ℂ := fun y => if h : y⁻¹ * g * y ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0
  show (∑ᶠ y, f y) / _ = ∑ x : Γ ⧸ H, f x.out
  have hf : ∀ (y : Γ) (k : H), f (y * k) = f y := fun y k => by
    have e : (y * k)⁻¹ * g * (y * k) = (k : Γ)⁻¹ * (y⁻¹ * g * y) * k := by group
    simp only [f]
    by_cases h : y⁻¹ * g * y ∈ H
    · have h' : (y * k)⁻¹ * g * (y * k) ∈ H := e ▸ H.mul_mem (H.mul_mem (H.inv_mem k.2) h) k.2
      rw [dif_pos h', dif_pos h, show (⟨_, h'⟩ : H) = k⁻¹ * ⟨_, h⟩ * k from Subtype.ext e, map_mul, map_mul, map_inv,
        mul_right_comm, inv_mul_cancel, one_mul]
    · rw [dif_neg h, dif_neg]
      intro h'
      apply h
      rw [show y⁻¹ * g * y = (k : Γ) * ((y * k)⁻¹ * g * (y * k)) * (k : Γ)⁻¹ by group]
      exact H.mul_mem (H.mul_mem k.2 h') (H.inv_mem k.2)
  haveI := Fintype.ofFinite Γ
  have exists_place_above₆ : ∀ x : Γ ⧸ H, ∑ y ∈ Finset.univ.filter (fun y : Γ => (y : Γ ⧸ H) = x), f y = (Nat.card H : ℂ) * f x.out := by
    intro x
    rw [Nat.card_eq_fintype_card, Finset.sum_congr rfl (g := fun _ => f x.out) fun y hy => ?_, Finset.sum_const,
      nsmul_eq_mul]
    · congr 1
      norm_cast
      rw [← Finset.card_univ]
      refine Finset.card_bij' (fun y hy => (⟨x.out⁻¹ * y, QuotientGroup.eq.1 ((QuotientGroup.out_eq' x).trans
          (Finset.mem_filter.1 hy).2.symm)⟩ : H)) (fun k _ => x.out * k) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k _
        simp [QuotientGroup.mk_mul_of_mem _ k.2]
      · intro y _
        simp
      · intro k _
        simp
    · have h := QuotientGroup.eq.1 ((QuotientGroup.out_eq' x).trans (Finset.mem_filter.1 hy).2.symm)
      rw [← hf x.out ⟨_, h⟩, mul_inv_cancel_left]
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ (fun y : Γ => (y : Γ ⧸ H)) f,
    Finset.sum_congr rfl fun x _ => exists_place_above₆ x, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem setup (F L : Fld) [FiniteDimensional ℚ L] (h : F ≤ L) (hG : CharactersWithLocalConditions.GalOver F L) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (π : Gal F →* Γ), Function.Surjective π ∧
      ∀ a, π a = 1 ↔ (a : AbsGaloisRat) ∈ Gal L := by
  haveI hn : ((Gal L).subgroupOf (Gal F)).Normal := ⟨fun a ha g => hG.2 g g.2 a ha⟩
  haveI : Finite (AbsGaloisRat ⧸ Gal L) := Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen L)
  haveI : (Gal L).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Gal F ⧸ (Gal L).subgroupOf (Gal F), inferInstance, inferInstance, QuotientGroup.mk' _,
    QuotientGroup.mk'_surjective _, fun a => (QuotientGroup.eq_one_iff a).trans Subgroup.mem_subgroupOf⟩

theorem field (F L : Fld) [FiniteDimensional ℚ L] (h : F ≤ L) {Γ : Type} [Group Γ] [Finite Γ] (π : Gal F →* Γ)
    (hπ : ∀ a, π a = 1 ↔ (a : AbsGaloisRat) ∈ Gal L) (H : Subgroup Γ) (hH : Group.IsNilpotent H) :
    ∃ M : Fld, NumberField M ∧ F ≤ M ∧ ArtinGalois.FieldTowers.ALayer F L M ∧ ∀ g, g ∈ Gal M ↔ ∃ hg : g ∈ Gal F, π ⟨g, hg⟩ ∈ H := by
  let P : Subgroup AbsGaloisRat := (H.comap π).map (Gal F).subtype
  have hFL : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_le h
  have hLP : Gal L ≤ P := fun g hg => ⟨⟨g, hFL hg⟩, by
    show π _ ∈ H
    rw [(hπ ⟨g, hFL hg⟩).2 hg]
    exact H.one_mem, rfl⟩
  have hPF : P ≤ Gal F := Subgroup.map_subtype_le _
  have ho : IsOpen (P : Set AbsGaloisRat) := Subgroup.isOpen_mono hLP (IntermediateField.fixingSubgroup_isOpen L)
  have hP : Gal (IntermediateField.fixedField P) = P :=
    InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := Qb) ⟨P, P.isClosed_of_isOpen ho⟩
  have hML : IntermediateField.fixedField P ≤ L := by
    conv_rhs => rw [← InfiniteGalois.fixedField_fixingSubgroup (k := ℚ) (K := Qb) L]
    exact fun z hz g => hz ⟨g.1, hLP g.2⟩
  have hFM : F ≤ IntermediateField.fixedField P := fun z hz g =>
    (IntermediateField.mem_fixingSubgroup_iff F g.1).1 (hPF g.2) z hz
  haveI : FiniteDimensional ℚ (IntermediateField.fixedField P) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hML).toLinearMap (IntermediateField.inclusion hML).injective
  obtain ⟨m, hm⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).1 hH
  refine ⟨IntermediateField.fixedField P, { }, hFM, ⟨hFM, hML, m, ?_⟩, fun g => ?_⟩
  · rw [hP]
    show ((H.comap π).map (Gal F).subtype).lowerCentralSeries m ≤ _
    rw [← Subgroup.map_lowerCentralSeries]
    rintro g ⟨a, ha, rfl⟩
    have h1 : π a ∈ ((H.comap π).map π).lowerCentralSeries m := by
      rw [← Subgroup.map_lowerCentralSeries]
      exact ⟨a, ha, rfl⟩
    have h2 := Subgroup.lowerCentralSeries_mono m (Subgroup.map_comap_le π H) h1
    simp only [hm] at h2
    exact (hπ a).1 h2
  · rw [hP]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨a.2, ha⟩, fun ⟨hg, hh⟩ => ⟨⟨g, hg⟩, hh, rfl⟩⟩

end ArtinGaloisProofs.BrauerInductionData
