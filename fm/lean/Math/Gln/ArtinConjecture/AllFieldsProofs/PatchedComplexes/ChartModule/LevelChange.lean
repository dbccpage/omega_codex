import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.DiamondOperatorTwists
open ArtinAllFields

section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

theorem iwahori_le_iwahori_units (hU : Loc.IsTame U) (hT : Loc.IsTame (Loc.units F)) : Loc.iwahoriSubgroupWithDiagonal (Fin n) U ≤ Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F) := fun x hx => by
  obtain ⟨a, b, c⟩ := (Loc.mem_iwahori_iff₇ hU).1 hx
  exact (Loc.mem_iwahori_iff₇ hT).2 ⟨a, b, fun i => let ⟨u, hu, e⟩ := c i; ⟨u, hU.norm_eq u hu, e⟩⟩

theorem diag_conj (hU : Loc.IsTame U) {t : Fin n → Fˣ} (ht : ∀ i, t i ∈ Loc.units F) {x : GL (Fin n) F} (hx : x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin n) U) :
    Loc.diag t * x * (Loc.diag t)⁻¹ ∈ Loc.iwahoriSubgroupWithDiagonal (Fin n) U := by
  obtain ⟨a, b, c⟩ := (Loc.mem_iwahori_iff₇ hU).1 hx
  have ht' : ∀ i, ‖(t i : F)‖ = 1 := ht
  have e : ∀ i j, (Loc.diag t * x * (Loc.diag t)⁻¹).val i j = t i * x.val i j * ((t j)⁻¹ : Fˣ) := fun i j => by
    rw [← map_inv, Units.val_mul, Units.val_mul, Loc.ApartmentLocalization.diag_val, Loc.ApartmentLocalization.diag_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  refine (Loc.mem_iwahori_iff₇ hU).2 ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
  · rw [e]; simpa [norm_mul, ht'] using a i j
  · rw [e]; simpa [norm_mul, ht'] using b i j h
  · obtain ⟨u, hu, k⟩ := c i
    exact ⟨u, hu, by rw [e, k, mul_right_comm, Units.mul_inv, one_mul]⟩

theorem exists_diag_mul (hU : Loc.IsTame U) (hT : Loc.IsTame (Loc.units F)) {x : GL (Fin n) F} (hx : x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F)) :
    ∃ t : Fin n → Fˣ, (∀ i, t i ∈ Loc.units F) ∧ (Loc.diag t)⁻¹ * x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin n) U := by
  obtain ⟨a, b, c⟩ := (Loc.mem_iwahori_iff₇ hT).1 hx
  choose t ht e using c
  have ht' : ∀ i, ‖(t i : F)‖ = 1 := ht
  refine ⟨t, ht, (Loc.mem_iwahori_iff₇ hU).2 ?_⟩
  have k : ∀ i j, ((Loc.diag t)⁻¹ * x).val i j = ((t i)⁻¹ : Fˣ) * x.val i j := fun i j => by
    rw [← map_inv, Units.val_mul, Loc.ApartmentLocalization.diag_val, Matrix.diagonal_mul]
    rfl
  refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ⟨1, one_mem _, ?_⟩⟩
  · rw [k]; simpa [ht'] using a i j
  · rw [k]; simpa [ht'] using b i j h
  · rw [k, e]; simp

theorem perm_conj (w : Equiv.Perm (Fin n)) (x : GL (Fin n) F) (i j : Fin n) :
    ((Loc.perm w : GL (Fin n) F)⁻¹ * x * Loc.perm w).val i j = x.val (w i) (w j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_single (w j), Loc.ApartmentLocalization.perm_val, if_pos rfl, mul_one,
    Matrix.mul_apply, Fintype.sum_eq_single (w i), Loc.ApartmentLocalization.perm_val, if_pos (by simp), one_mul]
  · intro k hk
    rw [Loc.ApartmentLocalization.perm_val, if_neg (fun h => hk (by simp [h])), zero_mul]
  · intro k hk
    rw [Loc.ApartmentLocalization.perm_val, if_neg hk, mul_zero]

theorem proj_weyl (hU : Loc.IsTame U) (hT : Loc.IsTame (Loc.units F)) (w : Equiv.Perm (Fin n)) (v : GL (Fin n) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin n) U →₀ Λ) :
    Loc.hk Λ (Loc.iwahoriSubgroupWithDiagonal (Fin n) U) (Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F)) 1 (Loc.weyl Λ U w v) =
      Loc.weyl Λ (Loc.units F) w (Loc.hk Λ (Loc.iwahoriSubgroupWithDiagonal (Fin n) U) (Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F)) 1 v) := by
  refine LinearMap.congr_fun (f := Loc.hk Λ _ _ 1 ∘ₗ Loc.weyl Λ U w) (g := Loc.weyl Λ (Loc.units F) w ∘ₗ Loc.hk Λ _ _ 1) ?_ v
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H x =>
  have le := iwahori_le_iwahori_units (n := n) hU hT
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [Loc.hecke_single_of_le_of_mem le (one_mem _)]
  simp only [Loc.weyl, Loc.hecke_single₂]
  have fin := Loc.finite_orbit hU (Loc.iwahori_le_maxCompact hU) (le_refl (Loc.iwahoriSubgroupWithDiagonal (Fin n) U)) ((Loc.perm w⁻¹ : GL (Fin n) F) : GL (Fin n) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin n) U)
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, ← finsum_mem_eq_finite_toFinset_sum _ fin]
  refine finsum_mem_eq_of_bijOn (Subgroup.quotientMapOfLE le) ⟨?_, ?_, ?_⟩ fun y _ => ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, le a.2⟩, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
    change ((a.1 * Loc.perm w⁻¹ : GL (Fin n) F) : GL (Fin n) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F)) = ((a'.1 * Loc.perm w⁻¹ : GL (Fin n) F)) at h
    change ((a.1 * Loc.perm w⁻¹ : GL (Fin n) F) : GL (Fin n) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin n) U) = ((a'.1 * Loc.perm w⁻¹ : GL (Fin n) F))
    rw [QuotientGroup.eq] at h ⊢
    rw [show (a.1 * Loc.perm w⁻¹)⁻¹ * (a'.1 * Loc.perm w⁻¹) = (Loc.perm w⁻¹)⁻¹ * (a.1⁻¹ * a'.1) * Loc.perm w⁻¹ by group] at h ⊢
    obtain ⟨h1, h2, -⟩ := (Loc.mem_iwahori_iff₇ hT).1 h
    refine (Loc.mem_iwahori_iff₇ hU).2 ⟨h1, h2, fun i => ?_⟩
    rw [perm_conj]
    exact ((Loc.mem_iwahori_iff₇ hU).1 (mul_mem (inv_mem a.2) a'.2)).2.2 _
  · rintro _ ⟨a, rfl⟩
    obtain ⟨t, ht, hb⟩ := exists_diag_mul hU hT a.2
    refine ⟨_, ⟨⟨Loc.diag t * ((Loc.diag t)⁻¹ * a.1) * (Loc.diag t)⁻¹, diag_conj hU ht hb⟩, rfl⟩, ?_⟩
    change ((Loc.diag t * ((Loc.diag t)⁻¹ * a.1) * (Loc.diag t)⁻¹ * Loc.perm w⁻¹ : GL (Fin n) F) : GL (Fin n) F ⧸ Loc.iwahoriSubgroupWithDiagonal (Fin n) (Loc.units F)) =
      ((a.1 * Loc.perm w⁻¹ : GL (Fin n) F))
    rw [show Loc.diag t * ((Loc.diag t)⁻¹ * a.1) * (Loc.diag t)⁻¹ = a.1 * Loc.diag t⁻¹ by rw [map_inv]; group, mul_assoc,
      Loc.ApartmentLocalization.diag_perm, ← mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ (Loc.ApartmentLocalization.diag_mem_iwahori (fun i => inv_mem (ht _)) hT)
  · induction y using QuotientGroup.induction_on with | H y =>
    rw [MulAction.Quotient.smul_mk, Loc.hecke_single_of_le_of_mem le (one_mem _)]
    rfl
end

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {p : ℕ} {τ : Fˣ}

theorem exists_pow_mul (hτ : τ ∈ Loc.units F) (h : ∀ u ∈ Loc.units F, ∃ k : ℤ, ∃ y ∈ Loc.units F, u = τ ^ k * y ^ p) (n : ℕ) :
    ∀ u ∈ Loc.units F, ∃ k : ℤ, ∃ y ∈ Loc.units F, u = τ ^ k * y ^ (p ^ n) := by
  induction n with
  | zero => exact fun u hu => ⟨0, u, hu, by simp⟩
  | succ n ih =>
    intro u hu
    obtain ⟨k, y, hy, rfl⟩ := ih u hu
    obtain ⟨l, z, hz, rfl⟩ := h y hy
    refine ⟨k + l * ↑(p ^ n), z, hz, ?_⟩
    rw [mul_pow, zpow_add, zpow_mul, zpow_natCast, ← pow_mul, pow_succ' p n, mul_assoc]

theorem zpow_mem_iff {e : ℕ} (hτ : τ ∈ Loc.units F) (gen : ∀ u ∈ Loc.units F, ∃ k : ℤ, ∃ y ∈ Loc.units F, u = τ ^ k * y ^ e)
    (rel : (Loc.powUnits F e).relIndex (Loc.units F) = e) (k : ℤ) : τ ^ k ∈ Loc.powUnits F e ↔ (e : ℤ) ∣ k := by
  set H := (Loc.powUnits F e).subgroupOf (Loc.units F)
  let c : Loc.units F ⧸ H := QuotientGroup.mk ⟨τ, hτ⟩
  have top : Subgroup.zpowers c = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k, y, hy, e'⟩ := gen u.1 u.2
    refine ⟨k, (QuotientGroup.mk_zpow _ _ k).symm.trans (QuotientGroup.eq.2 ?_)⟩
    refine Subgroup.mem_subgroupOf.2 (Loc.mem_powUnits.2 ⟨y, hy, ?_⟩)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_zpow, e']
    group
  have ord : orderOf c = e := by
    rw [← Nat.card_zpowers, top, Subgroup.card_top, ← Subgroup.index_eq_card]
    exact rel
  rw [show ((e : ℤ) ∣ k) = ((orderOf c : ℤ) ∣ k) by rw [ord], orderOf_dvd_iff_zpow_eq_one]
  refine Iff.trans ?_ ((Iff.of_eq (congrArg (· = 1) (QuotientGroup.mk_zpow H ⟨τ, hτ⟩ k))).symm.trans Iff.rfl).symm
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simp
end

end ArtinAllFieldsProofs.DiamondOperatorTwists
