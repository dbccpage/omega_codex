import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.SmallerField

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.SolvableLayersSL2

section grp
variable {G : Type*} [Group G]

def D (S : Subgroup G) : ℕ → Subgroup G
  | 0 => S
  | n + 1 => ⁅D S n, D S n⁆

theorem comm_le (H : Subgroup G) : ⁅H, H⁆ ≤ H :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

theorem D_le_self (S : Subgroup G) (n : ℕ) : D S n ≤ S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (comm_le (D S n)).trans ih

theorem D_antitone (S : Subgroup G) {a b : ℕ} (h : a ≤ b) : D S b ≤ D S a :=
  antitone_nat_of_succ_le (fun n => comm_le (D S n)) h

theorem D_mono {S T : Subgroup G} (h : S ≤ T) (n : ℕ) : D S n ≤ D T n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.commutator_mono ih ih

theorem D_top (n : ℕ) : D (⊤ : Subgroup G) n = derivedSeries G n := by
  induction n with
  | zero => rw [derivedSeries_zero]; rfl
  | succ n ih => rw [derivedSeries_succ, ← ih]; rfl

theorem D_le_lcs (S : Subgroup G) (n : ℕ) : D S n ≤ S.lowerCentralSeries n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Subgroup.commutator_mono ih (D_le_self S n)

theorem map_subtype_derived (S : Subgroup G) (n : ℕ) :
    (derivedSeries S n).map S.subtype = D S n := by
  induction n with
  | zero => rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]; rfl
  | succ n ih => rw [derivedSeries_succ, Subgroup.map_commutator, ih]; rfl

theorem quot_step (P A : Subgroup G) [A.Normal] (n : ℕ) :
    (D (P ⊔ A) n).map (QuotientGroup.mk' A) ≤ (D P n).map (QuotientGroup.mk' A) := by
  induction n with
  | zero =>
    show (P ⊔ A).map (QuotientGroup.mk' A) ≤ P.map (QuotientGroup.mk' A)
    rw [Subgroup.map_le_map_iff', QuotientGroup.ker_mk']
    exact sup_le le_rfl le_sup_right
  | succ n ih =>
    show (⁅D (P ⊔ A) n, D (P ⊔ A) n⁆).map (QuotientGroup.mk' A) ≤ (⁅D P n, D P n⁆).map (QuotientGroup.mk' A)
    rw [Subgroup.map_commutator, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem key (P A : Subgroup G) [A.Normal] (m : ℕ) (hm : P.lowerCentralSeries m ≤ A) : D (P ⊔ A) m ≤ A := by
  have h := quot_step P A m
  rw [Subgroup.map_le_map_iff', QuotientGroup.ker_mk'] at h
  exact le_sup_left.trans (h.trans (sup_le ((D_le_lcs P m).trans hm) le_rfl))
end grp

theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup B]
  exact (IntermediateField.le_iff_le _ _).2 h

theorem gal_sup' (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup

theorem gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := IntermediateField.fixingSubgroup_antitone h

theorem normal_gal (L0 : Fld) (h : FinGal L0) : (Gal L0).Normal := by
  have hn := (IntermediateField.normal_iff_forall_map_le' (K := L0)).1 h.2.to_normal
  refine ⟨fun n hn' g => ?_⟩
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hn' ⊢
  intro x hx
  have hx' : g⁻¹ x ∈ L0 := hn g⁻¹ ⟨x, hx, rfl⟩
  simp only [AlgEquiv.mul_apply]
  rw [hn' _ hx']
  exact AlgEquiv.apply_symm_apply g x

theorem gal_adjoin_set {S : Set Qb} {g : AbsGaloisRat} (h : ∀ x ∈ S, g x = x) :
    g ∈ Gal (IntermediateField.adjoin ℚ S) := by
  have : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hs : g ∈ MulAction.stabilizer AbsGaloisRat x := h x hx
    exact (Subgroup.zpowers_le.2 hs) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

theorem solv_poly (p : Polynomial ℚ) [Group.IsSolvable p.Gal] (S : Set Qb) (hS : S ⊆ p.rootSet Qb) :
    ∃ n, derivedSeries AbsGaloisRat n ≤ Gal (IntermediateField.adjoin ℚ S) := by
  have : Fact ((p.map (algebraMap ℚ Qb)).Splits) := ⟨IsAlgClosed.splits _⟩
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 ‹_›
  refine ⟨n, fun g hg => gal_adjoin_set fun x hx => ?_⟩
  have h1 : Polynomial.Gal.restrict p Qb g = 1 := by
    have := map_derivedSeries_le_derivedSeries (Polynomial.Gal.restrict p Qb) n ⟨g, hg, rfl⟩
    rw [hn] at this
    exact this
  have := Polynomial.Gal.restrict_smul g ⟨x, hS hx⟩
  rw [h1, one_smul] at this
  exact this.symm

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem sqrt_solv (a : ℚ) : ∃ n, derivedSeries AbsGaloisRat n ≤ Gal (sqrtF a) := by
  have := gal_X_pow_sub_C_isSolvable (F := ℚ) 2 a
  refine solv_poly (Polynomial.X ^ 2 - Polynomial.C a) {ArtinGalois.Data.sq a} ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.X_pow_sub_C_ne_zero two_pos a, ?_⟩
  simp [sq_spec]

theorem cube_solv : ∃ n, derivedSeries AbsGaloisRat n ≤ Gal cubeRootTwoSplittingField := by
  have := gal_X_pow_sub_C_isSolvable (F := ℚ) 3 2
  refine solv_poly (Polynomial.X ^ 3 - Polynomial.C 2) {z : Qb | z ^ 3 = 2} ?_
  intro x hx
  have hx' : x ^ 3 = 2 := hx
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2, ?_⟩
  simp [hx']

end ArtinGaloisProofs.SolvableLayersSL2
