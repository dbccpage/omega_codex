import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.FiniteAbelianKummer

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open Polynomial

noncomputable section

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem nonempty_kummerCharacterField_of_index_le : ∀ n : ℕ, ∀ (K : Type u) [Field K] (ω : K), IsPrimitiveRoot ω (p ^ 2) →
    ∀ (A : Type) [AddCommGroup A] (T : AddSubgroup A), T.FiniteIndex → T.index ≤ n →
      (∀ a : A, ∃ k : ℕ, p ^ k • a ∈ T) → ∀ e : Multiplicative T →* Kˣ, kummerNonPowerHyp p T e →
        Nonempty (kummerCharacterField K A T e) := by
  intro n
  induction n with
  | zero =>
    intro K _ ω hω A _ T hfi hn
    exact absurd (Nat.le_zero.mp hn) hfi.index_ne_zero
  | succ n ih =>
    intro K _ ω hω A _ T hfi hn hpg e hKP
    by_cases hT : ∀ a, a ∈ T
    · exact nonempty_kummerCharacterField_of_forall_mem T hT e
    push Not at hT
    obtain ⟨a0, ha0⟩ := hT
    obtain ⟨b, hbT, hpb⟩ : ∃ b, b ∉ T ∧ p • b ∈ T := by
      classical
      have hex : ∃ k, p ^ k • a0 ∈ T := hpg a0
      have hk : p ^ Nat.find hex • a0 ∈ T := Nat.find_spec hex
      have hk0 : Nat.find hex ≠ 0 := by
        intro h; rw [h, pow_zero, one_smul] at hk; exact ha0 hk
      refine ⟨p ^ (Nat.find hex - 1) • a0, Nat.find_min hex (by omega), ?_⟩
      rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      exact hk
    apply kummer_character_field_of_adjoin_root ω hω T b hbT hpb e hKP
    intro K1 _ ω1 hω1 e1 hKP1
    have hlt : T < supZmultiples T b := lt_of_le_of_ne le_sup_left (fun h => hbT (h ▸
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b)))
    have hidx := AddSubgroup.index_strictAnti hlt
    haveI : (supZmultiples T b).FiniteIndex := AddSubgroup.finiteIndex_of_le hlt.le
    exact ih K1 ω1 hω1 A (supZmultiples T b) inferInstance (by omega)
      (fun a => let ⟨k, hk⟩ := hpg a; ⟨k, AddSubgroup.mem_sup_left hk⟩) e1 hKP1

theorem kummerTheoryPGroup_of (L : Type u) [Field L] (p : ℕ) : kummerTheoryPGroup L p := by
  intro hpr hroots A _ T hfin hpg e hKP
  haveI := Fact.mk hpr
  obtain ⟨ω, hω⟩ := hroots 2
  haveI : T.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨D⟩ := nonempty_kummerCharacterField_of_index_le (p := p) T.index L ω hω A T inferInstance le_rfl hpg e hKP
  set I : Ideal (AddMonoidAlgebra L A) := Ideal.span (Set.range fun t : T =>
    AddMonoidAlgebra.single (t : A) (1 : L) -
      AddMonoidAlgebra.single 0 ((e (Multiplicative.ofAdd t) : Lˣ) : L)) with hI
  set χ' : Multiplicative A →* D.K' := (Units.coeHom D.K').comp D.χ with hχ'
  set Φ0 := AddMonoidAlgebra.lift L D.K' A χ' with hΦ0
  have hΦ0s : ∀ a s, Φ0 (AddMonoidAlgebra.single a s) = s • (D.χ (Multiplicative.ofAdd a) : D.K') :=
    fun a s => AddMonoidAlgebra.lift_single _ _ _
  have hker : ∀ x ∈ I, Φ0 x = 0 := by
    have hle : I ≤ RingHom.ker Φ0 := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hΦ0s, hΦ0s, D.ext t, ofAdd_zero, map_one,
        Units.val_one, one_smul, Algebra.smul_def, mul_one, sub_self]
    exact fun x hx => hle hx
  set Φ := Ideal.Quotient.liftₐ I Φ0 hker with hΦ
  have hΦmk : ∀ y, Φ (Ideal.Quotient.mk I y) = Φ0 y := fun y => by
    rw [hΦ, Ideal.Quotient.liftₐ_apply]; exact Ideal.Quotient.lift_mk _ _ _
  set v : D.ι → AddMonoidAlgebra L A ⧸ I :=
    fun j => Ideal.Quotient.mk I (AddMonoidAlgebra.single (D.r j) 1) with hv
  have hsing0 : ∀ u : L, Ideal.Quotient.mk I (AddMonoidAlgebra.single (0 : A) u) =
      algebraMap L (AddMonoidAlgebra L A ⧸ I) u := by
    intro u
    rw [← Ideal.Quotient.mk_algebraMap, AddMonoidAlgebra.coe_algebraMap]
    rfl
  have hrel : ∀ t : T, Ideal.Quotient.mk I (AddMonoidAlgebra.single (t : A) (1 : L)) =
      algebraMap L _ ((e (Multiplicative.ofAdd t) : Lˣ) : L) := by
    intro t
    rw [← hsing0]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨t, rfl⟩)
  have hspan : ∀ x : AddMonoidAlgebra L A ⧸ I, x ∈ Submodule.span L (Set.range v) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | single a s =>
      obtain ⟨j, hj⟩ := D.cover a
      have e1 : AddMonoidAlgebra.single a s = AddMonoidAlgebra.single (D.r j) (1 : L) *
          (AddMonoidAlgebra.single (0 : A) s * AddMonoidAlgebra.single (a - D.r j) (1 : L)) := by
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
          one_mul, zero_add, add_sub_cancel]
      rw [e1, map_mul, map_mul, hsing0, hrel ⟨a - D.r j, hj⟩, ← map_mul,
        mul_comm (Ideal.Quotient.mk I (AddMonoidAlgebra.single (D.r j) (1 : L))),
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan x)
    rw [map_sum] at hx
    have hx' : ∑ j, cf j • (D.χ (Multiplicative.ofAdd (D.r j)) : D.K') = 0 := by
      rw [← hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hv, hΦmk, hΦ0s, one_smul]
    have hc := Fintype.linearIndependent_iff.mp D.indep cf hx'
    simp [hc]
  haveI : IsDomain (AddMonoidAlgebra L A ⧸ I) := Function.Injective.isDomain Φ hinj
  haveI : Module.Finite L (AddMonoidAlgebra L A ⧸ I) := by
    classical
    refine ⟨⟨Finset.univ.image v, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact eq_top_iff.mpr fun x _ => hspan x
  haveI : Algebra.IsIntegral L (AddMonoidAlgebra L A ⧸ I) := Algebra.IsIntegral.of_finite _ _
  exact (Algebra.IsIntegral.isField_iff_isField (algebraMap L _).injective).mp (Field.toIsField L)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
