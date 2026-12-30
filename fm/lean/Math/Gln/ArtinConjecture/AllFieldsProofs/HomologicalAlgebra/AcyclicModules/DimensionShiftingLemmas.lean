import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.CoinducedDimensionShift

open CategoryTheory Limits Representation

def AcyclicOnFiniteSubgroups {Γ : Type} [Group Γ] (X : Rep.{0} ℤ Γ) : Prop :=
  ∀ F : Subgroup Γ, Finite F → ∀ i > 0, IsZero (groupHomology (Rep.res F.subtype X) i)

theorem rep_ind {Γ : Type} [Group Γ] {P : Rep.{0} ℤ Γ → Prop}
    (h : ∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ Γ V), P (Rep.of ρ))
    (X : Rep.{0} ℤ Γ) : P X := by
  suffices ∀ (V : Type) [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ Γ V), P (Rep.of ρ) from
    @this X.V X.hV1 X.hV2 X.ρ
  intro V _ m ρ
  obtain rfl : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact h V ρ

theorem isZero_groupHomology_of_acyclicOnFiniteSubgroups {Γ : Type} [Group Γ] {B : ℕ} (h : ArtinAllFieldsProofs.Dim.HomologicalDimensionLEOnAcyclic Γ B) (X : Rep.{0} ℤ Γ)
    (hX : AcyclicOnFiniteSubgroups X) : ∀ i > B, IsZero (groupHomology X i) := by
  induction X using rep_ind with | h V ρ =>
  exact h V ρ hX

theorem isZero_groupHomology_of_dimension_bound {Γ : Type} [Group Γ] {b : ℕ} (h : ArtinAllFieldsProofs.Dim.HomologicalDimensionLE Γ b) (X : Rep.{0} ℤ Γ) :
    ∀ i > b, IsZero (groupHomology X i) := by
  induction X using rep_ind with | h V ρ =>
  exact h V ρ

theorem isZero_sub {Γ : Type} [Group Γ] (S : Subgroup Γ) (H : Subgroup S) (X : Rep.{0} ℤ Γ)
    (i : ℕ) (h : IsZero (groupHomology (Rep.res (H.map S.subtype).subtype X) i)) :
    IsZero (groupHomology (Rep.res H.subtype (Rep.res S.subtype X)) i) := by
  let e : H ≃* H.map S.subtype :=
    H.equivMapOfInjective S.subtype Subtype.coe_injective
  refine h.of_iso (groupHomology.mapIso (A := Rep.res H.subtype (Rep.res S.subtype X))
    (B := Rep.res (H.map S.subtype).subtype X) e (@LinearEquiv.refl ℤ X.V _ _ X.hV2) (fun g => ?_) i)
  rfl

theorem ac_res {Γ : Type} [Group Γ] (S : Subgroup Γ) {X : Rep.{0} ℤ Γ} (hX : AcyclicOnFiniteSubgroups X) :
    AcyclicOnFiniteSubgroups (Rep.res S.subtype X) := by
  intro F hF i hi
  have : Finite (F.map S.subtype) :=
    Finite.of_equiv F (F.equivMapOfInjective S.subtype Subtype.coe_injective).toEquiv
  exact isZero_sub S F X i (hX _ this i hi)

theorem mackey_apply (hM : ArtinAllFieldsProofs.Dim.MackeyInd) {Γ : Type} [Group Γ] (S : Subgroup Γ)
    (X : Rep.{0} ℤ S) (hX : AcyclicOnFiniteSubgroups X) : AcyclicOnFiniteSubgroups (Rep.ind S.subtype X) := by
  induction X using rep_ind with | h V ρ =>
  exact hM Γ S V ρ hX

theorem mono_map_zero (hN : ArtinAllFieldsProofs.Dim.NakayamaRim) {F : Type} [Group F] [Finite F]
    (X Y : Rep.{0} ℤ F)
    (hX : ∀ H : Subgroup F, ∀ i > 0, IsZero (groupHomology (Rep.res H.subtype X) i))
    (f : X ⟶ Y) (hf : Function.Injective f.hom) :
    Mono (groupHomology.map (MonoidHom.id F) f 0) := by
  induction X using rep_ind with | h V ρ =>
  induction Y using rep_ind with | h W σ =>
  have := Fintype.ofFinite F
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  induction x using groupHomology.H0_induction_on with | h a =>
  rw [groupHomology.H0π_comp_map_apply] at hx
  have h0 := congrArg (groupHomology.H0Iso (Rep.of σ)).hom hx
  rw [groupHomology.H0π_comp_H0Iso_hom_apply, map_zero] at h0
  have hker : f.hom a ∈ Coinvariants.ker σ :=
    (Coinvariants.mk_eq_zero (ρ := σ)).1 h0
  have hnorm : ∀ y ∈ Coinvariants.ker σ, ∑ g : F, σ g y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨g, v⟩, rfl⟩ := hy
      simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero]
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun j => ?_
      simp [map_mul]
    | zero => simp
    | add y z _ _ hy hz => simp [Finset.sum_add_distrib, hy, hz]
    | smul c y _ hy => simp [← Finset.smul_sum, hy]
  have hna : ∑ g : F, ρ g a = 0 := by
    apply hf
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (hnorm _ hker)
    exact Rep.hom_comm_apply f g a
  have ha : a ∈ Coinvariants.ker ρ := by
    refine Submodule.span_le.2 ?_ (hN F V ρ hX a hna)
    rintro y ⟨g, v, rfl⟩
    exact Coinvariants.sub_mem_ker g v
  apply ((groupHomology.H0Iso (Rep.of ρ)).toLinearEquiv).injective
  rw [map_zero]
  refine (groupHomology.H0π_comp_H0Iso_hom_apply (Rep.of ρ) a).trans ?_
  exact (Coinvariants.mk_eq_zero (ρ := ρ)).2 ha

end ArtinAllFieldsLemmas.CoinducedDimensionShift
