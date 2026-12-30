import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part18

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Frobenius
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (AA IsRiemannGenus ord deg dm LL Dv)

variable {κ : Type} [Field κ] [IsAlgClosed κ] {C : Fn κ}

variable (C) in
abbrev H1 := AA κ C.F ⧸ adelesOfDivisorSupField (0 : Dv κ C.F)

def cls : AA κ C.F →ₗ[κ] H1 C := Submodule.mkQ _

theorem cls_surjective : Function.Surjective (cls (C := C)) := Submodule.mkQ_surjective _

theorem cls_eq_zero {α : AA κ C.F} : cls α = 0 ↔ ∃ f, ∀ P : Place κ C.F, α.1 P - f ∈ P.1 :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_adelesOfDivisorSupField_zero_iff

theorem cls_eq_cls {α β : AA κ C.F} :
    cls α = cls β ↔ ∃ f, ∀ P : Place κ C.F, α.1 P - β.1 P - f ∈ P.1 :=
  (Submodule.Quotient.eq _).trans mem_adelesOfDivisorSupField_zero_iff

theorem finite_H1 : Module.Finite κ (H1 C) :=
  (riemann (k := κ) (F := C.F)).elim fun _ h => (finrank_adele_quotient_eq h 0).1

theorem finrank_H1 {g : ℕ} (hg : IsRiemannGenus κ C.F g) : Module.finrank κ (H1 C) = g := by
  have h : (Module.finrank κ (H1 C) : ℤ) = _ := (finrank_adele_quotient_eq hg 0).2
  rw [riemannRochDim_zero, deg_zero] at h
  omega

def comapPlace (γ : C.F ≃ₐ[κ] C.F) : Place κ C.F → Place κ C.F :=
  AbsoluteGrothendieck.ClassGroupPTorsion.placeComapOfConstantPreserving γ.toRingEquiv fun c => ⟨c, γ.commutes c⟩

omit [IsAlgClosed κ] in
theorem mem_comapPlace {γ : C.F ≃ₐ[κ] C.F} {P : Place κ C.F} {a : C.F} :
    a ∈ (comapPlace γ P).1 ↔ γ a ∈ P.1 := Iff.rfl

omit [IsAlgClosed κ] in
theorem comapPlace_injective (γ : C.F ≃ₐ[κ] C.F) : Function.Injective (comapPlace γ) :=
  fun P Q h => Subtype.ext <| ValuationSubring.ext _ _ <| γ.surjective.forall.2 fun a => by
    rw [← mem_comapPlace, h, mem_comapPlace]

def mapRepartition (γ : C.F ≃ₐ[κ] C.F) : AA κ C.F →ₗ[κ] AA κ C.F where
  toFun α := ⟨fun P => γ (α.1 (comapPlace γ P)),
    Set.Finite.preimage (comapPlace_injective γ).injOn α.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add γ ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul γ ..)

omit [IsAlgClosed κ] in
theorem mapRepartition_apply (γ : C.F ≃ₐ[κ] C.F) (α : AA κ C.F) (P : Place κ C.F) :
    (mapRepartition γ α).1 P = γ (α.1 (comapPlace γ P)) := rfl

def action : (C.F ≃ₐ[κ] C.F) →* Module.End κ (H1 C) where
  toFun γ := Submodule.mapQ _ _ (mapRepartition γ) fun α h => by
    obtain ⟨f, hf⟩ := mem_adelesOfDivisorSupField_zero_iff.1 h
    refine mem_adelesOfDivisorSupField_zero_iff.2 ⟨γ f, fun P => ?_⟩
    rw [mapRepartition_apply, ← map_sub]
    exact hf (comapPlace γ P)
  map_one' := LinearMap.ext (cls_surjective.forall.2 fun _ => rfl)
  map_mul' _ _ := LinearMap.ext (cls_surjective.forall.2 fun _ => rfl)

theorem action_cls (γ : C.F ≃ₐ[κ] C.F) (α : AA κ C.F) :
    action γ (cls α) = cls (mapRepartition γ α) := rfl

theorem card_le_two {g : ℕ} (hg : IsRiemannGenus κ C.F g) (h2 : 2 ≤ g) (P : Place κ C.F)
    (S : Finset (Place κ C.F)) (hS : ∀ Q ∈ S, ∃ γ, action γ = 1 ∧ comapPlace γ P = Q) : S.card ≤ 2 := by
  classical
  by_contra! hcard
  let D : Dv κ C.F := ∑ Q ∈ S, Finsupp.single Q ((g : ℤ) - 1)
  let E : Dv κ C.F := Finsupp.single P ((g : ℤ) - 1)
  have hD (Q : Place κ C.F) : D Q = if Q ∈ S then (g : ℤ) - 1 else 0 := by
    simp only [D, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hdeg : deg D = S.card * ((g : ℤ) - 1) := by
    refine (map_sum (AddMonoidHom.mk' (deg (k := κ) (F := C.F)) deg_add) _ S).trans ?_
    simp only [AddMonoidHom.mk'_apply, deg_single, Finset.sum_const, nsmul_eq_mul]
  have hE : 0 ≤ E := Finsupp.single_nonneg.2 (by omega)
  have hle : adelesOfDivisorSupField D ≤ adelesOfDivisorSupField E := by
    refine sup_le (fun α hα => ?_) le_sup_right
    let β (Q : Place κ C.F) : AA κ C.F := ⟨fun V => if V = Q then α.1 V else 0,
      (Set.finite_singleton Q).subset fun V hV => by_contra fun h : V ≠ Q => hV (by simp [h])⟩
    have hβ (Q V : Place κ C.F) : (β Q).1 V = if V = Q then α.1 V else 0 := rfl
    rw [← sub_add_cancel α (∑ Q ∈ S, β Q)]
    refine add_mem (adelesOfDivisorSupField_mono hE (Submodule.mem_sup_left fun V => ?_)) (sum_mem fun Q hQ => ?_)
    · have := hα V
      rw [hD] at this
      simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply, hβ,
        Finset.sum_ite_eq]
      split_ifs at this ⊢
      · exact .inl (sub_self _)
      · rwa [sub_zero]
    obtain ⟨γ, hγ, rfl⟩ := hS Q hQ
    have h := (Submodule.Quotient.eq _).1
      ((action_cls γ (β (comapPlace γ P))).symm.trans (LinearMap.congr_fun hγ _))
    refine (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left fun V => ?_)).1 (adelesOfDivisorSupField_mono hE h)
    rw [mapRepartition_apply, hβ]
    split_ifs with hV
    · obtain rfl := comapPlace_injective γ hV
      refine (hα (comapPlace γ V)).imp (fun h => by rw [h, map_zero]) fun h => ?_
      rw [hD, if_pos hQ, ← AbsoluteGrothendieck.ClassGroupPTorsion.ord_apply_eq_of_mem_iff γ.toRingEquiv (comapPlace γ V) V fun _ => Iff.rfl] at h
      rwa [Finsupp.single_eq_same]
    · exact .inl (map_zero γ)
  obtain ⟨_, hdimD⟩ := finrank_adele_quotient_eq hg D
  have hdimE := (finrank_adele_quotient_eq hg E).2
  have hdim := LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
  have hrr := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := D) (by rw [hdeg]; zify at hcard h2; nlinarith)
  have hpos := riemannRochDim_mono hE
  rw [riemannRochDim_zero] at hpos
  rw [deg_single] at hdimE
  omega

variable (p : ℕ) [Fact p.Prime] [CharP κ p] [CharP C.F p]

def powRepartition : AA κ C.F →ₛₗ[frobenius κ p] AA κ C.F where
  toFun α := ⟨fun P => α.1 P ^ p, Set.Finite.subset α.2 fun _ h h' => h (pow_mem h' p)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_pow_char ..)
  map_smul' c α := Subtype.ext (funext fun P => smul_pow c (α.1 P) p)

def frobeniusMap : H1 C →ₛₗ[frobenius κ p] H1 C :=
  Submodule.mapQ _ _ (powRepartition p) fun α h => by
    obtain ⟨f, hf⟩ := mem_adelesOfDivisorSupField_zero_iff.1 h
    refine mem_adelesOfDivisorSupField_zero_iff.2 ⟨f ^ p, fun P => ?_⟩
    have := pow_mem (hf P) p
    rwa [sub_pow_char] at this

theorem frobeniusMap_cls (α : AA κ C.F) : frobeniusMap p (cls α) = cls (powRepartition p α) := rfl

theorem frobeniusMap_action (γ : C.F ≃ₐ[κ] C.F) (v : H1 C) :
    frobeniusMap p (action γ v) = action γ (frobeniusMap p v) := by
  obtain ⟨α, rfl⟩ := cls_surjective v
  rw [action_cls, frobeniusMap_cls, frobeniusMap_cls, action_cls]
  exact congrArg cls (Subtype.ext (funext fun _ => (map_pow γ _ p).symm))

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Frobenius
