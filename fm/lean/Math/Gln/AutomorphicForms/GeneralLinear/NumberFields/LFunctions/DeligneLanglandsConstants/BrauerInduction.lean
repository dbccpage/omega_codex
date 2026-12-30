import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.SolomonInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.AbelianWeightSpaces

open MulAction Automorphic
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne.BrauerDimensionZero
open InducedClassFunctions
variable {Γ Γ' V : Type} [Group Γ] [Group Γ'] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev Span (P : Γ → Prop) : AddSubgroup (Γ → ℂ) :=
  .closure {F | ∃ (H : Subgroup Γ) (l : H →* Circle), (∀ g, P g → ∃ h : g ∈ H, l ⟨g, h⟩ = 1) ∧ F = ind fun h => (l h : ℂ) - 1}
def Red (P : Γ → Prop) : AddSubgroup (Γ → ℂ) := (Span P).comap (.mk' (fun F g => F g - F 1) fun _ _ => funext fun _ => add_sub_add_comm ..)
theorem mem_red {P : Γ → Prop} {F : Γ → ℂ} : F ∈ Red P ↔ (fun g => F g - F 1) ∈ Span P := Iff.rfl
def Good (Γ : Type) [Group Γ] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V), ρ.character ∈ Red ⊥
def toRep {ι : Type} [Fintype ι] [DecidableEq ι] (r : Γ →* Matrix ι ι ℂ) : Representation ℂ Γ (ι → ℂ) := (Matrix.toLinAlgEquiv' : _ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom.comp r
theorem character_toRep {ι : Type} [Fintype ι] [DecidableEq ι] (r : Γ →* Matrix ι ι ℂ) (g : Γ) : (toRep r).character g = (r g).trace := Matrix.trace_toLin'_eq _

theorem isClass (l : Γ →* Circle) : IsClass fun h => (l h : ℂ) - 1 := fun _ _ => by simp
theorem inflate {P : Γ' → Prop} {s : Γ' →* Γ} (hs : Function.Surjective s) (hP : ∀ g, P g → s g = 1) {F : Γ → ℂ} (h : F ∈ Span ⊥) : F ∘ s ∈ Span P := by
  refine (AddSubgroup.closure_le ((Span P).comap (.mk' (· ∘ s) fun _ _ => rfl))).2 ?_ h
  rintro _ ⟨H, l, -, rfl⟩
  exact AddSubgroup.subset_closure ⟨H.comap s, l.comp (s.subgroupComap H), fun g p => ⟨H.ker_le_comap s (hP g p), (congrArg l (Subtype.ext (hP g p))).trans l.map_one⟩,
    (ind_inflate hs (isClass l)).symm⟩
theorem of_range {P : Γ → Prop} (ρ : Representation ℂ Γ V) (hP : ∀ g, P g → ρ g = 1) (h : Good ρ.toHomUnits.range) : ρ.character ∈ Red P := by
  have := inflate ρ.toHomUnits.rangeRestrict_surjective (fun g p => Subtype.ext (Units.ext (hP g p))) (mem_red.1 (h V ((Units.coeHom _).comp (Subgroup.subtype _))))
  rwa [← map_one ρ.toHomUnits.rangeRestrict] at this

variable [Finite Γ]
theorem ind_mem {H : Subgroup Γ} {F : H → ℂ} (h : F ∈ Span ⊥) : ind F ∈ Span ⊥ := by
  refine (AddSubgroup.closure_le ((Span ⊥).comap (indHom H))).2 ?_ h
  rintro _ ⟨J, l, -, rfl⟩
  obtain ⟨J, le, rfl⟩ : ∃ J' ≤ H, J'.subgroupOf H = J := ⟨J.map H.subtype, H.map_subtype_le J, J.comap_map_eq_self_of_injective H.subtype_injective⟩
  exact AddSubgroup.subset_closure ⟨J, l.comp (Subgroup.subgroupOfEquivOfLe le).symm.toMonoidHom, fun _ => False.elim, ind_tower le (isClass (l.comp (Subgroup.subgroupOfEquivOfLe le).symm.toMonoidHom))⟩

theorem good (Γ : Type) [Group Γ] [Finite Γ] : Good Γ := by
  induction hn : Nat.card Γ using Nat.strong_induction_on generalizing Γ with | _ n ih
  subst hn
  intro V _ _ _ ρ
  have := Fintype.ofFinite Γ
  have proper {H : Subgroup Γ} (h : H ≠ ⊤) : Good H := ih _ (H.card_le_card_group.lt_of_ne (mt H.eq_top_of_card_eq h)) _ rfl
  have kills {G W : Type} [Group G] [Finite G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W) (le : Nat.card G ≤ Nat.card Γ) {x y : G}
      (ne : x ≠ y) (e : σ x = σ y) : σ.character ∈ Red ⊥ :=
    have s := σ.toHomUnits.rangeRestrict_surjective
    have := Finite.of_surjective _ s
    of_range σ (fun _ => False.elim) (ih _ (((Nat.card_le_card_of_surjective _ s).lt_of_ne fun c =>
      ne (((Nat.bijective_iff_surjective_and_card _).2 ⟨s, c.symm⟩).1 (Subtype.ext (Units.ext e)))).trans_le le) _ rfl)
  have weights (A : Subgroup Γ) [A.Normal] [IsMulCommutative A] {a : A} (ne : a.1 ≠ 1)
      (h : ∀ ξ : Dual A, (ind fun g => (weight ρ ξ).character g - (weight ρ ξ).character 1) ∈ Span ⊥) : ρ.character ∈ Red ⊥ := character_mem ρ fun ξ : Dual A => by
    have e := kills (toRep (perm (Γ ⧸ stabilizer Γ ξ))) le_rfl ne (congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) (Matrix.ext fun c d => by
      obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
      have : a.1 • (d : Γ ⧸ stabilizer Γ ξ) = d := QuotientGroup.eq.2 (by simpa [mul_assoc] using smul_self (MulAut.conjNormal d⁻¹ a⁻¹) ξ)
      simp only [perm, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, this, one_smul]))
    replace e : ind (1 : stabilizer Γ ξ → ℂ) ∈ Red ⊥ := by
      convert e using 1
      funext g
      rw [character_toRep]
      convert (trace_perm (H := stabilizer Γ ξ) g).symm
    rw [show (weight ρ ξ).character = (fun g => (weight ρ ξ).character g - (weight ρ ξ).character 1) + Module.finrank ℂ (LinearMap.range (proj ρ ξ)) • 1 by ext; simp, ind_add]
    refine add_mem (mem_red.2 ?_) (nsmul_mem (S := (Red ⊥).comap (indHom (stabilizer Γ ξ))) e _)
    convert h ξ using 2
    simp [ind_apply, extendByZeroSubgroup₂, show ∀ m, (⟨1, m⟩ : stabilizer Γ ξ) = 1 from fun _ => rfl]
  rcases solomon_induction Γ with c | ⟨A, _, _, c⟩ | c
  · obtain _ | _ := subsingleton_or_nontrivial Γ
    · exact mem_red.2 (by simp only [Subsingleton.elim _ (1 : Γ), sub_self]; exact zero_mem _)
    obtain ⟨a, ne⟩ := exists_ne (1 : Γ)
    refine weights ⊤ (a := ⟨a, trivial⟩) ne fun ξ => ?_
    convert nsmul_mem (S := Span ⊥) (AddSubgroup.subset_closure ⟨stabilizer Γ ξ, ξ.hom.comp (Subgroup.inclusion le_top), fun _ => False.elim, rfl⟩)
      (Module.finrank ℂ (LinearMap.range (proj ρ ξ))) using 1
    refine (congrArg _ (funext fun g => ?_)).trans (map_nsmul (indHom _) ..)
    rw [Representation.char_one, Representation.character, weight_apply ρ ξ g trivial]
    simp [mul_sub, mul_comm, Subgroup.inclusion, MonoidHom.codRestrict_apply]
  · obtain ⟨a, m, c⟩ := SetLike.not_le_iff_exists.1 c
    refine weights A (a := ⟨a, m⟩) (fun e => c (by simp_all)) fun ξ => ind_mem (by_cases (fun e : stabilizer Γ ξ = ⊤ => ?_) fun e => proper e _ _)
    obtain ⟨g, ne⟩ := not_forall.1 (mt Subgroup.mem_center_iff.2 c)
    refine kills (weight ρ ξ) (Subgroup.card_le_card_group _) (x := ⟨g, e.ge trivial⟩ * ⟨a, e.ge trivial⟩) (y := ⟨a, e.ge trivial⟩ * ⟨g, e.ge trivial⟩) (mt (congrArg Subtype.val) ne) ?_
    rw [map_mul, map_mul, weight_apply ρ ξ ⟨a, _⟩ m, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · rw [mem_red, ← one_mul fun g => ρ.character g - ρ.character 1]
    refine (AddSubgroup.closure_le ((Span ⊥).comap (.mulRight fun g => ρ.character g - ρ.character 1))).2 ?_ c
    rintro _ ⟨H, ne, rfl⟩
    show ind _ * _ ∈ Span ⊥
    rw [← ind_mul _ fun g h => by rw [ρ.char_conj]]
    simp only [Pi.one_apply, one_mul]
    exact ind_mem (proper ne V (ρ.comp H.subtype))

end BrauerDimensionZero
open BrauerDimensionZero

theorem s_brauer : St_brauer := fun _ _ _ _ _ _ ρ h =>
  have := h.to_subtype
  have : Finite ρ.toHomUnits.range := .of_injective (fun x => (⟨x.1, x.2.imp fun _ => congrArg Units.val⟩ : Set.range ρ)) fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e))
  of_range ρ (fun _ => id) (good _)

end GeneralLinearForms.Deligne
