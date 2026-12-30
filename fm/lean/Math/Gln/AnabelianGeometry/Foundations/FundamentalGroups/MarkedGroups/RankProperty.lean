import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

namespace PadicSections
namespace G
namespace MarkedGroupRankProperty

def rkG (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} (c : Fin r → G) : Prop :=
  CgLift l G ∧
    (∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup G, IsOpen (H : Set G) →
      CgD l H ((if r = 0 then 2 else 1) + H.index * m)) ∧
    (∀ i : Fin r, c i ≠ 1) ∧
    ∀ (i j : Fin r) (w : G),
      (∃ z ∈ (Subgroup.zpowers (c i)).topologicalClosure,
        w * z * w⁻¹ ≠ 1 ∧ w * z * w⁻¹ ∈ (Subgroup.zpowers (c j)).topologicalClosure) →
      i = j ∧ w ∈ (Subgroup.zpowers (c i)).topologicalClosure

theorem rankCharacterProperty_iff_markedGroupRank {l : ℕ} (D : SdDatum l) : characterLiftRankFormula D ↔ rkG l (DatumQuotientGroup D) (quotientPlaceGenerators D) := Iff.rfl

variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']

theorem ker_open_comp {P P' M : Type} [Group P] [Group P'] [Group M] [TopologicalSpace P]
    [TopologicalSpace P'] (f : P →* P') (hf : Continuous f) (φ : P' →* M)
    (h : IsOpen (φ.ker : Set P')) : IsOpen ((φ.comp f).ker : Set P) := by
  have : ((φ.comp f).ker : Set P) = f ⁻¹' (φ.ker : Set P') := by
    ext x; simp
  rw [this]; exact h.preimage hf

theorem mem_map_iff (e : G ≃ₜ* G') (H : Subgroup G) (x : G) :
    e x ∈ H.map e.toMulEquiv.toMonoidHom ↔ x ∈ H := by
  rw [Subgroup.mem_map_equiv]; simp

theorem open_map (e : G ≃ₜ* G') (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    IsOpen ((H.map e.toMulEquiv.toMonoidHom : Subgroup G') : Set G') := by
  have : ((H.map e.toMulEquiv.toMonoidHom : Subgroup G') : Set G') = e '' (H : Set G) := by
    rw [Subgroup.coe_map]; rfl
  rw [this]; exact e.toHomeomorph.isOpenMap _ hH

theorem cont_sub (e : G ≃ₜ* G') (H : Subgroup G) :
    Continuous (e.toMulEquiv.subgroupMap H) :=
  Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _

theorem cont_sub_symm (e : G ≃ₜ* G') (H : Subgroup G) :
    Continuous (e.toMulEquiv.subgroupMap H).symm := by
  have h : ∀ y : H.map e.toMulEquiv.toMonoidHom,
      (((e.toMulEquiv.subgroupMap H).symm y : H) : G) = e.symm y := by
    intro y
    apply e.injective
    have := congrArg Subtype.val ((e.toMulEquiv.subgroupMap H).apply_symm_apply y)
    rw [e.apply_symm_apply]; exact this
  have hc : Continuous (fun y : H.map e.toMulEquiv.toMonoidHom => (e.symm y : G)) :=
    e.symm.continuous.comp continuous_subtype_val
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (e.toMulEquiv.subgroupMap H).symm) =
      (fun y : H.map e.toMulEquiv.toMonoidHom => (e.symm y : G)) := funext h
  rw [Function.comp_def] at this ⊢
  exact this ▸ hc

def charEquiv (l : ℕ) (e : G ≃ₜ* G') (H : Subgroup G) :
    CgChar l H ≃ CgChar l (H.map e.toMulEquiv.toMonoidHom) where
  toFun χ := ⟨χ.1.comp (e.toMulEquiv.subgroupMap H).symm.toMonoidHom,
    ker_open_comp _ (cont_sub_symm e H) _ χ.2⟩
  invFun χ := ⟨χ.1.comp (e.toMulEquiv.subgroupMap H).toMonoidHom,
    ker_open_comp _ (cont_sub e H) _ χ.2⟩
  left_inv χ := by
    apply Subtype.ext; ext x
    exact congrArg χ.1 ((e.toMulEquiv.subgroupMap H).symm_apply_apply x)
  right_inv χ := by
    apply Subtype.ext; ext x
    exact congrArg χ.1 ((e.toMulEquiv.subgroupMap H).apply_symm_apply x)

theorem generatorRank_map_iff (l : ℕ) (e : G ≃ₜ* G') (H : Subgroup G) (d : ℕ) :
    CgD l (H.map e.toMulEquiv.toMonoidHom) d ↔ CgD l H d := by
  unfold CgD
  rw [Nat.card_congr (charEquiv l e H)]

theorem index_map (e : G ≃ₜ* G') (H : Subgroup G) :
    (H.map e.toMulEquiv.toMonoidHom).index = H.index :=
  Subgroup.index_map_equiv H e.toMulEquiv

end MarkedGroupRankProperty
end G
end PadicSections
