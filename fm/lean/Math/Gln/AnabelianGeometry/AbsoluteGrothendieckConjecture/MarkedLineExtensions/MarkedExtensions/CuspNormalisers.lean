import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.NormalisersSurjective
import Mathlib.GroupTheory.RegularWreathProduct

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

def WreathBaseTrivialAt {D Q : Type} [Group D] [Group Q] (a : Q) : Subgroup (D ≀ᵣ Q) where
  carrier := {w | w.right = 1 ∧ w.left a = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {u v} hu hv => ⟨by simp [hu.1, hv.1], by simp [hu.1, hu.2, hv.2]⟩
  inv_mem' := fun {u} hu => ⟨by simp [hu.1], by simp [hu.1, hu.2]⟩

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {n : ℕ}
  {x : Fin n → E}

theorem map_mem_of_mem_closedCyclic {P : Type} [Group P] (hF : IsClosed (F : Set E)) {t : F →* P} (ht : IsLocallyConstant t)
    (S : Subgroup P) {y : E} (hy : y ∈ F) (h0 : t ⟨y, hy⟩ ∈ S) {u : F} (hu : (u : E) ∈ ClosedCyclicSubgroup₂ y) : t u ∈ S := by
  have hc : IsClosed (((S.comap t).map F.subtype : Subgroup E) : Set E) :=
    hF.isClosedMap_subtype_val _ ⟨ht ((S : Set P)ᶜ)⟩
  obtain ⟨v, hv, hv'⟩ := closedCyclic_le_of_isClosed hc (y := y) ⟨⟨y, hy⟩, h0, rfl⟩ hu
  obtain rfl : v = u := Subtype.val_injective hv'
  exact hv

theorem cusp_normaliser_of_typeZeroN (hF : IsClosed (F : Set E)) (hn : 2 ≤ n) (hp : Pre0 F x) (M : ℕ+) : Nrm F ⊥ M x := by
  classical
  intro c f hf hN l hl h0
  by_contra ha
  rw [sup_bot_eq] at hN
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨d, hd⟩ := exists_ne c
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let ξ : Fin n → Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod M) := fun i =>
    ⟨Pi.mulSingle 1 g, Multiplicative.ofAdd (l (x i))⟩
  obtain ⟨p, hp1⟩ := prod_solve n ξ d 1
  obtain ⟨t, ⟨ht, hv⟩, -⟩ := hp.2.2 _ _ hp1
  have hch : IsCharacterModOn F M (ofH (RegularWreathProduct.rightHom.comp t)) :=
    isCharacterModOn_ofH (ht.comp RegularWreathProduct.rightHom)
  have hf' := ab_eq (hasSumZeroCharacters_of_typeZeroN hp) hch hl d (fun i hi => by
    rw [ofH_apply_of_mem _ (hp.1 i), MonoidHom.comp_apply, hv, Function.update_of_ne hi]
    rfl) f hf
  rw [ofH_apply_of_mem _ hf] at hf'
  have hr : (t ⟨f, hf⟩).right = Multiplicative.ofAdd (l f) := by
    rw [← hf']; rfl
  have hc : t ⟨x c, hp.1 c⟩ = ⟨Pi.mulSingle 1 g, 1⟩ := by
    rw [hv, Function.update_of_ne hd.symm]
    simp [ξ, h0]
  have h1 : (Multiplicative.ofAdd (l f) : Multiplicative (ZMod M)) ≠ 1 := ha
  have h2 := map_mem_of_mem_closedCyclic hF ht (WreathBaseTrivialAt (Multiplicative.ofAdd (l f))) (hp.1 c)
    (by rw [hc]; exact ⟨rfl, Pi.mulSingle_eq_of_ne h1 _⟩)
    (u := ⟨f, hf⟩ * ⟨x c, hp.1 c⟩ * (⟨f, hf⟩ : F)⁻¹) (((nz_iff _ _).1 hN).1 _ (self_mem_closedCyclic _))
  have h3 := h2.2
  rw [map_mul, map_mul, map_inv, hc] at h3
  simp only [RegularWreathProduct.mul_left, RegularWreathProduct.inv_left, RegularWreathProduct.mul_right,
    Pi.mul_apply, Pi.inv_apply, hr, mul_one, inv_mul_cancel, Pi.mulSingle_eq_same,
    mul_inv_cancel_comm] at h3
  exact absurd h3 (by decide)

theorem markedExtensionProperties_of_normalisers : MarkedExtensionProperties := by
  intro k _ _ E _ _ _ _ _ _ pr n x hn hc hs hp hk
  exact ⟨hc, hp.1, hasSumZeroCharacters_of_typeZeroN hp, cusp_normaliser_of_typeZeroN (ker_closed hc) (by omega) hp, exists_mem_cusp_normalizer_map_eq hs hk, character_conj_cusp_eq_cyclotomic_mul hp.1 hk⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
