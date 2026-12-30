import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.CharacterDescent

noncomputable section

namespace PadicSections
namespace G
namespace CharacterValueAtPlace

open QuotientSectionOrbits

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

def val {n : ℕ} (ψ : N →* Multiplicative (ZMod n)) (x : Option (Fin D.r) × D.E) : ZMod n :=
  sdEval N ψ (placeElement₂ N (QuotientGroup.mk' (sdJ D) (sdGen D x.1)) (QuotientGroup.mk' (sdJ D) x.2))

theorem val_class {n : ℕ} (ψ : N →* Multiplicative (ZMod n)) {x y : Option (Fin D.r) × D.E}
    (h : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y) : val D N ψ y = val D N ψ x := by
  have := DatumCharacterDescent.t2Space_datumQuotientGroup D
  obtain ⟨h1, a, ha, z, hz, e⟩ := h
  unfold val
  rw [e, ← h1, map_mul, map_mul]
  have hz' := ClosedProcyclicSubgroups.map_mem (QuotientGroup.mk' (sdJ D)) QuotientGroup.continuous_mk _ z hz
  rw [NormalSubgroupPlaces.placeElement_mul_eq_conj N _ _ _ _ ha hz', NormalSubgroupPlaces.eval_conj N ψ _ _ ha]

omit [N.Normal] in
theorem val_none {n : ℕ} (ψ : N →* Multiplicative (ZMod n)) (w : D.E) :
    val D N ψ (none, w) = 0 := by
  unfold val
  have h1 : QuotientGroup.mk' (sdJ D) (sdGen D none) = 1 := quotient_mk_generator_eq_one D
  rw [h1]
  unfold placeElement₂
  rw [one_pow, mul_one, mul_inv_cancel]
  unfold sdEval
  rw [dif_pos N.one_mem]
  have : (⟨1, N.one_mem⟩ : N) = 1 := rfl
  rw [this, map_one, toAdd_one]

omit [N.Normal] in
theorem eval_down {n : ℕ} (ψ : N →* Multiplicative (ZMod n))
    (ch : N.comap (QuotientGroup.mk' (sdJ D)) →* Multiplicative (ZMod n))
    (hψ : ∀ x, ψ (DatumCharacterDescent.fNP D N x) = ch x) (X : D.E) :
    sdEval N ψ (QuotientGroup.mk' (sdJ D) X) = sdEval (N.comap (QuotientGroup.mk' (sdJ D))) ch X := by
  unfold sdEval
  by_cases hX : X ∈ N.comap (QuotientGroup.mk' (sdJ D))
  · rw [dif_pos hX, dif_pos (show QuotientGroup.mk' (sdJ D) X ∈ N from hX), ← hψ]
    rfl
  · rw [dif_neg hX, dif_neg (show QuotientGroup.mk' (sdJ D) X ∉ N from hX)]

theorem res_sum (hRes : sdRes D) (hN : IsOpen (N : Set (DatumQuotientGroup D))) (c : ℕ)
    (ψ : N →* Multiplicative (ZMod (l ^ c))) (hψ : IsOpen (ψ.ker : Set N)) :
    ∑ x ∈ PlaceRepresentativeSystem D N hN, val D N ψ x = 0 := by
  let ch := ψ.comp (DatumCharacterDescent.fNP D N)
  have hko : IsOpen (ch.ker : Set (N.comap (QuotientGroup.mk' (sdJ D)))) := by
    have : (ch.ker : Set (N.comap (QuotientGroup.mk' (sdJ D)))) =
        (DatumCharacterDescent.fNP D N) ⁻¹' (ψ.ker : Set N) := by
      ext x; simp [ch, MonoidHom.mem_ker]
    rw [this]; exact hψ.preimage (DatumCharacterDescent.continuous_preimageProjection D N)
  have hres := (hRes c _ (isOpen_preimage_subgroup D N hN) (PlaceRepresentativeSystem D N hN) (sdReps_placeRepresentatives D N hN)).1 ch hko
  rw [← hres]
  apply Finset.sum_congr rfl
  intro x _
  unfold val
  rw [← NormalSubgroupPlaces.map_placeElement_comap (QuotientGroup.mk' (sdJ D)) N]
  exact eval_down D N ψ ch (fun _ => rfl) _

theorem exists_character_val_eq_of_sum_eq_zero (hRes : sdRes D) (hN : IsOpen (N : Set (DatumQuotientGroup D))) (c : ℕ)
    (F : Option (Fin D.r) × D.E → ZMod (l ^ c))
    (hFc : ∀ x y, definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y → F x = F y)
    (hF0 : ∀ w, F (none, w) = 0) (hFs : ∑ x ∈ PlaceRepresentativeSystem D N hN, F x = 0) :
    ∃ ψ : N →* Multiplicative (ZMod (l ^ c)), IsOpen (ψ.ker : Set N) ∧
      ∀ x, val D N ψ x = F x := by
  have ht2 : T2Space D.E := t2Space_datum_group D
  obtain ⟨ch, hko, hv⟩ := (hRes c _ (isOpen_preimage_subgroup D N hN) (PlaceRepresentativeSystem D N hN) (sdReps_placeRepresentatives D N hN)).2 F hFs
  have hall : ∀ x : Option (Fin D.r) × D.E,
      sdEval (N.comap (QuotientGroup.mk' (sdJ D))) ch
        (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) (sdGen D x.1) x.2) = F x := by
    intro x
    set y := placeRepresentative D N (Quotient.mk (st D N) x)
    have hy : y ∈ PlaceRepresentativeSystem D N hN := (mem_placeRepresentatives_iff D N hN y).2 ⟨_, rfl⟩
    have hyx := rep_near D N _ x rfl
    rw [← hFc y x hyx, ← hv y hy]
    obtain ⟨h1, a, ha, z, hz, e⟩ := hyx
    rw [e, ← h1, NormalSubgroupPlaces.placeElement_mul_eq_conj _ _ _ _ _ ha hz, NormalSubgroupPlaces.eval_conj _ ch _ _ ha]
  have hJNP : sdJ D ≤ N.comap (QuotientGroup.mk' (sdJ D)) := by
    intro x hx
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact N.one_mem
  set K : Subgroup D.E := (ch.ker).map (N.comap (QuotientGroup.mk' (sdJ D))).subtype
  have hKo : IsOpen (K : Set D.E) := by
    have : (K : Set D.E) = Subtype.val '' (ch.ker : Set (N.comap (QuotientGroup.mk' (sdJ D)))) := by
      ext y; simp [K, Subgroup.coe_map]
    rw [this]; exact (isOpen_preimage_subgroup D N hN).isOpenMap_subtype_val _ hko
  have hJK : sdJ D ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_of_isOpen K hKo)
    unfold Subgroup.normalClosure
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨w, rfl⟩ := isConj_iff.1 hax
    have hpl := placeElement_eq_generatorConjugate D _ hJNP w
    have h0 := hall (none, w)
    rw [hF0] at h0
    change sdEval _ ch (placeElement₂ _ (sdGen D none) w) = 0 at h0
    rw [hpl] at h0
    have hm : generatorConjugate D w ∈ N.comap (QuotientGroup.mk' (sdJ D)) := hJNP (generatorConjugate_mem D w)
    unfold sdEval at h0
    rw [dif_pos hm] at h0
    exact ⟨⟨generatorConjugate D w, hm⟩, (MonoidHom.mem_ker (f := ch)).2 (toAdd_eq_zero.1 h0), rfl⟩
  have hJ : ∀ x : N.comap (QuotientGroup.mk' (sdJ D)), (x : D.E) ∈ sdJ D → ch x = 1 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hJK hx
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  obtain ⟨ψ, hψo, hψ⟩ := DatumCharacterDescent.descend D N hN ch hJ hko
  refine ⟨ψ, hψo, fun x => ?_⟩
  unfold val
  rw [← NormalSubgroupPlaces.map_placeElement_comap (QuotientGroup.mk' (sdJ D)) N, eval_down D N ψ ch hψ]
  exact hall x

end CharacterValueAtPlace
end G
end PadicSections

end
