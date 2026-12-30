import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.CanonicalGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Ranks

noncomputable section

namespace PadicSections
namespace G
namespace LabelSetTransport

open B FrattiniFrame LabelledGroupData CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport CanonicalGeneratorTransport₃ RestrictionTransport PicardTorsionCountTransport

section
variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']
  {thL : L ≃+* L'} {n s : ℕ} {S : Fin n → HPlace k L} {P : Fin s → HPlace k L}
  {S' : Fin n → HPlace k' L'} {P' : Fin s → HPlace k' L'}

theorem placeSetsCorrespond_range (hS : ∀ c, PlacesCorrespond thL (S c) (S' c)) : PlaceSetsCorrespond thL (Set.range S) (Set.range S') :=
  ⟨by rintro _ ⟨c, rfl⟩; exact ⟨S' c, ⟨c, rfl⟩, hS c⟩,
    by rintro _ ⟨c, rfl⟩; exact ⟨S c, ⟨c, rfl⟩, hS c⟩⟩

theorem setC_labelledPlaces (hS : ∀ c, PlacesCorrespond thL (S c) (S' c)) (hP : ∀ a, PlacesCorrespond thL (P a) (P' a)) :
    PlaceSetsCorrespond thL (labelledPlaces S P) (labelledPlaces S' P') :=
  ⟨by
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨S' c, Or.inl ⟨c, rfl⟩, hS c⟩
    · exact ⟨P' a, Or.inr ⟨a, rfl⟩, hP a⟩,
   by
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨S c, Or.inl ⟨c, rfl⟩, hS c⟩
    · exact ⟨P a, Or.inr ⟨a, rfl⟩, hP a⟩⟩

theorem exists_label_corresponding_place (hS : ∀ c, PlacesCorrespond thL (S c) (S' c)) (hP : ∀ a, PlacesCorrespond thL (P a) (P' a)) (i : ℕ)
    (V : HPlace k L) (hv : labAt S P i = some V) :
    ∃ V', labAt S' P' i = some V' ∧ PlacesCorrespond thL V V' := by
  unfold labAt at hv ⊢
  split_ifs at hv ⊢ with h h'
  · cases hv; exact ⟨_, rfl, hS _⟩
  · cases hv; exact ⟨_, rfl, hP _⟩

theorem exists_labAt_eq_some_and_plC (hS : ∀ c, PlacesCorrespond thL (S c) (S' c)) (hP : ∀ a, PlacesCorrespond thL (P a) (P' a)) (i : ℕ)
    (V' : HPlace k' L') (hv : labAt S' P' i = some V') :
    ∃ V, labAt S P i = some V ∧ PlacesCorrespond thL V V' := by
  unfold labAt at hv ⊢
  split_ifs at hv ⊢ with h h'
  · cases hv; exact ⟨_, rfl, hS _⟩
  · cases hv; exact ⟨_, rfl, hP _⟩

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l m b j n s : ℕ}
  {S : Fin n → HPlace k L} {P : Fin s → HPlace k L}
  {S' : Fin n → HPlace k' L'} {P' : Fin s → HPlace k' L'}
  {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'}
  (hk : Compat thK thL) (hL : Compat thL th) (hSc : ∀ c, PlacesCorrespond thL (S c) (S' c))
  (hPc : ∀ a, PlacesCorrespond thL (P a) (P' a))

variable (l m j) in
def eQ : (towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) ≃*
    (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P') ⧸ frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m)) :=
  QuotientGroup.congr _ _ (deC hk hL l (setC_labelledPlaces hSc hPc))
    (frattiniSeries_map_of_homeomorphic_equiv _ (continuous_towerConjugation hk hL l (setC_labelledPlaces hSc hPc)) (continuous_towerConjugation_symm hk hL l (setC_labelledPlaces hSc hPc)) l _)

theorem eQ_mk (σ : towerGaloisGroup₂ k L A l (labelledPlaces S P)) :
    eQ l m j hk hL hSc hPc (QuotientGroup.mk' _ σ) =
      QuotientGroup.mk' _ (deC hk hL l (setC_labelledPlaces hSc hPc) σ) :=
  QuotientGroup.congr_mk _ _ _ _ σ

theorem eQ_map (H : Subgroup (towerGaloisGroup₂ k L A l (labelledPlaces S P))) :
    ((H.map (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)))).map
      (eQ l m j hk hL hSc hPc).toMonoidHom) =
    (H.map (deC hk hL l (setC_labelledPlaces hSc hPc)).toMonoidHom).map
      (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m))) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem q_stab (i : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))) :
    H ∈ {H | ∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
      W.1.comap (algebraMap L _) = V.1 ∧
        H = (twStab W).map (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)))} ↔
    H.map (eQ l m j hk hL hSc hPc).toMonoidHom ∈
      {H | ∃ V, labAt S' P' i = some V ∧ ∃ W : towerPlace k' L' A' l (labelledPlaces S' P'),
      W.1.comap (algebraMap L' _) = V.1 ∧
        H = (twStab W).map (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m)))} := by
  have hc := compat_tT hk hL l (setC_labelledPlaces hSc hPc)
  constructor
  · rintro ⟨V, hV, W, hW, rfl⟩
    obtain ⟨V', hV', hp⟩ := exists_label_corresponding_place hSc hPc i V hV
    obtain ⟨W', hR⟩ := exists_related_towerPlace_right _ hc hk W
    refine ⟨V', hV', W', (comap_iff _ hc hR hp).1 hW, ?_⟩
    rw [eQ_map, ← stab_map _ hc hR]; rfl
  · rintro ⟨V', hV', W', hW', hH⟩
    obtain ⟨V, hV, hp⟩ := exists_labAt_eq_some_and_plC hSc hPc i V' hV'
    obtain ⟨W, hR⟩ := exists_related_towerPlace_left _ hc hk W'
    refine ⟨V, hV, W, (comap_iff _ hc hR hp).2 hW', ?_⟩
    apply Subgroup.map_injective (f := (eQ l m j hk hL hSc hPc).toMonoidHom)
      (eQ l m j hk hL hSc hPc).injective
    rw [hH, eQ_map, ← stab_map _ hc hR]; rfl

theorem q_rk (H : Subgroup (towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))) :
    rkF k' L' (twT k' L' A' l (labelledPlaces S' P'))
      ((H.map (eQ l m j hk hL hSc hPc).toMonoidHom).comap (QuotientGroup.mk' _)) =
    rkF k L (twT k L A l (labelledPlaces S P)) (H.comap (QuotientGroup.mk' _)) := by
  refine (rk_eq hk _ (compat_tT hk hL l (setC_labelledPlaces hSc hPc)) _ _ fun σ => ?_).symm
  rw [Subgroup.mem_comap, Subgroup.mem_comap]
  change _ ↔ QuotientGroup.mk' _ (deC hk hL l (setC_labelledPlaces hSc hPc) σ) ∈ _
  rw [← eQ_mk (j := j) (m := m) hk hL hSc hPc]
  exact (Subgroup.mem_map_iff_mem (eQ l m j hk hL hSc hPc).injective).symm

theorem q_can (ze : k) (ze' : k') (hze : thK ze = ze') (i : ℕ)
    (x : towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) :
    x ∈ {x | ∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
      W.1.comap (algebraMap L _) = V.1 ∧ ∃ si, IsCanonicalGeneratorAtLevel l b ze W si ∧
        x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) si} ↔
    eQ l m j hk hL hSc hPc x ∈ {x | ∃ V, labAt S' P' i = some V ∧ ∃ W : towerPlace k' L' A' l (labelledPlaces S' P'),
      W.1.comap (algebraMap L' _) = V.1 ∧ ∃ si, IsCanonicalGeneratorAtLevel l b ze' W si ∧
        x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m)) si} := by
  have hc := compat_tT hk hL l (setC_labelledPlaces hSc hPc)
  constructor
  · rintro ⟨V, hV, W, hW, si, hsi, rfl⟩
    obtain ⟨V', hV', hp⟩ := exists_label_corresponding_place hSc hPc i V hV
    obtain ⟨W', hR⟩ := exists_related_towerPlace_right _ hc hk W
    refine ⟨V', hV', W', (comap_iff _ hc hR hp).1 hW, deC hk hL l (setC_labelledPlaces hSc hPc) si, ?_,
      eQ_mk hk hL hSc hPc si⟩
    rw [← hze]; exact isCanonicalGeneratorAtLevel_conjAutMulEquiv hk _ hc hR ze si hsi
  · rintro ⟨V', hV', W', hW', si', hsi', hx⟩
    obtain ⟨V, hV, hp⟩ := exists_labAt_eq_some_and_plC hSc hPc i V' hV'
    obtain ⟨W, hR⟩ := exists_related_towerPlace_left _ hc hk W'
    have hR' : PlR (tT hk hL l (setC_labelledPlaces hSc hPc)).symm W' W := fun y => by
      rw [hR, RingEquiv.apply_symm_apply]
    refine ⟨V, hV, W, (comap_iff _ hc hR hp).2 hW', (deC hk hL l (setC_labelledPlaces hSc hPc)).symm si', ?_, ?_⟩
    · have h3 := isCanonicalGeneratorAtLevel_conjAutMulEquiv (b := b) (compat_symm hk) _ (compat_symm hc) hR' ze' si' hsi'
      rw [← hze, RingEquiv.symm_apply_apply] at h3
      exact h3
    · apply (eQ l m j hk hL hSc hPc).injective
      rw [hx, eQ_mk, MulEquiv.apply_symm_apply]

open Classical in
theorem q_nu {Q : Type} [Group Q] (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q)
    (nuS' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Q) (q : Q)
    (key : ∀ σ, nuS' (res l (Set.range S') (labelledPlaces S' P') (deC hk hL l (setC_labelledPlaces hSc hPc) σ)) =
      q * nuS (res l (Set.range S) (labelledPlaces S P) σ) * q⁻¹)
    (x : towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) :
    (if h : frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m) ≤
        (nuS'.comp (res l (Set.range S') (labelledPlaces S' P'))).ker
      then QuotientGroup.lift _ _ h else 1) (eQ l m j hk hL hSc hPc x) =
    q * (if h : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) ≤
        (nuS.comp (res l (Set.range S) (labelledPlaces S P))).ker
      then QuotientGroup.lift _ _ h else 1) x * q⁻¹ := by
  have hN := frattiniSeries_map_of_homeomorphic_equiv _ (continuous_towerConjugation hk hL l (setC_labelledPlaces hSc hPc))
    (continuous_towerConjugation_symm hk hL l (setC_labelledPlaces hSc hPc)) l (max j m)
  have hker : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) ≤
        (nuS.comp (res l (Set.range S) (labelledPlaces S P))).ker ↔
      frattiniSeries₂ (towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P')) l (max j m) ≤
        (nuS'.comp (res l (Set.range S') (labelledPlaces S' P'))).ker := by
    constructor
    · intro h σ' hσ'
      rw [← hN] at hσ'
      obtain ⟨σ, hσ, rfl⟩ := hσ'
      have h2 := h hσ
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at h2 ⊢
      change nuS' (res l (Set.range S') (labelledPlaces S' P') (deC hk hL l (setC_labelledPlaces hSc hPc) σ)) = 1
      rw [key, h2]; group
    · intro h σ hσ
      have h2 := h (hN ▸ Subgroup.mem_map_of_mem _ hσ)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at h2 ⊢
      change nuS' (res l (Set.range S') (labelledPlaces S' P') (deC hk hL l (setC_labelledPlaces hSc hPc) σ)) = 1 at h2
      rwa [key, conj_eq_one_iff] at h2
  induction x using QuotientGroup.induction_on with
  | H σ =>
    by_cases h : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) ≤
        (nuS.comp (res l (Set.range S) (labelledPlaces S P))).ker
    · rw [dif_pos h, dif_pos (hker.1 h)]
      erw [eQ_mk]
      rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
      exact key σ
    · rw [dif_neg h, dif_neg (fun h' => h (hker.2 h'))]
      simp

theorem q_key {Q : Type} [Group Q] (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q)
    (nuS' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Q) (q : Q)
    (hq : ∀ (g : towerGaloisGroup₂ k L A l (Set.range S)) (g' : towerGaloisGroup₂ k' L' A' l (Set.range S')),
      (∀ (y : twT k L A l (Set.range S)) (y' : twT k' L' A' l (Set.range S')),
        (y' : A') = th (y : A) → ((g' y' : twT _ _ _ _ _) : A') = th ((g y : twT _ _ _ _ _) : A)) →
      nuS' g' = q * nuS g * q⁻¹) (σ : towerGaloisGroup₂ k L A l (labelledPlaces S P)) :
    nuS' (res l (Set.range S') (labelledPlaces S' P') (deC hk hL l (setC_labelledPlaces hSc hPc) σ)) =
      q * nuS (res l (Set.range S) (labelledPlaces S P) σ) * q⁻¹ := by
  have h0 := placeSetsCorrespond_range (thL := thL) (S := S) (S' := S') hSc
  have h1 := setC_labelledPlaces (thL := thL) (S := S) (S' := S') (P := P) (P' := P') hSc hPc
  by_cases hex : ∃ f : towerGaloisGroup₂ k L A l (labelledPlaces S P) →* towerGaloisGroup₂ k L A l (Set.range S), ∀ si, IsRes l si (f si)
  · exact hq _ _ (fun y y' hy => res_match hk hL l h0 h1 Set.subset_union_left
      Set.subset_union_left hex σ y y' hy)
  · have hex' : ¬ ∃ f : towerGaloisGroup₂ k' L' A' l (labelledPlaces S' P') →* towerGaloisGroup₂ k' L' A' l (Set.range S'),
        ∀ si, IsRes l si (f si) := fun h =>
      hex (resEx_of (compat_symm hk) (compat_symm hL) l (placeSetsCorrespond_symm h0) (placeSetsCorrespond_symm h1) h)
    rw [res_neg l hex, res_neg l hex']
    simp

end

end LabelSetTransport
end G
end PadicSections
