import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem mem_inertiaGroupsOver_iff_exists_conj {S : Set (HPlace k L)} (hTr : TowerTransitiveOnPlaces) (hB : twBase k L A l)
    {r : ℕ} (U : Fin r → towerPlace k L A l S)
    (hU1 : ∀ i, ∃ V ∈ S, (U i).1.comap (algebraMap L _) = V.1)
    (hU2 : ∀ V ∈ S, ∃! i, (U i).1.comap (algebraMap L _) = V.1) (I : Subgroup (towerGaloisGroup₂ k L A l S)) :
    I ∈ towerInertiaGroupsOverSet l S ↔ ∃ (i : Fin r) (h : towerGaloisGroup₂ k L A l S),
      I = (twStab (U i)).map (MulAut.conj h).toMonoidHom := by
  constructor
  · rintro ⟨W, ⟨V, hV, hWV⟩, rfl⟩
    obtain ⟨i, hi, -⟩ := hU2 V hV
    obtain ⟨g, hg⟩ := hTr k L A l S hB (U i) W (hi.trans hWV.symm)
    refine ⟨i, g, ?_⟩
    rw [towerPlaceTranslate_of_trans (U i) W g hg, towerPlaceTranslate_stab]
  · rintro ⟨i, h, rfl⟩
    obtain ⟨V, hV, hUV⟩ := hU1 i
    refine ⟨towerPlaceTranslate h (U i), ⟨V, hV, ?_⟩, (towerPlaceTranslate_stab h (U i)).symm⟩
    rw [towerPlaceTranslate_below]; exact hUV

theorem eq_of_map_conj_twStab_eq {S : Set (HPlace k L)} (hSep : InertiaGroupsSeparated) (hT : twTowHyp k L A l S)
    {r : ℕ} (U : Fin r → towerPlace k L A l S)
    (hU1 : ∀ i, ∃ V ∈ S, (U i).1.comap (algebraMap L _) = V.1)
    (hU2 : ∀ V ∈ S, ∃! i, (U i).1.comap (algebraMap L _) = V.1) (i i' : Fin r)
    (h : towerGaloisGroup₂ k L A l S) (he : (twStab (U i)).map (MulAut.conj h).toMonoidHom = twStab (U i')) :
    i = i' := by
  rw [← towerPlaceTranslate_stab] at he
  obtain ⟨hne, hdis⟩ := hSep k L A l S hT
  obtain ⟨V, hV, hUV⟩ := hU1 i
  obtain ⟨V', hV', hUV'⟩ := hU1 i'
  have hov : twOverSet k L S _ (towerPlaceTranslate h (U i)).1 := ⟨V, hV, by rw [towerPlaceTranslate_below]; exact hUV⟩
  have heq : towerPlaceTranslate h (U i) = U i' := by
    by_contra hc
    have := hdis _ _ hov ⟨V', hV', hUV'⟩ hc
    rw [he, inf_idem] at this
    exact hne _ ⟨V', hV', hUV'⟩ this
  have hb : (U i).1.comap (algebraMap L _) = (U i').1.comap (algebraMap L _) := by
    rw [← towerPlaceTranslate_below h (U i), heq]
  obtain ⟨j, -, hj⟩ := hU2 V hV
  exact (hj i hUV).trans (hj i' (hb.symm.trans hUV)).symm

end

section
variable {G G' : Type} [Group G] [Group G']

theorem conj_map_map (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext x; simp [mul_assoc]

theorem map_conj_one (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  ext x; simp

theorem map_conj_equiv (f : G ≃* G') (H : Subgroup G) (a : G) :
    (H.map (MulAut.conj a).toMonoidHom).map f.toMonoidHom =
      (H.map f.toMonoidHom).map (MulAut.conj (f a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem cusp_map_of_enumerations (hTr : TowerTransitiveOnPlaces) (hSep : InertiaGroupsSeparated) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hT : twTowHyp k L A l S) (hT' : twTowHyp k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k' L' A' l S')
    (hI : ∀ I : Subgroup (towerGaloisGroup₂ k L A l S), I ∈ towerInertiaGroupsOverSet l S ↔ I.map al.toMonoidHom ∈ towerInertiaGroupsOverSet l S')
    {r r' : ℕ} (U : Fin r → towerPlace k L A l S)
    (hU1 : ∀ i, ∃ V ∈ S, (U i).1.comap (algebraMap L _) = V.1)
    (hU2 : ∀ V ∈ S, ∃! i, (U i).1.comap (algebraMap L _) = V.1)
    (U' : Fin r' → towerPlace k' L' A' l S')
    (hU1' : ∀ i, ∃ V ∈ S', (U' i).1.comap (algebraMap L' _) = V.1)
    (hU2' : ∀ V ∈ S', ∃! i, (U' i).1.comap (algebraMap L' _) = V.1) :
    ∃ f : Fin r → Fin r', Function.Injective f ∧ ∀ i, ∃ h : towerGaloisGroup₂ k' L' A' l S',
      (twStab (U i)).map al.toMonoidHom = (twStab (U' (f i))).map (MulAut.conj h).toMonoidHom := by
  have hmem : ∀ i, (twStab (U i)).map al.toMonoidHom ∈ towerInertiaGroupsOverSet l S' := fun i =>
    (hI _).1 ((mem_inertiaGroupsOver_iff_exists_conj hTr (twTowHyp_twBase hT) U hU1 hU2 _).2
      ⟨i, 1, (map_conj_one _).symm⟩)
  choose f h hf using fun i =>
    (mem_inertiaGroupsOver_iff_exists_conj hTr (twTowHyp_twBase hT') U' hU1' hU2' _).1 (hmem i)
  refine ⟨f, fun i i' hii => ?_, fun i => ⟨h i, hf i⟩⟩
  have e1 : (twStab (U i')).map al.toMonoidHom =
      ((twStab (U i)).map al.toMonoidHom).map (MulAut.conj (h i' * (h i)⁻¹)).toMonoidHom := by
    rw [hf i', hf i, conj_map_map, hii]; congr 2; group
  rw [← al.apply_symm_apply (h i' * (h i)⁻¹), ← map_conj_equiv] at e1
  have e2 := Subgroup.map_injective al.injective e1
  exact eq_of_map_conj_twStab_eq hSep hT U hU1 hU2 i i' _ e2.symm

end

end G
end PadicSections

end
