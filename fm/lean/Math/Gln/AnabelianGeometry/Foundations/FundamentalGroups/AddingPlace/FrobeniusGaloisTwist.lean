import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.CuspsPreserved

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem inertia_subgroup_insert_of_twStab_eq (hTr : TowerTransitiveOnPlaces) (hB : twBase k L A l) {S : Set (HPlace k L)}
    {x : HPlace k L} (W : towerPlace k L A l (insert x S)) (hW : W.1.comap (algebraMap L _) = x.1)
    {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S))
    (hWc1 : ∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1)
    (hWc2 : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1)
    (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
    (hstW : twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure)
    (hstc : ∀ i, twStab (Wc i) =
      (Subgroup.zpowers (e (D.c (Fin.cast hr.symm i)))).topologicalClosure)
    (I : Subgroup (towerGaloisGroup₂ k L A l (insert x S))) :
    I ∈ towerInertiaGroupsOverSet l (insert x S) ↔ ∃ (o : Option (Fin D.r)) (h : towerGaloisGroup₂ k L A l (insert x S)),
      I = ((generatorClosedSubgroup D o).map e.toMulEquiv.toMonoidHom).map (MulAut.conj h).toMonoidHom := by
  have hZW : (generatorClosedSubgroup D none).map e.toMulEquiv.toMonoidHom = twStab W := by
    rw [hstW]; exact generatorClosedSubgroup_map D e none
  have hZc : ∀ j : Fin D.r, (generatorClosedSubgroup D (some j)).map e.toMulEquiv.toMonoidHom =
      twStab (Wc (Fin.cast hr j)) := fun j => by
    rw [hstc]; exact generatorClosedSubgroup_map D e (some j)
  constructor
  · rintro ⟨W'', hov, rfl⟩
    rcases (over_insert W''.1).1 hov with h | ⟨V, hV, hV'⟩
    · obtain ⟨g, hg⟩ := hTr k L A l _ hB W W'' (hW.trans h.symm)
      refine ⟨none, g, ?_⟩
      rw [towerPlaceTranslate_of_trans W W'' g hg, towerPlaceTranslate_stab, hZW]
    · obtain ⟨i, hi, -⟩ := hWc2 V hV
      obtain ⟨g, hg⟩ := hTr k L A l _ hB (Wc i) W'' (hi.trans hV'.symm)
      refine ⟨some (Fin.cast hr.symm i), g, ?_⟩
      rw [towerPlaceTranslate_of_trans (Wc i) W'' g hg, towerPlaceTranslate_stab, hZc]
      rfl
  · rintro ⟨o, h, rfl⟩
    rcases o with _ | j
    · refine ⟨towerPlaceTranslate h W, (over_insert _).2 (Or.inl ?_), ?_⟩
      · rw [towerPlaceTranslate_below]; exact hW
      · rw [towerPlaceTranslate_stab, hZW]
    · obtain ⟨V, hV, hV'⟩ := hWc1 (Fin.cast hr j)
      refine ⟨towerPlaceTranslate h (Wc (Fin.cast hr j)), (over_insert _).2
        (Or.inr ⟨V, hV, ?_⟩), ?_⟩
      · rw [towerPlaceTranslate_below]; exact hV'
      · rw [towerPlaceTranslate_stab, hZc]

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem inertia_twist_of_twStab_eq (hTr : TowerTransitiveOnPlaces) (hB : twBase k L A l) (hB' : twBase k' L' A' l)
    {S : Set (HPlace k L)} {x : HPlace k L} {S' : Set (HPlace k' L')} {x' : HPlace k' L'}
    (W : towerPlace k L A l (insert x S)) (hW : W.1.comap (algebraMap L _) = x.1)
    {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S))
    (hWc1 : ∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1)
    (hWc2 : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1)
    (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
    (hstW : twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure)
    (hstc : ∀ i, twStab (Wc i) =
      (Subgroup.zpowers (e (D.c (Fin.cast hr.symm i)))).topologicalClosure)
    (W' : towerPlace k' L' A' l (insert x' S')) (hW' : W'.1.comap (algebraMap L' _) = x'.1)
    {r' : ℕ} (Wc' : Fin r' → towerPlace k' L' A' l (insert x' S'))
    (hWc1' : ∀ i, ∃ V ∈ S', (Wc' i).1.comap (algebraMap L' _) = V.1)
    (hWc2' : ∀ V ∈ S', ∃! i, (Wc' i).1.comap (algebraMap L' _) = V.1)
    (D' : SdDatum l) (e' : D'.E ≃ₜ* towerGaloisGroup₂ k' L' A' l (insert x' S')) (hr' : D'.r = r')
    (hstW' : twStab W' = (Subgroup.zpowers (e' D'.de)).topologicalClosure)
    (hstc' : ∀ i, twStab (Wc' i) =
      (Subgroup.zpowers (e' (D'.c (Fin.cast hr'.symm i)))).topologicalClosure)
    (alp : D.E ≃ₜ* D'.E) (eC : Fin D.r ≃ Fin D'.r)
    (hde : ∃ w : D'.E, (generatorClosedSubgroup D none).map alp.toMulEquiv.toMonoidHom =
      (generatorClosedSubgroup D' none).map (MulAut.conj w).toMonoidHom)
    (hc : ∀ i : Fin D.r, ∃ w : D'.E, (generatorClosedSubgroup D (some i)).map alp.toMulEquiv.toMonoidHom =
      (generatorClosedSubgroup D' (some (eC i))).map (MulAut.conj w).toMonoidHom)
    (I : Subgroup (towerGaloisGroup₂ k L A l (insert x S))) :
    I ∈ towerInertiaGroupsOverSet l (insert x S) ↔
      I.map (e.symm.trans (alp.trans e')).toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l (insert x' S') := by
  set alpp := e.symm.trans (alp.trans e') with halpp
  let ε : Option (Fin D.r) ≃ Option (Fin D'.r) := Equiv.optionCongr eC
  have hZ : ∀ o, ∃ w : D'.E, (generatorClosedSubgroup D o).map alp.toMulEquiv.toMonoidHom =
      (generatorClosedSubgroup D' (ε o)).map (MulAut.conj w).toMonoidHom := by
    rintro (_ | i)
    · exact hde
    · exact hc i
  choose w hw using hZ
  have hE : ∀ (o : Option (Fin D.r)) (c : towerGaloisGroup₂ k L A l (insert x S)),
      (((generatorClosedSubgroup D o).map e.toMulEquiv.toMonoidHom).map (MulAut.conj c).toMonoidHom).map
        alpp.toMulEquiv.toMonoidHom =
      ((generatorClosedSubgroup D' (ε o)).map e'.toMulEquiv.toMonoidHom).map
        (MulAut.conj (alpp c * e' (w o))).toMonoidHom := by
    intro o c
    rw [map_conj_equiv alpp.toMulEquiv, halpp, map_trans3, subgroup_map_map_symm_continuousMulEquiv,
      hw, map_conj_equiv e'.toMulEquiv, conj_map_map]
    rfl
  rw [inertia_subgroup_insert_of_twStab_eq hTr hB W hW Wc hWc1 hWc2 D e hr hstW hstc,
    inertia_subgroup_insert_of_twStab_eq hTr hB' W' hW' Wc' hWc1' hWc2' D' e' hr' hstW' hstc']
  constructor
  · rintro ⟨o, c, rfl⟩
    exact ⟨ε o, _, hE o c⟩
  · rintro ⟨o', h', hI⟩
    obtain ⟨o, rfl⟩ := ε.surjective o'
    refine ⟨o, alpp.symm (h' * (e' (w o))⁻¹), ?_⟩
    apply Subgroup.map_injective (f := alpp.toMulEquiv.toMonoidHom) alpp.toMulEquiv.injective
    rw [hI, hE]
    congr 2
    rw [ContinuousMulEquiv.apply_symm_apply]; group

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem twFrob_iterate_algebraMap {S : Set (HPlace k L)} {Q : ℕ} {φ : twT k L A l S ≃+* twT k L A l S}
    (hφ : twFrob Q φ) (m : ℕ) (y : L) : ∃ y' : L, (⇑φ)^[m] (algebraMap L _ y) = algebraMap L _ y' := by
  induction m with
  | zero => exact ⟨y, rfl⟩
  | succ m ih =>
    obtain ⟨y', hy'⟩ := ih
    obtain ⟨y'', hy''⟩ := hφ.2.1 y'
    exact ⟨y'', by rw [Function.iterate_succ_apply', hy', hy'']⟩

theorem twFrob_trans_galois {S : Set (HPlace k L)} {Q : ℕ} {φ : twT k L A l S ≃+* twT k L A l S}
    (hφ : twFrob Q φ) (g : towerGaloisGroup₂ k L A l S) : twFrob Q (φ.trans g.toRingEquiv) := by
  have hit : ∀ (m : ℕ) (y : L), (⇑(φ.trans g.toRingEquiv))^[m] (algebraMap L _ y) =
      (⇑φ)^[m] (algebraMap L _ y) := by
    intro m y
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      obtain ⟨y', hy'⟩ := twFrob_iterate_algebraMap hφ (m + 1) y
      rw [Function.iterate_succ_apply'] at hy'
      show g (φ _) = _
      rw [hy']; exact g.commutes y'
  have hb : ∀ W : ValuationSubring (twT k L A l S),
      (W.comap g.toRingEquiv.toRingHom).comap (algebraMap L _) = W.comap (algebraMap L _) := by
    intro W; ext y
    show g (algebraMap L _ y) ∈ W ↔ _
    rw [g.commutes]; rfl
  refine ⟨hφ.1, fun y => ?_, fun y => ?_, fun c => ?_, fun y => ?_, fun W => ?_⟩
  · obtain ⟨y', hy'⟩ := hφ.2.1 y
    exact ⟨y', by show g (φ _) = _; rw [hy']; exact g.commutes y'⟩
  · obtain ⟨y', hy'⟩ := hφ.2.2.1 y
    refine ⟨y', ?_⟩
    show φ.symm (g.symm _) = _
    rw [g.symm.commutes]; exact hy'
  · show g (φ _) = _
    rw [hφ.2.2.2.1 c, map_pow, g.commutes]
  · have := hφ.2.2.2.2.1 y
    simp only [hit]; exact this
  · have h2 : W.comap (φ.trans g.toRingEquiv).toRingHom =
        (W.comap g.toRingEquiv.toRingHom).comap φ.toRingHom := rfl
    rw [h2, ← hφ.2.2.2.2.2]
    unfold twOverSet; rw [hb]

end

end G
end PadicSections

end
