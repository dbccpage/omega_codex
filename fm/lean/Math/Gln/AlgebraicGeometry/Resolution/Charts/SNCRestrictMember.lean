import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.CoordSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private def shiftIdx (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem shiftIdx_ne (j i : ℕ) : shiftIdx j i ≠ j := by
  unfold shiftIdx
  split_ifs with h <;> omega

private theorem shiftIdx_inj (j i i' : ℕ) (h : shiftIdx j i = shiftIdx j i') : i = i' := by
  unfold shiftIdx at h
  split_ifs at h <;> omega

private theorem getElem_eraseIdx_shiftIdx {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : shiftIdx j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[shiftIdx j i]'hs := by
  unfold shiftIdx at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def complInv (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (exists_complEmb m S hs))

private theorem mem_of_complInv_eq_none (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : complInv m S s = none) : s ∈ S := by
  by_contra hs
  unfold complInv at h
  rw [dif_neg hs] at h
  simp at h

private theorem complEmb_of_complInv_eq_some (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : complInv m S s = some u) : complEmb m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold complInv at h
    rw [dif_pos hs] at h
    simp at h
  · unfold complInv at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (exists_complEmb m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (exists_complEmb m S hs)

private def transportIdx {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (shiftIdx j i)).bind (complInv m S)

private theorem transportIdx_some {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : transportIdx S j a i = some u) : a (shiftIdx j i) = some (complEmb m S u) := by
  rcases hs : a (shiftIdx j i) with _ | s
  · exfalso
    unfold transportIdx at h
    rw [hs] at h
    simp at h
  · have h' : complInv m S s = some u := by
      unfold transportIdx at h
      rw [hs] at h
      exact h
    rw [complEmb_of_complInv_eq_some m S s u h']

private theorem transportIdx_none {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : transportIdx S j a i = none) :
    a (shiftIdx j i) = none ∨ ∃ s, a (shiftIdx j i) = some s ∧ s ∈ S := by
  rcases hs : a (shiftIdx j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : complInv m S s = none := by
      unfold transportIdx at h
      rw [hs] at h
      exact h
    exact mem_of_complInv_eq_none m S s h'

theorem charts_lemma7 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleChart q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → restrictIdeal L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → restrictIdeal L[i] U = c.coordIdeal {t})) :
    CoordinatesDef2 q L := by
  refine (coordinates_lemma28 q L).mpr ⟨?_, fun x => coordinates_lemma21 (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine isSmoothDivisor_of_chartAt _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem exists_chart_comap_subschemeι_eraseIdx {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : EtaleChart ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          restrictIdeal (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          restrictIdeal (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.coordIdeal {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (coordinates_lemma28 p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).exists_chart
  obtain ⟨V, hVB, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := hVB
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.notMem_support_of_comap_ι_eq_top _ ?_ hxU
    rw [← restrictIdeal_eq]
    exact h2 j hj haj
  · have hzmem : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have h2V : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrictIdeal (E[i]'hi) V = ⊤ :=
      fun i hi hn => restrictIdeal_eq_top_of_le _ hVU (h2 i hi hn)
    have h3V : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        restrictIdeal (E[i]'hi) V = (c.restrict hVU).coordIdeal {s} :=
      fun i hi s hsm => restrictIdeal_coordIdeal_of_le hVU c (E[i]'hi) {s} (h3 i hi s hsm)
    have hZV : restrictIdeal (E[j]'hj) V = (c.restrict hVU).coordIdeal {t} := h3V j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        shiftIdx j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold shiftIdx
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[shiftIdx j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[shiftIdx j i]'(hlen i hi) :=
        getElem_eraseIdx_shiftIdx E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, hzmem, m - ({t} : Finset (Fin m)).card,
      (c.restrict hVU).restrictToSubscheme hV (E[j]'hj) {t} hZV,
      transportIdx {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact shiftIdx_inj j i i'
        (h1 (shiftIdx j i) (hlen i hi) (shiftIdx j i') (hlen i' hi')
          (complEmb m {t} u) (transportIdx_some {t} j a i u hu)
          (transportIdx_some {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases transportIdx_none {t} j a i hn with hnone | ⟨s, hsome, hsmem⟩
      · exact restrictIdeal_comap_subschemeι_eq_top (E[j]'hj) V _
          (h2V (shiftIdx j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (shiftIdx j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp hsmem]
        exact shiftIdx_ne j i (h1 (shiftIdx j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.restrict hVU).restrictToSubscheme_coordIdeal_singleton hV (E[j]'hj) {t} hZV u
        (E[shiftIdx j i]'(hlen i hi))
        (h3V (shiftIdx j i) (hlen i hi) (complEmb m {t} u)
          (transportIdx_some {t} j a i u hu))

theorem charts_lemma5 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (j : ℕ) (hj : j < E.length) :
    CoordinatesDef2 ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  charts_lemma7 ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (exists_chart_comap_subschemeι_eraseIdx p E hE j hj)

theorem charts_lemma10 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (n : ℕ) : CoordinatesDef2 p (E.take n) := by
  obtain ⟨hsm, hpos⟩ := (coordinates_lemma28 p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (coordinates_lemma28 p (E.take n)).mpr
    ⟨fun D hD => hsm D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).exists_chart
  refine coordinates_lemma21 ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai hai'
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai hai'
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem charts_lemma6 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    CoordinatesDef2 (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact charts_lemma5 p E hE j hj

theorem charts_lemma11 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    CoordinatesDef2 ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  charts_lemma10 _ _ (charts_lemma5 p E hE j hj) n

end Hironaka

end
