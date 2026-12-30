import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def nonUnitPart (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem nonUnitPart_nil : nonUnitPart ([] : List X.IdealSheafData) = [] := rfl

private theorem nonUnitPart_cons_ne (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : nonUnitPart (D :: T) = D :: nonUnitPart T := by
  simp [nonUnitPart, h]

private theorem nonUnitPart_cons_top (T : List X.IdealSheafData) :
    nonUnitPart ((⊤ : X.IdealSheafData) :: T) = nonUnitPart T := by
  simp [nonUnitPart]

private theorem mem_of_mem_nonUnitPart {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ nonUnitPart E) : D ∈ E := by
  simp only [nonUnitPart, List.mem_filter] at h
  exact h.1

private theorem mem_nonUnitPart {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ nonUnitPart E := by
  simp only [nonUnitPart, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def unshiftIndex (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def shiftIndex (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem exists_indexMap_of_nonUnitPart_eq (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → nonUnitPart E' = nonUnitPart E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen hfilt
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [nonUnitPart_cons_top] at hfilt
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' hfilt
        refine ⟨unshiftIndex g₀, ?_, ?_⟩
        · intro i hi hne
          cases i with
          | zero => simp at hne
          | succ i =>
            simp only [List.getElem?_cons_succ] at hne
            simp only [List.length_cons] at hi
            simp only [unshiftIndex, List.getElem?_cons_succ]
            exact h1 i (by omega) hne
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : unshiftIndex g₀ (i + 1) = g₀ i := rfl
              have e2 : unshiftIndex g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [nonUnitPart_cons_ne D T' hD] at hfilt
        cases E with
        | nil =>
          rw [nonUnitPart_nil] at hfilt
          exact absurd hfilt (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [nonUnitPart_cons_top] at hfilt
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have hfilt' : nonUnitPart (D :: T') = nonUnitPart T := by
              rw [nonUnitPart_cons_ne D T' hD]
              exact hfilt
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' hfilt'
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi hne
              obtain ⟨ha, hb⟩ := h1 i hi hne
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have hgij' : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [nonUnitPart_cons_ne C T hC] at hfilt
            simp only [List.cons.injEq] at hfilt
            obtain ⟨hDC, hTT⟩ := hfilt
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' hTT
            refine ⟨shiftIndex g₀, ?_, ?_⟩
            · intro i hi hne
              cases i with
              | zero =>
                simp only [shiftIndex]
                refine ⟨by simp, ?_⟩
                simp [hDC]
              | succ i =>
                simp only [List.getElem?_cons_succ] at hne
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) hne
                simp only [shiftIndex, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : shiftIndex g₀ 0 = 0 := rfl
                  have e2 : shiftIndex g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : shiftIndex g₀ 0 = 0 := rfl
                  have e2 : shiftIndex g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : shiftIndex g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : shiftIndex g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def transportAssignment {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem transportAssignment_of_eq_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    transportAssignment E' a g i = none := by
  simp [transportAssignment, h]

private theorem transportAssignment_of_ne_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    transportAssignment E' a g i = a (g i) := by
  simp [transportAssignment, h]

private theorem transportAssignment_spec {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleChart p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrictIdeal E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrictIdeal E[i] U = c.coordIdeal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        transportAssignment E' a g i = some t → transportAssignment E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), transportAssignment E' a g i = none →
        restrictIdeal E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), transportAssignment E' a g i = some t →
        restrictIdeal E'[i] U = c.coordIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti htj
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [transportAssignment_of_eq_top E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [transportAssignment_of_eq_top E' a g j hc] at htj
      simp at htj
    rw [transportAssignment_of_ne_top E' a g i hni] at hti
    rw [transportAssignment_of_ne_top E' a g j hnj] at htj
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨hgj, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) hgj t hti htj)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [transportAssignment_of_ne_top E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [transportAssignment_of_eq_top E' a g i hc] at hti
      simp at hti
    rw [transportAssignment_of_ne_top E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem isSmoothDivisor_top (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    IsSmoothDivisor p (⊤ : X.IdealSheafData) := by
  refine isSmoothDivisor_of_chartAt (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_etaleChart p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem coordinates_lemma22 (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : nonUnitPart E = nonUnitPart E') (x : X)
    (hE : CoordinatesDef3 p E x) : CoordinatesDef3 p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.exists_chart
  obtain ⟨g, hg1, hg2⟩ :=
    exists_indexMap_of_nonUnitPart_eq (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨k1, k2, k3⟩ := transportAssignment_spec c E E' a g hg1 hg2 hinj hnone hsome
  exact coordinates_lemma21 ⟨U, hxU, m, c, transportAssignment E' a g, k1, k2, k3⟩

theorem coordinates_lemma30 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : nonUnitPart E = nonUnitPart E') (hE : CoordinatesDef2 p E) :
    CoordinatesDef2 p E' := by
  rw [coordinates_lemma28] at hE ⊢
  obtain ⟨hsm, hpos⟩ := hE
  refine ⟨?_, fun x => coordinates_lemma22 p E E' h x (hpos x)⟩
  intro D hD
  by_cases hDt : D = ⊤
  · rw [hDt]
    exact isSmoothDivisor_top p
  · have h1 : D ∈ nonUnitPart E' := mem_nonUnitPart hD hDt
    rw [← h] at h1
    exact hsm D (mem_of_mem_nonUnitPart h1)

theorem coordinates_lemma15 (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : nonUnitPart E = nonUnitPart E') (hE : CoordinatesDef1 p Z E) :
    CoordinatesDef1 p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    exists_indexMap_of_nonUnitPart_eq (E.length + E'.length) E E' le_rfl h.symm
  refine coordinates_lemma14 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZ⟩ := hE.exists_chart hx
  obtain ⟨k1, k2, k3⟩ := transportAssignment_spec c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, transportAssignment E' a g, S, k1, k2, k3, hZ⟩

end Hironaka
