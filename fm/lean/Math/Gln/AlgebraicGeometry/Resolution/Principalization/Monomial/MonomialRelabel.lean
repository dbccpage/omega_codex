import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenter
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLex
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace MonomialStep

structure Relabelling {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  toFirst : Fin size → Fin L.length
  toSecond : Fin size → Fin L'.length
  strictMono_toFirst : StrictMono toFirst
  strictMono_toSecond : StrictMono toSecond
  get_eq : ∀ a : Fin size, L.get (toFirst a) = L'.get (toSecond a)
  exists_toFirst : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, toFirst a = i
  exists_toSecond : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, toSecond a = i

namespace Relabelling

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L') :
    Relabelling L' L where
  size := h.size
  toFirst := h.toSecond
  toSecond := h.toFirst
  strictMono_toFirst := h.strictMono_toSecond
  strictMono_toSecond := h.strictMono_toFirst
  get_eq := fun a => (h.get_eq a).symm
  exists_toFirst := h.exists_toSecond
  exists_toSecond := h.exists_toFirst

def pullback {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.toFirst a ∈ J) Finset.univ

def transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.toSecond (h.pullback J)

theorem mem_pullback {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.pullback J ↔ h.toFirst a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem mem_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.transport J ↔ ∃ a : Fin h.size, h.toSecond a = i ∧ h.toFirst a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.mem_pullback J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.mem_pullback J a).2 haJ, hai⟩

theorem symm_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : Relabelling L L') :
    h.symm.symm = h := rfl

end Relabelling

private def relabelRefl {Y : Scheme.{u}} (L : List Y.IdealSheafData) : Relabelling L L where
  size := L.length
  toFirst := id
  toSecond := id
  strictMono_toFirst := strictMono_id
  strictMono_toSecond := strictMono_id
  get_eq := fun _ => rfl
  exists_toFirst := fun i _ => ⟨i, rfl⟩
  exists_toSecond := fun i _ => ⟨i, rfl⟩

private def relabelTopLeft {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') : Relabelling ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  toFirst := fun a => (rel.toFirst a).succ
  toSecond := rel.toSecond
  strictMono_toFirst := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.strictMono_toFirst hab)
  strictMono_toSecond := rel.strictMono_toSecond
  get_eq := fun a => rel.get_eq a
  exists_toFirst := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.exists_toFirst j hj
      exact ⟨a, by rw [ha]⟩
  exists_toSecond := rel.exists_toSecond

private def relabelTopRight {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') : Relabelling L ((⊤ : Y.IdealSheafData) :: L') :=
  (relabelTopLeft rel.symm).symm

private def relabelCons {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : Relabelling L L') : Relabelling (D :: L) (D :: L') where
  size := rel.size + 1
  toFirst := Fin.cases 0 (fun b => (rel.toFirst b).succ)
  toSecond := Fin.cases 0 (fun b => (rel.toSecond b).succ)
  strictMono_toFirst := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strictMono_toFirst (Fin.succ_lt_succ_iff.1 hab))
  strictMono_toSecond := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strictMono_toSecond (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  exists_toFirst := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.exists_toFirst j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  exists_toSecond := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.exists_toSecond j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem nonempty_relabelling_of_length_add_le {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      MarkedTriple.nontrivialPart L = MarkedTriple.nontrivialPart L' →
      Nonempty (Relabelling L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨relabelRefl []⟩
  | succ n ih =>
      intro L L' hlen hfil
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨relabelRefl []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have hfil' : MarkedTriple.nontrivialPart ([] : List Y.IdealSheafData)
                    = MarkedTriple.nontrivialPart t' := by
                  simpa [MarkedTriple.nontrivialPart] using hfil
                obtain ⟨r⟩ := ih [] t' hlen' hfil'
                exact ⟨relabelTopRight r⟩
              · exfalso
                simp [MarkedTriple.nontrivialPart, hD'] at hfil
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have hfil' : MarkedTriple.nontrivialPart t = MarkedTriple.nontrivialPart L' := by
              simpa [MarkedTriple.nontrivialPart] using hfil
            obtain ⟨r⟩ := ih t L' hlen' hfil'
            exact ⟨relabelTopLeft r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [MarkedTriple.nontrivialPart, hD] at hfil
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have hfil' : MarkedTriple.nontrivialPart (D :: t)
                      = MarkedTriple.nontrivialPart t' := by
                    simpa [MarkedTriple.nontrivialPart, hD] using hfil
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' hfil'
                  exact ⟨relabelTopRight r⟩
                · have hcons : D = D' ∧ MarkedTriple.nontrivialPart t
                      = MarkedTriple.nontrivialPart t' := by
                    simpa [MarkedTriple.nontrivialPart, hD, hD'] using hfil
                  obtain ⟨rfl, hfil'⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' hfil'
                  exact ⟨relabelCons _ r⟩

theorem nonempty_relabelling {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') : Nonempty (Relabelling L L') := by
  rw [MarkedTriple.boundaryEquiv_iff] at h
  exact nonempty_relabelling_of_length_add_le (L.length + L'.length) L L' le_rfl h

theorem boundaryEquiv_refl {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    MarkedTriple.BoundaryEquiv L L :=
  MarkedTriple.BoundaryEquiv.refl L

theorem boundaryEquiv_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') : MarkedTriple.BoundaryEquiv L' L :=
  h.symm

theorem boundaryEquiv_trans {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv L L') (h' : MarkedTriple.BoundaryEquiv L' L'') :
    MarkedTriple.BoundaryEquiv L L'' :=
  h.trans h'

theorem boundaryEquiv_append {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : MarkedTriple.BoundaryEquiv L₁ L₁') (h₂ : MarkedTriple.BoundaryEquiv L₂ L₂') :
    MarkedTriple.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.append h₂

private theorem support_top_eq_empty {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem interIdeal_eq_top {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    interIdeal L J = ⊤ := by
  rw [interIdeal_eq]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem components_good {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ components L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : interIdeal L J = ⊤ := interIdeal_eq_top L J hj hg
  have h2 : C ⊆ (↑(interIdeal L J).support : Set ↥Y) := by
    simp only [components, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, support_top_eq_empty] at h2
  exact (irreducible_of_mem_components hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem components_congr {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (hEq : interIdeal L J = interIdeal L' J') : components L J = components L' J' := by
  unfold components
  rw [hEq]

private theorem interIdeal_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (J : Finset (Fin L.length)) (hgood : ∀ j ∈ J, L.get j ≠ ⊤) :
    interIdeal L J = interIdeal L' (rel.transport J) := by
  rw [interIdeal_eq, interIdeal_eq]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.exists_toFirst j (hgood j hj)
    have hmem : rel.toSecond a ∈ rel.transport J :=
      (rel.mem_transport J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.toSecond a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.transport J) => L'.get i)
      (rel.toSecond a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.mem_transport J i).1 hi
    have h1 : L'.get i = L.get (rel.toFirst a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.toFirst a) haJ

private theorem image_pullback {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (J : Finset (Fin L.length)) (hgood : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.toFirst (rel.pullback J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.mem_pullback J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.exists_toFirst j (hgood j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.mem_pullback J a).2 (by rw [ha]; exact hj)

private theorem card_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (J : Finset (Fin L.length)) (hgood : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.transport J).card = J.card := by
  have h1 : (rel.transport J).card = (rel.pullback J).card :=
    Finset.card_image_of_injective _ rel.strictMono_toSecond.injective
  have h2 : (Finset.image rel.toFirst (rel.pullback J)).card = (rel.pullback J).card :=
    Finset.card_image_of_injective _ rel.strictMono_toFirst.injective
  rw [image_pullback rel J hgood] at h2
  rw [h1, ← h2]

private theorem candidate_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : IsCandidate I m L r J C) : IsCandidate I m L' r (rel.transport J) C := by
  unfold IsCandidate at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have hgood : ∀ j ∈ J, L.get j ≠ ⊤ := components_good hC
  refine ⟨?_, ?_, horder⟩
  · rw [card_transport rel J hgood]
    exact hcard
  · rw [← components_congr J (rel.transport J) (interIdeal_transport rel J hgood)]
    exact hC

private theorem minLevel_eq_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) :
    minLevel I m L = minLevel I m L' := by
  have hsets : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsCandidate I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        IsCandidate I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.transport J, C, candidate_transport rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.transport J, C, candidate_transport rel.symm hc⟩
  unfold minLevel
  exact congrArg sInf hsets

private theorem iSup_candidate_le {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : IsCandidate I m L r J C), orderAlong I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : IsCandidate I m L' r J C),
        orderAlong I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.transport J)
    (le_iSup_of_le C (le_iSup_of_le (candidate_transport rel hc) le_rfl))

private theorem maxOrder_eq_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) :
    maxOrder I m L = maxOrder I m L' := by
  have hmin : minLevel I m L = minLevel I m L' := minLevel_eq_rel rel I m
  unfold maxOrder
  rw [hmin]
  exact le_antisymm (iSup_candidate_le rel I m _) (iSup_candidate_le rel.symm I m _)

private theorem best_good {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hJ : IsBest I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold IsBest at hJ
  obtain ⟨C, hc, -⟩ := hJ
  unfold IsCandidate at hc
  exact components_good hc.2.1

private theorem card_of_isBest {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hJ : IsBest I m L J) :
    J.card = minLevel I m L := by
  unfold IsBest at hJ
  obtain ⟨C, hc, -⟩ := hJ
  unfold IsCandidate at hc
  exact hc.1

private theorem isBest_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (hJ : IsBest I m L J) : IsBest I m L' (rel.transport J) := by
  unfold IsBest at hJ ⊢
  obtain ⟨C, hc, hord⟩ := hJ
  refine ⟨C, ?_, ?_⟩
  · rw [← minLevel_eq_rel rel I m]
    exact candidate_transport rel hc
  · rw [hord]
    exact maxOrder_eq_rel rel I m

private theorem isBest_chosenIndices {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), IsBest I m L J) :
    IsBest I m L (chosenIndices I m L) ∧
      ∀ K : Finset (Fin L.length), IsBest I m L K →
        encodeFinset K ≤ encodeFinset (chosenIndices I m L) := by
  have hne : ({c : ℕ | ∃ J : Finset (Fin L.length), IsBest I m L J ∧
      encodeFinset J = c}).Nonempty := by
    obtain ⟨J, hJ⟩ := hex
    exact ⟨encodeFinset J, J, hJ, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), IsBest I m L J ∧
      encodeFinset J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold encodeFinset
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : maxCode I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), IsBest I m L J ∧
      encodeFinset J = c} := by
    unfold maxCode
    exact Nat.sSup_mem hne hbdd
  obtain ⟨J₀, hJ₀, hcode⟩ := hmem
  have hdite : ∃ J : Finset (Fin L.length), IsBest I m L J ∧ encodeFinset J = maxCode I m L :=
    ⟨J₀, hJ₀, hcode⟩
  have hch : chosenIndices I m L = hdite.choose := by
    unfold chosenIndices
    exact dif_pos hdite
  have hspec := hdite.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold maxCode
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem chosenIndices_eq_empty {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), IsBest I m L J) :
    chosenIndices I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), IsBest I m L J ∧ encodeFinset J = maxCode I m L := by
    rintro ⟨J, hJ, -⟩
    exact hex ⟨J, hJ⟩
  unfold chosenIndices
  exact dif_neg hno

private theorem chosenIndices_eq_of {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hJ : IsBest I m L J)
    (hmax : ∀ K : Finset (Fin L.length), IsBest I m L K → encodeFinset K ≤ encodeFinset J) :
    chosenIndices I m L = J := by
  obtain ⟨hb, hub⟩ := isBest_chosenIndices I m L ⟨J, hJ⟩
  have h1 : encodeFinset (chosenIndices I m L) = encodeFinset J :=
    le_antisymm (hmax _ hb) (hub J hJ)
  exact encodeFinset_injective h1

private theorem chosen_good {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ chosenIndices I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), IsBest I m L J
  · exact best_good I m L (isBest_chosenIndices I m L hex).1
  · rw [chosenIndices_eq_empty I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem encode_lt_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (J K : Finset (Fin L.length))
    (hJ : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    encodeFinset (rel.transport K) < encodeFinset (rel.transport J) ↔
      encodeFinset K < encodeFinset J := by
  have hcardT : (rel.transport J).card = (rel.transport K).card := by
    rw [card_transport rel J hJ, card_transport rel K hK]
    exact hcard
  have e1 := encodeFinset_lt_iff_lex (rel.transport J) (rel.transport K) hcardT
  have e2 := encodeFinset_lt_iff_lex J K hcard
  have htJ : rel.transport J = Finset.image rel.toSecond (rel.pullback J) := rfl
  have htK : rel.transport K = Finset.image rel.toSecond (rel.pullback K) := rfl
  have hA := lex_sortedPositions_image_iff rel.toSecond rel.strictMono_toSecond
    (rel.pullback J) (rel.pullback K)
  have hB := lex_sortedPositions_image_iff rel.toFirst rel.strictMono_toFirst
    (rel.pullback J) (rel.pullback K)
  rw [image_pullback rel J hJ, image_pullback rel K hK] at hB
  rw [e1, e2, htJ, htK, hA, hB]

private theorem transport_symm_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.transport (rel.symm.transport K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.mem_transport _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (Relabelling.mem_transport rel.symm K (rel.toFirst a)).1 haK
    have hba : b = a := rel.strictMono_toFirst.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.exists_toSecond i (hK i hi)
    refine (rel.mem_transport _ i).2 ⟨a, ha, ?_⟩
    refine (Relabelling.mem_transport rel.symm K (rel.toFirst a)).2 ⟨a, rfl, ?_⟩
    show rel.toSecond a ∈ K
    rw [ha]
    exact hi

private theorem chosenIndices_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) :
    chosenIndices I m L' = rel.transport (chosenIndices I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), IsBest I m L J
  · obtain ⟨hbest, hub⟩ := isBest_chosenIndices I m L hex
    refine chosenIndices_eq_of I m L' (isBest_transport rel I m hbest) ?_
    intro K hK
    have hK0 : IsBest I m L (rel.symm.transport K) := isBest_transport rel.symm I m hK
    have hKeq : rel.transport (rel.symm.transport K) = K :=
      transport_symm_transport rel K (best_good I m L' hK)
    have hcard : (rel.symm.transport K).card = (chosenIndices I m L).card := by
      rw [card_of_isBest I m L hK0, card_of_isBest I m L hbest]
    have hlt := encode_lt_transport rel (rel.symm.transport K) (chosenIndices I m L)
      (best_good I m L hK0) (best_good I m L hbest) hcard
    have hnot : ¬ (encodeFinset (chosenIndices I m L) < encodeFinset (rel.symm.transport K)) :=
      not_lt.2 (hub _ hK0)
    have hnot2 : ¬ (encodeFinset (rel.transport (chosenIndices I m L)) <
        encodeFinset (rel.transport (rel.symm.transport K))) := fun hc => hnot (hlt.1 hc)
    rw [hKeq] at hnot2
    exact not_lt.1 hnot2
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), IsBest I m L' J := by
      rintro ⟨J, hJ⟩
      exact hex ⟨rel.symm.transport J, isBest_transport rel.symm I m hJ⟩
    rw [chosenIndices_eq_empty I m L' hex', chosenIndices_eq_empty I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.mem_transport _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem centerSet_eq_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) :
    centerSet I m L = centerSet I m L' := by
  have hmin := minLevel_eq_rel rel I m
  have hmax := maxOrder_eq_rel rel I m
  have hch := chosenIndices_transport rel I m
  have hgood := chosen_good I m L
  have hback : rel.symm.transport (rel.transport (chosenIndices I m L)) = chosenIndices I m L :=
    transport_symm_transport rel.symm (chosenIndices I m L) hgood
  have hsets : {C : Set ↥Y | IsCandidate I m L (minLevel I m L) (chosenIndices I m L) C ∧
        orderAlong I C = maxOrder I m L}
      = {C : Set ↥Y | IsCandidate I m L' (minLevel I m L') (chosenIndices I m L') C ∧
        orderAlong I C = maxOrder I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← hmin, ← hmax]
    constructor
    · rintro ⟨hc, hord⟩
      exact ⟨candidate_transport rel hc, hord⟩
    · rintro ⟨hc, hord⟩
      refine ⟨?_, hord⟩
      have h2 := candidate_transport rel.symm hc
      rwa [hback] at h2
  unfold centerSet
  exact congrArg Set.sUnion hsets

private theorem subloc_congr {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    sublocusIdeal M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = sublocusIdeal M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem centerIdeal_eq_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : Relabelling L L') (I : Y.IdealSheafData) (m : ℕ) :
    centerIdeal I m L = centerIdeal I m L' := by
  have hmin := minLevel_eq_rel rel I m
  have descentField1 := centerSet_eq_rel rel I m
  have hint : interIdeal L (chosenIndices I m L) = interIdeal L' (chosenIndices I m L') := by
    rw [chosenIndices_transport rel I m]
    exact interIdeal_transport rel (chosenIndices I m L) (chosen_good I m L)
  have hiff : (minLevel I m L ≠ 0 ∧
        IsOpen (⇑(interIdeal L (chosenIndices I m L)).subschemeι ⁻¹' centerSet I m L))
      ↔ (minLevel I m L' ≠ 0 ∧
        IsOpen (⇑(interIdeal L' (chosenIndices I m L')).subschemeι ⁻¹' centerSet I m L')) := by
    rw [hmin, hint, descentField1]
  unfold centerIdeal
  by_cases hc : minLevel I m L ≠ 0 ∧
      IsOpen (⇑(interIdeal L (chosenIndices I m L)).subschemeι ⁻¹' centerSet I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact subloc_congr hint descentField1 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem minLevel_eq_of_boundaryEquiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : MarkedTriple.BoundaryEquiv L L') :
    minLevel I m L = minLevel I m L' := by
  obtain ⟨rel⟩ := nonempty_relabelling h
  exact minLevel_eq_rel rel I m

theorem maxOrder_eq_of_boundaryEquiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : MarkedTriple.BoundaryEquiv L L') :
    maxOrder I m L = maxOrder I m L' := by
  obtain ⟨rel⟩ := nonempty_relabelling h
  exact maxOrder_eq_rel rel I m

theorem centerSet_eq_of_boundaryEquiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : MarkedTriple.BoundaryEquiv L L') :
    centerSet I m L = centerSet I m L' := by
  obtain ⟨rel⟩ := nonempty_relabelling h
  exact centerSet_eq_rel rel I m

theorem centerIdeal_eq_of_boundaryEquiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : MarkedTriple.BoundaryEquiv L L') :
    centerIdeal I m L = centerIdeal I m L' := by
  obtain ⟨rel⟩ := nonempty_relabelling h
  exact centerIdeal_eq_rel rel I m

theorem centerIdeal_eq_of_boundaryEquiv_of_finite {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : MarkedTriple.BoundaryEquiv L L')
    (_hfin : {J : Finset (Fin L.length) | IsBest I m L J}.Finite) :
    centerIdeal I m L = centerIdeal I m L' :=
  centerIdeal_eq_of_boundaryEquiv I m h

end MonomialStep

end Hironaka
