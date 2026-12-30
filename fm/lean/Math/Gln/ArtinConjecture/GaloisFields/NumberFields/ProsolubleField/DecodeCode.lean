import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.CountableCoding

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem LocChar_congr {l : ℕ} {F' : Fld} {P : Ideal Zb} {χ χ' : AbsGaloisRat → ZMod l} (h : LocChar l F' P χ)
    (he : ∀ x ∈ DecompositionGroupAt P ⊓ Gal F', χ' x = χ x) : LocChar l F' P χ' := by
  obtain ⟨hadd, F1, hfd, hc⟩ := h
  refine ⟨fun a ha b hb => ?_, F1, hfd, fun a ha x hx => ?_⟩
  · rw [he _ (mul_mem ha hb), he a ha, he b hb, hadd a ha b hb]
  · have hx' : x ∈ DecompositionGroupAt P ⊓ Gal F' := (Subgroup.mem_inf.mp hx).1
    rw [he _ (mul_mem ha hx'), he a ha, hc a ha x hx]

theorem eq_of_samePlace_representative {F : Fld} {t : LocalCharacterProblem} (ht : t.Valid F) {P P' : Ideal Zb} (hP : P ∈ t.Z) (hP' : P' ∈ t.Z)
    (h : LieOverSamePlace t.F' (representativeMaximalIdeal t P) (representativeMaximalIdeal t P')) : P = P' := by
  have h1 := (entry_facts ht hP).2.1
  have h2 := (entry_facts ht hP').2.1
  apply ht.2.2.2.2 P hP P' hP'
  unfold LieOverSamePlace at h ⊢
  rw [← h1, ← h2, h]

theorem dχ_eq {F : Fld} {t : LocalCharacterProblem} (ht : t.Valid F) {P : Ideal Zb} (hP : P ∈ t.Z) :
    ∀ x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F', (decodeWith t.F' (code t)).χ (representativeMaximalIdeal t P) x = χP t P x := by
  intro x hx
  have : NeZero t.l := ⟨ht.2.2.1.ne_zero⟩
  have hfacts := (entry_facts ht hP).2.2.2.2.2 x hx
  have hex : ∃ e ∈ (code t).2.2, maximalIdealOverSpan t.F' e.1 = representativeMaximalIdeal t P ∧ ∃ n, (e.2.1.map x, n) ∈ e.2.2 :=
    ⟨entry t P, Finset.mem_image_of_mem _ hP, rfl, (χP t P x).val, (hfacts _).mpr rfl⟩
  show (if h : ∃ e ∈ (code t).2.2, maximalIdealOverSpan t.F' e.1 = representativeMaximalIdeal t P ∧ ∃ n, (e.2.1.map x, n) ∈ e.2.2
    then ((Classical.choose (Classical.choose_spec h).2.2 : ℕ) : ZMod (code t).2.1) else 0) = χP t P x
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  have hn : ((Classical.choose hex).2.1.map x, Classical.choose (Classical.choose_spec hex).2.2) ∈
      (Classical.choose hex).2.2 := Classical.choose_spec (Classical.choose_spec hex).2.2
  generalize Classical.choose (Classical.choose_spec hex).2.2 = n0 at hn ⊢
  obtain ⟨P', hP', he'⟩ := Finset.mem_image.mp hs.1
  have hrep : representativeMaximalIdeal t P' = representativeMaximalIdeal t P := by
    have := hs.2.1
    rw [← he'] at this
    exact this
  have hPP : P' = P := eq_of_samePlace_representative ht hP' hP (by rw [hrep]; rfl)
  subst hPP
  rw [← he'] at hn
  have := (hfacts _).mp hn
  show ((n0 : ℕ) : ZMod t.l) = χP t P' x
  rw [this, ZMod.natCast_zmod_val]

theorem decode_code {F : Fld} {t : LocalCharacterProblem} (ht : t.Valid F) :
    (decodeWith t.F' (code t)).Valid F ∧ ∀ Ω, HasLocalCharacterSolution (decodeWith t.F' (code t)).F' Ω (decodeWith t.F' (code t)).l
      (decodeWith t.F' (code t)).Z (decodeWith t.F' (code t)).χ → HasLocalCharacterSolution t.F' Ω t.l t.Z t.χ := by
  have hZdef : (decodeWith t.F' (code t)).Z = (t.Z.image (entry t)).image (fun e => maximalIdealOverSpan t.F' e.1) := rfl
  have hZ : ∀ R, R ∈ (decodeWith t.F' (code t)).Z ↔ ∃ P ∈ t.Z, representativeMaximalIdeal t P = R := by
    intro R
    rw [hZdef, Finset.image_image, Finset.mem_image]
    exact Iff.rfl
  have hFd : (decodeWith t.F' (code t)).F' = t.F' := rfl
  have hld : (decodeWith t.F' (code t)).l = t.l := rfl
  refine ⟨⟨hFd ▸ ht.1, hFd ▸ ht.2.1, hld ▸ ht.2.2.1, ?_, ?_⟩, ?_⟩
  · intro R hR
    obtain ⟨P, hP, rfl⟩ := (hZ R).mp hR
    have hf := entry_facts ht hP
    exact ⟨hf.1, LocChar_congr hf.2.2.2.2.1 (dχ_eq ht hP)⟩
  · intro R hR R' hR' hs
    obtain ⟨P, hP, rfl⟩ := (hZ R).mp hR
    obtain ⟨P', hP', rfl⟩ := (hZ R').mp hR'
    rw [eq_of_samePlace_representative ht hP hP' hs]
  · rintro Ω ⟨ψ, hadd, hF1, hnt, hloc⟩
    refine ⟨ψ, hadd, hF1, hnt, fun P hP => ?_⟩
    have hf := entry_facts ht hP
    apply sol_move hf.2.2.1 hf.2.2.2.1 hadd
    intro g hg
    rw [hloc (representativeMaximalIdeal t P) ((hZ _).mpr ⟨P, hP, rfl⟩) g hg, dχ_eq ht hP g hg]
    rfl

theorem localCharacterProblemEnumeration_holds (F : Fld) (hF : FiniteDimensional ℚ F) : LocalCharacterProblemEnumeration F := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Code
  let t0 : LocalCharacterProblem := ⟨F, 2, ∅, fun _ _ => 0⟩
  have ht0 : t0.Valid F := ⟨le_rfl, hF, Nat.prime_two, by simp [t0], by simp [t0]⟩
  let E : ℕ → LocalCharacterProblem := fun k => if (decode (f k)).Valid F then decode (f k) else t0
  refine ⟨E, fun k => ?_, fun t ht => ?_⟩
  · show (if (decode (f k)).Valid F then decode (f k) else t0).Valid F
    split_ifs with h
    · exact h
    · exact ht0
  · obtain ⟨k, hk⟩ := hf (code t)
    have : FiniteDimensional ℚ t.F' := ht.2.1
    have hdec : decode (f k) = decodeWith t.F' (code t) := by
      rw [hk, decode]
      congr 1
      exact sOf_spec t.F'
    obtain ⟨hv, hsol⟩ := decode_code ht
    have hEk : E k = decodeWith t.F' (code t) := by
      show (if (decode (f k)).Valid F then decode (f k) else t0) = _
      rw [if_pos (hdec ▸ hv), hdec]
    refine ⟨k, by rw [hEk]; rfl, fun Ω h => ?_⟩
    have h' : HasLocalCharacterSolution (E k).F' Ω (E k).l (E k).Z (E k).χ := h
    rw [hEk] at h'
    exact hsol Ω h'

end ArtinGaloisProofs.b1_omega
