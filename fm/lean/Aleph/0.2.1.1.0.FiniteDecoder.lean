import Aleph.«0.2.1.0.0.Collision»

/-!
# Aleph.«0.2.1.1.0.FiniteDecoder» — the finite decoder criterion

AuthorityEffect: None.

On a finite listing of occasions, a decoder from report to need exists exactly
when no witnessed collision exists. The decoder is built by looking up the
first listed occasion with the same report.

Terms: a listing `W : List H` that contains every occasion (`∀ h, h ∈ W`),
decidable equality on reports and answers, and a fallback answer. The listing
is supplied; it is not discovered.

Source: §2 "Finite decoder criterion" of `AnomalonCosmos/TheAleph/aleph.lean`
(`aleph:sec_2`).
-/

namespace Aleph

set_option autoImplicit false

section Decoder

variable {H R A : Type} [DecidableEq R]

/-- First entry whose projected occasion has report `r`. -/
def lookupByReport {E : Type} (proj : E → H) (report : H → R)
    (entries : List E) (r : R) : Option E :=
  entries.find? (fun e => decide (report (proj e) = r))

/-- A found entry is listed and has the requested report. -/
theorem lookupByReport_spec {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {r : R} {e : E}
    (h : lookupByReport proj report entries r = some e) :
    e ∈ entries ∧ report (proj e) = r :=
  ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true
      (List.find?_some (p := fun y : E => decide (report (proj y) = r)) h)⟩

/-- A failed lookup means no listed entry has the requested report. -/
theorem lookupByReport_none {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {r : R}
    (h : lookupByReport proj report entries r = none) :
    ∀ e ∈ entries, report (proj e) ≠ r := by
  intro e he heq
  unfold lookupByReport at h
  rw [List.find?_eq_none] at h
  exact h e he (decide_eq_true heq)

/-- Looking up the report of a listed entry finds some entry. -/
theorem lookupByReport_some_of_mem {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {e₀ : E} (he₀ : e₀ ∈ entries) :
    ∃ e, lookupByReport proj report entries (report (proj e₀)) = some e := by
  cases hf : lookupByReport proj report entries (report (proj e₀)) with
  | none => exact absurd rfl (lookupByReport_none hf e₀ he₀)
  | some e => exact ⟨e, rfl⟩

/-- Read back an answer from the first listed occasion with the same report. -/
def decodeOn (W : List H) (report : H → R) (need : H → A) (fallback : A) (r : R) : A :=
  ((lookupByReport id report W r).map need).getD fallback

/-- With no collision, `decodeOn` recovers the need on every occasion. -/
theorem decoder_of_no_collision [DecidableEq A] (W : List H) (hW : ∀ h, h ∈ W)
    (report : H → R) (need : H → A) (fallback : A)
    (hno : ∀ a b, ¬ Collision report need a b) :
    ∀ x, decodeOn W report need fallback (report x) = need x := by
  intro x
  obtain ⟨h, hf⟩ := lookupByReport_some_of_mem (proj := id) (report := report) (hW x)
  change lookupByReport id report W (report x) = some h at hf
  unfold decodeOn
  rw [hf]
  exact Decidable.byContradiction (fun hne => hno h x ⟨(lookupByReport_spec hf).2, hne⟩)

/-- On a finite listing, `Factors` holds iff no witnessed collision exists. -/
theorem decoder_iff_no_collision [DecidableEq A] (W : List H) (hW : ∀ h, h ∈ W)
    (report : H → R) (need : H → A) (fallback : A) :
    Aleph.Obstruction.Factors report need ↔
      ∀ a b, ¬ Collision report need a b := by
  constructor
  · intro hd a b hc
    exact collision_blocks_decoder hc hd
  · intro hno
    exact ⟨decodeOn W report need fallback,
      decoder_of_no_collision W hW report need fallback hno⟩

end Decoder

end Aleph

/-! ## Public theorem axiom census -/

#print axioms Aleph.decoder_iff_no_collision
#print axioms Aleph.decoder_of_no_collision
#print axioms Aleph.lookupByReport_none
#print axioms Aleph.lookupByReport_some_of_mem
#print axioms Aleph.lookupByReport_spec
