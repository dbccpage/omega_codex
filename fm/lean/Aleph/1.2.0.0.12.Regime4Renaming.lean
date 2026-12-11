import Aleph.«0.1.4.0.0.SeparationProgress»

/-!
# Aleph.«1.2.0.0.12.Regime4Renaming»

AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/Regime4Renaming.lean`.
Declarations keep their source statements and source names.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/


/-!
# Regime4 renaming, `Iso4` symmetry and transitivity, collapse and separability transport

Core-only reconstruction (Lean 4.33, no Mathlib, no classical axioms) of results of the legacy
repository 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b:

* `lean4/Derivation/CountTransport.lean`: `collapsed_rename`, `collapsedCount_rename`,
  `non_injective_does_not_transport`.
* `lean4/Derivation/FormTransport.lean`: `collapsed_renameForms`, `collapsed_renameDataForm`.
* `lean4/Derivation/IsoCanon.lean`: `relabel_iso`, `Iso.trans`.
* `lean4/Derivation/IsoCollapse.lean`: `Iso.symm`, `collapsed_transport`.
* `lean4/Derivation/TransitionTransport.lean`: `transStep_rename_fwd`, `transStep_image_total`,
  `least_pair_selection_not_congruent`.

Layer: formal distinction. The content is invariance of the collapse and separability relations of
`MinimalSeparation.Regime4` under relabelling. It is not an operational specification (no policy is
specified; the least-pair selection is only a chosen fixture policy), not a structural obstruction
in the sense of an impossibility over a class, and not a performed witnessing.

## What is carried

* `Iso4` symmetry (`iso4Symm`) and transitivity (`iso4Trans`), unconditionally. Omega's `iso4Refl`
  already exists and keeps its ordering hypothesis on the requirements.
* Transport of `collapsed4` and `separable4` along any `Iso4`, in both directions, for admitted data
  (`collapsed4_iso4`, `separable4_iso4`).
* Bijective datum renaming that keeps the admitted range `[0, n)` (`Ren4`, `mapData4`):
  `collapsed4_mapData`, `separable4_mapData`, and the count corollary `collapsedCount4_mapData`.
* Bijective form renaming (`renameForms4`): `collapsed4_renameForms`, `separable4_renameForms`; the
  combined action `relabel4` with `collapsed4_relabel4`, `separable4_relabel4`.
* `relabel4Iso`: a regime is `Iso4` to its relabelling, with the ordered-requirements hypothesis kept.
* A response step `respondStep4` and its transport under the padded renaming
  (`respondStep4_rename_fwd`, `respondStep4_image_total`, `respondStep4_rename_fwd_wf`).

## Admissions and choices

* `S0_lean_core_host`: Lean 4 core as host.
* Chosen carrier: Omega's `Regime4` over `Nat` data, `Nat` forms and `Nat × List Nat` instances.
* Chosen renaming type: `Ren4 n`, a bijection of `Nat` (two-sided inverse) that maps `[0, n)` into
  itself in both directions, as the legacy `DRen`. The range fields are used in `wfCtx4_mapData`
  and nowhere else; no countermodel is carried showing the range fields are necessary.
* Chosen selection policy for the fixture: `leastCollapsedPair4`, lexicographic search over pairs
  `i < j`, using Omega's `collapsed4Bool`.

## Restated against the legacy statements

* Legacy `Iso.symm`, `Iso.trans`, `collapsed_transport` act on a six-field regime with rules; here
  the carrier is `Regime4`, whose `Iso4` has no rules field. Names are `iso4Symm`, `iso4Trans`,
  `collapsed4_iso4`, not `Iso4.symm` and so on: this module cannot extend the namespace of
  `MinimalSeparation`.
* Collapse reads only `data`, `forms`, `insts`; requirements never enter. So the collapse transport
  theorems carry no ordering hypothesis. The legacy `relabel_iso` needs `q.1 <= q.2` on the
  requirements; the same hypothesis `hord` is kept in `relabel4Iso`, and it is needed:
  `unordered_reqs_no_self_iso4` and `relabel4Iso_needs_ordered` are decided/closed fixtures (a regime
  with the requirement `(1, 0)` has no `Iso4` to itself nor to its identity relabelling), while
  `collapse_transport_without_ordered_reqs` shows collapse transport still holds there. Hence
  `iso4Refl` needs its hypothesis too.
* Legacy `collapsed_rename` is stated for the datum pair of arbitrary naturals; so is
  `collapsed4_mapData`. Along an `Iso4` the datum maps are only constrained on the range, so
  `collapsed4_iso4` requires `d, d' < r.data`.
* Separability is the negation of collapse on `Regime4` (`separable4_iff_not_collapsed4`, constructive
  through the existing decision procedure), so separability transport is derived, not separately
  argued.
* The counting corollary uses Omega's `collapsed4Bool` as the decider instead of a caller-supplied
  decider with a correctness hypothesis.
* Transition transport: legacy `TransStep` is "impose the pair into the requirement store, then
  respond". `Regime4` has no imposition step, so `respondStep4` is the response half only
  (`validResponse4` with collapse guard, `i, j < data`, and the named child `s`; it is a partial
  relation, not the legacy `TransStep`, so the two transport theorems are response-half results). The legacy
  orientation `i < j` is dropped (collapse and separability are symmetric), so the renamed pair
  need not be re-sorted. The forward and image-total theorems hold for the padded renaming
  `padF4 n σ.f` acting on the regime, the response items and the child; `respondStep4_rename_fwd_wf`
  recovers the legacy shape (plain `mapData4 σ.f r`) under the legacy hypotheses that instance
  arguments and requirement entries lie below `n`.

## Provenance

`Ren4`, `collapsed4_mapData` (with `wfCtx4_mapData`, `plug4_mapCtx4`), `iso4Trans`, `iso4Symm`,
`collapsed4_renameForms` and `relabel4Iso` are close ports of the legacy `DRen`, `collapsed_rename`,
`Iso.trans`, `Iso.symm`, `collapsed_renameForms` and `relabel_iso`, adapted to `Regime4`: the proof
structure and several tactic scripts follow the legacy text. The response-step transport, the
fixtures and the Omega-specific lemmas are new.

## Negative fixtures

* `non_injective_does_not_transport`: the constant map `fun _ => 0` on `markedDatum4`: the renamed
  regime collapses the images, the original separates `0` and `1` (decided).
* `unordered_reqs_no_self_iso4`, `relabel4Iso_needs_ordered`: ordering of requirements is needed
  for an isomorphism to the identity relabelling.
* `image_total_iff_fails`: no iff for image totality over an arbitrary child (decided).
* `collapsed4_iso4_bound_needed`: the range bound on `collapsed4_iso4` is needed (decided).
* `least_pair_selection_not_congruent`: on `regime4Least` and the double transposition, the
  collapse relation transports but the index-least selection returns `(0, 1)` on both sides while
  the renaming carries `(0, 1)` to `(2, 3)` (decided).

## Left out, OPEN or OWED

* The imposition half of the legacy `TransStep` (inserting the pair into the requirement store): not
  carried, `Regime4` has no matching step.
* An iff version of `respondStep4_image_total` over an arbitrary child: not stated and false in
  general (the requirement action re-sorts, so it is not injective on regimes with unordered
  requirements); `image_total_iff_fails` carries a decided countermodel.
* Necessity of the range-keeping fields of `Ren4`: no countermodel carried.
* Canonical keys, automorphism orbits, and the non-isomorphism of children of least-pair
  selections: not carried (the legacy certifies the last computationally, not in Lean).
-/
set_option autoImplicit false

namespace OmegaCodex.Regime4Renaming
open OmegaCodex.MinimalSeparation

/-- The sorted pair is ordered. -/
theorem sortPair4_ordered (p : Nat × Nat) : (sortPair4 p).1 ≤ (sortPair4 p).2 := by
  unfold sortPair4
  split <;> simp_all <;> omega

/-- Sorting is symmetric in its two arguments. -/
theorem sortPair4_swap (a b : Nat) : sortPair4 (b, a) = sortPair4 (a, b) := by
  unfold sortPair4
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have : a = b := Nat.le_antisymm h1 h2
      subst this; rfl
    · simp [h1, h2]
  · have h2 : b ≤ a := Nat.le_of_lt (Nat.not_le.mp h1)
    simp [h1, h2]

/-- Applying a map after sorting and re-sorting is the same as re-sorting the mapped pair. -/
theorem sortPair4_comp (g : Nat → Nat) (p : Nat × Nat) :
    sortPair4 (g (sortPair4 p).1, g (sortPair4 p).2) = sortPair4 (g p.1, g p.2) := by
  obtain ⟨a, b⟩ := p
  unfold sortPair4
  by_cases h : a ≤ b
  · simp [h]
  · simp only [h, if_false]
    exact sortPair4_swap _ _

/-- An ordered pair is a fixed point of `sortPair4`. -/
theorem sortPair4_of_le {a b : Nat} (h : a ≤ b) : sortPair4 (a, b) = (a, b) := by
  simp [sortPair4, h]

/-- Symmetry of `Iso4`: swap the forward and backward maps. Needs no ordering hypothesis on the requirements, since `reqs_fwd` and `reqs_bwd` simply exchange. -/
def iso4Symm {r s : Regime4} (h : Iso4 r s) : Iso4 s r where
  dmap := h.dinv
  dinv := h.dmap
  fmap := h.finv
  finv := h.fmap
  dmap_lt := h.dinv_lt
  dinv_lt := h.dmap_lt
  dinv_dmap := h.dmap_dinv
  dmap_dinv := h.dinv_dmap
  fmap_lt := h.finv_lt
  finv_lt := h.fmap_lt
  finv_fmap := h.fmap_finv
  fmap_finv := h.finv_fmap
  arity := fun f hf => by
    have hf' := List.mem_range.mp hf
    have h1 := h.arity (h.finv f) (List.mem_range.mpr (h.finv_lt f hf))
    rw [h.fmap_finv f hf] at h1
    exact h1.symm
  insts_fwd := h.insts_bwd
  insts_bwd := h.insts_fwd
  reqs_fwd := h.reqs_bwd
  reqs_bwd := h.reqs_fwd

/-- Transitivity of `Iso4`: compose the maps. The requirement fields compose through `sortPair4_comp`; no ordering hypothesis is needed. -/
def iso4Trans {r s t : Regime4} (h : Iso4 r s) (k : Iso4 s t) : Iso4 r t where
  dmap := k.dmap ∘ h.dmap
  dinv := h.dinv ∘ k.dinv
  fmap := k.fmap ∘ h.fmap
  finv := h.finv ∘ k.finv
  dmap_lt := fun d hd =>
    k.dmap_lt _ (List.mem_range.mpr (h.dmap_lt d hd))
  dinv_lt := fun d hd =>
    h.dinv_lt _ (List.mem_range.mpr (k.dinv_lt d hd))
  dinv_dmap := fun d hd => by
    show h.dinv (k.dinv (k.dmap (h.dmap d))) = d
    rw [k.dinv_dmap _ (List.mem_range.mpr (h.dmap_lt d hd))]
    exact h.dinv_dmap d hd
  dmap_dinv := fun d hd => by
    show k.dmap (h.dmap (h.dinv (k.dinv d))) = d
    rw [h.dmap_dinv _ (List.mem_range.mpr (k.dinv_lt d hd))]
    exact k.dmap_dinv d hd
  fmap_lt := fun f hf =>
    k.fmap_lt _ (List.mem_range.mpr (h.fmap_lt f hf))
  finv_lt := fun f hf =>
    h.finv_lt _ (List.mem_range.mpr (k.finv_lt f hf))
  finv_fmap := fun f hf => by
    show h.finv (k.finv (k.fmap (h.fmap f))) = f
    rw [k.finv_fmap _ (List.mem_range.mpr (h.fmap_lt f hf))]
    exact h.finv_fmap f hf
  fmap_finv := fun f hf => by
    show k.fmap (h.fmap (h.finv (k.finv f))) = f
    rw [h.fmap_finv _ (List.mem_range.mpr (k.finv_lt f hf))]
    exact k.fmap_finv f hf
  arity := fun f hf => by
    show t.forms.getD (k.fmap (h.fmap f)) 0 = r.forms.getD f 0
    rw [k.arity _ (List.mem_range.mpr (h.fmap_lt f hf))]
    exact h.arity f hf
  insts_fwd := fun p hp => by
    have h1 := k.insts_fwd _ (h.insts_fwd p hp)
    simpa [List.map_map] using h1
  insts_bwd := fun p hp => by
    have h1 := h.insts_bwd _ (k.insts_bwd p hp)
    simpa [List.map_map] using h1
  reqs_fwd := fun q hq => by
    have h1 := k.reqs_fwd _ (h.reqs_fwd q hq)
    rwa [sortPair4_comp (k.dmap)] at h1
  reqs_bwd := fun q hq => by
    have h1 := h.reqs_bwd _ (k.reqs_bwd q hq)
    rwa [sortPair4_comp (h.dinv)] at h1


/-- Transport a context along an isomorphism: the form by `fmap`, the filled slots by `dmap`, holes stay holes. -/
def iso4Cmap {r s : Regime4} (h : Iso4 r s) (c : Ctx4) : Ctx4 :=
  ⟨h.fmap c.form, c.slots.map (Option.map h.dmap)⟩

/-- Plugging the transported context with the transported datum is the transport of the plugged instance. -/
theorem plug4_iso4Cmap {r s : Regime4} (h : Iso4 r s) (c : Ctx4) (d : Nat) :
    plug4 (iso4Cmap h c) (h.dmap d) = (h.fmap (plug4 c d).1, (plug4 c d).2.map h.dmap) := by
  have hfun : (fun sl : Option Nat => Option.getD (Option.map h.dmap sl) (h.dmap d))
            = (fun sl : Option Nat => h.dmap (Option.getD sl d)) := by
    funext sl; cases sl <;> rfl
  simp only [plug4, iso4Cmap, List.map_map, Prod.mk.injEq, true_and]
  show List.map ((fun sl => Option.getD sl (h.dmap d)) ∘ Option.map h.dmap) c.slots
     = List.map (h.dmap ∘ (fun sl => Option.getD sl d)) c.slots
  exact congrArg (fun g => List.map g c.slots) hfun

/-- Well-formed contexts of `r` are carried to well-formed contexts of `s`. The arity field of the isomorphism is what makes the slot count agree. -/
theorem wfCtx4_iso4Cmap {r s : Regime4} (h : Iso4 r s) {c : Ctx4} (hc : wfCtx4 r c) :
    wfCtx4 s (iso4Cmap h c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.fmap_lt c.form (List.mem_range.mpr h1)
  · show (c.slots.map (Option.map h.dmap)).length = s.forms.getD (h.fmap c.form) 0
    rw [List.length_map, h2, h.arity c.form (List.mem_range.mpr h1)]
  · show none ∈ c.slots.map (Option.map h.dmap)
    exact List.mem_map.mpr ⟨none, h3, rfl⟩
  · intro sl hsl
    obtain ⟨t, ht, hte⟩ := List.mem_map.mp hsl
    have h4t := h4 t ht
    cases t with
    | none => exact hte ▸ trivial
    | some x => exact hte ▸ h.dmap_lt x (List.mem_range.mpr h4t)

/-- In a well-formed context, plugging an admitted datum gives an instance whose arguments are all admitted. -/
theorem plug4_args_lt {r : Regime4} {c : Ctx4} (hc : wfCtx4 r c) {d : Nat}
    (hd : d < r.data) : ∀ a ∈ (plug4 c d).2, a < r.data := by
  intro a ha
  obtain ⟨sl, hsl, hsle⟩ := List.mem_map.mp ha
  have h4 := hc.2.2.2 sl hsl
  subst hsle
  cases sl with
  | none => exact hd
  | some x => exact h4

/-- Derivability transports across an isomorphism, for an instance whose form index and arguments are admitted. The admitted-range hypotheses are used: the inverse maps are only constrained on the range. -/
theorem derivable4_iso4Imap {r s : Regime4} (h : Iso4 r s) {i : Inst4}
    (hf : i.1 < r.forms.length) (ha : ∀ a ∈ i.2, a < r.data) :
    derivable4 s (h.fmap i.1, i.2.map h.dmap) ↔ derivable4 r i := by
  constructor
  · intro hd
    have hb := h.insts_bwd _ hd
    have e2 : (i.2.map h.dmap).map h.dinv = i.2 := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id i.2]
      exact List.map_congr_left
        (fun a ha' => h.dinv_dmap a (List.mem_range.mpr (ha a ha')))
    simp only at hb
    rw [h.finv_fmap i.1 (List.mem_range.mpr hf), e2] at hb
    exact hb
  · intro hd
    exact h.insts_fwd i hd

/-- One direction of collapse transport along an isomorphism, for admitted data. -/
theorem collapsed4_iso4Fwd {r s : Regime4} (h : Iso4 r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data)
    (H : collapsed4 s (h.dmap d) (h.dmap d')) : collapsed4 r d d' := by
  intro c hc
  have hh := H (iso4Cmap h c) (wfCtx4_iso4Cmap h hc)
  rw [plug4_iso4Cmap h, plug4_iso4Cmap h,
      derivable4_iso4Imap h (i := plug4 c d) hc.1 (plug4_args_lt hc hd),
      derivable4_iso4Imap h (i := plug4 c d') hc.1 (plug4_args_lt hc hd')] at hh
  exact hh


/-- On `Regime4`, separability is exactly the negation of collapse (constructive: collapse is decidable through `collapsed4Bool`). -/
theorem separable4_iff_not_collapsed4 (r : Regime4) (d d' : Nat) :
    separable4 r d d' ↔ ¬ collapsed4 r d d' := by
  constructor
  · exact separable4_not_collapsed4
  · intro hn
    cases hb : collapsed4Bool r d d' with
    | true => exact absurd ((collapsed4_iff_collapsed4Bool r d d').mpr hb) hn
    | false => exact (separable4_iff_collapsed4Bool_false r d d').mpr hb

/-- Collapse is symmetric. -/
theorem collapsed4_symm {r : Regime4} {d d' : Nat} (h : collapsed4 r d d') :
    collapsed4 r d' d :=
  (collapsed4_equivalence r).symm h

/-- Separability is symmetric. -/
theorem separable4_symm {r : Regime4} {d d' : Nat} (h : separable4 r d d') :
    separable4 r d' d :=
  (separable4_iff_not_collapsed4 r d' d).mpr
    (fun hc => ((separable4_iff_not_collapsed4 r d d').mp h) (collapsed4_symm hc))

/-- Collapse transports along any `Iso4`, in both directions, for admitted data (`d`, `d'` below `r.data`). The datum pair is carried by the isomorphism's datum map; the requirements never enter. -/
theorem collapsed4_iso4 {r s : Regime4} (h : Iso4 r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data) :
    collapsed4 s (h.dmap d) (h.dmap d') ↔ collapsed4 r d d' := by
  constructor
  · exact collapsed4_iso4Fwd h hd hd'
  · intro Hr
    have key := collapsed4_iso4Fwd (iso4Symm h) (d := h.dmap d) (d' := h.dmap d')
      (h.dmap_lt d (List.mem_range.mpr hd)) (h.dmap_lt d' (List.mem_range.mpr hd'))
    have e1 : (iso4Symm h).dmap (h.dmap d) = d := h.dinv_dmap d (List.mem_range.mpr hd)
    have e2 : (iso4Symm h).dmap (h.dmap d') = d' := h.dinv_dmap d' (List.mem_range.mpr hd')
    rw [e1, e2] at key
    exact key Hr

/-- Separability transports along any `Iso4`, in both directions, for admitted data. -/
theorem separable4_iso4 {r s : Regime4} (h : Iso4 r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data) :
    separable4 s (h.dmap d) (h.dmap d') ↔ separable4 r d d' := by
  rw [separable4_iff_not_collapsed4, separable4_iff_not_collapsed4, collapsed4_iso4 h hd hd']

/-! ## Bijective datum renaming -/

/-- A datum renaming of the admitted range `[0, n)`: a bijection on `Nat` (two-sided inverse `g`) that maps the range into itself in both directions. Same shape as the legacy `DRen`. -/
structure Ren4 (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  fg : ∀ x, g (f x) = x
  gf : ∀ x, f (g x) = x
  fbound : ∀ x, x < n → f x < n
  gbound : ∀ x, x < n → g x < n

/-- A renaming is injective. -/
theorem Ren4.f_inj {n : Nat} (σ : Ren4 n) {x y : Nat} (h : σ.f x = σ.f y) : x = y := by
  have := congrArg σ.g h
  rwa [σ.fg, σ.fg] at this

/-- Rename the datum indices inside an instance's argument tuple. -/
def mapInst4 (f : Nat → Nat) (p : Inst4) : Inst4 := (p.1, p.2.map f)

/-- Rename the datum indices of the filled slots of a context; holes stay holes. -/
def mapCtx4 (f : Nat → Nat) (c : Ctx4) : Ctx4 := ⟨c.form, c.slots.map (Option.map f)⟩

/-- Rename a requirement pair and re-sort it, since a bijection need not preserve the order of a pair. -/
def mapReq4 (f : Nat → Nat) (q : Nat × Nat) : Nat × Nat := sortPair4 (f q.1, f q.2)

/-- The datum action on a regime: instances and requirements are renamed, data count and forms are unchanged. Collapse reads neither requirements nor anything but `data`, `forms`, `insts`. -/
def mapData4 (f : Nat → Nat) (r : Regime4) : Regime4 :=
  { r with insts := r.insts.map (mapInst4 f), reqs := r.reqs.map (mapReq4 f) }

/-- Mapping an injective function over lists is injective. -/
theorem list_map_inj4 {f : Nat → Nat} (hf : ∀ {x y}, f x = f y → x = y) :
    ∀ {l m : List Nat}, l.map f = m.map f → l = m := by
  intro l
  induction l with
  | nil => intro m h; cases m with
    | nil => rfl
    | cons b bs => exact absurd h (by simp)
  | cons a as ih =>
    intro m h
    cases m with
    | nil => exact absurd h (by simp)
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h1 : a = b := hf h.1
      have h2 : as = bs := ih h.2
      subst h1; subst h2; rfl

/-- Instance renaming by an injective map is injective. -/
theorem mapInst4_inj {f : Nat → Nat} (hf : ∀ {x y}, f x = f y → x = y)
    {i j : Inst4} (h : mapInst4 f i = mapInst4 f j) : i = j := by
  obtain ⟨a, l⟩ := i
  obtain ⟨b, m⟩ := j
  simp only [mapInst4, Prod.mk.injEq] at h
  have h2 : l = m := list_map_inj4 hf h.2
  have h1 : a = b := h.1
  subst h1; subst h2; rfl

/-- Plugging commutes with datum renaming: a hole receives the renamed datum on the left and is renamed after receiving on the right. -/
theorem plug4_mapCtx4 (f : Nat → Nat) (c : Ctx4) (d : Nat) :
    plug4 (mapCtx4 f c) (f d) = mapInst4 f (plug4 c d) := by
  have hfun : (fun s : Option Nat => Option.getD (Option.map f s) (f d))
            = (fun s : Option Nat => f (Option.getD s d)) := by
    funext s; cases s <;> rfl
  simp only [plug4, mapCtx4, mapInst4, List.map_map, Prod.mk.injEq, true_and]
  show List.map ((fun s => Option.getD s (f d)) ∘ Option.map f) c.slots
     = List.map (f ∘ (fun s => Option.getD s d)) c.slots
  exact congrArg (fun g => List.map g c.slots) hfun

/-- Derivability transports under an injective datum renaming. -/
theorem derivable4_mapData {f : Nat → Nat} (hf : ∀ {x y}, f x = f y → x = y)
    (r : Regime4) (i : Inst4) :
    derivable4 (mapData4 f r) (mapInst4 f i) ↔ derivable4 r i := by
  unfold derivable4
  constructor
  · intro hm
    obtain ⟨j, hj, hij⟩ := List.mem_map.mp hm
    exact mapInst4_inj hf hij ▸ hj
  · intro hm
    exact List.mem_map.mpr ⟨i, hm, rfl⟩

/-- Well-formed contexts transport under a bounded bijective renaming of the admitted range. This is the only place the bound fields of `Ren4` are used. -/
theorem wfCtx4_mapData {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n) (c : Ctx4) :
    wfCtx4 (mapData4 σ.f r) (mapCtx4 σ.f c) ↔ wfCtx4 r c := by
  subst hn
  simp only [wfCtx4, mapCtx4, mapData4, List.length_map]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · obtain ⟨s, hs, hse⟩ := List.mem_map.mp h3
      cases s with
      | none => exact hs
      | some x => exact absurd hse (by simp)
    · intro s hs
      have hm := h4 (Option.map σ.f s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
      cases s with
      | none => trivial
      | some x =>
        show x < r.data
        have hx : σ.f x < r.data := hm
        have := σ.gbound _ hx
        rwa [σ.fg] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, List.mem_map.mpr ⟨none, h3, rfl⟩, ?_⟩
    intro s hs
    obtain ⟨t, ht, hte⟩ := List.mem_map.mp hs
    have hm := h4 t ht
    cases t with
    | none => exact hte ▸ trivial
    | some x =>
      have hx : x < r.data := hm
      have : σ.f x < r.data := σ.fbound _ hx
      exact hte ▸ this

/-- The inverse renaming undoes the context renaming. -/
theorem mapCtx4_f_g {n : Nat} (σ : Ren4 n) (c : Ctx4) :
    mapCtx4 σ.f (mapCtx4 σ.g c) = c := by
  simp only [mapCtx4, List.map_map]
  have hfun : (Option.map σ.f ∘ Option.map σ.g) = (fun s : Option Nat => s) := by
    funext s; cases s with
    | none => rfl
    | some x => show Option.map σ.f (some (σ.g x)) = some x
                rw [Option.map]; exact congrArg some (σ.gf x)
  rw [hfun]
  simp

/-- A bijective datum renaming that keeps the admitted range preserves collapse, in both directions. The datum arguments `d`, `d'` are arbitrary naturals; no ordering of the requirements is assumed. -/
theorem collapsed4_mapData {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    (d d' : Nat) :
    collapsed4 (mapData4 σ.f r) (σ.f d) (σ.f d') ↔ collapsed4 r d d' := by
  constructor
  · intro h c hc
    have hwf := (wfCtx4_mapData σ r hn c).mpr hc
    have hh := h (mapCtx4 σ.f c) hwf
    rw [plug4_mapCtx4, plug4_mapCtx4] at hh
    rwa [derivable4_mapData σ.f_inj, derivable4_mapData σ.f_inj] at hh
  · intro h c' hc'
    have hc : mapCtx4 σ.f (mapCtx4 σ.g c') = c' := mapCtx4_f_g σ c'
    have hwf : wfCtx4 r (mapCtx4 σ.g c') := by
      rw [← wfCtx4_mapData σ r hn (mapCtx4 σ.g c'), hc]; exact hc'
    have hh := h (mapCtx4 σ.g c') hwf
    have e1 : plug4 c' (σ.f d) = mapInst4 σ.f (plug4 (mapCtx4 σ.g c') d) := by
      rw [← plug4_mapCtx4, hc]
    have e2 : plug4 c' (σ.f d') = mapInst4 σ.f (plug4 (mapCtx4 σ.g c') d') := by
      rw [← plug4_mapCtx4, hc]
    rw [e1, e2, derivable4_mapData σ.f_inj, derivable4_mapData σ.f_inj]
    exact hh

/-- A bijective datum renaming that keeps the admitted range preserves separability, in both directions. -/
theorem separable4_mapData {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    (d d' : Nat) :
    separable4 (mapData4 σ.f r) (σ.f d) (σ.f d') ↔ separable4 r d d' := by
  rw [separable4_iff_not_collapsed4, separable4_iff_not_collapsed4, collapsed4_mapData σ r hn]


/-- The collapsed-pair count over a candidate list is invariant under datum renaming; the decider is `collapsed4Bool` of Omega, no caller-supplied decider. -/
theorem collapsedCount4_mapData {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    (L : List (Nat × Nat)) :
    (L.map (fun x => (σ.f x.1, σ.f x.2))).countP
        (fun x => collapsed4Bool (mapData4 σ.f r) x.1 x.2) =
      L.countP (fun x => collapsed4Bool r x.1 x.2) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hstep : collapsed4Bool (mapData4 σ.f r) (σ.f a.1) (σ.f a.2) = collapsed4Bool r a.1 a.2 := by
      apply Bool.eq_iff_iff.mpr
      rw [← collapsed4_iff_collapsed4Bool, ← collapsed4_iff_collapsed4Bool]
      exact collapsed4_mapData σ r hn a.1 a.2
    simp only [List.map_cons, List.countP_cons, ih, hstep]

/-! ## Bijective form renaming -/

/-- Permute a list of form arities: position `j` of the result holds the arity at old position `g j`. -/
def permForms4 (g : Nat → Nat) (forms : List Nat) : List Nat :=
  (List.range forms.length).map (fun j => forms.getD (g j) 0)

/-- Permuting a form list keeps its length. -/
theorem permForms4_length (g : Nat → Nat) (forms : List Nat) :
    (permForms4 g forms).length = forms.length := by
  simp [permForms4]

/-- Reading position `j` of the permuted list reads position `g j` of the original, for `j` in range. -/
theorem permForms4_getD (g : Nat → Nat) (forms : List Nat) {j : Nat}
    (hj : j < forms.length) :
    (permForms4 g forms).getD j 0 = forms.getD (g j) 0 := by
  unfold permForms4
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hrange : (List.range forms.length)[j]? = some j := by
    simp [hj]
  rw [hrange]
  rfl

/-- Rename the form index of an instance. -/
def mapInstForm4 (φ : Nat → Nat) (p : Inst4) : Inst4 := (φ p.1, p.2)

/-- Rename the form index of a context. -/
def mapCtxForm4 (φ : Nat → Nat) (c : Ctx4) : Ctx4 := ⟨φ c.form, c.slots⟩

/-- The form action on a regime: arities permuted, instance form indices renamed; data and requirements untouched. -/
def renameForms4 (r : Regime4) (τ : Ren4 r.forms.length) : Regime4 :=
  { r with forms := permForms4 τ.g r.forms, insts := r.insts.map (mapInstForm4 τ.f) }

/-- Form renaming of instances by an injective map is injective. -/
theorem mapInstForm4_inj {φ : Nat → Nat} (hφ : ∀ {x y}, φ x = φ y → x = y)
    {i j : Inst4} (h : mapInstForm4 φ i = mapInstForm4 φ j) : i = j := by
  obtain ⟨a, l⟩ := i
  obtain ⟨b, m⟩ := j
  simp only [mapInstForm4, Prod.mk.injEq] at h
  have h1 : a = b := hφ h.1
  subst h1; rw [h.2]

/-- Derivability transports under a form renaming. -/
theorem derivable4_renameForms (r : Regime4) (τ : Ren4 r.forms.length) (i : Inst4) :
    derivable4 (renameForms4 r τ) (mapInstForm4 τ.f i) ↔ derivable4 r i := by
  unfold derivable4
  constructor
  · intro hm
    obtain ⟨j, hj, hij⟩ := List.mem_map.mp hm
    exact mapInstForm4_inj τ.f_inj hij ▸ hj
  · intro hm
    exact List.mem_map.mpr ⟨i, hm, rfl⟩

/-- Well-formed contexts transport under a form renaming; the arity step is the crux. -/
theorem wfCtx4_renameForms (r : Regime4) (τ : Ren4 r.forms.length) (c : Ctx4) :
    wfCtx4 (renameForms4 r τ) (mapCtxForm4 τ.f c) ↔ wfCtx4 r c := by
  simp only [wfCtx4, mapCtxForm4, renameForms4, permForms4_length]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hcf : c.form < r.forms.length := by
      have := τ.gbound _ h1
      rwa [τ.fg] at this
    refine ⟨hcf, ?_, h3, h4⟩
    rw [h2, permForms4_getD τ.g r.forms (τ.fbound c.form hcf), τ.fg]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨τ.fbound c.form h1, ?_, h3, h4⟩
    rw [h2, permForms4_getD τ.g r.forms (τ.fbound c.form h1), τ.fg]

/-- The inverse form renaming undoes the context form renaming. -/
theorem mapCtxForm4_f_g {n : Nat} (τ : Ren4 n) (c : Ctx4) :
    mapCtxForm4 τ.f (mapCtxForm4 τ.g c) = c := by
  simp [mapCtxForm4, τ.gf]

/-- A bijective form renaming preserves collapse, in both directions; the datum pair is untouched. -/
theorem collapsed4_renameForms (r : Regime4) (τ : Ren4 r.forms.length) (d d' : Nat) :
    collapsed4 (renameForms4 r τ) d d' ↔ collapsed4 r d d' := by
  constructor
  · intro h c hc
    have hwf := (wfCtx4_renameForms r τ c).mpr hc
    have hh := h (mapCtxForm4 τ.f c) hwf
    change derivable4 _ (mapInstForm4 τ.f (plug4 c d)) ↔ derivable4 _ (mapInstForm4 τ.f (plug4 c d')) at hh
    rwa [derivable4_renameForms, derivable4_renameForms] at hh
  · intro h c' hc'
    have hc : mapCtxForm4 τ.f (mapCtxForm4 τ.g c') = c' := mapCtxForm4_f_g τ c'
    have hwf : wfCtx4 r (mapCtxForm4 τ.g c') := by
      rw [← wfCtx4_renameForms r τ (mapCtxForm4 τ.g c'), hc]; exact hc'
    have hh := h (mapCtxForm4 τ.g c') hwf
    have e1 : plug4 c' d = mapInstForm4 τ.f (plug4 (mapCtxForm4 τ.g c') d) := by
      simp only [plug4, mapInstForm4, mapCtxForm4, τ.gf]
    have e2 : plug4 c' d' = mapInstForm4 τ.f (plug4 (mapCtxForm4 τ.g c') d') := by
      simp only [plug4, mapInstForm4, mapCtxForm4, τ.gf]
    rw [e1, e2, derivable4_renameForms, derivable4_renameForms]
    exact hh

/-- A bijective form renaming preserves separability, in both directions. -/
theorem separable4_renameForms (r : Regime4) (τ : Ren4 r.forms.length) (d d' : Nat) :
    separable4 (renameForms4 r τ) d d' ↔ separable4 r d d' := by
  rw [separable4_iff_not_collapsed4, separable4_iff_not_collapsed4, collapsed4_renameForms r τ]

/-- The combined action: datum renaming `π` after which forms are renamed by `φ`. -/
def relabel4 (r : Regime4) (π : Ren4 r.data) (φ : Ren4 r.forms.length) : Regime4 :=
  renameForms4 (mapData4 π.f r) φ

/-- The combined datum and form renaming preserves collapse, with the datum pair carried by `π` only. No ordering hypothesis on the requirements. -/
theorem collapsed4_relabel4 (r : Regime4) (π : Ren4 r.data) (φ : Ren4 r.forms.length)
    (d d' : Nat) :
    collapsed4 (relabel4 r π φ) (π.f d) (π.f d') ↔ collapsed4 r d d' := by
  unfold relabel4
  rw [collapsed4_renameForms (mapData4 π.f r) φ]
  exact collapsed4_mapData π r rfl d d'

/-- The combined renaming preserves separability. -/
theorem separable4_relabel4 (r : Regime4) (π : Ren4 r.data) (φ : Ren4 r.forms.length)
    (d d' : Nat) :
    separable4 (relabel4 r π φ) (π.f d) (π.f d') ↔ separable4 r d d' := by
  rw [separable4_iff_not_collapsed4, separable4_iff_not_collapsed4, collapsed4_relabel4]

/-- A regime is `Iso4` to its relabelling. The ordering hypothesis `hord` on the requirements is needed (see `relabel4Iso_needs_ordered`) and is used in `reqs_bwd`. -/
def relabel4Iso (r : Regime4) (π : Ren4 r.data) (φ : Ren4 r.forms.length)
    (hord : ∀ q ∈ r.reqs, q.1 ≤ q.2) : Iso4 r (relabel4 r π φ) where
  dmap := π.f
  dinv := π.g
  fmap := φ.f
  finv := φ.g
  dmap_lt := fun d hd => by
    have : π.f d < r.data := π.fbound d (List.mem_range.mp hd)
    simpa [relabel4, renameForms4, mapData4] using this
  dinv_lt := fun d hd => by
    have hd' : d < r.data := by simpa [relabel4, renameForms4, mapData4] using hd
    exact π.gbound d hd'
  dinv_dmap := fun d _ => π.fg d
  dmap_dinv := fun d _ => π.gf d
  fmap_lt := fun f hf => by
    have : φ.f f < r.forms.length := φ.fbound f (List.mem_range.mp hf)
    simpa [relabel4, renameForms4, mapData4, permForms4_length] using this
  finv_lt := fun f hf => by
    have hf' : f < r.forms.length := by
      simpa [relabel4, renameForms4, mapData4, permForms4_length] using hf
    exact φ.gbound f hf'
  finv_fmap := fun f _ => φ.fg f
  fmap_finv := fun f _ => φ.gf f
  arity := fun f hf => by
    have hf' := List.mem_range.mp hf
    show (permForms4 φ.g r.forms).getD (φ.f f) 0 = r.forms.getD f 0
    rw [permForms4_getD φ.g r.forms (φ.fbound f hf'), φ.fg]
  insts_fwd := fun p hp => by
    show (φ.f p.1, p.2.map π.f) ∈ (r.insts.map (mapInst4 π.f)).map (mapInstForm4 φ.f)
    exact List.mem_map.mpr ⟨mapInst4 π.f p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  insts_bwd := fun p hp => by
    obtain ⟨p1, hp1, hp1e⟩ := List.mem_map.mp hp
    obtain ⟨p0, hp0, hp0e⟩ := List.mem_map.mp hp1
    subst hp1e; subst hp0e
    have e : (φ.g (mapInstForm4 φ.f (mapInst4 π.f p0)).1,
        (mapInstForm4 φ.f (mapInst4 π.f p0)).2.map π.g) = p0 := by
      obtain ⟨a, l⟩ := p0
      simp only [mapInstForm4, mapInst4, φ.fg, List.map_map, Prod.mk.injEq, true_and]
      conv => rhs; rw [← List.map_id l]
      exact List.map_congr_left (fun x _ => π.fg x)
    show (φ.g (mapInstForm4 φ.f (mapInst4 π.f p0)).1,
        (mapInstForm4 φ.f (mapInst4 π.f p0)).2.map π.g) ∈ r.insts
    rw [e]; exact hp0
  reqs_fwd := fun q hq => by
    show sortPair4 (π.f q.1, π.f q.2) ∈ r.reqs.map (mapReq4 π.f)
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  reqs_bwd := fun q hq => by
    obtain ⟨q0, hq0, hq0e⟩ := List.mem_map.mp hq
    show sortPair4 (π.g q.1, π.g q.2) ∈ r.reqs
    rw [← hq0e]
    show sortPair4 (π.g (sortPair4 (π.f q0.1, π.f q0.2)).1,
      π.g (sortPair4 (π.f q0.1, π.f q0.2)).2) ∈ r.reqs
    rw [sortPair4_comp π.g, π.fg, π.fg]
    have : sortPair4 (q0.1, q0.2) = q0 := by
      rw [sortPair4_of_le (hord q0 hq0)]
    rw [this]; exact hq0


/-! ## Response step under datum renaming -/

/-- Extend a map below `n` by the identity at and above `n`, so a renaming can act on data admitted later by a response. -/
def padF4 (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < n then f x else x

/-- Below `n` the padded map agrees with the map. -/
theorem padF4_lt {n : Nat} (f : Nat → Nat) {x : Nat} (h : x < n) : padF4 n f x = f x := by
  simp [padF4, h]

/-- At and above `n` the padded map is the identity. -/
theorem padF4_ge {n : Nat} (f : Nat → Nat) {x : Nat} (h : ¬ x < n) : padF4 n f x = x := by
  simp [padF4, h]

/-- A renaming of `[0, n)` padded to a renaming of `[0, m)` for `n ≤ m`. -/
def Ren4.pad {n : Nat} (σ : Ren4 n) (m : Nat) (hm : n ≤ m) : Ren4 m where
  f := padF4 n σ.f
  g := padF4 n σ.g
  fg := fun x => by
    by_cases h : x < n
    · rw [padF4_lt _ h, padF4_lt _ (σ.fbound x h), σ.fg]
    · rw [padF4_ge _ h, padF4_ge _ h]
  gf := fun x => by
    by_cases h : x < n
    · rw [padF4_lt _ h, padF4_lt _ (σ.gbound x h), σ.gf]
    · rw [padF4_ge _ h, padF4_ge _ h]
  fbound := fun x hx => by
    by_cases h : x < n
    · rw [padF4_lt _ h]; exact Nat.lt_of_lt_of_le (σ.fbound x h) hm
    · rwa [padF4_ge _ h]
  gbound := fun x hx => by
    by_cases h : x < n
    · rw [padF4_lt _ h]; exact Nat.lt_of_lt_of_le (σ.gbound x h) hm
    · rwa [padF4_ge _ h]

/-- The padded map keeps every range `[0, m)` with `n ≤ m`, in both directions. -/
theorem padF4_lt_iff {n : Nat} (σ : Ren4 n) {m : Nat} (hm : n ≤ m) (x : Nat) :
    x < m ↔ padF4 n σ.f x < m := by
  constructor
  · intro hx; exact (σ.pad m hm).fbound x hx
  · intro hx
    have := (σ.pad m hm).gbound _ hx
    have e := (σ.pad m hm).fg x
    rw [show (σ.pad m hm).f x = padF4 n σ.f x from rfl] at e
    rwa [e] at this

/-- Rename the datum indices mentioned by a response item. -/
def mapItem4 (f : Nat → Nat) : Item4 → Item4
  | .newDatum => .newDatum
  | .newForm a => .newForm a
  | .newInst fm args => .newInst fm (args.map f)

/-- Item renaming by a left inverse undoes item renaming. -/
theorem mapItem4_inv {f g : Nat → Nat} (h : ∀ x, f (g x) = x) (it : Item4) :
    mapItem4 f (mapItem4 g it) = it := by
  cases it with
  | newDatum => rfl
  | newForm a => rfl
  | newInst fm args =>
    simp only [mapItem4, List.map_map]
    conv => rhs; rw [← List.map_id args]
    exact congrArg (Item4.newInst fm) (List.map_congr_left (fun x _ => h x))

/-- Inserting a new element commutes with an injective map. -/
theorem insertNew4_map {g : Inst4 → Inst4} (hg : ∀ {x y}, g x = g y → x = y)
    (l : List Inst4) (a : Inst4) :
    insertNew4 (l.map g) (g a) = (insertNew4 l a).map g := by
  unfold insertNew4
  by_cases h : a ∈ l
  · have h' : g a ∈ l.map g := List.mem_map.mpr ⟨a, h, rfl⟩
    simp [h, h']
  · have h' : g a ∉ l.map g := fun hm => by
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
      exact h (hg hba ▸ hb)
    simp [h, h']

/-- Applying an item commutes with datum renaming that keeps the range `[0, n)`; the argument admission guard transports because the renaming keeps the range. -/
theorem applyItem4_mapData {n : Nat} {f : Nat → Nat} (hinj : ∀ {x y}, f x = f y → x = y)
    (hb : ∀ x, x < n ↔ f x < n) (r : Regime4) (hn : r.data = n) (it : Item4) :
    applyItem4 (mapData4 f r) (mapItem4 f it) = (applyItem4 r it).map (mapData4 f) := by
  cases it with
  | newDatum => rfl
  | newForm a =>
    by_cases ha : 1 ≤ a
    · simp [applyItem4, mapItem4, ha, mapData4]
    · simp [applyItem4, mapItem4, ha]
  | newInst fm args =>
    have hcond : (fm < (mapData4 f r).forms.length ∧
          (args.map f).length = (mapData4 f r).forms.getD fm 0 ∧
          (∀ x ∈ args.map f, x < (mapData4 f r).data)) ↔
        (fm < r.forms.length ∧ args.length = r.forms.getD fm 0 ∧ (∀ x ∈ args, x < r.data)) := by
      simp only [mapData4, List.length_map]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun x hx => ?_⟩
        rw [hn, hb]
        exact hn ▸ h3 (f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [hn]
        exact (hb y).mp (hn ▸ h3 y hy)
    by_cases hc : (fm < r.forms.length ∧ args.length = r.forms.getD fm 0 ∧ (∀ x ∈ args, x < r.data))
    · have hc' := hcond.mpr hc
      simp only [applyItem4, mapItem4]
      rw [if_pos hc', if_pos hc]
      simp only [Option.map_some, mapData4]
      have := insertNew4_map (g := mapInst4 f) (fun h => mapInst4_inj hinj h) r.insts (fm, args)
      simp only [mapInst4] at this
      rw [this]
    · have hc' : ¬ (fm < (mapData4 f r).forms.length ∧
          (args.map f).length = (mapData4 f r).forms.getD fm 0 ∧
          (∀ x ∈ args.map f, x < (mapData4 f r).data)) := fun h => hc (hcond.mp h)
      simp only [applyItem4, mapItem4]
      rw [if_neg hc', if_neg hc]
      rfl

/-- Applying an item never lowers the datum count. -/
theorem applyItem4_data_le {r s : Regime4} {it : Item4} (h : applyItem4 r it = some s) :
    r.data ≤ s.data := by
  cases it with
  | newDatum => simp only [applyItem4, Option.some.injEq] at h; subst h; exact Nat.le_succ _
  | newForm a =>
    simp only [applyItem4] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _
    · cases h
  | newInst fm args =>
    simp only [applyItem4] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _
    · cases h

/-- Unfolding a response one item at a time. -/
theorem applyDelta4_cons (r : Regime4) (it : Item4) (δ : List Item4) :
    applyDelta4 r (it :: δ) = (applyItem4 r it).bind (fun r1 => applyDelta4 r1 δ) := by
  cases h : applyItem4 r it <;> simp [applyDelta4, List.foldlM, h]

/-- Applying a response never lowers the datum count. -/
theorem applyDelta4_data_le {δ : List Item4} : ∀ {r s : Regime4},
    applyDelta4 r δ = some s → r.data ≤ s.data := by
  induction δ with
  | nil => intro r s h; change some r = some s at h; simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | cons it δ ih =>
    intro r s h
    rw [applyDelta4_cons] at h
    cases h1 : applyItem4 r it with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h
      exact Nat.le_trans (applyItem4_data_le h1) (ih h)

/-- Applying a whole response commutes with a range-keeping injective renaming, as long as the renaming keeps every range from `n` upward (the padded renaming does). -/
theorem applyDelta4_mapData {n : Nat} {f : Nat → Nat} (hinj : ∀ {x y}, f x = f y → x = y)
    (hb : ∀ m, n ≤ m → ∀ x, x < m ↔ f x < m) (δ : List Item4) :
    ∀ (r : Regime4), n ≤ r.data →
      applyDelta4 (mapData4 f r) (δ.map (mapItem4 f)) = (applyDelta4 r δ).map (mapData4 f) := by
  induction δ with
  | nil => intro r _; rfl
  | cons it δ ih =>
    intro r hr
    rw [List.map_cons, applyDelta4_cons, applyDelta4_cons,
      applyItem4_mapData hinj (hb r.data hr) r rfl it]
    cases h1 : applyItem4 r it with
    | none => rfl
    | some r1 =>
      simp only [Option.map_some, Option.bind_some]
      exact ih r1 (Nat.le_trans hr (applyItem4_data_le h1))


/-- A response step of `Regime4` at a collapsed pair: the response applies and makes the pair separable together with every stored requirement pair. This is `validResponse4` plus the collapse and range guard and the named child; the legacy imposition of the pair into the requirement store is not carried (Regime4 has no such step). -/
def respondStep4 (r : Regime4) (i j : Nat) (δ : List Item4) (s : Regime4) : Prop :=
  i < r.data ∧ j < r.data ∧ collapsed4 r i j ∧ applyDelta4 r δ = some s ∧
  separable4 s i j ∧ ∀ q ∈ r.reqs, separable4 s q.1 q.2

/-- A response step is a `validResponse4`. -/
theorem respondStep4_validResponse4 {r s : Regime4} {i j : Nat} {δ : List Item4}
    (h : respondStep4 r i j δ s) : validResponse4 r i j δ :=
  ⟨s, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Separability of the sorted pair is separability of the pair. -/
theorem separable4_sortPair4 {t : Regime4} {x y : Nat} :
    separable4 t (sortPair4 (x, y)).1 (sortPair4 (x, y)).2 ↔ separable4 t x y := by
  unfold sortPair4
  by_cases h : x ≤ y
  · simp [h]
  · simp only [h, if_false]
    exact ⟨separable4_symm, separable4_symm⟩

/-- A datum renaming carries every response step onto a response step: the renamed regime takes the renamed pair, the renamed response, and ends in the renamed child. The renaming is the padded one at both levels, so no well-formedness of `r` is assumed. -/
theorem respondStep4_rename_fwd {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    {i j : Nat} {δ : List Item4} {s : Regime4} (h : respondStep4 r i j δ s) :
    respondStep4 (mapData4 (padF4 n σ.f) r) (padF4 n σ.f i) (padF4 n σ.f j)
      (δ.map (mapItem4 (padF4 n σ.f))) (mapData4 (padF4 n σ.f) s) := by
  obtain ⟨hi, hj, hcol, happ, hsep, hreq⟩ := h
  have hle : n ≤ r.data := hn ▸ Nat.le_refl n
  have hsd : n ≤ s.data := Nat.le_trans hle (applyDelta4_data_le happ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show padF4 n σ.f i < r.data
    rw [hn]; exact (padF4_lt_iff σ (Nat.le_refl n) i).mp (hn ▸ hi)
  · show padF4 n σ.f j < r.data
    rw [hn]; exact (padF4_lt_iff σ (Nat.le_refl n) j).mp (hn ▸ hj)
  · exact (collapsed4_mapData (σ.pad n (Nat.le_refl n)) r hn i j).mpr hcol
  · rw [applyDelta4_mapData (f := padF4 n σ.f) (fun h => (σ.pad n (Nat.le_refl n)).f_inj h)
      (fun m hm x => padF4_lt_iff σ hm x) δ r hle, happ]
    rfl
  · exact (separable4_mapData (σ.pad s.data hsd) s rfl i j).mpr hsep
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact separable4_sortPair4.mpr
      ((separable4_mapData (σ.pad s.data hsd) s rfl q.1 q.2).mpr (hreq q hq))

/-- Every response step of the renamed regime is the image of a response step of `r`. An iff with an arbitrary child is not stated: the requirement action re-sorts pairs and is not injective on regimes with unordered requirements. -/
theorem respondStep4_image_total {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    {i' j' : Nat} {δ' : List Item4} {s' : Regime4}
    (h : respondStep4 (mapData4 (padF4 n σ.f) r) i' j' δ' s') :
    ∃ i j δ s, respondStep4 r i j δ s ∧ i' = padF4 n σ.f i ∧ j' = padF4 n σ.f j ∧
      δ' = δ.map (mapItem4 (padF4 n σ.f)) ∧ s' = mapData4 (padF4 n σ.f) s := by
  have hle : n ≤ r.data := hn ▸ Nat.le_refl n
  let P := σ.pad n (Nat.le_refl n)
  obtain ⟨i, rfl⟩ : ∃ i, i' = P.f i := ⟨P.g i', (P.gf i').symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, j' = P.f j := ⟨P.g j', (P.gf j').symm⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, δ' = δ.map (mapItem4 P.f) :=
    ⟨δ'.map (mapItem4 P.g), by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id δ']
      exact List.map_congr_left (fun it _ => (mapItem4_inv P.gf it).symm)⟩
  obtain ⟨hi, hj, hcol, happ, hsep, hreq⟩ := h
  rw [show mapItem4 P.f = mapItem4 (padF4 n σ.f) from rfl,
    applyDelta4_mapData (f := padF4 n σ.f) (fun h => P.f_inj h)
      (fun m hm x => padF4_lt_iff σ hm x) δ r hle] at happ
  cases hA : applyDelta4 r δ with
  | none => rw [hA] at happ; cases happ
  | some s =>
    rw [hA] at happ
    simp only [Option.map_some, Option.some.injEq] at happ
    have hsd : n ≤ s.data := Nat.le_trans hle (applyDelta4_data_le hA)
    subst happ
    refine ⟨i, j, δ, s, ⟨?_, ?_, ?_, hA, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · have hi2 : padF4 n σ.f i < r.data := hi
      rw [hn] at hi2 ⊢
      exact (padF4_lt_iff σ (Nat.le_refl n) i).mpr hi2
    · have hj2 : padF4 n σ.f j < r.data := hj
      rw [hn] at hj2 ⊢
      exact (padF4_lt_iff σ (Nat.le_refl n) j).mpr hj2
    · exact (collapsed4_mapData P r hn i j).mp hcol
    · exact (separable4_mapData (σ.pad s.data hsd) s rfl i j).mp hsep
    · intro q hq
      have := hreq (mapReq4 (padF4 n σ.f) q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (separable4_mapData (σ.pad s.data hsd) s rfl q.1 q.2).mp
        (separable4_sortPair4.mp this)

/-- For a regime whose instance arguments and requirement entries lie in `[0, n)`, padding does not change its renaming. -/
theorem mapData4_pad_eq {n : Nat} (σ : Ren4 n) (r : Regime4)
    (hinst : ∀ p ∈ r.insts, ∀ a ∈ p.2, a < n)
    (hreq : ∀ q ∈ r.reqs, q.1 < n ∧ q.2 < n) :
    mapData4 (padF4 n σ.f) r = mapData4 σ.f r := by
  unfold mapData4
  congr 1
  · apply List.map_congr_left
    intro p hp
    unfold mapInst4
    congr 1
    apply List.map_congr_left
    intro a ha
    exact padF4_lt _ (hinst p hp a ha)
  · apply List.map_congr_left
    intro q hq
    unfold mapReq4
    rw [padF4_lt _ (hreq q hq).1, padF4_lt _ (hreq q hq).2]

/-- The legacy-shaped form of `respondStep4_rename_fwd`: instance arguments and requirements in range (the legacy `hinst`, `hreq`, both used) so that the renamed regime is the plain `mapData4 σ.f r`. -/
theorem respondStep4_rename_fwd_wf {n : Nat} (σ : Ren4 n) (r : Regime4) (hn : r.data = n)
    (hinst : ∀ p ∈ r.insts, ∀ a ∈ p.2, a < n)
    (hreq : ∀ q ∈ r.reqs, q.1 < n ∧ q.2 < n)
    {i j : Nat} {δ : List Item4} {s : Regime4} (h : respondStep4 r i j δ s) :
    respondStep4 (mapData4 σ.f r) (σ.f i) (σ.f j)
      (δ.map (mapItem4 (padF4 n σ.f))) (mapData4 (padF4 n σ.f) s) := by
  have hi : i < n := hn ▸ h.1
  have hj : j < n := hn ▸ h.2.1
  have := respondStep4_rename_fwd σ r hn h
  rwa [mapData4_pad_eq σ r hinst hreq, padF4_lt _ hi, padF4_lt _ hj] at this


/-! ## Negative fixtures and concrete instances -/

/-- The identity renaming. -/
def ren4Id (n : Nat) : Ren4 n where
  f := id
  g := id
  fg := fun _ => rfl
  gf := fun _ => rfl
  fbound := fun _ hx => hx
  gbound := fun _ hx => hx

/-- An isomorphism sends a requirement to an ordered requirement of the target. -/
theorem iso4_reqs_fwd_ordered {r s : Regime4} (h : Iso4 r s) {q : Nat × Nat}
    (hq : q ∈ r.reqs) : ∃ q' ∈ s.reqs, q'.1 ≤ q'.2 :=
  ⟨_, h.reqs_fwd q hq, sortPair4_ordered _⟩

/-- An isomorphism sends a requirement of the target back to an ordered requirement of the source. -/
theorem iso4_reqs_bwd_ordered {r s : Regime4} (h : Iso4 r s) {q : Nat × Nat}
    (hq : q ∈ s.reqs) : ∃ q' ∈ r.reqs, q'.1 ≤ q'.2 :=
  ⟨_, h.reqs_bwd q hq, sortPair4_ordered _⟩

/-- Two data, one unary form, no instances, one unordered requirement `(1, 0)`. -/
def unorderedReqs4 : Regime4 := ⟨2, [1], [], [(1, 0)]⟩

/-- Negative fixture: a regime with an unordered requirement has no `Iso4` to itself, so `iso4Refl` needs its ordering hypothesis. -/
theorem unordered_reqs_no_self_iso4 : ¬ Nonempty (Iso4 unorderedReqs4 unorderedReqs4) := by
  rintro ⟨h⟩
  obtain ⟨q', hq', ho⟩ := iso4_reqs_fwd_ordered h (q := (1, 0)) (by decide)
  have : q' = (1, 0) := by simpa [unorderedReqs4] using hq'
  subst this
  exact absurd ho (by decide)

/-- Negative fixture: without ordered requirements the conclusion of `relabel4Iso` fails, even for the identity renaming. -/
theorem relabel4Iso_needs_ordered :
    ¬ Nonempty (Iso4 unorderedReqs4
      (relabel4 unorderedReqs4 (ren4Id 2) (ren4Id 1))) := by
  rintro ⟨h⟩
  have hmem : (0, 1) ∈ (relabel4 unorderedReqs4 (ren4Id 2) (ren4Id 1)).reqs := by decide
  obtain ⟨q', hq', ho⟩ := iso4_reqs_bwd_ordered h hmem
  have : q' = (1, 0) := by simpa [unorderedReqs4] using hq'
  subst this
  exact absurd ho (by decide)

/-- Collapse transport under the identity relabelling holds on the unordered-requirement regime, where `Iso4` does not: the ordering is needed for isomorphism, not for collapse. -/
theorem collapse_transport_without_ordered_reqs :
    collapsed4 (relabel4 unorderedReqs4 (ren4Id 2) (ren4Id 1))
        ((ren4Id 2).f 0) ((ren4Id 2).f 1) ∧
      collapsed4 unorderedReqs4 0 1 := by
  refine ⟨?_, ?_⟩
  · exact (collapsed4_relabel4 unorderedReqs4 (ren4Id 2) (ren4Id 1) 0 1).mpr (by decide)
  · decide

/-- Two data, one unary form, one instance naming datum 0: datum 0 is derivable in the hole context and datum 1 is not. -/
def markedDatum4 : Regime4 := ⟨2, [1], [(0, [0])], []⟩

/-- Negative fixture, decided: for the constant map the renamed regime collapses the images (both `0`) while the original separates `0` and `1`, so bijectivity is needed. -/
theorem non_injective_does_not_transport :
    collapsed4 (mapData4 (fun _ => 0) markedDatum4) ((fun _ => 0) 0) ((fun _ => 0) 1) ∧
      ¬ collapsed4 markedDatum4 0 1 := by
  decide

/-- Four data, one unary form, instances marking data 2 and 3; the collapse classes are `{0,1}` and `{2,3}`. -/
def regime4Least : Regime4 := ⟨4, [1], [(0, [2]), (0, [3])], []⟩

/-- The double transposition 0 and 2, 1 and 3. -/
def swap02_13 (x : Nat) : Nat :=
  if x = 0 then 2 else if x = 1 then 3 else if x = 2 then 0 else if x = 3 then 1 else x

/-- The double transposition as a renaming of `[0, 4)`. -/
def ren4Swap02_13 : Ren4 4 where
  f := swap02_13
  g := swap02_13
  fg := fun x => by unfold swap02_13; split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> omega
  gf := fun x => by unfold swap02_13; split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> omega
  fbound := by decide
  gbound := by decide

/-- All pairs `(i, j)` with `i < j < n`, in lexicographic order. -/
def pairsLt4 (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => ((List.range n).filter (fun j => i < j)).map (fun j => (i, j)))

/-- The index-least collapsed pair, found by lexicographic search (a chosen selection policy). -/
def leastCollapsedPair4 (r : Regime4) : Option (Nat × Nat) :=
  (pairsLt4 r.data).find? (fun p => collapsed4Bool r p.1 p.2)

/-- The collapse relation is congruent but the index-least selection is not: the regime and its renaming both have `(0, 1)` as least collapsed pair, while the renaming carries `(0, 1)` to `(2, 3)`. -/
theorem least_pair_selection_not_congruent :
    collapsed4 regime4Least 0 1 ∧
    collapsed4 (mapData4 ren4Swap02_13.f regime4Least) (ren4Swap02_13.f 0) (ren4Swap02_13.f 1) ∧
    leastCollapsedPair4 regime4Least = some (0, 1) ∧
    leastCollapsedPair4 (mapData4 ren4Swap02_13.f regime4Least) = some (0, 1) ∧
    (ren4Swap02_13.f 0, ren4Swap02_13.f 1) ≠ (0, 1) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  exact (collapsed4_mapData ren4Swap02_13 regime4Least rfl 0 1).mpr (by decide)

/-- Instance of `separable4_iso4` on the existing isomorphism `iso4U1U0`: a separation of `U1_4` is carried to `U0_4`. -/
theorem iso4_transport_example :
    separable4 U1_4 0 1 ∧ separable4 U0_4 1 0 := by
  refine ⟨by decide, ?_⟩
  exact (separable4_iso4 iso4U1U0 (d := 0) (d' := 1) (by decide) (by decide)).mpr (by decide)

/-- Instance of `iso4Symm` and `iso4Trans`: the composite of `iso4U1U0` with its symmetric is an isomorphism `U0_4` to `U0_4` fixing both data. -/
theorem iso4_symm_trans_example :
    ∃ h : Iso4 U0_4 U0_4, ∀ d, d < 2 → h.dmap d = d :=
  ⟨iso4Trans (iso4Symm iso4U1U0) iso4U1U0, by decide⟩

/-- A concrete response step: the pair `(0, 1)` of `R2L4`, answered by a unary form and the instance `(0, [0])`, gives `U0_4`. -/
theorem respondStep4_example :
    respondStep4 R2L4 0 1 [Item4.newForm 1, Item4.newInst 0 [0]] U0_4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The transposition of data 0 and 1 as a renaming of `[0, 2)`. -/
def ren4Swap01 : Ren4 2 where
  f := swap01_4
  g := swap01_4
  fg := fun x => by
    unfold swap01_4; split <;> simp_all <;> split <;> simp_all <;> omega
  gf := fun x => by
    unfold swap01_4; split <;> simp_all <;> split <;> simp_all <;> omega
  fbound := by decide
  gbound := by decide

/-- Instance of `respondStep4_rename_fwd` on the concrete step `respondStep4_example` under the transposition. -/
theorem respondStep4_rename_example :
    respondStep4 (mapData4 (padF4 2 swap01_4) R2L4) (padF4 2 swap01_4 0) (padF4 2 swap01_4 1)
      ([Item4.newForm 1, Item4.newInst 0 [0]].map (mapItem4 (padF4 2 swap01_4)))
      (mapData4 (padF4 2 swap01_4) U0_4) :=
  respondStep4_rename_fwd ren4Swap01 R2L4 rfl respondStep4_example

/-- A child of `R2L4` whose requirement store is the unordered pair `(1, 0)`. -/
def childUnordered4 : Regime4 := ⟨2, [1], [(0, [0])], [(1, 0)]⟩

/-- Negative fixture, decided: the image-total statement cannot be an iff over an arbitrary child.
Under the identity renaming, the renamed step ends in the image of `childUnordered4`, which equals
the image of `U0_4` (the requirement action re-sorts), yet `childUnordered4` is not a response of
`R2L4` to the same items. -/
theorem image_total_iff_fails :
    respondStep4 (mapData4 (padF4 2 (ren4Id 2).f) R2L4) (padF4 2 (ren4Id 2).f 0)
        (padF4 2 (ren4Id 2).f 1)
        ([Item4.newForm 1, Item4.newInst 0 [0]].map (mapItem4 (padF4 2 (ren4Id 2).f)))
        (mapData4 (padF4 2 (ren4Id 2).f) childUnordered4) ∧
      ¬ respondStep4 R2L4 0 1 [Item4.newForm 1, Item4.newInst 0 [0]] childUnordered4 := by
  refine ⟨?_, ?_⟩
  · have e : mapData4 (padF4 2 (ren4Id 2).f) childUnordered4 =
        mapData4 (padF4 2 (ren4Id 2).f) U0_4 := by decide
    rw [e]
    exact respondStep4_rename_fwd (ren4Id 2) R2L4 rfl respondStep4_example
  · intro h
    have := h.2.2.2.1
    revert this
    decide

/-- The datum map of an isomorphism `U1_4` to `U0_4` that swaps `0` and `1` and sends every other
datum to `0`. -/
def oddDmap4 (d : Nat) : Nat := if d = 0 then 1 else 0

/-- The swap of data 0 and 1 as an isomorphism `U1_4` to `U0_4`, with forward map `oddDmap4`
(it agrees with `swap01_4` on the range and differs outside it). -/
def iso4Odd : Iso4 U1_4 U0_4 where
  dmap := oddDmap4
  dinv := swap01_4
  fmap := id
  finv := id
  dmap_lt := by decide
  dinv_lt := by decide
  dinv_dmap := by decide
  dmap_dinv := by decide
  fmap_lt := by decide
  finv_lt := by decide
  finv_fmap := by decide
  fmap_finv := by decide
  arity := by decide
  insts_fwd := by decide
  insts_bwd := by decide
  reqs_fwd := by decide
  reqs_bwd := by decide

/-- Negative fixture, decided: the bound `d' < r.data` of `collapsed4_iso4` is needed. For `d' = 5`
outside the range, `U1_4` collapses `0` and `5` while the image pair is separated in `U0_4`. -/
theorem collapsed4_iso4_bound_needed :
    collapsed4 U1_4 0 5 ∧ ¬ collapsed4 U0_4 (iso4Odd.dmap 0) (iso4Odd.dmap 5) := by
  decide

end OmegaCodex.Regime4Renaming

#print axioms OmegaCodex.Regime4Renaming.collapsed4_iso4
#print axioms OmegaCodex.Regime4Renaming.collapse_transport_without_ordered_reqs
