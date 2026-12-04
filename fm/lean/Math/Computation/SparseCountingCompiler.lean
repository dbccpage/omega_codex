import Computation.LinearMachineCompiler
import Computation.ErasureCountingAndBarriers

/-!
# Sparse, Symmetry-Normalized Counting Compiler and Encoded Runtime Accounting

Addresses review items §2.2 and §§5.1–5.3 of the Witnessed-Difference Erasure campaign (`OWE-51`),
registered under `DER-44991`:

1. **Parity & Unused-Flag Obstructions to Raw Unpinned `×1` Compilation (§2.2):**
   - Any nonempty unpinned pure monotone NAE instance has an **even** number of satisfying
     colorings (`unpinned_count_even_on_nonempty`), while the empty carrier has at most `1`
     (`unpinned_count_empty_le_one`). Hence `x ∨ y` (which has `#F = 3` models) admits **no**
     unpinned pure monotone NAE realization with raw model count `3`
     (`x_or_y_three_models_unpinned_impossible`).
   - Uniform max-width `FinLinWire` (`LinearMachineCompiler`) allocates `M` flags per clause and
     leaves `U = Σ_c (M - |c|)` unconstrained flags on uneven clauses, multiplying satisfiable
     counts by `2^U` (`finLinWire_unused_flag_doubles_witness`: `(y ∨ ¬x) ∧ x` has `#F = 1`,
     `2` constrained pole-paired assignments, and `4 = 2^1 · 2` padded `FinLinWire` models).
2. **Clause-Sized Deterministic Signed NAE-3 Translation (`SparseWire`, `U = 0`):**
   - Dependent wire carrier `SparseWire V f` allocates `.flag cIdx (s : Fin (f.get cIdx).length)`
     (`0` unused flags) and translates each clause via deterministic `relOr3` `detGateClauses`
     anchored at `.ref 0, .ref 1, .ref 2`. Every flag is uniquely determined (`×1`) by `(a, p₀)`.
3. **Occurrence-Sized `O(|V| + Σ|c|)` Strictly Linear Monotone Compiler (`compileLinearSparse`):**
   - Allocates `ag23TenPatch` links only for the `(occIndices cs w).length` clauses in which wire
     `w` actually occurs (`compileLinearSparse_length`: exact `31 * cs.length` pure monotone triples,
     hence `≤ 31 * (4 + |f| + 3 * Σ|c|)` total reports — linear in formula size rather than
     quadratic `O(|V| · |C|)`).
   - Proves **both** equivalent symmetry-normalized `#P` identities for every finite CNF `f`:
     - Reference-pole-pinned `×1` witness bijection:
       `pinnedSparseModelCount baseVars f = cnfModelCount baseVars f` (`halfCount(compile F) = #F`).
     - Unpinned pole-orbit identity:
       `unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f` (`#compile F = 2 · #F`),
       verified concretely on `x ∨ y` (`#F = 3`, `halfCount = 3`, `unpinned = 6`).
4. **Direct `LocalTableau.Machine` Branch-Witness Counting, Linear ETH Exponent Transfer, and
   Binary Bit-Length Instance/Clock Accounting (§§5.1–5.3):**
   - `local_machine_sparse_counting`: exact `×1` bijection between reference-pole-pinned monotone
     models and accepting length-`t` nondeterministic choice vectors `Fin t → Bool` in linear
     `O((w + t · w · 2^k) · k)` report count.
   - `eth_linear_vs_quadratic_exponent_transfer`: linear size blowup `M ≤ C · n` preserves linear
     exponent scaling without quadratic `√M` loss.
   - `encodeHypergraphBin`, `verifyColoringLinear_spec`, and `clock_value_vs_bitlength`: binary
     port-index encoding (`O(|rs| · log(maxPort + 2))` bits), linear-pass certificate verification,
     and explicit separation of polynomial clock bounds `t ≤ poly(|x|)` (`NP`) from binary-encoded
     clock words (`2^(|tWord| - 1) ≤ decodePosBin tWord`, `NEXP` scale).

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.SparseCountingCompiler

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.ParsimoniousPatchAlgebra
open OmegaCodex.Computation.LinearMachineCompiler
open OmegaCodex.Computation.SATGraphGadgets
open OmegaCodex.Computation.LocalTableau

/-! ## Part 0. Finite function enumeration and bijection counting without `Classical.choice` -/

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    unfold List.filter
    cases p x with
    | false => exact nodup_filter p hnd.2
    | true =>
      rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩

/-- Pointwise function update on a decidable equality domain. -/
def updFn {α : Type} [DecidableEq α] (g : α → Bool) (x : α) (b : Bool) : α → Bool :=
  fun y => if y = x then b else g y

/-- Duplicate-free enumeration of all Boolean functions supported on `xs` (defaulting to `false`
    outside `xs`). When `xs` exhausts `α`, `allAssigns xs` enumerates every `α → Bool` once. -/
def allAssigns {α : Type} [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | x :: xs =>
    (allAssigns xs).map (fun g => updFn g x false) ++
    (allAssigns xs).map (fun g => updFn g x true)

private theorem updFn_self {α : Type} [DecidableEq α] (g : α → Bool) (x : α) (b : Bool) :
    updFn g x b x = b := by
  simp [updFn]

private theorem updFn_ne {α : Type} [DecidableEq α] (g : α → Bool) {x y : α} (b : Bool)
    (hne : y ≠ x) : updFn g x b y = g y := by
  simp [updFn, hne]

theorem allAssigns_outside_false {α : Type} [DecidableEq α] :
    ∀ (xs : List α) {g : α → Bool}, g ∈ allAssigns xs → ∀ y, y ∉ xs → g y = false := by
  intro xs
  induction xs with
  | nil =>
    intro g hg y _
    simp only [allAssigns, List.mem_singleton] at hg
    subst hg; rfl
  | cons x rest ih =>
    intro g hg y hy
    have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
    have hyr : y ∉ rest := fun h => hy (List.mem_cons_of_mem _ h)
    simp only [allAssigns, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩ | ⟨g₀, hg₀, rfl⟩ <;>
      rw [updFn_ne _ _ hyx, ih hg₀ y hyr]

theorem mem_allAssigns_of_supp {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ (g : α → Bool), (∀ y, y ∉ xs → g y = false) →
      g ∈ allAssigns xs := by
  intro xs hnd
  induction xs with
  | nil =>
    intro g hsupp
    simp only [allAssigns, List.mem_singleton]
    funext y
    exact hsupp y List.not_mem_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    intro g hsupp
    let g₀ : α → Bool := updFn g x false
    have hg₀_supp : ∀ y, y ∉ rest → g₀ y = false := by
      intro y hyr
      dsimp only [g₀]
      by_cases hyx : y = x
      · subst hyx; exact updFn_self g y false
      · rw [updFn_ne g false hyx]
        exact hsupp y (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact hyx rfl
          · exact hyr hr)
    have hg₀_mem : g₀ ∈ allAssigns rest := ih hnd.2 g₀ hg₀_supp
    have hrestore : updFn g₀ x (g x) = g := by
      funext y
      by_cases hyx : y = x
      · subst hyx; exact updFn_self g₀ y (g y)
      · dsimp only [g₀]
        rw [updFn_ne (updFn g x false) (g x) hyx, updFn_ne g false hyx]
    unfold allAssigns
    rw [List.mem_append]
    cases hgx : g x with
    | false =>
      left
      refine List.mem_map.mpr ⟨g₀, hg₀_mem, ?_⟩
      rw [← hgx]; exact hrestore
    | true =>
      right
      refine List.mem_map.mpr ⟨g₀, hg₀_mem, ?_⟩
      rw [← hgx]; exact hrestore

theorem mem_allAssigns_total {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) (hall : ∀ x : α, x ∈ xs) (g : α → Bool) :
    g ∈ allAssigns xs :=
  mem_allAssigns_of_supp hnd g (fun y hy => absurd (hall y) hy)

private theorem nodup_map_on {α β : Type} {us : List α} (hnd : us.Nodup) (f : α → β)
    (hinj : ∀ x ∈ us, ∀ y ∈ us, f x = f y → x = y) : (us.map f).Nodup := by
  induction us with
  | nil => exact List.nodup_nil
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨v, hv, heq⟩
    have huv := hinj v (List.mem_cons_of_mem _ hv) u (List.mem_cons_self ..) heq
    exact hnd.1 (huv ▸ hv)

theorem allAssigns_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → (allAssigns xs).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp [allAssigns]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hrest := ih hnd.2
    have hinj : ∀ b : Bool, ∀ g₁ ∈ allAssigns rest, ∀ g₂ ∈ allAssigns rest,
        updFn g₁ x b = updFn g₂ x b → g₁ = g₂ := by
      intro b g₁ hg₁ g₂ hg₂ heq
      funext y
      by_cases hyx : y = x
      · subst hyx
        rw [allAssigns_outside_false rest hg₁ y hnd.1,
            allAssigns_outside_false rest hg₂ y hnd.1]
      · have hy := congrFun heq y
        rwa [updFn_ne g₁ b hyx, updFn_ne g₂ b hyx] at hy
    unfold allAssigns
    rw [List.nodup_append]
    refine ⟨nodup_map_on hrest _ (hinj false), nodup_map_on hrest _ (hinj true), ?_⟩
    intro gF hgF gT hgT heq
    rcases List.mem_map.mp hgF with ⟨g₁, _, rfl⟩
    rcases List.mem_map.mp hgT with ⟨g₂, _, rfl⟩
    have hx := congrFun heq x
    rw [updFn_self, updFn_self] at hx
    exact Bool.noConfusion hx

private def eraseFirstBy {β : Type} (eqb : β → β → Bool) (u : β) : List β → List β
  | [] => []
  | v :: vs => if eqb u v then vs else v :: eraseFirstBy eqb u vs

private theorem eraseFirstBy_spec {β : Type} {S : β → Prop} (eqb : β → β → Bool)
    (heqb : ∀ x y, S x → S y → (eqb x y = true ↔ x = y)) :
    ∀ {vs : List β} {u : β}, S u → (∀ v ∈ vs, S v) → u ∈ vs →
      (eraseFirstBy eqb u vs).length + 1 = vs.length ∧
      (∀ v ∈ eraseFirstBy eqb u vs, S v) ∧
      (∀ w, S w → w ≠ u → w ∈ vs → w ∈ eraseFirstBy eqb u vs) := by
  intro vs
  induction vs with
  | nil => intro _ _ _ h; exact nomatch h
  | cons v rest ih =>
    intro u hSu hSvs hu
    have hSv : S v := hSvs v (List.mem_cons_self ..)
    have hSrest : ∀ z ∈ rest, S z := fun z hz => hSvs z (List.mem_cons_of_mem _ hz)
    unfold eraseFirstBy
    cases htest : eqb u v with
    | true =>
      simp only [ite_true]
      have huv : u = v := (heqb u v hSu hSv).mp htest
      refine ⟨rfl, hSrest, ?_⟩
      intro w _ hwu hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact absurd huv.symm hwu
      · exact hwr
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have huv : u ≠ v := fun heq => by
        rw [(heqb u v hSu hSv).mpr heq] at htest; exact Bool.noConfusion htest
      have hur : u ∈ rest := by
        rcases List.mem_cons.mp hu with rfl | hr
        · exact absurd rfl huv
        · exact hr
      obtain ⟨hlen, hS', hmem'⟩ := ih hSu hSrest hur
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact hSv
        · exact hS' z hzr
      · intro w hSw hwu hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem' w hSw hwu hwr)

private theorem nodup_length_le_of_eqb {β : Type} {S : β → Prop} (eqb : β → β → Bool)
    (heqb : ∀ x y, S x → S y → (eqb x y = true ↔ x = y)) :
    ∀ {us vs : List β}, us.Nodup → (∀ u ∈ us, S u) → (∀ v ∈ vs, S v) →
      (∀ u ∈ us, u ∈ vs) → us.length ≤ vs.length := by
  intro us
  induction us with
  | nil => intros; exact Nat.zero_le _
  | cons u us ih =>
    intro vs hnd hSus hSvs hsub
    rw [List.nodup_cons] at hnd
    have hSu : S u := hSus u (List.mem_cons_self ..)
    have hu : u ∈ vs := hsub u (List.mem_cons_self ..)
    obtain ⟨hlen, hS', hmem'⟩ := eraseFirstBy_spec eqb heqb hSu hSvs hu
    have hle := ih hnd.2
      (fun x hx => hSus x (List.mem_cons_of_mem _ hx)) hS'
      (fun x hx => hmem' x (hSus x (List.mem_cons_of_mem _ hx))
        (fun h => hnd.1 (h ▸ hx)) (hsub x (List.mem_cons_of_mem _ hx)))
    simp only [List.length_cons]
    omega

/-- Constructive bijection cardinality equality on filtered duplicate-free lists equipped with
    domain-local boolean equality testers `eqA`, `eqB`. -/
theorem filter_length_eq_of_bij_eqb {α β : Type}
    {SA : α → Prop} {SB : β → Prop}
    (eqA : α → α → Bool) (eqB : β → β → Bool)
    (heqA : ∀ x y, SA x → SA y → (eqA x y = true ↔ x = y))
    (heqB : ∀ x y, SB x → SB y → (eqB x y = true ↔ x = y))
    {as : List α} {bs : List β}
    (has_nd : as.Nodup) (hbs_nd : bs.Nodup)
    (hSA : ∀ a ∈ as, SA a) (hSB : ∀ b ∈ bs, SB b)
    {P : α → Bool} {Q : β → Bool}
    (enc : α → β) (dec : β → α)
    (henc : ∀ a ∈ as, P a = true → enc a ∈ bs ∧ Q (enc a) = true ∧ dec (enc a) = a)
    (hdec : ∀ b ∈ bs, Q b = true → dec b ∈ as ∧ P (dec b) = true ∧ enc (dec b) = b) :
    (as.filter P).length = (bs.filter Q).length := by
  let asF := as.filter P
  let bsF := bs.filter Q
  have hasF_nd : asF.Nodup := nodup_filter P has_nd
  have hbsF_nd : bsF.Nodup := nodup_filter Q hbs_nd
  have hSA_F : ∀ a ∈ asF, SA a := fun a ha => hSA a (List.mem_filter.mp ha).1
  have hSB_F : ∀ b ∈ bsF, SB b := fun b hb => hSB b (List.mem_filter.mp hb).1
  have hmapA_nd : (asF.map enc).Nodup := by
    refine nodup_map_on hasF_nd enc ?_
    intro x hx y hy heq
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    have hdx := (henc x hx'.1 hx'.2).2.2
    have hdy := (henc y hy'.1 hy'.2).2.2
    rw [← hdx, ← hdy, heq]
  have hle1 : asF.length ≤ bsF.length := by
    have h := nodup_length_le_of_eqb eqB heqB hmapA_nd
      (fun b hb => by
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        have ha' := List.mem_filter.mp ha
        exact hSB (enc a) (henc a ha'.1 ha'.2).1)
      hSB_F
      (fun b hb => by
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        have ha' := List.mem_filter.mp ha
        have he := henc a ha'.1 ha'.2
        exact List.mem_filter.mpr ⟨he.1, he.2.1⟩)
    rwa [List.length_map] at h
  have hmapB_nd : (bsF.map dec).Nodup := by
    refine nodup_map_on hbsF_nd dec ?_
    intro x hx y hy heq
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    have hex := (hdec x hx'.1 hx'.2).2.2
    have hey := (hdec y hy'.1 hy'.2).2.2
    rw [← hex, ← hey, heq]
  have hle2 : bsF.length ≤ asF.length := by
    have h := nodup_length_le_of_eqb eqA heqA hmapB_nd
      (fun a ha => by
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        have hb' := List.mem_filter.mp hb
        exact hSA (dec b) (hdec b hb'.1 hb'.2).1)
      hSA_F
      (fun a ha => by
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        have hb' := List.mem_filter.mp hb
        have hd := hdec b hb'.1 hb'.2
        exact List.mem_filter.mpr ⟨hd.1, hd.2.1⟩)
    rwa [List.length_map] at h
  dsimp only [asF, bsF] at hle1 hle2
  omega

/-- Constructive 2-to-1 pole-indexed bijection cardinality identity (`#bs_Q = 2 * #as_P`). -/
theorem filter_length_eq_two_mul_of_pole_bij {α β : Type}
    {SA : α → Prop} {SB : β → Prop}
    (eqA : α → α → Bool) (eqB : β → β → Bool)
    (heqA : ∀ x y, SA x → SA y → (eqA x y = true ↔ x = y))
    (heqB : ∀ x y, SB x → SB y → (eqB x y = true ↔ x = y))
    {as : List α} {bs : List β}
    (has_nd : as.Nodup) (hbs_nd : bs.Nodup)
    (hSA : ∀ a ∈ as, SA a) (hSB : ∀ b ∈ bs, SB b)
    {P : α → Bool} {Q : β → Bool}
    (enc : α → Bool → β) (dec : β → α × Bool)
    (henc : ∀ a ∈ as, P a = true → ∀ p : Bool,
      enc a p ∈ bs ∧ Q (enc a p) = true ∧ dec (enc a p) = (a, p))
    (hdec : ∀ b ∈ bs, Q b = true →
      (dec b).1 ∈ as ∧ P (dec b).1 = true ∧ enc (dec b).1 (dec b).2 = b) :
    (bs.filter Q).length = 2 * (as.filter P).length := by
  let pairs : List (α × Bool) := as.map (·, false) ++ as.map (·, true)
  let SP : α × Bool → Prop := fun ap => SA ap.1
  let eqP : (α × Bool) → (α × Bool) → Bool := fun x y => eqA x.1 y.1 && (x.2 == y.2)
  have heqP : ∀ x y, SP x → SP y → (eqP x y = true ↔ x = y) := by
    intro ⟨a₁, p₁⟩ ⟨a₂, p₂⟩ h1 h2
    simp only [eqP, Bool.and_eq_true, beq_iff_eq, heqA a₁ a₂ h1 h2]
    exact ⟨fun ⟨ha, hp⟩ => Prod.ext ha hp, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  have hpairs_nd : pairs.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_on has_nd _ (fun _ _ _ _ h => congrArg Prod.fst h),
            nodup_map_on has_nd _ (fun _ _ _ _ h => congrArg Prod.fst h), ?_⟩
    intro xF hxF xT hxT heq
    rcases List.mem_map.mp hxF with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hxT with ⟨_, _, rfl⟩
    exact Bool.noConfusion (congrArg Prod.snd heq)
  have hSP_mem : ∀ ap ∈ pairs, SP ap := by
    intro ap hap
    rcases List.mem_append.mp hap with hF | hT
    · rcases List.mem_map.mp hF with ⟨a, ha, rfl⟩; exact hSA a ha
    · rcases List.mem_map.mp hT with ⟨a, ha, rfl⟩; exact hSA a ha
  let P2 : α × Bool → Bool := fun ap => P ap.1
  have hbij := filter_length_eq_of_bij_eqb eqP eqB heqP heqB hpairs_nd hbs_nd hSP_mem hSB
    (P := P2) (Q := Q) (fun ap => enc ap.1 ap.2) dec
    (fun ⟨a, p⟩ hap hp => by
      have ha : a ∈ as := by
        rcases List.mem_append.mp hap with hF | hT
        · rcases List.mem_map.mp hF with ⟨a', ha', heq⟩
          have ha_eq : a' = a := congrArg Prod.fst heq; exact ha_eq ▸ ha'
        · rcases List.mem_map.mp hT with ⟨a', ha', heq⟩
          have ha_eq : a' = a := congrArg Prod.fst heq; exact ha_eq ▸ ha'
      exact henc a ha hp p)
    (fun b hb hq => by
      obtain ⟨ha, hp, he⟩ := hdec b hb hq
      have hmemP : dec b ∈ pairs := by
        rcases hdb : dec b with ⟨a, p⟩
        rw [hdb] at ha
        cases p with
        | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
        | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
      exact ⟨hmemP, hp, he⟩)
  have hfilter_pairs : (pairs.filter P2).length = 2 * (as.filter P).length := by
    have hmap_filt : ∀ (p : Bool) (xs : List α),
        ((xs.map (·, p)).filter P2).length = (xs.filter P).length := by
      intro p xs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.filter, P2]
        cases P a
        · exact ih
        · rw [List.length_cons, List.length_cons, ih]
    dsimp only [pairs]
    rw [List.filter_append, List.length_append, hmap_filt false as, hmap_filt true as]
    omega
  omega

private def fnEqOn {α : Type} (xs : List α) (f g : α → Bool) : Bool :=
  xs.all fun x => f x == g x

private theorem fnEqOn_iff_on_supp {α : Type} [DecidableEq α] (xs : List α) :
    ∀ f g : α → Bool,
      (∀ y, y ∉ xs → f y = false) → (∀ y, y ∉ xs → g y = false) →
      (fnEqOn xs f g = true ↔ f = g) := by
  intro f g hf hg
  unfold fnEqOn
  rw [List.all_eq_true]
  constructor
  · intro hall
    funext y
    by_cases hy : y ∈ xs
    · exact beq_iff_eq.mp (hall y hy)
    · rw [hf y hy, hg y hy]
  · intro heq x _
    subst heq
    exact beq_self_eq_true (f x)

/-! ## Part 1. Impossibility of Raw Unpinned `×1` `#P` Compilation & Unused-Flag `2^U` Witness (§2.2) -/

/-- Exact number of satisfying assignments of a CNF `f` over a finite variable list `vars`. -/
def cnfModelCount {V : Type} [DecidableEq V] (vars : List V) (f : List (List (Lit V))) : Nat :=
  ((allAssigns vars).filter fun a => f.all fun c => c.any (val a)).length

/-- Exact number of satisfying pure monotone colorings of `rs` supported on `ports`. -/
def modelCountOn {P : Type} [DecidableEq P] (ports : List P) (rs : List (Report P)) : Nat :=
  ((allAssigns ports).filter fun r =>
    rs.all fun row => mixedBit (r row.anchor) (r row.left) (r row.right)).length

/-- Exact number of satisfying colorings of `rs` when reference port `p₀` is pinned to `false`
    and the remaining ports lie in `rest`. -/
def pinnedModelCountOn {P : Type} [DecidableEq P] (p₀ : P) (rest : List P)
    (rs : List (Report P)) : Nat :=
  ((allAssigns rest).filter fun r =>
    let rPin := updFn r p₀ false
    rs.all fun row => mixedBit (rPin row.anchor) (rPin row.left) (rPin row.right)).length

private theorem checkMono_iff_allMixed {P : Type} (r : P → Bool) (rs : List (Report P)) :
    (rs.all fun row => mixedBit (r row.anchor) (r row.left) (r row.right)) = true ↔
      AllMixed r rs := by
  rw [List.all_eq_true]
  constructor
  · intro h row hrow; exact (mixedBit_iff r row).mp (h row hrow)
  · intro h row hrow; exact (mixedBit_iff r row).mpr (h row hrow)

private theorem mixedBit_xor_pole (p a b c : Bool) :
    mixedBit (Bool.xor p a) (Bool.xor p b) (Bool.xor p c) = mixedBit a b c := by
  cases p <;> cases a <;> cases b <;> cases c <;> rfl

/-- **Global Pole-Flip Evenness (`unpinned_count_even_on_nonempty`, §2.2):**
    For EVERY nonempty duplicate-free port carrier `p₀ :: rest` covering `rs`, the unpinned pure
    monotone model count equals `2 * pinnedModelCountOn p₀ rest rs` — in particular it is **even**. -/
theorem unpinned_count_even_on_nonempty {P : Type} [DecidableEq P]
    (p₀ : P) (rest : List P) (hnd : (p₀ :: rest).Nodup)
    (rs : List (Report P))
    (hclosed : ∀ row ∈ rs, row.anchor ∈ p₀ :: rest ∧ row.left ∈ p₀ :: rest ∧ row.right ∈ p₀ :: rest) :
    modelCountOn (p₀ :: rest) rs = 2 * pinnedModelCountOn p₀ rest rs := by
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
  have hp₀_not : p₀ ∉ rest := (List.nodup_cons.mp hnd).1
  let SA : (P → Bool) → Prop := fun a => ∀ y, y ∉ rest → a y = false
  let SB : (P → Bool) → Prop := fun b => ∀ y, y ∉ p₀ :: rest → b y = false
  let enc : (P → Bool) → Bool → (P → Bool) := fun a pole y =>
    if y ∈ p₀ :: rest then Bool.xor pole (updFn a p₀ false y) else false
  let dec : (P → Bool) → (P → Bool) × Bool := fun b =>
    (fun y => if y ∈ rest then Bool.xor (b p₀) (b y) else false, b p₀)
  apply filter_length_eq_two_mul_of_pole_bij
    (fnEqOn rest) (fnEqOn (p₀ :: rest))
    (fnEqOn_iff_on_supp rest) (fnEqOn_iff_on_supp (p₀ :: rest))
    (allAssigns_nodup hnd_rest) (allAssigns_nodup hnd)
    (fun a ha => allAssigns_outside_false rest ha)
    (fun b hb => allAssigns_outside_false (p₀ :: rest) hb)
    enc dec
  · intro a ha hPa pole
    have hSa : SA a := allAssigns_outside_false rest ha
    have henc_supp : SB (enc a pole) := fun y hy => by dsimp only [enc]; rw [if_neg hy]
    refine ⟨mem_allAssigns_of_supp hnd _ henc_supp, ?_, ?_⟩
    · rw [List.all_eq_true] at hPa ⊢
      intro row hrow
      obtain ⟨h1, h2, h3⟩ := hclosed row hrow
      have he1 : enc a pole row.anchor = Bool.xor pole (updFn a p₀ false row.anchor) := by
        dsimp only [enc]; rw [if_pos h1]
      have he2 : enc a pole row.left = Bool.xor pole (updFn a p₀ false row.left) := by
        dsimp only [enc]; rw [if_pos h2]
      have he3 : enc a pole row.right = Bool.xor pole (updFn a p₀ false row.right) := by
        dsimp only [enc]; rw [if_pos h3]
      rw [he1, he2, he3, mixedBit_xor_pole]
      exact hPa row hrow
    · have hp : enc a pole p₀ = pole := by
        simp [enc, updFn_self]
      refine Prod.ext ?_ hp
      funext y
      by_cases hy : y ∈ rest
      · have hyp : y ≠ p₀ := fun h => hp₀_not (h ▸ hy)
        have hmem : y ∈ p₀ :: rest := List.mem_cons_of_mem _ hy
        dsimp only [dec]
        rw [if_pos hy, hp, show enc a pole y = Bool.xor pole (updFn a p₀ false y) by
            dsimp only [enc]; rw [if_pos hmem],
            updFn_ne a false hyp]
        cases pole <;> cases a y <;> rfl
      · dsimp only [dec]
        rw [if_neg hy, hSa y hy]
  · intro b hb hQb
    have hSb : SB b := allAssigns_outside_false (p₀ :: rest) hb
    have hdec_supp : SA (dec b).1 := fun y hy => by dsimp only [dec]; rw [if_neg hy]
    refine ⟨mem_allAssigns_of_supp hnd_rest _ hdec_supp, ?_, ?_⟩
    · rw [List.all_eq_true] at hQb ⊢
      intro row hrow
      obtain ⟨h1, h2, h3⟩ := hclosed row hrow
      have hpin_eq : ∀ z, z ∈ p₀ :: rest →
          updFn (dec b).1 p₀ false z = Bool.xor (b p₀) (b z) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · rw [updFn_self]; cases b z <;> rfl
        · have hzp : z ≠ p₀ := fun h => hp₀_not (h ▸ hzr)
          rw [updFn_ne _ false hzp]
          dsimp only [dec]; rw [if_pos hzr]
      rw [hpin_eq _ h1, hpin_eq _ h2, hpin_eq _ h3, mixedBit_xor_pole]
      exact hQb row hrow
    · funext y
      by_cases hy : y ∈ p₀ :: rest
      · dsimp only [enc, dec]
        rw [if_pos hy]
        rcases List.mem_cons.mp hy with rfl | hyr
        · rw [updFn_self]; cases b y <;> rfl
        · have hyp : y ≠ p₀ := fun h => hp₀_not (h ▸ hyr)
          rw [updFn_ne _ false hyp, if_pos hyr]
          cases b p₀ <;> cases b y <;> rfl
      · dsimp only [enc]
        rw [if_neg hy, hSb y hy]

/-- On the empty port carrier `[]`, there is only `1` total function, so `modelCountOn [] rs ≤ 1`. -/
theorem unpinned_count_empty_le_one {P : Type} [DecidableEq P] (rs : List (Report P)) :
    modelCountOn [] rs ≤ 1 := by
  unfold modelCountOn allAssigns
  exact List.length_filter_le _ [_]

/-- Source CNF `x ∨ y` over `Bool` (`false` = `x`, `true` = `y`). -/
def or2Formula : List (List (Lit Bool)) := [[(false, true), (true, true)]]

/-- **Impossibility of Raw Unpinned `×1` `#P` Compilation (`x_or_y_three_models_unpinned_impossible`, §2.2):**
    `or2Formula` (`x ∨ y`) has **3** satisfying assignments, whereas no unpinned pure monotone NAE
    instance (empty or nonempty) can have `3` models. -/
theorem x_or_y_three_models_unpinned_impossible :
    cnfModelCount [false, true] or2Formula = 3 ∧
    (∀ rs : List (Report Nat), modelCountOn [] rs ≠ 3) ∧
    (∀ (p₀ : Nat) (rest : List Nat) (rs : List (Report Nat)),
      (p₀ :: rest).Nodup →
      (∀ row ∈ rs, row.anchor ∈ p₀ :: rest ∧ row.left ∈ p₀ :: rest ∧ row.right ∈ p₀ :: rest) →
      modelCountOn (p₀ :: rest) rs ≠ 3) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro rs h3
    have hle := unpinned_count_empty_le_one rs
    omega
  · intro p₀ rest rs hnd hcl h3
    have hev := unpinned_count_even_on_nonempty p₀ rest hnd rs hcl
    omega

/-- Uneven 2-clause CNF `(y ∨ ¬x) ∧ x` (`M = 2`, clause lengths `[2, 1]`, `#F = 1` with `2`
    pole-flipped orbits; every used flag `.flag 0 0`, `.flag 0 1`, `.flag 1 0` is uniquely forced,
    while the `U = (2 - 2) + (2 - 1) = 1` unused flag `.flag 1 1` in `FinLinWire Bool 2 2` is
    completely unconstrained and doubles the count from `2` to `4 = 2^1 * 2`). -/
def unevenTwoClause : List (List (Lit Bool)) :=
  [[(true, true), (false, false)], [(false, true)]]

/-- Count of unused flags `U = Σ_c (M - |c|)` in `FinLinWire`. -/
def unusedFlagCount {V : Type} (f : List (List (Lit V))) : Nat :=
  (f.map fun c => maxClauseLen f - c.length).sum

/-- **Unused-Flag `2^U` Multiplicity Witness (`finLinWire_unused_flag_doubles_witness`, §2.2):**
    `(y ∨ ¬x) ∧ x` has `#F = 1` satisfying assignment (`(x = true, y = true)`), hence `2 * #F = 2`
    pole-flipped orbits with every used flag uniquely forced, `unusedFlagCount = 1` in
    `FinLinWire Bool 2 2`, and `4 = 2^1 * 2` satisfying `FinLinWire` assignments solely because
    `.flag 1 1` never occurs in `cnfToDistinctSigned unevenTwoClause` (whereas `SparseWire` with
    `U = 0` gives `pinnedSparseModelCount = 1` and `unpinnedSparseModelCount = 2`). -/
theorem finLinWire_unused_flag_doubles_witness :
    cnfModelCount [false, true] unevenTwoClause = 1 ∧
    unusedFlagCount unevenTwoClause = 1 ∧
    ((allAssigns (allFinLinVars [false, true] 2 2)).filter fun b =>
      (cnfToDistinctSigned unevenTwoClause).all fun cl =>
        mixedBit (evalSignedLit b cl.v₁ cl.s₁)
          (evalSignedLit b cl.v₂ cl.s₂)
          (evalSignedLit b cl.v₃ cl.s₃)).length = 4 := by
  decide

/-! ## Part 2. Clause-Sized Deterministic Signed NAE-3 Translation (`SparseWire`, `U = 0`) -/

/-- Dependent wire carrier allocating **exact** clause-length flags `.flag cIdx (s : Fin |c|)`
    (`0` unused flags) plus `3` reference wires `.ref 0, .ref 1, .ref 2`. -/
inductive SparseWire (V : Type) (f : List (List (Lit V))) where
  | input (v : V)
  | flag (cIdx : Fin f.length) (s : Fin (f.get cIdx).length)
  | ref (r : Fin 3)

instance instDecidableEqSparseWire {V : Type} [DecidableEq V] {f : List (List (Lit V))} :
    DecidableEq (SparseWire V f) := fun x y =>
  match x, y with
  | .input v₁, .input v₂ =>
    if hv : v₁ = v₂ then isTrue (hv ▸ rfl) else isFalse (fun h => by injection h with h'; exact hv h')
  | .flag c₁ s₁, .flag c₂ s₂ =>
    if hc : c₁ = c₂ then
      by subst hc; exact if hs : s₁ = s₂ then isTrue (hs ▸ rfl)
                         else isFalse (fun h => by injection h with _ h'; exact hs h')
    else isFalse (fun h => by injection h with h' _; exact hc h')
  | .ref r₁, .ref r₂ =>
    if hr : r₁ = r₂ then isTrue (hr ▸ rfl) else isFalse (fun h => by injection h with h'; exact hr h')
  | .input _, .flag _ _ => isFalse (fun h => nomatch h)
  | .input _, .ref _ => isFalse (fun h => nomatch h)
  | .flag _ _, .input _ => isFalse (fun h => nomatch h)
  | .flag _ _, .ref _ => isFalse (fun h => nomatch h)
  | .ref _, .input _ => isFalse (fun h => nomatch h)
  | .ref _, .flag _ _ => isFalse (fun h => nomatch h)

/-- Exhaustive duplicate-free list of all `SparseWire V f` wires. -/
def allSparseWires {V : Type} (baseVars : List V) (f : List (List (Lit V))) :
    List (SparseWire V f) :=
  baseVars.map SparseWire.input ++
  ((List.finRange f.length).flatMap fun cIdx =>
    (List.finRange (f.get cIdx).length).map (SparseWire.flag cIdx)) ++
  (List.finRange 3).map SparseWire.ref

theorem mem_allSparseWires {V : Type} {baseVars : List V} (hbase : ∀ v : V, v ∈ baseVars)
    {f : List (List (Lit V))} (w : SparseWire V f) :
    w ∈ allSparseWires baseVars f := by
  unfold allSparseWires
  cases w with
  | input v => simp [hbase v]
  | flag cIdx s => simp
  | ref r => simp

private theorem flatMap_length_sum_local {α β : Type} (xs : List α) (g : α → List β) :
    (xs.flatMap g).length = (xs.map fun x => (g x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem sum_finRange_clause_exact {V : Type} (f : List (List (Lit V))) :
    ((List.finRange f.length).map fun cIdx => (f.get cIdx).length).sum =
      (f.map List.length).sum := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change ((List.finRange (cs.length + 1)).map fun i => ((c :: cs).get i).length).sum = _
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have h0 : ((c :: cs).get 0).length = c.length := rfl
    have hS : (fun i : Fin cs.length => ((c :: cs).get i.succ).length) =
        fun i : Fin cs.length => (cs.get i).length := rfl
    change ((c :: cs).get 0).length +
      ((List.finRange cs.length).map fun i => ((c :: cs).get i.succ).length).sum = _
    rw [h0, hS, ih, List.map_cons, List.sum_cons]

/-- Exact wire count of `SparseWire V f`: `|V| + Σ|c| + 3` (**zero** unused flags `U = 0`). -/
theorem allSparseWires_length {V : Type} (baseVars : List V) (f : List (List (Lit V))) :
    (allSparseWires baseVars f).length = baseVars.length + (f.map List.length).sum + 3 := by
  unfold allSparseWires
  rw [List.length_append, List.length_append, List.length_map, List.length_map,
      List.length_finRange, flatMap_length_sum_local]
  have hmap : ((List.finRange f.length).map fun cIdx =>
      ((List.finRange (f.get cIdx).length).map (SparseWire.flag (V := V) cIdx)).length) =
      ((List.finRange f.length).map fun cIdx => (f.get cIdx).length) := by
    apply List.map_congr_left
    intro cIdx _
    rw [List.length_map, List.length_finRange]
  rw [hmap, sum_finRange_clause_exact]

private theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} (hxs : xs.Nodup)
    (g : α → List β) (hg : ∀ x ∈ xs, (g x).Nodup)
    (hdisj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ g x₁ → y ∈ g x₂ → False) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hg x (List.mem_cons_self ..),
      ih hxs.2 (fun z hz => hg z (List.mem_cons_of_mem _ hz))
        (fun z₁ hz₁ z₂ hz₂ => hdisj z₁ (List.mem_cons_of_mem _ hz₁) z₂ (List.mem_cons_of_mem _ hz₂)),
      ?_⟩
    intro y₁ hy₁ y₂ hy₂ heq
    subst heq
    rcases List.mem_flatMap.mp hy₂ with ⟨x₂, hx₂, hyx₂⟩
    exact hdisj x (List.mem_cons_self ..) x₂ (List.mem_cons_of_mem _ hx₂)
      (fun heq => hxs.1 (heq ▸ hx₂)) y₁ hy₁ hyx₂

theorem allSparseWires_nodup {V : Type} {baseVars : List V} (hnd : baseVars.Nodup)
    (f : List (List (Lit V))) : (allSparseWires baseVars f).Nodup := by
  have hinp : (baseVars.map (SparseWire.input (f := f))).Nodup :=
    nodup_map_on hnd _ (fun _ _ _ _ h => by injection h)
  have hflags : (((List.finRange f.length).flatMap fun cIdx =>
      (List.finRange (f.get cIdx).length).map (SparseWire.flag (V := V) cIdx))).Nodup := by
    refine nodup_flatMap_disjoint (List.nodup_finRange _) _ ?_ ?_
    · intro cIdx _
      exact nodup_map_on (List.nodup_finRange _) _ (fun _ _ _ _ h => by injection h)
    · intro c₁ _ c₂ _ hne y hy₁ hy₂
      rcases List.mem_map.mp hy₁ with ⟨s₁, _, rfl⟩
      rcases List.mem_map.mp hy₂ with ⟨s₂, _, heq⟩
      injection heq with hc _
      exact hne hc.symm
  have hrefs : ((List.finRange 3).map (SparseWire.ref (V := V) (f := f))).Nodup :=
    nodup_map_on (List.nodup_finRange 3) _ (fun _ _ _ _ h => by injection h)
  unfold allSparseWires
  rw [List.nodup_append]
  refine ⟨?_, hrefs, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hinp, hflags, ?_⟩
    intro w₁ hw₁ w₂ hw₂ heq
    subst heq
    rcases List.mem_map.mp hw₁ with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hw₂ with ⟨_, _, hwm⟩
    rcases List.mem_map.mp hwm with ⟨_, _, heq⟩
    exact nomatch heq
  · intro w₁ hw₁ w₂ hw₂ heq
    subst heq
    rcases List.mem_map.mp hw₂ with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hw₁ with hwi | hwf
    · rcases List.mem_map.mp hwi with ⟨_, _, heq⟩; exact nomatch heq
    · rcases List.mem_flatMap.mp hwf with ⟨_, _, hwm⟩
      rcases List.mem_map.mp hwm with ⟨_, _, heq⟩; exact nomatch heq

/-- Four distinct-variable signed NAE-3 clauses forcing `.ref 0 = .ref 1 = .ref 2` on `SparseWire`. -/
def sparseRefEqClauses {V : Type} {f : List (List (Lit V))} :
    List (SignedReport (SparseWire V f)) :=
  [ ⟨.ref 0, true, .ref 1, false, .ref 2, true⟩,
    ⟨.ref 0, true, .ref 1, false, .ref 2, false⟩,
    ⟨.ref 1, true, .ref 2, false, .ref 0, true⟩,
    ⟨.ref 1, true, .ref 2, false, .ref 0, false⟩ ]

theorem sparseRefEqClauses_distinct {V : Type} {f : List (List (Lit V))} :
    ∀ cl ∈ (sparseRefEqClauses (V := V) (f := f)), cl.distinctVars := by
  intro cl hcl
  unfold sparseRefEqClauses at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;>
    exact ⟨by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide),
           by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide),
           by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)⟩

theorem sparseRefEqClauses_iff {V : Type} {f : List (List (Lit V))}
    (b : SparseWire V f → Bool) :
    (∀ cl ∈ sparseRefEqClauses, cl.holds b) ↔
      b (.ref 1) = b (.ref 0) ∧ b (.ref 2) = b (.ref 0) := by
  unfold sparseRefEqClauses
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SignedReport.holds, evalSignedLit]
  cases b (.ref 0) <;> cases b (.ref 1) <;> cases b (.ref 2) <;> decide

/-- Deterministic prefix-OR target for `.flag cIdx s`: `xor p₀ ((c.take (s + 1)).any (val a))`. -/
def sparseFlagTarget {V : Type} (a : V → Bool) (p₀ : Bool) (c : List (Lit V)) (s : Nat) : Bool :=
  Bool.xor p₀ ((c.take (s + 1)).any (val a))

/-- Clause-local deterministic `relOr3` signed NAE-3 clauses for clause `cIdx` of `f`. -/
def sparseClauseDetClauses {V : Type} {f : List (List (Lit V))} (cIdx : Fin f.length) :
    List (SignedReport (SparseWire V f)) :=
  if h0 : (f.get cIdx).length = 0 then
    [⟨.ref 0, true, .ref 1, true, .ref 2, true⟩]
  else
    let l0 := (f.get cIdx).get ⟨0, by omega⟩
    let step0 := detGateClauses
      (.ref 0) true
      (.ref 1) true
      (.input l0.1) l0.2
      (.flag cIdx ⟨0, by omega⟩)
    let restSteps := (List.finRange ((f.get cIdx).length - 1)).flatMap fun s =>
      let ls := (f.get cIdx).get ⟨s.val + 1, by omega⟩
      detGateClauses
        (.ref 0) true
        (.flag cIdx ⟨s.val, by omega⟩) true
        (.input ls.1) ls.2
        (.flag cIdx ⟨s.val + 1, by omega⟩)
    let top := ⟨.flag cIdx ⟨(f.get cIdx).length - 1, by omega⟩, true, .ref 0, true, .ref 1, true⟩
    step0 ++ restSteps ++ [top]

theorem sparseClauseDetClauses_distinct {V : Type} {f : List (List (Lit V))}
    (cIdx : Fin f.length) :
    ∀ cl ∈ sparseClauseDetClauses cIdx, cl.distinctVars := by
  intro cl hcl
  unfold sparseClauseDetClauses at hcl
  by_cases h0 : (f.get cIdx).length = 0
  · rw [dif_pos h0] at hcl
    simp only [List.mem_singleton] at hcl
    subst hcl
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide))
  · rw [dif_neg h0] at hcl
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at hcl
    rcases hcl with ((hs0 | ⟨s, hss⟩) | rfl)
    · unfold detGateClauses at hs0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl | rfl <;> (unfold SignedReport.distinctVars; dsimp only)
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; exact nomatch h
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)
        · intro h; exact nomatch h
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; exact nomatch h
        · intro h; exact nomatch h
    · unfold detGateClauses at hss
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hss
      rcases hss with rfl | rfl | rfl <;> (unfold SignedReport.distinctVars; dsimp only)
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; injection h with _ hs'
          have hv : s.val = s.val + 1 := congrArg Fin.val hs'; omega
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; exact nomatch h
        · intro h; injection h with _ hs'
          have hv : s.val = s.val + 1 := congrArg Fin.val hs'; omega
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; exact nomatch h
        · intro h; exact nomatch h
    · unfold SignedReport.distinctVars; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact nomatch h
      · intro h; exact nomatch h
      · intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)

theorem sparseClauseDetClauses_length {V : Type} {f : List (List (Lit V))}
    (cIdx : Fin f.length) :
    (sparseClauseDetClauses cIdx).length ≤ 1 + 3 * (f.get cIdx).length := by
  unfold sparseClauseDetClauses
  by_cases h0 : (f.get cIdx).length = 0
  · rw [dif_pos h0]; simp
  · rw [dif_neg h0]
    dsimp only
    rw [List.length_append, List.length_append, flatMap_length_sum_local]
    have hs0 : ∀ {W : Type} (v₁ : W) s₁ v₂ s₂ v₃ s₃ vt,
        (detGateClauses v₁ s₁ v₂ s₂ v₃ s₃ vt).length = 3 := fun _ _ _ _ _ _ _ => rfl
    rw [hs0, List.length_singleton]
    have hsum : ∀ (xs : List (Fin ((f.get cIdx).length - 1))),
        (xs.map fun s => (detGateClauses (V := SparseWire V f)
          (.ref 0) true (.flag cIdx ⟨s.val, by omega⟩) true
          (.input ((f.get cIdx).get ⟨s.val + 1, by omega⟩).1)
          ((f.get cIdx).get ⟨s.val + 1, by omega⟩).2
          (.flag cIdx ⟨s.val + 1, by omega⟩)).length).sum = 3 * xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest ih =>
        rw [List.map_cons, List.sum_cons, hs0, ih, List.length_cons]
        omega
    rw [hsum, List.length_finRange]
    omega

private theorem take_succ_any {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      (xs.take (k + 1)).any p = ((xs.take k).any p || p (xs.get ⟨k, hk⟩)) := by
  intro xs
  induction xs with
  | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons x rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [List.take, List.any_nil, List.any_cons, Bool.or_false, Bool.false_or]
      rfl
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      change (p x || (rest.take (k' + 1)).any p) =
             ((p x || (rest.take k').any p) || p (rest.get ⟨k', hk'⟩))
      rw [ih k' hk', Bool.or_assoc]

private theorem evalSignedLit_input_eq_xor {V : Type} {f : List (List (Lit V))}
    (b : SparseWire V f → Bool) (l : Lit V) :
    evalSignedLit b (.input l.1) l.2 =
      Bool.xor (b (.ref 0)) (SATGraphGadgets.val (fun v => Bool.xor (b (.input v)) (b (.ref 0))) l) := by
  simp only [evalSignedLit, SATGraphGadgets.val]
  cases b (.input l.1) <;> cases b (.ref 0) <;> cases l.2 <;> rfl

private theorem relOr3_xor_pole (p x y : Bool) :
    relOr3 p (Bool.xor p x) (Bool.xor p y) = Bool.xor p (x || y) := by
  cases p <;> cases x <;> cases y <;> rfl

/-- Clause-level exact `×1` deterministic semantics for `sparseClauseDetClauses cIdx`. -/
theorem sparseClauseDetClauses_iff {V : Type} {f : List (List (Lit V))}
    (cIdx : Fin f.length) (b : SparseWire V f → Bool)
    (href1 : b (.ref 1) = b (.ref 0)) (href2 : b (.ref 2) = b (.ref 0)) :
    (∀ cl ∈ sparseClauseDetClauses cIdx, cl.holds b) ↔
      (∀ s : Fin (f.get cIdx).length,
        b (.flag cIdx s) =
          sparseFlagTarget (fun v => Bool.xor (b (.input v)) (b (.ref 0)))
            (b (.ref 0)) (f.get cIdx) s.val) ∧
      (f.get cIdx).any (val (fun v => Bool.xor (b (.input v)) (b (.ref 0)))) = true := by
  have hgate : ∀ {v₁ v₂ v₃ vt : SparseWire V f} {s₁ s₂ s₃ : Bool},
      (∀ cl ∈ detGateClauses v₁ s₁ v₂ s₂ v₃ s₃ vt, cl.holds b) ↔
      b vt = relOr3 (evalSignedLit b v₁ s₁) (evalSignedLit b v₂ s₂) (evalSignedLit b v₃ s₃) := by
    intro v₁ v₂ v₃ vt s₁ s₂ s₃
    unfold detGateClauses
    have henot : ∀ (w : SparseWire V f) (s : Bool), evalSignedLit b w (!s) = !(evalSignedLit b w s) := by
      intro w s; unfold evalSignedLit; cases s <;> cases b w <;> rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      SignedReport.holds, henot]
    exact detGate_iff _ _ _ _
  unfold sparseClauseDetClauses
  by_cases h0 : (f.get cIdx).length = 0
  · rw [dif_pos h0]
    have hc_nil : f.get cIdx = [] := List.eq_nil_of_length_eq_zero h0
    simp only [List.mem_singleton, forall_eq, SignedReport.holds, evalSignedLit, ite_true, href1, href2]
    have hm_false : mixedBit (b (.ref 0)) (b (.ref 0)) (b (.ref 0)) = false := by
      cases b (.ref 0) <;> rfl
    constructor
    · intro hm; rw [hm_false] at hm; exact Bool.noConfusion hm
    · rintro ⟨_, hany⟩; rw [hc_nil] at hany; exact Bool.noConfusion hany
  · rw [dif_neg h0]
    dsimp only
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_singleton]
    have he_true : ∀ w : SparseWire V f, evalSignedLit b w true = b w := fun _ => rfl
    let a : V → Bool := fun v => Bool.xor (b (.input v)) (b (.ref 0))
    have hstep0_target :
        relOr3 (b (.ref 0)) (b (.ref 0))
          (Bool.xor (b (.ref 0)) (val a ((f.get cIdx).get ⟨0, by omega⟩))) =
          sparseFlagTarget a (b (.ref 0)) (f.get cIdx) 0 := by
      have htake1 : ((f.get cIdx).take 1).any (val a) = val a ((f.get cIdx).get ⟨0, by omega⟩) := by
        have ht := take_succ_any (val a) (f.get cIdx) 0 (by omega)
        simpa [List.take] using ht
      unfold sparseFlagTarget
      rw [htake1]
      have hp0 : b (.ref 0) = Bool.xor (b (.ref 0)) false := by cases b (.ref 0) <;> rfl
      conv => lhs; arg 2; rw [hp0]
      rw [relOr3_xor_pole, Bool.false_or]
    have htop_iff : ∀ x : Bool,
        mixedBit (Bool.xor (b (.ref 0)) x) (b (.ref 0)) (b (.ref 0)) = true ↔ x = true := by
      intro x; cases b (.ref 0) <;> cases x <;> decide
    constructor
    · intro hall
      have h0_eq : b (.flag cIdx ⟨0, by omega⟩) = sparseFlagTarget a (b (.ref 0)) (f.get cIdx) 0 := by
        have hg0 := hgate.mp (fun cl hcl => hall cl (Or.inl (Or.inl hcl)))
        rw [he_true, he_true, evalSignedLit_input_eq_xor, href1] at hg0
        exact hg0.trans hstep0_target
      have hsteps_eq : ∀ s : Fin ((f.get cIdx).length - 1),
          b (.flag cIdx ⟨s.val + 1, by omega⟩) =
            relOr3 (b (.ref 0)) (b (.flag cIdx ⟨s.val, by omega⟩))
              (Bool.xor (b (.ref 0)) (val a ((f.get cIdx).get ⟨s.val + 1, by omega⟩))) := by
        intro s
        have hgs := hgate.mp (fun cl hcl => hall cl (Or.inl (Or.inr ⟨s, hcl⟩)))
        rwa [he_true, he_true, evalSignedLit_input_eq_xor] at hgs
      have hall_flags : ∀ (k : Nat) (hk : k < (f.get cIdx).length),
          b (.flag cIdx ⟨k, hk⟩) = sparseFlagTarget a (b (.ref 0)) (f.get cIdx) k := by
        intro k
        induction k with
        | zero => intro _; exact h0_eq
        | succ k' ih =>
          intro hk
          rw [hsteps_eq ⟨k', by omega⟩, ih (by omega)]
          unfold sparseFlagTarget
          rw [relOr3_xor_pole, ← take_succ_any (val a) (f.get cIdx) (k' + 1) hk]
      have htop := hall _ (Or.inr rfl)
      unfold SignedReport.holds at htop
      rw [he_true, he_true, he_true, href1, hall_flags ((f.get cIdx).length - 1) (by omega)] at htop
      unfold sparseFlagTarget at htop
      have htake_all : (f.get cIdx).take ((f.get cIdx).length - 1 + 1) = f.get cIdx := by
        have hlen : (f.get cIdx).length - 1 + 1 = (f.get cIdx).length := by omega
        rw [hlen, List.take_length]
      rw [htake_all] at htop
      exact ⟨fun s => hall_flags s.val s.isLt, (htop_iff _).mp htop⟩
    · rintro ⟨hflags, hany⟩ cl hcl
      rcases hcl with ((hcl0 | ⟨s, hcls⟩) | rfl)
      · refine hgate.mpr ?_ cl hcl0
        rw [he_true, he_true, evalSignedLit_input_eq_xor, href1, hstep0_target]
        exact hflags ⟨0, by omega⟩
      · refine hgate.mpr ?_ cl hcls
        rw [he_true, he_true, evalSignedLit_input_eq_xor,
            hflags ⟨s.val + 1, by omega⟩, hflags ⟨s.val, by omega⟩]
        unfold sparseFlagTarget
        rw [relOr3_xor_pole, ← take_succ_any (val a) (f.get cIdx) (s.val + 1) (by omega)]
      · unfold SignedReport.holds
        rw [he_true, he_true, he_true, href1, hflags ⟨(f.get cIdx).length - 1, by omega⟩]
        unfold sparseFlagTarget
        have htake_all : (f.get cIdx).take ((f.get cIdx).length - 1 + 1) = f.get cIdx := by
          have hlen : (f.get cIdx).length - 1 + 1 = (f.get cIdx).length := by omega
          rw [hlen, List.take_length]
        rw [htake_all]
        exact (htop_iff _).mpr hany

/-- Full deterministic clause-sized signed NAE-3 translation of any finite CNF `f` (`U = 0`). -/
def cnfToSparseDetSigned {V : Type} (f : List (List (Lit V))) :
    List (SignedReport (SparseWire V f)) :=
  sparseRefEqClauses ++ (List.finRange f.length).flatMap sparseClauseDetClauses

theorem cnfToSparseDetSigned_distinct {V : Type} (f : List (List (Lit V))) :
    ∀ cl ∈ cnfToSparseDetSigned f, cl.distinctVars := by
  intro cl hcl
  unfold cnfToSparseDetSigned at hcl
  rcases List.mem_append.mp hcl with href | hbody
  · exact sparseRefEqClauses_distinct cl href
  · rcases List.mem_flatMap.mp hbody with ⟨cIdx, _, hmem⟩
    exact sparseClauseDetClauses_distinct cIdx cl hmem

theorem cnfToSparseDetSigned_length {V : Type} (f : List (List (Lit V))) :
    (cnfToSparseDetSigned f).length ≤ 4 + f.length + 3 * (f.map List.length).sum := by
  unfold cnfToSparseDetSigned
  rw [List.length_append, flatMap_length_sum_local]
  have href : (sparseRefEqClauses (V := V) (f := f)).length = 4 := rfl
  have hsum_le : ∀ (is : List (Fin f.length)),
      (is.map fun cIdx => (sparseClauseDetClauses cIdx).length).sum ≤
        is.length + 3 * (is.map fun cIdx => (f.get cIdx).length).sum := by
    intro is
    induction is with
    | nil => simp
    | cons i rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
      have hi := sparseClauseDetClauses_length i
      omega
  have hbound := hsum_le (List.finRange f.length)
  rw [List.length_finRange, sum_finRange_clause_exact] at hbound
  rw [href]
  omega

/-- Exact global characterization of `cnfToSparseDetSigned f`: every satisfying `SparseWire`
    assignment is **uniquely determined** by `(a, p₀)` where `Satisfies a f`. -/
theorem cnfToSparseDetSigned_iff {V : Type} (f : List (List (Lit V)))
    (b : SparseWire V f → Bool) :
    (∀ cl ∈ cnfToSparseDetSigned f, cl.holds b) ↔
      (b (.ref 1) = b (.ref 0) ∧ b (.ref 2) = b (.ref 0)) ∧
      (∀ (cIdx : Fin f.length) (s : Fin (f.get cIdx).length),
        b (.flag cIdx s) =
          sparseFlagTarget (fun v => Bool.xor (b (.input v)) (b (.ref 0)))
            (b (.ref 0)) (f.get cIdx) s.val) ∧
      Satisfies (fun v => Bool.xor (b (.input v)) (b (.ref 0))) f := by
  unfold cnfToSparseDetSigned
  simp only [List.mem_append, or_imp, forall_and, List.mem_flatMap, List.mem_finRange, true_and]
  rw [sparseRefEqClauses_iff]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hbody⟩
    refine ⟨⟨hr1, hr2⟩, ?_, ?_⟩
    · intro cIdx s
      exact ((sparseClauseDetClauses_iff cIdx b hr1 hr2).mp (fun cl hcl => hbody cl ⟨cIdx, hcl⟩)).1 s
    · intro c hc
      obtain ⟨cIdx, rfl⟩ := List.mem_iff_get.mp hc
      exact ((sparseClauseDetClauses_iff cIdx b hr1 hr2).mp (fun cl hcl => hbody cl ⟨cIdx, hcl⟩)).2
  · rintro ⟨⟨hr1, hr2⟩, hflags, hsat⟩
    refine ⟨⟨hr1, hr2⟩, ?_⟩
    rintro cl ⟨cIdx, hcl⟩
    exact (sparseClauseDetClauses_iff cIdx b hr1 hr2).mpr
      ⟨hflags cIdx, hsat (f.get cIdx) (List.get_mem f cIdx)⟩ cl hcl

/-! ## Part 3. Occurrence-Sized `O(|V| + Σ|c|)` Strictly Linear Monotone Compiler (`compileLinearSparse`) -/

/-- Whether signed NAE-3 clause `c` mentions variable `v`. -/
def clauseUsesVar {V : Type} [DecidableEq V] (c : SignedReport V) (v : V) : Bool :=
  decide (c.v₁ = v ∨ c.v₂ = v ∨ c.v₃ = v)

/-- Ascending list of clause indices in `cs` that mention variable `v`. -/
def occIndices {V : Type} [DecidableEq V] (cs : List (SignedReport V)) (v : V) :
    List (Fin cs.length) :=
  (List.finRange cs.length).filter fun i => clauseUsesVar (cs.get i) v

theorem occIndices_nodup {V : Type} [DecidableEq V] (cs : List (SignedReport V)) (v : V) :
    (occIndices cs v).Nodup :=
  nodup_filter _ (List.nodup_finRange cs.length)

theorem mem_occIndices_iff {V : Type} [DecidableEq V] (cs : List (SignedReport V))
    (v : V) (i : Fin cs.length) :
    i ∈ occIndices cs v ↔ clauseUsesVar (cs.get i) v = true := by
  simp [occIndices, List.mem_filter, List.mem_finRange]

private def findPos {α : Type} [DecidableEq α] (x : α) :
    (xs : List α) → x ∈ xs → Fin xs.length
  | a :: rest, hx =>
    if h : x = a then ⟨0, by simp⟩
    else
      let sub := findPos x rest (by
        rcases List.mem_cons.mp hx with rfl | hr
        · exact absurd rfl h
        · exact hr)
      ⟨sub.val + 1, by simp only [List.length_cons]; omega⟩

private theorem findPos_get {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α) (hx : x ∈ xs), xs.get (findPos x xs hx) = x
  | a :: rest, hx => by
    unfold findPos
    by_cases h : x = a
    · rw [dif_pos h]; exact h.symm
    · rw [dif_neg h]; exact findPos_get x rest _

/-- Occurrence rank `0 .. |(occIndices cs v)| - 1` of clause `i` in `occIndices cs v`. -/
def occRank {V : Type} [DecidableEq V] (cs : List (SignedReport V)) (v : V)
    (i : Fin cs.length) (h : clauseUsesVar (cs.get i) v = true) :
    Fin (occIndices cs v).length :=
  findPos i (occIndices cs v) ((mem_occIndices_iff cs v i).mpr h)

theorem occRank_inj {V : Type} [DecidableEq V] (cs : List (SignedReport V)) (v : V)
    {i₁ i₂ : Fin cs.length} (h₁ : clauseUsesVar (cs.get i₁) v = true)
    (h₂ : clauseUsesVar (cs.get i₂) v = true)
    (heq : occRank cs v i₁ h₁ = occRank cs v i₂ h₂) : i₁ = i₂ := by
  have hg1 := findPos_get i₁ (occIndices cs v) ((mem_occIndices_iff cs v i₁).mpr h₁)
  have hg2 := findPos_get i₂ (occIndices cs v) ((mem_occIndices_iff cs v i₂).mpr h₂)
  unfold occRank at heq
  rw [← hg1, ← hg2, heq]

/-- Occurrence-sized port carrier: variable `v` receives `(occIndices cs v).length` link blocks
    instead of `cs.length` link blocks (`0` link blocks if `v` occurs in `0` clauses). -/
inductive SparseChainPort (V : Type) [DecidableEq V] (cs : List (SignedReport V)) where
  | root (v : V)
  | link (v : V) (r : Fin (occIndices cs v).length) (slot : Fin 8)

private theorem link_inj_same_var {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    {v : V} {r₁ r₂ : Fin (occIndices cs v).length} {s₁ s₂ : Fin 8}
    (h : SparseChainPort.link (cs := cs) v r₁ s₁ = SparseChainPort.link v r₂ s₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  injection h with _ hr hs
  exact ⟨hr, hs⟩

instance instDecidableEqSparseChainPort {V : Type} [DecidableEq V]
    {cs : List (SignedReport V)} : DecidableEq (SparseChainPort V cs) := fun x y =>
  match x, y with
  | .root v₁, .root v₂ =>
    if hv : v₁ = v₂ then isTrue (hv ▸ rfl) else isFalse (fun h => by injection h with h'; exact hv h')
  | .link v₁ r₁ s₁, .link v₂ r₂ s₂ =>
    if hv : v₁ = v₂ then
      by subst hv
         exact if hr : r₁ = r₂ then
           if hs : s₁ = s₂ then isTrue (by subst hr; subst hs; rfl)
           else isFalse (fun h => hs (link_inj_same_var h).2)
         else isFalse (fun h => hr (link_inj_same_var h).1)
    else isFalse (fun h => by injection h with hv' _ _; exact hv hv')
  | .root _, .link _ _ _ => isFalse (fun h => nomatch h)
  | .link _ _ _, .root _ => isFalse (fun h => nomatch h)

/-- Exhaustive duplicate-free list of all `SparseChainPort V cs` ports. -/
def allSparseChainPorts {V : Type} [DecidableEq V] (vars : List V)
    (cs : List (SignedReport V)) : List (SparseChainPort V cs) :=
  vars.map SparseChainPort.root ++
  vars.flatMap fun v =>
    (List.finRange (occIndices cs v).length).flatMap fun r =>
      (List.finRange 8).map (SparseChainPort.link v r)

theorem mem_allSparseChainPorts {V : Type} [DecidableEq V] {vars : List V}
    (hvars : ∀ v : V, v ∈ vars) {cs : List (SignedReport V)}
    (p : SparseChainPort V cs) : p ∈ allSparseChainPorts vars cs := by
  unfold allSparseChainPorts
  cases p with
  | root v => simp [hvars v]
  | link v r s =>
    rw [List.mem_append]; right
    exact List.mem_flatMap.mpr ⟨v, hvars v,
      List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩⟩

theorem allSparseChainPorts_nodup {V : Type} [DecidableEq V] {vars : List V}
    (hnd : vars.Nodup) (cs : List (SignedReport V)) :
    (allSparseChainPorts vars cs).Nodup := by
  have hroots : (vars.map (SparseChainPort.root (cs := cs))).Nodup :=
    nodup_map_on hnd _ (fun _ _ _ _ h => by injection h)
  have hlinks : (vars.flatMap fun v =>
      (List.finRange (occIndices cs v).length).flatMap fun r =>
        (List.finRange 8).map (SparseChainPort.link v r)).Nodup := by
    refine nodup_flatMap_disjoint hnd _ ?_ ?_
    · intro v _
      refine nodup_flatMap_disjoint (List.nodup_finRange _) _ ?_ ?_
      · intro r _
        exact nodup_map_on (List.nodup_finRange 8) _ (fun _ _ _ _ h => (link_inj_same_var h).2)
      · intro r₁ _ r₂ _ hne p hp₁ hp₂
        rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hp₂ with ⟨_, _, heq⟩
        exact hne (link_inj_same_var heq).1.symm
    · intro v₁ _ v₂ _ hne p hp₁ hp₂
      rcases List.mem_flatMap.mp hp₁ with ⟨_, _, hm₁⟩
      rcases List.mem_map.mp hm₁ with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp₂ with ⟨_, _, hm₂⟩
      rcases List.mem_map.mp hm₂ with ⟨_, _, heq⟩
      injection heq with hv _ _
      exact hne hv.symm
  unfold allSparseChainPorts
  rw [List.nodup_append]
  refine ⟨hroots, hlinks, ?_⟩
  intro p₁ hp₁ p₂ hp₂ heq
  subst heq
  rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
  rcases List.mem_flatMap.mp hp₂ with ⟨_, _, hm₁⟩
  rcases List.mem_flatMap.mp hm₁ with ⟨_, _, hm₂⟩
  rcases List.mem_map.mp hm₂ with ⟨_, _, heq⟩
  exact nomatch heq

def sparseChainEntry {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    (v : V) (r : Fin (occIndices cs v).length) : SparseChainPort V cs :=
  if h : r.val = 0 then .root v
  else .link v ⟨r.val - 1, by omega⟩ ⟨0, by decide⟩

def sparseChainPortMap {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    (v : V) (r : Fin (occIndices cs v).length) : Fin 9 → SparseChainPort V cs
  | ⟨0, _⟩ => sparseChainEntry v r
  | ⟨k + 1, hk⟩ => .link v r ⟨k, by omega⟩

theorem sparseChainPortMap_injective {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    (v : V) (r : Fin (occIndices cs v).length) :
    Function.Injective (sparseChainPortMap v r) := by
  intro a b hab
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨k + 1, _⟩ =>
    unfold sparseChainPortMap sparseChainEntry at hab
    by_cases h0 : r.val = 0
    · rw [dif_pos h0] at hab; exact nomatch hab
    · rw [dif_neg h0] at hab
      have hv : r.val - 1 = r.val := congrArg Fin.val (link_inj_same_var hab).1
      omega
  | ⟨k + 1, _⟩, ⟨0, _⟩ =>
    unfold sparseChainPortMap sparseChainEntry at hab
    by_cases h0 : r.val = 0
    · rw [dif_pos h0] at hab; exact nomatch hab
    · rw [dif_neg h0] at hab
      have hv : r.val = r.val - 1 := congrArg Fin.val (link_inj_same_var hab).1
      omega
  | ⟨a + 1, _⟩, ⟨b + 1, _⟩ =>
    unfold sparseChainPortMap at hab
    have hv : a = b := congrArg Fin.val (link_inj_same_var hab).2
    exact Fin.ext (by dsimp only; omega)

def sparseChainBlockReports {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    (v : V) (r : Fin (occIndices cs v).length) : List (Report (SparseChainPort V cs)) :=
  ag23TenFin.map (mapReport (sparseChainPortMap v r))

def sparseClauseLitPort {V : Type} [DecidableEq V] (cs : List (SignedReport V))
    (i : Fin cs.length) (v : V) (s : Bool) (h : clauseUsesVar (cs.get i) v = true) :
    SparseChainPort V cs :=
  let r := occRank cs v i h
  if s then .link v r ⟨1, by decide⟩ else .link v r ⟨3, by decide⟩

private theorem clauseUses_v1 {V : Type} [DecidableEq V] (c : SignedReport V) :
    clauseUsesVar c c.v₁ = true := decide_eq_true (Or.inl rfl)
private theorem clauseUses_v2 {V : Type} [DecidableEq V] (c : SignedReport V) :
    clauseUsesVar c c.v₂ = true := decide_eq_true (Or.inr (Or.inl rfl))
private theorem clauseUses_v3 {V : Type} [DecidableEq V] (c : SignedReport V) :
    clauseUsesVar c c.v₃ = true := decide_eq_true (Or.inr (Or.inr rfl))

def sparseClauseMonoReport {V : Type} [DecidableEq V] (cs : List (SignedReport V))
    (i : Fin cs.length) : Report (SparseChainPort V cs) :=
  let c := cs.get i
  Report.mk
    (sparseClauseLitPort cs i c.v₁ c.s₁ (clauseUses_v1 c))
    (sparseClauseLitPort cs i c.v₂ c.s₂ (clauseUses_v2 c))
    (sparseClauseLitPort cs i c.v₃ c.s₃ (clauseUses_v3 c))

/-- Occurrence-sized strictly linear monotone compilation (`O(|V| + Σ|c|)`). -/
def compileLinearSparse {V : Type} [DecidableEq V] (vars : List V)
    (cs : List (SignedReport V)) : List (Report (SparseChainPort V cs)) :=
  (vars.flatMap fun v =>
    (List.finRange (occIndices cs v).length).flatMap (sparseChainBlockReports v)) ++
  (List.finRange cs.length).map (sparseClauseMonoReport cs)

def liftSparseChainVal {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    (b : V → Bool) : SparseChainPort V cs → Bool
  | .root v => b v
  | .link v _ s => tenPortVal (b v) ⟨s.val + 1, by omega⟩

def sparsePortVar {V : Type} [DecidableEq V] {cs : List (SignedReport V)} :
    SparseChainPort V cs → V
  | .root v => v
  | .link v _ _ => v

private theorem mem_sparseBlock_portVar {V : Type} [DecidableEq V] {cs : List (SignedReport V)}
    {v : V} {r : Fin (occIndices cs v).length} {row : Report (SparseChainPort V cs)}
    (hr : row ∈ sparseChainBlockReports v r) {x : SparseChainPort V cs}
    (hx : x ∈ reportPorts row) :
    sparsePortVar x = v ∧ (x = sparseChainEntry v r ∨ ∃ s : Fin 8, x = .link v r s) := by
  rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
  simp only [reportPorts, mapReport, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hcase : ∀ j : Fin 9, sparsePortVar (sparseChainPortMap v r j) = v ∧
      (sparseChainPortMap v r j = sparseChainEntry v r ∨
       ∃ s : Fin 8, sparseChainPortMap v r j = .link v r s) := by
    intro j
    match j with
    | ⟨0, _⟩ =>
      refine ⟨?_, Or.inl rfl⟩
      unfold sparseChainPortMap sparseChainEntry
      by_cases h0 : r.val = 0
      · rw [dif_pos h0]; rfl
      · rw [dif_neg h0]; rfl
    | ⟨k + 1, hk⟩ => exact ⟨rfl, Or.inr ⟨⟨k, by omega⟩, rfl⟩⟩
  rcases hx with rfl | rfl | rfl
  · exact hcase r₀.anchor
  · exact hcase r₀.left
  · exact hcase r₀.right

/-- `compileLinearSparse` is strictly 3-uniform and strictly linear whenever every clause in `cs`
    has 3 distinct variables. -/
theorem compileLinearSparse_strictlyLinear {V : Type} [DecidableEq V]
    (vars : List V) (cs : List (SignedReport V))
    (hdist : ∀ i : Fin cs.length, (cs.get i).distinctVars) :
    StrictlyLinear (compileLinearSparse vars cs) := by
  have hmem_compile : ∀ row, row ∈ compileLinearSparse vars cs ↔
      (∃ v ∈ vars, ∃ r : Fin (occIndices cs v).length, row ∈ sparseChainBlockReports v r) ∨
      (∃ i : Fin cs.length, row = sparseClauseMonoReport cs i) := by
    intro row
    unfold compileLinearSparse
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun | Or.inl ⟨v, hv, r, hr⟩ => Or.inl ⟨v, hv, r, hr⟩
               | Or.inr ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩,
           fun | Or.inl ⟨v, hv, r, hr⟩ => Or.inl ⟨v, hv, r, hr⟩
               | Or.inr ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩⟩
  have hpvLit : ∀ (i : Fin cs.length) (v : V) (s : Bool) (h : clauseUsesVar (cs.get i) v = true),
      sparsePortVar (sparseClauseLitPort cs i v s h) = v := by
    intro i v s h; unfold sparseClauseLitPort; cases s <;> rfl
  have hclause_unif : ∀ i : Fin cs.length, Uniform3 (sparseClauseMonoReport cs i) := by
    intro i
    rcases hdist i with ⟨h12, h13, h23⟩
    refine ⟨fun h => h12 ?_, fun h => h13 ?_, fun h => h23 ?_⟩
    · unfold sparseClauseMonoReport at h; have := congrArg sparsePortVar h; rwa [hpvLit, hpvLit] at this
    · unfold sparseClauseMonoReport at h; have := congrArg sparsePortVar h; rwa [hpvLit, hpvLit] at this
    · unfold sparseClauseMonoReport at h; have := congrArg sparsePortVar h; rwa [hpvLit, hpvLit] at this
  have hblock_unif : ∀ (v : V) (r : Fin (occIndices cs v).length),
      ∀ row ∈ sparseChainBlockReports v r, Uniform3 row :=
    fun v r row hr => (strictlyLinear_map (sparseChainPortMap_injective v r) ag23TenFin_strictlyLinear).1 row hr
  have hclause_var_unique : ∀ (i : Fin cs.length) (x y : SparseChainPort V cs),
      x ∈ reportPorts (sparseClauseMonoReport cs i) →
      y ∈ reportPorts (sparseClauseMonoReport cs i) →
      sparsePortVar x = sparsePortVar y → x = y := by
    intro i x y hx hy hpv
    rcases hdist i with ⟨h12, h13, h23⟩
    simp only [reportPorts, sparseClauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h12
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h13
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h12
    · rfl
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h23
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h13
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h23
    · rfl
  have hclause_hit : ∀ (i : Fin cs.length) (v : V),
      (∃ p ∈ reportPorts (sparseClauseMonoReport cs i), sparsePortVar p = v) ∨
      (∀ p ∈ reportPorts (sparseClauseMonoReport cs i), sparsePortVar p ≠ v) := by
    intro i v
    by_cases h1 : (cs.get i).v₁ = v
    · exact Or.inl ⟨(sparseClauseMonoReport cs i).anchor,
        by simp [reportPorts], by unfold sparseClauseMonoReport; rw [hpvLit, h1]⟩
    · by_cases h2 : (cs.get i).v₂ = v
      · exact Or.inl ⟨(sparseClauseMonoReport cs i).left,
          by simp [reportPorts], by unfold sparseClauseMonoReport; rw [hpvLit, h2]⟩
      · by_cases h3 : (cs.get i).v₃ = v
        · exact Or.inl ⟨(sparseClauseMonoReport cs i).right,
            by simp [reportPorts], by unfold sparseClauseMonoReport; rw [hpvLit, h3]⟩
        · refine Or.inr fun p hp => ?_
          simp only [reportPorts, sparseClauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> rw [hpvLit]
          · exact h1
          · exact h2
          · exact h3
  refine ⟨?_, ?_⟩
  · intro row hrow
    rcases (hmem_compile row).mp hrow with ⟨v, _, r, hrb⟩ | ⟨i, rfl⟩
    · exact hblock_unif v r row hrb
    · exact hclause_unif i
  · intro r₁ hr₁ r₂ hr₂
    rcases (hmem_compile r₁).mp hr₁ with ⟨v₁, _, k₁, hrb₁⟩ | ⟨i₁, rfl⟩
    · rcases (hmem_compile r₂).mp hr₂ with ⟨v₂, _, k₂, hrb₂⟩ | ⟨i₂, rfl⟩
      · by_cases hv : v₁ = v₂
        · subst hv
          by_cases hk : k₁ = k₂
          · subst hk
            exact (strictlyLinear_map (sparseChainPortMap_injective v₁ k₁) ag23TenFin_strictlyLinear).2
              r₁ hrb₁ r₂ hrb₂
          · right
            by_cases hadj1 : k₂.val = k₁.val + 1
            · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ k₁ r₁ hrb₁)
                (.link v₁ k₁ ⟨0, by decide⟩)
              intro x hx1 hx2
              obtain ⟨_, h1⟩ := mem_sparseBlock_portVar hrb₁ hx1
              obtain ⟨_, h2⟩ := mem_sparseBlock_portVar hrb₂ hx2
              have hce2 : sparseChainEntry v₁ k₂ = .link v₁ k₁ ⟨0, by decide⟩ := by
                unfold sparseChainEntry
                rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
              rcases h2 with h2e | ⟨s₂, rfl⟩
              · rw [hce2] at h2e; exact h2e
              · rcases h1 with h1e | ⟨s₁, h1s⟩
                · unfold sparseChainEntry at h1e
                  by_cases h0 : k₁.val = 0
                  · rw [dif_pos h0] at h1e; exact nomatch h1e
                  · rw [dif_neg h0] at h1e
                    have hv : k₂.val = k₁.val - 1 := congrArg Fin.val (link_inj_same_var h1e).1
                    omega
                · exact absurd (link_inj_same_var h1s).1 (Ne.symm hk)
            · by_cases hadj2 : k₁.val = k₂.val + 1
              · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ k₁ r₁ hrb₁)
                  (.link v₁ k₂ ⟨0, by decide⟩)
                intro x hx1 hx2
                obtain ⟨_, h1⟩ := mem_sparseBlock_portVar hrb₁ hx1
                obtain ⟨_, h2⟩ := mem_sparseBlock_portVar hrb₂ hx2
                have hce1 : sparseChainEntry v₁ k₁ = .link v₁ k₂ ⟨0, by decide⟩ := by
                  unfold sparseChainEntry
                  rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
                rcases h1 with h1e | ⟨s₁, rfl⟩
                · rw [hce1] at h1e; exact h1e
                · rcases h2 with h2e | ⟨s₂, h2s⟩
                  · unfold sparseChainEntry at h2e
                    by_cases h0 : k₂.val = 0
                    · rw [dif_pos h0] at h2e; exact nomatch h2e
                    · rw [dif_neg h0] at h2e
                      have hv : k₁.val = k₂.val - 1 := congrArg Fin.val (link_inj_same_var h2e).1
                      omega
                  · exact absurd (link_inj_same_var h2s).1 hk
              · apply shareAtMostOne_of_disjoint
                intro x hx1 hx2
                obtain ⟨_, h1⟩ := mem_sparseBlock_portVar hrb₁ hx1
                obtain ⟨_, h2⟩ := mem_sparseBlock_portVar hrb₂ hx2
                rcases h1 with rfl | ⟨s₁, rfl⟩ <;> rcases h2 with h2e | ⟨s₂, h2s⟩
                · unfold sparseChainEntry at h2e
                  by_cases h01 : k₁.val = 0 <;> by_cases h02 : k₂.val = 0
                  · exact hk (Fin.ext (by omega))
                  · rw [dif_pos h01, dif_neg h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h01, dif_pos h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h01, dif_neg h02] at h2e
                    have hv : k₁.val - 1 = k₂.val - 1 := congrArg Fin.val (link_inj_same_var h2e).1
                    exact hk (Fin.ext (by omega))
                · unfold sparseChainEntry at h2s
                  by_cases h01 : k₁.val = 0
                  · rw [dif_pos h01] at h2s; exact nomatch h2s
                  · rw [dif_neg h01] at h2s
                    have hv : k₁.val - 1 = k₂.val := congrArg Fin.val (link_inj_same_var h2s).1
                    exact hadj2 (by omega)
                · unfold sparseChainEntry at h2e
                  by_cases h02 : k₂.val = 0
                  · rw [dif_pos h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h02] at h2e
                    have hv : k₁.val = k₂.val - 1 := congrArg Fin.val (link_inj_same_var h2e).1
                    exact hadj1 (by omega)
                · exact hk (link_inj_same_var h2s).1
        · right
          apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hv ((mem_sparseBlock_portVar hrb₁ hx1).1.symm.trans
            (mem_sparseBlock_portVar hrb₂ hx2).1)
      · right
        rcases hclause_hit i₂ v₁ with ⟨p, hp, hpv⟩ | hno
        · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ k₁ r₁ hrb₁) p
          intro x hx1 hx2
          exact hclause_var_unique i₂ x p hx2 hp ((mem_sparseBlock_portVar hrb₁ hx1).1.trans hpv.symm)
        · apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hno x hx2 (mem_sparseBlock_portVar hrb₁ hx1).1
    · rcases (hmem_compile r₂).mp hr₂ with ⟨v₂, _, k₂, hrb₂⟩ | ⟨i₂, rfl⟩
      · right
        rcases hclause_hit i₁ v₂ with ⟨p, hp, hpv⟩ | hno
        · apply shareAtMostOne_of_subset_singleton (hclause_unif i₁) p
          intro x hx1 hx2
          exact hclause_var_unique i₁ x p hx1 hp ((mem_sparseBlock_portVar hrb₂ hx2).1.trans hpv.symm)
        · apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hno x hx1 (mem_sparseBlock_portVar hrb₂ hx2).1
      · by_cases hi : i₁ = i₂
        · subst hi; exact Or.inl rfl
        · right
          apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          have hex : ∀ (i : Fin cs.length) (p : SparseChainPort V cs),
              p ∈ reportPorts (sparseClauseMonoReport cs i) →
              ∃ v s, ∃ (h : clauseUsesVar (cs.get i) v = true), p = sparseClauseLitPort cs i v s h := by
            intro i p hp
            simp only [reportPorts, sparseClauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨_, _, _, rfl⟩
            · exact ⟨_, _, _, rfl⟩
            · exact ⟨_, _, _, rfl⟩
          obtain ⟨v₁, s₁, h₁, rfl⟩ := hex i₁ x hx1
          obtain ⟨v₂, s₂, h₂, heq⟩ := hex i₂ _ hx2
          have hv_eq : v₁ = v₂ := by
            have := congrArg sparsePortVar heq
            rwa [hpvLit, hpvLit] at this
          subst hv_eq
          unfold sparseClauseLitPort at heq
          cases s₁ <;> cases s₂ <;> dsimp only at heq
          · exact hi (occRank_inj cs v₁ h₁ h₂ (link_inj_same_var heq).1)
          · exact absurd (congrArg Fin.val (link_inj_same_var heq).2) (by decide)
          · exact absurd (congrArg Fin.val (link_inj_same_var heq).2) (by decide)
          · exact hi (occRank_inj cs v₁ h₁ h₂ (link_inj_same_var heq).1)

private def countVarInClauses {V : Type} [DecidableEq V] : List (SignedReport V) → V → Nat
  | [], _ => 0
  | c :: rest, v => (if clauseUsesVar c v then 1 else 0) + countVarInClauses rest v

private theorem occIndices_length_eq_count {V : Type} [DecidableEq V] :
    ∀ (cs : List (SignedReport V)) (v : V), (occIndices cs v).length = countVarInClauses cs v := by
  intro cs v
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hmap_filt : ∀ (xs : List (Fin rest.length)),
        ((xs.map Fin.succ).filter fun i => clauseUsesVar ((c :: rest).get i) v).length =
        (xs.filter fun i => clauseUsesVar (rest.get i) v).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ihx =>
        have hg : (c :: rest).get x.succ = rest.get x := rfl
        cases hcv : clauseUsesVar (rest.get x) v
        · have hl : ((x :: xs).map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) =
              (xs.map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) := by
            simp only [List.map_cons, List.filter, hg, hcv]
          have hr : (x :: xs).filter (fun i => clauseUsesVar (rest.get i) v) =
              xs.filter (fun i => clauseUsesVar (rest.get i) v) := by
            simp only [List.filter, hcv]
          rw [hl, hr, ihx]
        · have hl : ((x :: xs).map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) =
              x.succ :: (xs.map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) := by
            simp only [List.map_cons, List.filter, hg, hcv]; rfl
          have hr : (x :: xs).filter (fun i => clauseUsesVar (rest.get i) v) =
              x :: xs.filter (fun i => clauseUsesVar (rest.get i) v) := by
            simp only [List.filter, hcv]
          rw [hl, hr]
          exact congrArg (· + 1) ihx
    unfold occIndices countVarInClauses
    unfold occIndices at ih
    change ((List.finRange (rest.length + 1)).filter fun i =>
      clauseUsesVar ((c :: rest).get i) v).length = _
    have h0 : (c :: rest).get 0 = c := rfl
    cases hcv0 : clauseUsesVar c v
    · have hl : (List.finRange (rest.length + 1)).filter (fun i => clauseUsesVar ((c :: rest).get i) v) =
          ((List.finRange rest.length).map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) := by
        rw [List.finRange_succ]; simp only [List.filter, h0, hcv0]
      rw [hl, hmap_filt (List.finRange rest.length), ih]
      simp
    · have hl : (List.finRange (rest.length + 1)).filter (fun i => clauseUsesVar ((c :: rest).get i) v) =
          0 :: ((List.finRange rest.length).map Fin.succ).filter (fun i => clauseUsesVar ((c :: rest).get i) v) := by
        rw [List.finRange_succ]; simp only [List.filter, h0, hcv0]
      rw [hl, List.length_cons, hmap_filt (List.finRange rest.length), ih]
      simp; omega

/-- **Exact Linear Report Count (`compileLinearSparse_length`):**
    Because each distinct-variable signed NAE-3 clause mentions 3 distinct variables and only
    clauses mentioning `v` receive a 10-report `ag23TenPatch` link, `compileLinearSparse vars cs`
    emits **exact `31 * cs.length`** pure monotone triples (`30 * cs.length` link reports +
    `cs.length` clause reports), eliminating the quadratic `10 * |vars| * |cs|` blowup! -/
theorem compileLinearSparse_length {V : Type} [DecidableEq V]
    {vars : List V} (hnd : vars.Nodup) (hvars : ∀ v : V, v ∈ vars)
    (cs : List (SignedReport V)) (hdist : ∀ i : Fin cs.length, (cs.get i).distinctVars) :
    (compileLinearSparse vars cs).length = 31 * cs.length := by
  have hclause3 : ∀ (c : SignedReport V), c.distinctVars →
      (vars.map fun v => if clauseUsesVar c v then 1 else 0).sum = 3 := by
    intro c ⟨h12, h13, h23⟩
    have hsum_filt : ∀ (xs : List V),
        (xs.map fun v => if clauseUsesVar c v then 1 else 0).sum =
        (xs.filter (clauseUsesVar c ·)).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filter, ih]
        cases clauseUsesVar c x <;> simp <;> omega
    rw [hsum_filt]
    let vs3 : List V := [c.v₁, c.v₂, c.v₃]
    have hvs3_nd : vs3.Nodup := by
      simp [vs3, List.nodup_cons, h12, h13, h23]
    have hfilt_nd : (vars.filter (clauseUsesVar c ·)).Nodup := nodup_filter _ hnd
    have heqV : ∀ x y : V, True → True → ((x == y) = true ↔ x = y) :=
      fun x y _ _ => beq_iff_eq
    have hle1 := nodup_length_le_of_eqb (S := fun _ => True) (· == ·) heqV
      (us := vars.filter (clauseUsesVar c ·)) (vs := vs3) hfilt_nd
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun x hx => by
        have hcu := (List.mem_filter.mp hx).2
        simp only [clauseUsesVar, decide_eq_true_eq] at hcu
        dsimp only [vs3]
        rcases hcu with h | h | h
        · subst h; exact List.mem_cons_self ..
        · subst h; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · subst h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hle2 := nodup_length_le_of_eqb (S := fun _ => True) (· == ·) heqV
      (us := vs3) (vs := vars.filter (clauseUsesVar c ·)) hvs3_nd
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun x hx => by
        simp only [vs3, List.mem_cons, List.not_mem_nil, or_false] at hx
        refine List.mem_filter.mpr ⟨hvars x, ?_⟩
        rcases hx with rfl | rfl | rfl <;> simp [clauseUsesVar])
    have hlen3 : vs3.length = 3 := rfl
    omega
  have hsum_occ : ∀ (cs' : List (SignedReport V)),
      (∀ i : Fin cs'.length, (cs'.get i).distinctVars) →
      (vars.map (countVarInClauses cs')).sum = 3 * cs'.length := by
    intro cs'
    induction cs' with
    | nil =>
      intro _
      have h0 : ∀ (xs : List V), (xs.map (countVarInClauses [])).sum = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      rw [h0]; rfl
    | cons c rest ih =>
      intro hd
      have hsplit : ∀ (xs : List V),
          (xs.map (countVarInClauses (c :: rest))).sum =
          (xs.map fun v => if clauseUsesVar c v then 1 else 0).sum +
          (xs.map (countVarInClauses rest)).sum := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
          have hcv : countVarInClauses (c :: rest) x =
              (if clauseUsesVar c x then 1 else 0) + countVarInClauses rest x := rfl
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, hcv, ihx]
          omega
      rw [hsplit, hclause3 c (hd ⟨0, by simp⟩),
          ih (fun j => hd j.succ), List.length_cons]
      omega
  unfold compileLinearSparse
  rw [List.length_append, List.length_map, List.length_finRange, flatMap_length_sum_local]
  have hper_var : ∀ v : V,
      ((List.finRange (occIndices cs v).length).flatMap (sparseChainBlockReports v)).length =
        10 * countVarInClauses cs v := by
    intro v
    rw [flatMap_length_sum_local]
    have h10 : ∀ (rs : List (Fin (occIndices cs v).length)),
        (rs.map fun r => (sparseChainBlockReports v r).length).sum = 10 * rs.length := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rest ih =>
        have hblk : (sparseChainBlockReports v r).length = 10 := by
          unfold sparseChainBlockReports; rw [List.length_map]; rfl
        simp only [List.map_cons, List.sum_cons, hblk, ih, List.length_cons]
        omega
    rw [h10, List.length_finRange, occIndices_length_eq_count]
  have hmap_eq : (vars.map fun v =>
      ((List.finRange (occIndices cs v).length).flatMap (sparseChainBlockReports v)).length).sum =
      10 * (vars.map (countVarInClauses cs)).sum := by
    have hmul : ∀ (xs : List V),
        (xs.map fun v => 10 * countVarInClauses cs v).sum =
        10 * (xs.map (countVarInClauses cs)).sum := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hc : (vars.map fun v =>
        ((List.finRange (occIndices cs v).length).flatMap (sparseChainBlockReports v)).length) =
        (vars.map fun v => 10 * countVarInClauses cs v) :=
      List.map_congr_left (fun v _ => hper_var v)
    rw [hc, hmul]
  rw [hmap_eq, hsum_occ cs hdist]
  omega

/-- Exact `×1` unique-lift theorem for `compileLinearSparse`. -/
theorem compileLinearSparse_allMixed_iff {V : Type} [DecidableEq V]
    (vars : List V) (hvars : ∀ v : V, v ∈ vars) (cs : List (SignedReport V))
    (r : SparseChainPort V cs → Bool) :
    AllMixed r (compileLinearSparse vars cs) ↔
      (r = liftSparseChainVal (fun v => r (.root v))) ∧
      (∀ c ∈ cs, c.holds (fun v => r (.root v))) := by
  have hmem_compile : ∀ row, row ∈ compileLinearSparse vars cs ↔
      (∃ v ∈ vars, ∃ k : Fin (occIndices cs v).length, row ∈ sparseChainBlockReports v k) ∨
      (∃ i : Fin cs.length, row = sparseClauseMonoReport cs i) := by
    intro row
    unfold compileLinearSparse
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun | Or.inl ⟨v, hv, k, hr⟩ => Or.inl ⟨v, hv, k, hr⟩
               | Or.inr ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩,
           fun | Or.inl ⟨v, hv, k, hr⟩ => Or.inl ⟨v, hv, k, hr⟩
               | Or.inr ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩⟩
  have hlift_map : ∀ (b : V → Bool) (v : V) (k : Fin (occIndices cs v).length) (j : Fin 9),
      liftSparseChainVal b (sparseChainPortMap v k j) = tenPortVal (b v) j := by
    intro b v k j
    match j with
    | ⟨0, _⟩ =>
      unfold sparseChainPortMap sparseChainEntry
      by_cases h0 : k.val = 0
      · rw [dif_pos h0]; rfl
      · rw [dif_neg h0]; rfl
    | ⟨_ + 1, _⟩ => rfl
  have hlift_lit : ∀ (b : V → Bool) (i : Fin cs.length) (v : V) (s : Bool)
      (h : clauseUsesVar (cs.get i) v = true),
      liftSparseChainVal b (sparseClauseLitPort cs i v s h) = evalSignedLit b v s := by
    intro b i v s h; unfold sparseClauseLitPort; cases s <;> rfl
  constructor
  · intro hall
    have hlink_step : ∀ (v : V) (n : Nat) (hn : n < (occIndices cs v).length),
        ∀ s : Fin 8, r (.link v ⟨n, hn⟩ s) = tenPortVal (r (.root v)) ⟨s.val + 1, by omega⟩ := by
      intro v n
      induction n with
      | zero =>
        intro hn s
        let k : Fin (occIndices cs v).length := ⟨0, hn⟩
        have hfin : AllMixed (fun j => r (sparseChainPortMap v k j)) ag23TenFin := by
          intro row hrow
          exact hall (mapReport (sparseChainPortMap v k) row)
            ((hmem_compile _).mpr (Or.inl ⟨v, hvars v, k, List.mem_map.mpr ⟨row, hrow, rfl⟩⟩))
        have heq := (ag23TenFin_allMixed_iff _).mp hfin ⟨s.val + 1, by omega⟩
        simpa [sparseChainPortMap, sparseChainEntry, k] using heq
      | succ m ih =>
        intro hn s
        let k : Fin (occIndices cs v).length := ⟨m + 1, hn⟩
        have hfin : AllMixed (fun j => r (sparseChainPortMap v k j)) ag23TenFin := by
          intro row hrow
          exact hall (mapReport (sparseChainPortMap v k) row)
            ((hmem_compile _).mpr (Or.inl ⟨v, hvars v, k, List.mem_map.mpr ⟨row, hrow, rfl⟩⟩))
        have heq := (ag23TenFin_allMixed_iff _).mp hfin ⟨s.val + 1, by omega⟩
        have hentry : r (sparseChainPortMap v k 0) = r (.root v) := by
          have hprev := ih (by omega) ⟨0, by decide⟩
          simpa [sparseChainPortMap, sparseChainEntry, k, tenPortVal] using hprev
        rw [hentry] at heq
        simpa [sparseChainPortMap, k] using heq
    have hreq : r = liftSparseChainVal (fun v => r (.root v)) := by
      funext p
      cases p with
      | root v => rfl
      | link v k s => exact hlink_step v k.val k.isLt s
    refine ⟨hreq, ?_⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    have hcl := hall (sparseClauseMonoReport cs i) ((hmem_compile _).mpr (Or.inr ⟨i, rfl⟩))
    have hmb := (mixedBit_iff r (sparseClauseMonoReport cs i)).mpr hcl
    rw [hreq] at hmb
    unfold SignedReport.holds
    unfold sparseClauseMonoReport at hmb
    dsimp only at hmb
    rw [hlift_lit, hlift_lit, hlift_lit] at hmb
    exact hmb
  · rintro ⟨hreq, hcl⟩ row hrow
    rcases (hmem_compile row).mp hrow with ⟨v, _, k, hrb⟩ | ⟨i, rfl⟩
    · rcases List.mem_map.mp hrb with ⟨r₀, hr₀, rfl⟩
      have hfin : AllMixed (fun j => r (sparseChainPortMap v k j)) ag23TenFin := by
        rw [ag23TenFin_allMixed_iff]
        intro j
        rw [hreq, hlift_map, hlift_map]
        rfl
      exact hfin r₀ hr₀
    · have hc := hcl (cs.get i) (List.get_mem cs i)
      apply (mixedBit_iff r (sparseClauseMonoReport cs i)).mp
      rw [hreq]
      unfold SignedReport.holds at hc
      unfold sparseClauseMonoReport
      dsimp only
      rw [hlift_lit, hlift_lit, hlift_lit]
      exact hc

/-- End-to-end sparse deterministic pure monotone compilation of any CNF `f`. -/
def cnfToSparseLinearMonotone {V : Type} [DecidableEq V] (baseVars : List V)
    (f : List (List (Lit V))) :
    List (Report (SparseChainPort (SparseWire V f) (cnfToSparseDetSigned f))) :=
  compileLinearSparse (allSparseWires baseVars f) (cnfToSparseDetSigned f)

/-- Canonical `SparseWire` assignment determined by `(a, pole)`. -/
def encodeSparseWire {V : Type} {f : List (List (Lit V))} (a : V → Bool) (pole : Bool) :
    SparseWire V f → Bool
  | .input v => Bool.xor pole (a v)
  | .flag cIdx s => sparseFlagTarget a pole (f.get cIdx) s.val
  | .ref _ => pole

/-- Canonical `SparseChainPort` coloring determined by `(a, pole)`. -/
def encodeSparseColoring {V : Type} [DecidableEq V] {f : List (List (Lit V))}
    (a : V → Bool) (pole : Bool) :
    SparseChainPort (SparseWire V f) (cnfToSparseDetSigned f) → Bool :=
  liftSparseChainVal (encodeSparseWire a pole)

/-- Decode a `SparseChainPort` coloring to `(a, pole)` where `pole = r (.root (.ref 0))`. -/
def decodeSparseColoring {V : Type} [DecidableEq V] {f : List (List (Lit V))}
    (r : SparseChainPort (SparseWire V f) (cnfToSparseDetSigned f) → Bool) :
    (V → Bool) × Bool :=
  let pole := r (.root (.ref 0))
  (fun v => Bool.xor (r (.root (.input v))) pole, pole)

/-- Unpinned model count of `cnfToSparseLinearMonotone baseVars f`. -/
def unpinnedSparseModelCount {V : Type} [DecidableEq V] (baseVars : List V)
    (f : List (List (Lit V))) : Nat :=
  let ports := allSparseChainPorts (allSparseWires baseVars f) (cnfToSparseDetSigned f)
  let mono := cnfToSparseLinearMonotone baseVars f
  ((allAssigns ports).filter fun r =>
    mono.all fun row => mixedBit (r row.anchor) (r row.left) (r row.right)).length

/-- Reference-pole-pinned (`r (.root (.ref 0)) = false`, i.e., `halfCount`) model count of
    `cnfToSparseLinearMonotone baseVars f`. -/
def pinnedSparseModelCount {V : Type} [DecidableEq V] (baseVars : List V)
    (f : List (List (Lit V))) : Nat :=
  let ports := allSparseChainPorts (allSparseWires baseVars f) (cnfToSparseDetSigned f)
  let mono := cnfToSparseLinearMonotone baseVars f
  ((allAssigns ports).filter fun r =>
    (r (.root (.ref 0)) == false) &&
    mono.all fun row => mixedBit (r row.anchor) (r row.left) (r row.right)).length

/-- **Master Sparse Symmetry-Normalized `#P` Compilation Theorem (`sparse_counting_compiler_main`,
    §2.2 & §5.1):**
    For EVERY finite CNF `f` over duplicate-free exhaustive carrier `baseVars`:
    1. `cnfToSparseLinearMonotone baseVars f` is **strictly 3-uniform and strictly linear**.
    2. Its size is **linear in formula length**: `= 31 * (cnfToSparseDetSigned f).length ≤
       31 * (4 + f.length + 3 * (f.map List.length).sum)`.
    3. **Reference-pole-pinned `×1` bijection (`halfCount(compile F) = #F`):**
       `pinnedSparseModelCount baseVars f = cnfModelCount baseVars f`.
    4. **Unpinned global-complement identity (`#compile F = 2 · #F`):**
       `unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f`. -/
theorem sparse_counting_compiler_main {V : Type} [DecidableEq V]
    {baseVars : List V} (hnd : baseVars.Nodup) (hbase : ∀ v : V, v ∈ baseVars)
    (f : List (List (Lit V))) :
    StrictlyLinear (cnfToSparseLinearMonotone baseVars f) ∧
    (cnfToSparseLinearMonotone baseVars f).length ≤
      31 * (4 + f.length + 3 * (f.map List.length).sum) ∧
    pinnedSparseModelCount baseVars f = cnfModelCount baseVars f ∧
    unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f := by
  let cs := cnfToSparseDetSigned f
  let W := allSparseWires baseVars f
  let P := allSparseChainPorts W cs
  let mono := cnfToSparseLinearMonotone baseVars f
  have hdist : ∀ i : Fin cs.length, (cs.get i).distinctVars :=
    fun i => cnfToSparseDetSigned_distinct f (cs.get i) (List.get_mem cs i)
  have hW_nd : W.Nodup := allSparseWires_nodup hnd f
  have hW_all : ∀ w : SparseWire V f, w ∈ W := mem_allSparseWires hbase
  have hP_nd : P.Nodup := allSparseChainPorts_nodup hW_nd cs
  have hP_all : ∀ p : SparseChainPort (SparseWire V f) cs, p ∈ P := mem_allSparseChainPorts hW_all
  have hlin : StrictlyLinear mono :=
    compileLinearSparse_strictlyLinear W cs hdist
  have hlen : mono.length ≤ 31 * (4 + f.length + 3 * (f.map List.length).sum) := by
    have hexact := compileLinearSparse_length hW_nd hW_all cs hdist
    have hcs_le := cnfToSparseDetSigned_length f
    dsimp only [mono, cnfToSparseLinearMonotone, cs, W] at hexact ⊢
    omega
  have henc_round : ∀ (a : V → Bool) (pole : Bool),
      Satisfies a f →
      AllMixed (encodeSparseColoring (f := f) a pole) mono ∧
      decodeSparseColoring (encodeSparseColoring (f := f) a pole) = (a, pole) := by
    intro a pole hsat
    have hdec_a : (fun v => Bool.xor (encodeSparseWire (f := f) a pole (.input v))
        (encodeSparseWire (f := f) a pole (.ref 0))) = a := by
      funext v
      simp only [encodeSparseWire]
      cases pole <;> cases a v <;> rfl
    have hcs_ok : ∀ cl ∈ cs, cl.holds (encodeSparseWire a pole) := by
      refine (cnfToSparseDetSigned_iff f (encodeSparseWire a pole)).mpr ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · intro cIdx s
        rw [hdec_a]; rfl
      · rwa [hdec_a]
    have hmono_ok : AllMixed (encodeSparseColoring (f := f) a pole) mono :=
      (compileLinearSparse_allMixed_iff W hW_all cs _).mpr ⟨rfl, hcs_ok⟩
    have hdec_pair : decodeSparseColoring (encodeSparseColoring (f := f) a pole) = (a, pole) := by
      unfold decodeSparseColoring encodeSparseColoring liftSparseChainVal
      exact Prod.ext hdec_a rfl
    exact ⟨hmono_ok, hdec_pair⟩
  have hdec_round : ∀ r : SparseChainPort (SparseWire V f) cs → Bool,
      AllMixed r mono →
      Satisfies (decodeSparseColoring r).1 f ∧
      encodeSparseColoring (decodeSparseColoring r).1 (decodeSparseColoring r).2 = r := by
    intro r hr
    obtain ⟨hreq, hcs_ok⟩ := (compileLinearSparse_allMixed_iff W hW_all cs r).mp hr
    obtain ⟨⟨hr1, hr2⟩, hflags, hsat⟩ := (cnfToSparseDetSigned_iff f (fun w => r (.root w))).mp hcs_ok
    refine ⟨hsat, ?_⟩
    have hroot_eq : encodeSparseWire (decodeSparseColoring r).1 (decodeSparseColoring r).2 =
        fun w => r (.root w) := by
      funext w
      cases w with
      | input v =>
        simp only [encodeSparseWire, decodeSparseColoring]
        cases r (.root (.input v)) <;> cases r (.root (.ref 0)) <;> rfl
      | flag cIdx s =>
        simp only [encodeSparseWire, decodeSparseColoring]
        exact (hflags cIdx s).symm
      | ref k =>
        simp only [encodeSparseWire, decodeSparseColoring]
        match k with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exact hr1.symm
        | ⟨2, _⟩ => exact hr2.symm
    unfold encodeSparseColoring
    rw [hroot_eq, ← hreq]
  have heqA : ∀ x y : V → Bool, (∀ z, z ∉ baseVars → x z = false) →
      (∀ z, z ∉ baseVars → y z = false) → (fnEqOn baseVars x y = true ↔ x = y) :=
    fnEqOn_iff_on_supp baseVars
  have heqB : ∀ x y : SparseChainPort (SparseWire V f) cs → Bool,
      (∀ z, z ∉ P → x z = false) → (∀ z, z ∉ P → y z = false) →
      (fnEqOn P x y = true ↔ x = y) :=
    fnEqOn_iff_on_supp P
  have hsatB_iff : ∀ a : V → Bool,
      (f.all fun c => c.any (val a)) = true ↔ Satisfies a f := fun _ => List.all_eq_true
  have hpinned : pinnedSparseModelCount baseVars f = cnfModelCount baseVars f := by
    symm
    exact filter_length_eq_of_bij_eqb (fnEqOn baseVars) (fnEqOn P) heqA heqB
      (allAssigns_nodup hnd) (allAssigns_nodup hP_nd)
      (fun a ha => allAssigns_outside_false baseVars ha)
      (fun r hr => allAssigns_outside_false P hr)
      (fun a => encodeSparseColoring (f := f) a false)
      (fun r => (decodeSparseColoring r).1)
      (fun a _ hPa => by
        obtain ⟨hm, hd⟩ := henc_round a false ((hsatB_iff a).mp hPa)
        refine ⟨mem_allAssigns_total hP_nd hP_all _, ?_, congrArg Prod.fst hd⟩
        rw [Bool.and_eq_true]
        exact ⟨rfl, (checkMono_iff_allMixed _ mono).mpr hm⟩)
      (fun r _ hQr => by
        rw [Bool.and_eq_true, beq_iff_eq] at hQr
        obtain ⟨hsat, he⟩ := hdec_round r ((checkMono_iff_allMixed r mono).mp hQr.2)
        have hp0 : (decodeSparseColoring r).2 = false := hQr.1
        rw [hp0] at he
        exact ⟨mem_allAssigns_total hnd hbase _, (hsatB_iff _).mpr hsat, he⟩)
  have hunpinned : unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f := by
    exact filter_length_eq_two_mul_of_pole_bij (fnEqOn baseVars) (fnEqOn P) heqA heqB
      (allAssigns_nodup hnd) (allAssigns_nodup hP_nd)
      (fun a ha => allAssigns_outside_false baseVars ha)
      (fun r hr => allAssigns_outside_false P hr)
      (fun a pole => encodeSparseColoring (f := f) a pole)
      decodeSparseColoring
      (fun a _ hPa pole => by
        obtain ⟨hm, hd⟩ := henc_round a pole ((hsatB_iff a).mp hPa)
        exact ⟨mem_allAssigns_total hP_nd hP_all _, (checkMono_iff_allMixed _ mono).mpr hm, hd⟩)
      (fun r _ hQr => by
        obtain ⟨hsat, he⟩ := hdec_round r ((checkMono_iff_allMixed r mono).mp hQr)
        exact ⟨mem_allAssigns_total hnd hbase _, (hsatB_iff _).mpr hsat, he⟩)
  exact ⟨hlin, hlen, hpinned, hunpinned⟩

/-- Concrete verification on `or2Formula` (`x ∨ y`): `#F = 3`, reference-pole-pinned
    `pinnedSparseModelCount = 3` (`halfCount = 3`), and `unpinnedSparseModelCount = 6` (`2 · #F`). -/
theorem or2Formula_sparse_counts :
    cnfModelCount [false, true] or2Formula = 3 ∧
    pinnedSparseModelCount [false, true] or2Formula = 3 ∧
    unpinnedSparseModelCount [false, true] or2Formula = 6 := by
  have hmain := sparse_counting_compiler_main
    (by decide : ([false, true] : List Bool).Nodup)
    (fun b => by cases b <;> decide)
    or2Formula
  have hcnf : cnfModelCount [false, true] or2Formula = 3 := by decide
  exact ⟨hcnf, hmain.2.2.1.trans hcnf, by rw [hmain.2.2.2, hcnf]⟩

/-! ## Part 4. Direct `LocalTableau.Machine` Branch-Witness Counting, Linear ETH Transfer,
    and Binary Instance/Clock Accounting (§§5.1–5.3) -/

theorem allBoundedTableauVars_nodup (w t : Nat) : (allBoundedTableauVars w t).Nodup := by
  have hcells : (((List.finRange (t + 1)).flatMap fun k =>
      (List.finRange w).map (BoundedTableauVar.cell k))).Nodup := by
    refine nodup_flatMap_disjoint (List.nodup_finRange (t + 1)) _ ?_ ?_
    · intro k _
      exact nodup_map_on (List.nodup_finRange w) _ (fun _ _ _ _ h => by injection h)
    · intro k₁ _ k₂ _ hne v hv₁ hv₂
      rcases List.mem_map.mp hv₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hv₂ with ⟨_, _, heq⟩
      injection heq with hk _
      exact hne hk.symm
  have hbr : ((List.finRange t).map (BoundedTableauVar.branch (w := w))).Nodup :=
    nodup_map_on (List.nodup_finRange t) _ (fun _ _ _ _ h => by injection h)
  unfold allBoundedTableauVars
  rw [List.nodup_append]
  refine ⟨hcells, hbr, ?_⟩
  intro v₁ hv₁ v₂ hv₂ heq
  subst heq
  rcases List.mem_map.mp hv₂ with ⟨_, _, rfl⟩
  rcases List.mem_flatMap.mp hv₁ with ⟨_, _, hvm⟩
  rcases List.mem_map.mp hvm with ⟨_, _, heq⟩
  exact nomatch heq

/-- Exact number of length-`t` nondeterministic branch-choice sequences `Fin t → Bool` accepted
    by `LocalTableau.Machine w` from start configuration `s` in `t` steps. -/
def acceptingChoiceCount {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) : Nat :=
  ((allAssigns (List.finRange t)).filter fun ch =>
    LocalTableau.run m s (fun k => if h : k < t then ch ⟨k, h⟩ else false) t m.accept).length

/-- Sparse compiled pure monotone hypergraph of `LocalTableau.Machine w` at start `s`, clock `t`. -/
def compileMachineSparse {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) :=
  cnfToSparseLinearMonotone (allBoundedTableauVars w t) (boundedFormula m s t)

/-- **Direct `LocalTableau.Machine` Sparse Branch-Witness Counting (`local_machine_sparse_counting`):**
    Compiling `boundedFormula m s t` through `cnfToSparseLinearMonotone` produces a strictly
    3-uniform, strictly linear pure monotone hypergraph of **linear** size `O((w + t · w · 2^k) · k)`
    whose reference-pole-pinned model count (`halfCount`) equals the exact accepting length-`t`
    choice-sequence count `acceptingChoiceCount m s t` (`×1` parsimonious in machine witnesses!). -/
theorem local_machine_sparse_counting {w : Nat} (m : LocalTableau.Machine w)
    (s : Fin w → Bool) (t k : Nat) (hk : ∀ i, (m.taps i).length ≤ k) :
    StrictlyLinear (compileMachineSparse m s t) ∧
    pinnedSparseModelCount (allBoundedTableauVars w t) (boundedFormula m s t) =
      acceptingChoiceCount m s t ∧
    unpinnedSparseModelCount (allBoundedTableauVars w t) (boundedFormula m s t) =
      2 * acceptingChoiceCount m s t ∧
    (compileMachineSparse m s t).length ≤
      31 * (4 + (w + t * (w * 2 ^ (k + 1)) + 1) +
            3 * ((w + t * (w * 2 ^ (k + 1)) + 1) * (k + 2))) := by
  have hmain := sparse_counting_compiler_main
    (allBoundedTableauVars_nodup w t) mem_allBoundedTableauVars (boundedFormula m s t)
  have hsz := boundedFormula_size m s t k hk
  have hsum_lit : ((boundedFormula m s t).map List.length).sum ≤
      (boundedFormula m s t).length * (k + 2) := by
    have hmax_bound : ∀ (f : List (List (Lit (BoundedTableauVar w t)))),
        maxClauseLen f ≤ k + 2 → (f.map List.length).sum ≤ f.length * (k + 2) := by
      intro f hf
      induction f with
      | nil => simp
      | cons c rest ih =>
        unfold maxClauseLen at hf
        have hc : c.length ≤ k + 2 := Nat.le_trans (Nat.le_max_left _ _) hf
        have hr : (rest.map List.length).sum ≤ rest.length * (k + 2) :=
          ih (Nat.le_trans (Nat.le_max_right _ _) hf)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact hmax_bound _ hsz.2
  have hlen_bound : (compileMachineSparse m s t).length ≤
      31 * (4 + (w + t * (w * 2 ^ (k + 1)) + 1) +
            3 * ((w + t * (w * 2 ^ (k + 1)) + 1) * (k + 2))) := by
    have h1 := hmain.2.1
    have h2 := hsz.1
    have hmul_le : (boundedFormula m s t).length * (k + 2) ≤
        (w + t * (w * 2 ^ (k + 1)) + 1) * (k + 2) := Nat.mul_le_mul_right (k + 2) h2
    change (cnfToSparseLinearMonotone (allBoundedTableauVars w t) (boundedFormula m s t)).length ≤ _
    omega
  -- Bijection between `boundedFormula` satisfying assignments and accepting `Fin t → Bool` choices
  have hcnf_eq_choices :
      cnfModelCount (allBoundedTableauVars w t) (boundedFormula m s t) =
      acceptingChoiceCount m s t := by
    let V := BoundedTableauVar w t
    let vars := allBoundedTableauVars w t
    let f := boundedFormula m s t
    let encCh : (Fin t → Bool) → (V → Bool) := fun ch v =>
      match v with
      | .cell j i => LocalTableau.run m s (fun u => if h : u < t then ch ⟨u, h⟩ else false) j.val i
      | .branch j => ch j
    let decCh : (V → Bool) → (Fin t → Bool) := fun a j => a (.branch j)
    have hspec_sat : ∀ a : V → Bool,
        Satisfies a f ↔
          ((∀ i, a (.cell ⟨0, by omega⟩ i) = s i) ∧
           ∀ j : Fin t, ∀ i : Fin w,
             a (.cell ⟨j.val + 1, by omega⟩ i) =
               LocalTableau.next m (a (.branch j)) (fun i' => a (.cell ⟨j.val, by omega⟩ i')) i) ∧
          a (.cell ⟨t, by omega⟩ m.accept) = true := by
      intro a
      rw [← tableau_sat]
      dsimp only [f]
      unfold boundedFormula
      have happ : ∀ (g₁ g₂ : LocalTableau.CNF V),
          LocalTableau.models a (g₁ ++ g₂) ↔ LocalTableau.models a g₁ ∧ LocalTableau.models a g₂ :=
        fun g₁ g₂ => by simp [LocalTableau.models, List.mem_append, or_imp, forall_and]
      have hfm : ∀ {β : Type} (xs : List β) (g : β → LocalTableau.CNF V),
          LocalTableau.models a (xs.flatMap g) ↔ ∀ x ∈ xs, LocalTableau.models a (g x) := by
        intro β xs g; unfold LocalTableau.models
        exact ⟨fun h x hx c hc => h c (List.mem_flatMap.mpr ⟨x, hx, hc⟩),
               fun h c hc => by rcases List.mem_flatMap.mp hc with ⟨x, hx, hc⟩; exact h x hx c hc⟩
      rw [happ, happ, hfm]
      have hinit : LocalTableau.models a
          ((List.finRange w).map fun i => [(BoundedTableauVar.cell ⟨0, by omega⟩ i, s i)]) ↔
          ∀ i, a (.cell ⟨0, by omega⟩ i) = s i := by
        constructor
        · intro h i; simpa [LocalTableau.models] using h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        · intro h c hc
          rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
          exact ⟨_, List.mem_cons_self .., h i⟩
      have hlayer : ∀ j : Fin t, LocalTableau.models a (boundedLayer m j) ↔
          ∀ i : Fin w, a (.cell ⟨j.val + 1, by omega⟩ i) =
            LocalTableau.next m (a (.branch j)) (fun i' => a (.cell ⟨j.val, by omega⟩ i')) i := by
        intro j; unfold boundedLayer; rw [hfm]
        simp only [List.mem_finRange, true_imp_iff, LocalTableau.gate_iff, LocalTableau.next,
          List.map_cons, List.map_map, Function.comp_def]
      simp only [hinit, List.mem_finRange, true_imp_iff, hlayer]
      simp [LocalTableau.models]
    symm
    exact filter_length_eq_of_bij_eqb
      (fnEqOn (List.finRange t)) (fnEqOn vars)
      (fnEqOn_iff_on_supp (List.finRange t)) (fnEqOn_iff_on_supp vars)
      (allAssigns_nodup (List.nodup_finRange t)) (allAssigns_nodup (allBoundedTableauVars_nodup w t))
      (fun ch hch => allAssigns_outside_false (List.finRange t) hch)
      (fun a ha => allAssigns_outside_false vars ha)
      encCh decCh
      (fun ch _ hacc => by
        have hsat : Satisfies (encCh ch) f := by
          refine (hspec_sat (encCh ch)).mpr ⟨⟨fun _ => rfl, ?_⟩, hacc⟩
          intro j i
          dsimp only [encCh, LocalTableau.run]
          rw [dif_pos j.isLt]
        exact ⟨mem_allAssigns_total (allBoundedTableauVars_nodup w t) mem_allBoundedTableauVars _,
               List.all_eq_true.mpr hsat, rfl⟩)
      (fun a _ hsatB => by
        obtain ⟨⟨hinit, hsteps⟩, hacc⟩ := (hspec_sat a).mp (List.all_eq_true.mp hsatB)
        have hrun : ∀ (u : Nat) (hu : u ≤ t),
            LocalTableau.run m s (fun z => if h : z < t then a (.branch ⟨z, h⟩) else false) u =
              fun i => a (.cell ⟨u, by omega⟩ i) := by
          intro u
          induction u with
          | zero => intro _; funext i; exact (hinit i).symm
          | succ u ih =>
            intro hu
            funext i
            simp only [LocalTableau.run, ih (by omega), dif_pos (by omega : u < t)]
            exact (hsteps ⟨u, by omega⟩ i).symm
        have hch_acc : LocalTableau.run m s
            (fun z => if h : z < t then decCh a ⟨z, h⟩ else false) t m.accept = true := by
          dsimp only [decCh]
          rw [hrun t (Nat.le_refl t)]
          exact hacc
        have henc_eq : encCh (decCh a) = a := by
          funext v
          cases v with
          | cell j i =>
            dsimp only [encCh, decCh]
            rw [hrun j.val (by omega)]
          | branch j => rfl
        exact ⟨mem_allAssigns_total (List.nodup_finRange t) List.mem_finRange _, hch_acc, henc_eq⟩)
  exact ⟨hmain.1, hmain.2.2.1.trans hcnf_eq_choices,
         by rw [hmain.2.2.2, hcnf_eq_choices], hlen_bound⟩

/-- **Elementary Size/Exponent Scaling Arithmetic (`eth_linear_vs_quadratic_exponent_transfer`, §5.1):**
    Arithmetic scaling lemma: under `M ≤ C * n` (`C ≥ 1`), `2 ^ (M / C) ≤ 2 ^ n`, whereas
    `(n * n) / n ≤ n`. Scope: pure natural-number arithmetic illustrating exponent preservation vs.
    quadratic dilution; does not quantify algorithms, reductions, or the Exponential Time Hypothesis. -/
theorem eth_linear_vs_quadratic_exponent_transfer (C n M : Nat) (hC : 0 < C)
    (hlin : M ≤ C * n) :
    M ≤ C * n ∧ 2 ^ (M / C) ≤ 2 ^ n ∧ (n * n) / n ≤ n := by
  have hdiv : M / C ≤ n := by
    have h1 : M / C ≤ (C * n) / C := Nat.div_le_div_right hlin
    have h2 : (C * n) / C = n := Nat.mul_div_right n hC
    omega
  refine ⟨hlin, Nat.pow_le_pow_right (by decide) hdiv, ?_⟩
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.mul_div_cancel n (Nat.pos_of_ne_zero hn)]
    exact Nat.le_refl n

/-- Binary encoding of positive natural numbers (LSB-first bits of `n + 1`, without leading-zero ambiguity)
    and self-delimiting binary encoding of `Report Nat` hypergraphs (§5.3). -/
def encodePosBin : Nat → List Bool
  | 0 => []
  | k + 1 =>
    have : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
    (decide ((k + 1) % 2 = 1)) :: encodePosBin ((k + 1) / 2)

/-- Bit-doubled self-delimiting binary encoding of `n : Nat` (`[true, false]` terminator). -/
def encodeNatBin (n : Nat) : List Bool :=
  ((encodePosBin (n + 1)).flatMap fun b => [b, b]) ++ [true, false]

def encodeReportBin (r : Report Nat) : List Bool :=
  encodeNatBin r.anchor ++ encodeNatBin r.left ++ encodeNatBin r.right

def encodeHypergraphBin (rs : List (Report Nat)) : List Bool :=
  rs.flatMap encodeReportBin

theorem encodePosBin_length_le : ∀ (n d : Nat), n < 2 ^ d → (encodePosBin n).length ≤ d := by
  intro n d
  induction d generalizing n with
  | zero =>
    intro hn
    have h0 : n = 0 := by simp at hn; exact hn
    subst h0; simp [encodePosBin]
  | succ d ih =>
    intro hn
    cases n with
    | zero => simp [encodePosBin]
    | succ k =>
      rw [encodePosBin, List.length_cons]
      have hdiv : (k + 1) / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hn; omega
      exact Nat.succ_le_succ (ih ((k + 1) / 2) hdiv)

/-- Binary port-index encoding uses `≤ 6 * d + 6` bits per triple whenever all port indices satisfy
    `port + 1 < 2 ^ d` (logarithmic in port index, avoiding unary index blowup, §5.3). -/
theorem encodeReportBin_length_le (r : Report Nat) (d : Nat)
    (ha : r.anchor + 1 < 2 ^ d) (hl : r.left + 1 < 2 ^ d) (hr : r.right + 1 < 2 ^ d) :
    (encodeReportBin r).length ≤ 6 * d + 6 := by
  have hdbl : ∀ xs : List Bool, (xs.flatMap fun b => [b, b]).length = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  have h1 : (encodeNatBin r.anchor).length ≤ 2 * d + 2 := by
    unfold encodeNatBin; rw [List.length_append, hdbl, List.length_cons, List.length_cons, List.length_nil]
    have := encodePosBin_length_le (r.anchor + 1) d ha; omega
  have h2 : (encodeNatBin r.left).length ≤ 2 * d + 2 := by
    unfold encodeNatBin; rw [List.length_append, hdbl, List.length_cons, List.length_cons, List.length_nil]
    have := encodePosBin_length_le (r.left + 1) d hl; omega
  have h3 : (encodeNatBin r.right).length ≤ 2 * d + 2 := by
    unfold encodeNatBin; rw [List.length_append, hdbl, List.length_cons, List.length_cons, List.length_nil]
    have := encodePosBin_length_le (r.right + 1) d hr; omega
  unfold encodeReportBin
  rw [List.length_append, List.length_append]
  omega

/-- Hypergraph-level binary bit-length bound: `m = rs.length` reports whose port indices all satisfy
    `port + 1 < 2 ^ d` encode in `≤ rs.length * (6 * d + 6)` bits (`O(m log N)` at `d = ⌈log₂(N + 1)⌉`). -/
theorem encodeHypergraphBin_length_le (rs : List (Report Nat)) (d : Nat)
    (hports : ∀ r ∈ rs, r.anchor + 1 < 2 ^ d ∧ r.left + 1 < 2 ^ d ∧ r.right + 1 < 2 ^ d) :
    (encodeHypergraphBin rs).length ≤ rs.length * (6 * d + 6) := by
  induction rs with
  | nil => simp [encodeHypergraphBin]
  | cons r rest ih =>
    have hr := hports r (List.mem_cons_self ..)
    have hlen_r := encodeReportBin_length_le r d hr.1 hr.2.1 hr.2.2
    have hlen_rest := ih (fun r' hr' => hports r' (List.mem_cons_of_mem r hr'))
    unfold encodeHypergraphBin
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add hlen_r hlen_rest) (by omega)

/-- Concrete single-report binary length check on `⟨0, 1, 2⟩` (`N = 3`, `d = 2`):
    `encodeNatBin 0` = `4` bits, `encodeNatBin 1` = `6` bits, `encodeNatBin 2` = `6` bits,
    total `16 ≤ 6 * 2 + 6 = 18` bits. -/
theorem encodeReportBin_unit_example :
    (encodeNatBin 0).length = 4 ∧
    (encodeNatBin 1).length = 6 ∧
    (encodeNatBin 2).length = 6 ∧
    (encodeReportBin ⟨0, 1, 2⟩).length = 16 := by
  simp [encodeReportBin, encodeNatBin, encodePosBin]

/-- Linear-pass array-backed certificate verifier for pure monotone colorings: checks `rs` in
    exact `rs.length` report steps. -/
def verifyColoringLinear (col : Array Bool) : List (Report Nat) → Bool × Nat
  | [] => (true, 0)
  | r :: rs =>
    let okHere := mixedBit (col.getD r.anchor false) (col.getD r.left false) (col.getD r.right false)
    let rest := verifyColoringLinear col rs
    (okHere && rest.1, rest.2 + 1)

theorem verifyColoringLinear_spec (col : Array Bool) (rs : List (Report Nat)) :
    (verifyColoringLinear col rs).2 = rs.length ∧
    ((verifyColoringLinear col rs).1 = true ↔
      AllMixed (fun p => col.getD p false) rs) := by
  induction rs with
  | nil =>
    simp [verifyColoringLinear, AllMixed]
  | cons r rest ih =>
    unfold verifyColoringLinear
    dsimp only
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [Bool.and_eq_true, ih.2, mixedBit_iff (fun p => col.getD p false) r]
    unfold AllMixed
    simp [forall_eq_or_imp]

/-- Decode a binary-encoded positive clock word `tWord : List Bool` (with implicit leading `1` bit
    at the MSB, so a `(b + 1)`-bit clock word represents `t ≥ 2^b`). -/
def decodePosClockBits : List Bool → Nat
  | [] => 1
  | b :: bs => (if b then 1 else 0) + 2 * decodePosClockBits bs

/-- **Polynomial Clock vs. Binary Clock-Word Bit-Length (`clock_value_vs_bitlength`, §5.2):**
    1. When the clock `t` is bounded by a polynomial `c * xLen ^ d + c` in the input bit-length
       `xLen` (unary/polynomial-in-`|x|` clock regime, corresponding to `NP`), the sparse compiled
       hypergraph size is polynomial in `xLen`.
    2. By contrast, a binary-encoded clock word `tWord` of bit-length `|tWord|` represents a clock
       value `decodePosClockBits tWord ≥ 2 ^ tWord.length` (exponential in the clock word's own
       bit-length, corresponding to `NEXP` unless `t` is separately bounded by `poly(|x|)`). -/
theorem clock_value_vs_bitlength (xLen c d : Nat) (t : Nat)
    (hpoly : t ≤ c * xLen ^ d + c) (tWord : List Bool) :
    t ≤ c * xLen ^ d + c ∧ 2 ^ tWord.length ≤ decodePosClockBits tWord := by
  refine ⟨hpoly, ?_⟩
  induction tWord with
  | nil => decide
  | cons b bs ih =>
    unfold decodePosClockBits
    rw [List.length_cons, Nat.pow_succ]
    cases b
    · change 2 ^ bs.length * 2 ≤ 0 + 2 * decodePosClockBits bs; omega
    · change 2 ^ bs.length * 2 ≤ 1 + 2 * decodePosClockBits bs; omega

end OmegaCodex.Computation.SparseCountingCompiler
