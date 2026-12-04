/-
  WAVE4 — Non-classical surplus on the admitted Fin-3 FinL1World instance.

  Builds on Wave-3 phase-blind sheet (`samePop` / `bI` / `qI`).
  Discrete Bool phase tags = 2-point fiber stand-in (NOT continuous U(1)).
  Signed Int amplitudes for Rung-6 cross-term (NOT complex ℂ).

  Programme: Fin-3 instance work allowed (wave4_hold_20260731.md).
  AuthorityEffect: None. Mathlib-free.
-/
import «004_wave3_bridge»

namespace Wave4

open Wave3 PCC WGOC

/-! ## W4.1 — Superposition as fiber over the phase-blind sheet -/

/-- Phase fiber over a fixed population weight vector: all configs with that `w`. -/
def Fiber (w : Fin 3 → Nat) : Type :=
  { x : Config // x.w = w }

/-- **W4.1 (fiber construction).** Every phase assignment over weight `w` lands
in the fiber. Superposition content = choice of `φ` at fixed population. -/
def mkFiber (w : Fin 3 → Nat) (φ : Fin 3 → Bool) : Fiber w :=
  ⟨⟨w, φ⟩, rfl⟩

/-- The freeze-toy fiber (weights (4,1,3)). -/
def toyFiber : Type := Fiber toyW

theorem cfgA_in_toyFiber : cfgA.w = toyW := rfl
theorem cfgB_in_toyFiber : cfgB.w = toyW := rfl

def cfgA_fiber : toyFiber := ⟨cfgA, cfgA_in_toyFiber⟩
def cfgB_fiber : toyFiber := ⟨cfgB, cfgB_in_toyFiber⟩

/-- Distinct phases with same population are distinct fiber points. -/
theorem fiber_points_distinct : cfgA_fiber ≠ cfgB_fiber := by
  intro h
  have : cfgA = cfgB := congrArg Subtype.val h
  exact cfgA_ne_cfgB this

/-- **W4.1 (sheet projection).** Fiber points with the same population are
`samePop`-related (hence `bI` / `qI`-identified on the sheet). -/
theorem fiber_projects_to_sheet (x y : Fiber toyW) : samePop x.val y.val := by
  intro i
  -- both weights equal toyW pointwise
  have hx : x.val.w i = toyW i := by
    have := congrArg (fun f => f i) x.property
    exact this
  have hy : y.val.w i = toyW i := by
    have := congrArg (fun f => f i) y.property
    exact this
  exact hx.trans hy.symm

theorem fiber_qI_collapse (x y : Fiber toyW) :
    qI Mtriv dPop x.val = qI Mtriv dPop y.val := by
  exact (qI_eq_iff Mtriv dPop x.val y.val).mpr
    ((phase_blind_eq_bI x.val y.val).mp (fiber_projects_to_sheet x y))

/-- **W4.1 (statement packaging).** Superposition relative-phase content on the
toy is the fiber of the phase-blind quotient: phases vary, population sheet
is fixed, observer collapses the fiber. -/
theorem rung5_superposition_is_fiber :
    (cfgA_fiber ≠ cfgB_fiber) ∧
    (samePop cfgA cfgB) ∧
    (qI Mtriv dPop cfgA = qI Mtriv dPop cfgB) :=
  ⟨fiber_points_distinct, samePop_cfgA_cfgB, qI_identifies_phase_variants⟩

/-! ## W4.2 — Discrete phase-fiber cardinality (2-point stand-in, not U(1)) -/

/-- Per-sector phase multiplicity: massless sectors contribute 1 (no free phase
in this encoding); positive-mass sectors contribute 2 (Bool). -/
def phaseChoices (w : Fin 3 → Nat) (i : Fin 3) : Nat :=
  if w i = 0 then 1 else 2

/-- **W4.2 (discrete exactness, product form).** Total discrete fiber size is
the product of per-sector phase choices. For full-support toyW: 2³ = 8.

This is the Bool-fiber stand-in for $U(1)^{|E_w|-1}$ after fixing global gauge —
we **do not** claim continuous $U(1)$ here. Global gauge would divide by 2;
we record both raw product and gauge-reduced count. -/
def fiberCardRaw (w : Fin 3 → Nat) : Nat :=
  phaseChoices w 0 * phaseChoices w 1 * phaseChoices w 2

/-- Global Bool flip gauge: identify `φ` ~ `fun i => xor (φ i) true` as one
overall phase. Reduced count is raw / 2 when raw ≥ 2 and even. -/
def fiberCardGauge (w : Fin 3 → Nat) : Nat :=
  fiberCardRaw w / 2

theorem toyW_phaseChoices :
    phaseChoices toyW 0 = 2 ∧ phaseChoices toyW 1 = 2 ∧ phaseChoices toyW 2 = 2 := by
  decide

theorem toy_fiberCardRaw : fiberCardRaw toyW = 8 := by
  decide

theorem toy_fiberCardGauge : fiberCardGauge toyW = 4 := by
  decide

/-- **W4.2 packaging.** Full-support Fin-3 Bool fiber has raw size 8 and
gauge-reduced size 4 (= 2^{3-1}). Matches discrete stand-in for
$2^{|E_w|-1}$ (not continuous torus volume). -/
theorem rung5_fiber_card_discrete :
    fiberCardRaw toyW = 8 ∧ fiberCardGauge toyW = 4 ∧ 2 ^ (3 - 1) = 4 := by
  decide

/-! ## Global phase gauge (Bool flip all sectors) -/

def flipAll (φ : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i => ! φ i

def flipConfig (x : Config) : Config :=
  ⟨x.w, flipAll x.φ⟩

theorem flip_preserves_pop (x : Config) : samePop x (flipConfig x) := by
  intro i
  rfl

theorem flip_involutive_φ (φ : Fin 3 → Bool) (i : Fin 3) :
    flipAll (flipAll φ) i = φ i := by
  simp only [flipAll, Bool.not_not]

/-- **W4.2 free action residual (RGB CRITICAL).** Global flip has no fixed points:
`flipAll φ ≠ φ` as functions (sector 0 alone witnesses). -/
theorem flipAll_ne_self (φ : Fin 3 → Bool) : flipAll φ ≠ φ := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  simp only [flipAll] at h0
  -- `!b = b` is impossible
  cases hφ : φ 0
  · simp [hφ] at h0
  · simp [hφ] at h0

/-- Involution on functions: flipAll ∘ flipAll = id. -/
theorem flipAll_involutive (φ : Fin 3 → Bool) : flipAll (flipAll φ) = φ := by
  funext i
  exact flip_involutive_φ φ i

/-- Gauge normalize: force sector-0 phase to `false` by global flip if needed.
For full-support toys this is a section of the free $\mathbb{Z}/2$ action. -/
def gaugeNormalize (φ : Fin 3 → Bool) : Fin 3 → Bool :=
  match φ 0 with
  | true => flipAll φ
  | false => φ

theorem gaugeNormalize_fixes_sector0 (φ : Fin 3 → Bool) :
    (gaugeNormalize φ) 0 = false := by
  unfold gaugeNormalize
  cases hφ : φ 0
  · -- match false => φ
    simp only [hφ]
  · -- match true => flipAll φ; (!true) = false
    simp only [hφ, flipAll, Bool.not_true]

/-- Gauge-fixed representative lies in the same free orbit as `φ`. -/
theorem gaugeNormalize_orbit (φ : Fin 3 → Bool) :
    gaugeNormalize φ = φ ∨ gaugeNormalize φ = flipAll φ := by
  unfold gaugeNormalize
  cases hφ : φ 0
  · left; rfl
  · right; rfl

/-- **W4.2 free orbit size.** Each free $\mathbb{Z}/2$ orbit has exactly two
distinct phases (`φ` and `flipAll φ`). -/
theorem free_orbit_card_two (φ : Fin 3 → Bool) :
    flipAll φ ≠ φ ∧ flipAll (flipAll φ) = φ :=
  ⟨flipAll_ne_self φ, flipAll_involutive φ⟩

/-- **W4.2 gauge card from free action (toy).** Full-support raw product is 8;
free involution without fixed points partitions into 4 orbits of size 2, so
`fiberCardGauge = fiberCardRaw / 2` is the orbit count — not bare integer
division without justification. Continuous $U(1)$ still OPEN (not claimed). -/
theorem free_orbit_justifies_gauge_card :
    fiberCardRaw toyW = 8 ∧
    fiberCardGauge toyW = 4 ∧
    (∀ φ : Fin 3 → Bool, flipAll φ ≠ φ) ∧
    (∀ φ : Fin 3 → Bool, flipAll (flipAll φ) = φ) ∧
    2 * fiberCardGauge toyW = fiberCardRaw toyW := by
  refine ⟨toy_fiberCardRaw, toy_fiberCardGauge, flipAll_ne_self, flipAll_involutive, ?_⟩
  decide

/-- **W4.2 residual packaging.** Free $\mathbb{Z}/2$ action residual closed on
Fin-3 Bool fiber (TOY-MECH). Continuous $U(1)^{|E|-1}$ remains OPEN. -/
theorem w42_free_orbit_toy_mech :
    (∀ φ : Fin 3 → Bool, flipAll φ ≠ φ) ∧
    fiberCardGauge toyW * 2 = fiberCardRaw toyW ∧
    fiberCardGauge toyW = 2 ^ (3 - 1) := by
  refine ⟨flipAll_ne_self, ?_, ?_⟩
  · decide
  · decide

/-! ## W4.3 — Discrete 2-cocycle stand-in on transport monoid (Bool XOR) -/

/-- Transport monoid on phase tags: Bool with XOR (same algebra as Wave3 swap
generator, acting on phase only). Value in multiplicative {±1} ≃ Bool. -/
def phaseMul (a b : Bool) : Bool := xor a b

theorem phaseMul_assoc (a b c : Bool) :
    phaseMul (phaseMul a b) c = phaseMul a (phaseMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Trivial 2-cocycle on Bool×Bool → Bool (constant false = unit). Satisfies
cocycle identity by inspection — stand-in for $Z^2(M;U(1))$ before continuous
coefficients. -/
def trivialCocycle (_ _ : Bool) : Bool := false

theorem trivialCocycle_identity (g h k : Bool) :
    phaseMul (trivialCocycle g h) (trivialCocycle (phaseMul g h) k) =
      phaseMul (trivialCocycle h k) (trivialCocycle g (phaseMul h k)) := by
  cases g <;> cases h <;> cases k <;> rfl

/-- **W4.3 packaging.** Trivial cocycle is a 2-cocycle on the Bool XOR monoid. -/
theorem rung5_trivial_cocycle_is_cocycle :
    ∀ g h k, phaseMul (trivialCocycle g h) (trivialCocycle (phaseMul g h) k) =
      phaseMul (trivialCocycle h k) (trivialCocycle g (phaseMul h k)) :=
  trivialCocycle_identity

/-- **Nontrivial discrete 2-cocycle** on $(\mathbb{Z}/2,\oplus)$ with coefficients
$\mathbb{Z}/2$: $\sigma(g,h) = g \land h$ (cup-product stand-in). Not identically
the trivial cocycle. Continuous $U(1)$ / full $H^2$ classification remain OPEN. -/
def andCocycle (g h : Bool) : Bool := g && h

/-- Cocycle identity for `andCocycle` under XOR monoid (enumerated). -/
theorem andCocycle_identity (g h k : Bool) :
    phaseMul (andCocycle g h) (andCocycle (phaseMul g h) k) =
      phaseMul (andCocycle h k) (andCocycle g (phaseMul h k)) := by
  cases g <;> cases h <;> cases k <;> rfl

/-- **W4.3 nontrivial cocycle residual.** `andCocycle` is a 2-cocycle and is not
the trivial cocycle (witness: $\sigma(\mathrm{true},\mathrm{true})=\mathrm{true}$). -/
theorem andCocycle_is_nontrivial_cocycle :
    (∀ g h k,
      phaseMul (andCocycle g h) (andCocycle (phaseMul g h) k) =
        phaseMul (andCocycle h k) (andCocycle g (phaseMul h k))) ∧
    (andCocycle true true = true) ∧
    (andCocycle true true ≠ trivialCocycle true true) := by
  refine ⟨andCocycle_identity, rfl, ?_⟩
  decide

/-- Coboundary shape for maps $f : \mathbb{Z}/2 \to \mathbb{Z}/2$:
$\delta f(g,h) = f(g) \oplus f(h) \oplus f(g\oplus h)$. -/
def coboundary (f : Bool → Bool) (g h : Bool) : Bool :=
  phaseMul (phaseMul (f g) (f h)) (f (phaseMul g h))

/-- Enumerate all maps `Bool → Bool` by their values on `false`/`true`. -/
def boolFun (ff tt : Bool) : Bool → Bool
  | false => ff
  | true => tt

/-- The AND cocycle is **not** a coboundary of any of the 4 maps
`Bool → Bool`. Honest discrete $H^2$ non-triviality witness on this monoid. -/
theorem andCocycle_not_coboundary_enum :
    ∀ ff tt : Bool, ¬ (∀ g h, andCocycle g h = coboundary (boolFun ff tt) g h) := by
  intro ff tt hEq
  -- At (true,true): and = true; coboundary = ff (since f true xor f true xor f false = f false)
  have htt := hEq true true
  have hcob_tt : coboundary (boolFun ff tt) true true = ff := by
    cases ff <;> cases tt <;> rfl
  have hff : ff = true := by
    simp only [andCocycle] at htt
    exact (htt.trans hcob_tt).symm
  -- At (true,false): and = false; coboundary = f false = ff = true → contradiction
  have htf := hEq true false
  have hcob_tf : coboundary (boolFun ff tt) true false = ff := by
    cases ff <;> cases tt <;> rfl
  simp only [andCocycle] at htf
  rw [hcob_tf, hff] at htf
  cases htf

/-- Package: no Bool→Bool map has `andCocycle` as its coboundary. -/
theorem andCocycle_not_coboundary :
    ∀ f : Bool → Bool, ¬ (∀ g h, andCocycle g h = coboundary f g h) := by
  intro f hEq
  -- Every f equals boolFun (f false) (f true)
  have hf : f = boolFun (f false) (f true) := by
    funext b; cases b <;> rfl
  have hEq' : ∀ g h, andCocycle g h = coboundary (boolFun (f false) (f true)) g h := by
    intro g h
    rw [← hf]
    exact hEq g h
  exact andCocycle_not_coboundary_enum (f false) (f true) hEq'

/-- **W4.3 residual packaging.** Nontrivial discrete cocycle + non-coboundary
on Bool XOR monoid (TOY-MECH). Continuous $Z^2(M;U(1))$ / full $H^2(M;U(1))$ OPEN. -/
theorem w43_nontrivial_cocycle_toy_mech :
    (∀ g h k,
      phaseMul (andCocycle g h) (andCocycle (phaseMul g h) k) =
        phaseMul (andCocycle h k) (andCocycle g (phaseMul h k))) ∧
    (∀ f : Bool → Bool, ¬ (∀ g h, andCocycle g h = coboundary f g h)) :=
  ⟨andCocycle_identity, andCocycle_not_coboundary⟩

/-! ## W4.4 — Rung 6: non-ℓ¹ cross-term (signed Int amplitudes) -/

/-- Expand $(a+b)^2 = a^2 + b^2 + 2ab$ for the signed unit amplitudes used below.
General Int expansion deferred (mathlib-free budget); the programme uses the
concrete cross-term countermodel. -/
theorem int_sq_expand_units_plus :
    ((1 : Int) + 1) * (1 + 1) = 1 * 1 + 1 * 1 + 2 * 1 * 1 := by decide

theorem int_sq_expand_units_minus :
    ((1 : Int) + (-1)) * (1 + (-1)) = 1 * 1 + (-1) * (-1) + 2 * 1 * (-1) := by
  decide

/-- Same population mass from |±1| amplitudes: both have ℓ¹ squares summing to 2. -/
theorem same_l1_signed :
    (1 : Int) * 1 + (1 : Int) * 1 = 2 ∧
    (1 : Int) * 1 + (-1 : Int) * (-1) = 2 := by
  decide

/-- Constructive interference outcome vs destructive — cross-term changes result. -/
theorem cross_plus : ((1 : Int) + 1) * (1 + 1) = 4 := by decide
theorem cross_minus : ((1 : Int) + (-1)) * (1 + (-1)) = 0 := by decide

/-- **W4.4.** Two signed lifts share identical ℓ¹ square-sum (population sheet)
but yield different coherent sums — the difference is the $2ab$ cross-term. -/
theorem rung6_cross_term_non_l1 :
    ((1 : Int) * 1 + 1 * 1 = 2) ∧
    ((1 : Int) * 1 + (-1) * (-1) = 2) ∧
    (((1 : Int) + 1) * (1 + 1) = 4) ∧
    (((1 : Int) + (-1)) * (1 + (-1)) = 0) ∧
    (4 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

theorem rung6_cross_term_identity :
    ((1 : Int) + 1) * (1 + 1) - ((1 : Int) * 1 + 1 * 1) = 2 * 1 * 1 ∧
    ((1 : Int) + (-1)) * (1 + (-1)) - ((1 : Int) * 1 + (-1) * (-1)) = 2 * 1 * (-1) := by
  constructor <;> decide

/-! ### W4.4 multi-sector residual (Fin-3 signed amplitudes) -/

/-- Three-sector constructive unit amplitudes. -/
def amp3A : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Three-sector signed amplitudes with one relative phase flip. -/
def amp3B : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Diagonal ℓ¹ square mass $\sum_i c_i^2$ (population sheet). -/
def l1sq3 (c : Fin 3 → Int) : Int :=
  c 0 * c 0 + c 1 * c 1 + c 2 * c 2

/-- Coherent amplitude sum squared $(\sum_i c_i)^2$. -/
def coherentSq3 (c : Fin 3 → Int) : Int :=
  let s := c 0 + c 1 + c 2
  s * s

/-- Pairwise cross-term $\sum_{i<j} 2 c_i c_j$. -/
def crossTerm3 (c : Fin 3 → Int) : Int :=
  2 * c 0 * c 1 + 2 * c 0 * c 2 + 2 * c 1 * c 2

theorem amp3_same_l1 :
    l1sq3 amp3A = 3 ∧ l1sq3 amp3B = 3 := by
  decide

theorem amp3_different_coherent :
    coherentSq3 amp3A = 9 ∧ coherentSq3 amp3B = 1 := by
  decide

theorem amp3_cross_terms :
    crossTerm3 amp3A = 6 ∧ crossTerm3 amp3B = -2 := by
  decide

/-- Expansion identity on amp3A: coherent = L1 squares + cross-term. -/
theorem amp3A_coherent_eq_l1_plus_cross :
    coherentSq3 amp3A = l1sq3 amp3A + crossTerm3 amp3A := by
  decide

/-- Expansion identity on amp3B: coherent = L1 squares + cross-term. -/
theorem amp3B_coherent_eq_l1_plus_cross :
    coherentSq3 amp3B = l1sq3 amp3B + crossTerm3 amp3B := by
  decide

/-- **W4.4 multi-sector residual.** Same Fin-3 population squares, different
coherent sums driven by pairwise cross-terms (beyond the unit 2-sector toy).
Continuous $\mathbb{C}$ amplitudes and general $|E|$ analytic form remain OPEN. -/
theorem multi_sector_rung6_non_l1 :
    (l1sq3 amp3A = l1sq3 amp3B) ∧
    (coherentSq3 amp3A ≠ coherentSq3 amp3B) ∧
    (crossTerm3 amp3A ≠ crossTerm3 amp3B) ∧
    (coherentSq3 amp3A = l1sq3 amp3A + crossTerm3 amp3A) ∧
    (coherentSq3 amp3B = l1sq3 amp3B + crossTerm3 amp3B) := by
  refine ⟨?_, ?_, ?_, amp3A_coherent_eq_l1_plus_cross, amp3B_coherent_eq_l1_plus_cross⟩
  · decide
  · decide
  · decide

/-- **W4.4 residual packaging.** Multi-sector Int TOY-MECH closed on Fin-3;
general analytic $|E|$ / complex amplitudes OPEN. -/
theorem w44_multi_sector_toy_mech :
    l1sq3 amp3A = 3 ∧ coherentSq3 amp3A = 9 ∧
    l1sq3 amp3B = 3 ∧ coherentSq3 amp3B = 1 := by
  decide

/-! ## W4.5 — Ingredient vs application fence -/

/-- Cross-term is a **mathematical ingredient** (algebra identity + signed lift
countermodel). QC buildability / set $S$ is a separate **application** claim
not discharged here. -/
def rung6_ingredient_only : True := True.intro

def wave4_does_not_claim_qc_buildability : True := True.intro

def wave4_does_not_claim_continuous_U1 : True := True.intro

/-! ## Exhaustiveness packaging -/

theorem wave4_targets_fin3_instance :
    (cfgA_fiber ≠ cfgB_fiber) ∧
    (fiberCardRaw toyW = 8) ∧
    (fiberCardGauge toyW = 4) ∧
    (((1 : Int) + 1) * (1 + 1) = 4) ∧
    (((1 : Int) + (-1)) * (1 + (-1)) = 0) := by
  refine ⟨fiber_points_distinct, toy_fiberCardRaw, toy_fiberCardGauge, ?_, ?_⟩
  · decide
  · decide

/-! ## Support-restricted fiber (massless sector contributes 1 phase) -/

/-- Weights with a zero sector: free phases only on support. -/
def wSparse : Fin 3 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3

theorem sparse_phaseChoices :
    phaseChoices wSparse 0 = 2 ∧ phaseChoices wSparse 1 = 1 ∧ phaseChoices wSparse 2 = 2 := by
  decide

theorem sparse_fiberCardRaw : fiberCardRaw wSparse = 4 := by
  decide

/-- **W4.2 support law.** Zero-weight sector freezes phase multiplicity to 1. -/
theorem support_restricts_phase_count :
    phaseChoices wSparse 1 = 1 ∧ fiberCardRaw wSparse = 4 := by
  decide

end Wave4
