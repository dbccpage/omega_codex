/-
  CGOC packet — Setting G3: finite adaptive runs reach the target.

  Packet: CGOC-20260730. Frozen statements:
  research/proof_packets/cgoc_counterexample_guided_observer_completion/001_frozen_formal_statements.md

  Contents (frozen labels):
    G3a  `greedySelector`, `greedySelector_progressive`, `progressive_exists`
    G3b  `adaptRun_equivalence`
    G3c  `adaptRun_bI_lower`           — no run stage ever cuts below B_I
                                         (the mechanized face of T13).
    G3d  `adaptRun_sub_succ`
    G3e  `adaptRun_saturated_stable`   — once saturated, literally constant.
    G3f  `adaptive_reaches_target`     — BOXED: a finite adaptive run reaches
                                         B_I within the partition-height
                                         budget.
    G3g  `saturated_endpoints_agree`   — BOXED: endpoint order-independence.
    G3h  `adaptive_endpoints_agree`

  The selector `σ : (X → X → Prop) → I` is TYPED INTO the admitted index
  set: a probe outside the admitted universe is not merely forbidden, it is
  UNREPRESENTABLE (adversarial gate T13). `Progressive` is the selector
  soundness spec: whenever the observer is unsaturated, the selected probe is
  strict. G3a shows the spec is satisfiable (classically) whenever `I` is
  inhabited; no computability of the selector is claimed.

  AuthorityEffect: None. An adaptive run is a diagnostic refinement schedule;
  reaching its fixed point licenses nothing.
-/
import «004_cgoc_compression»

namespace CGOC

open PCC WGOC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## The adaptive run -/

open Classical in
/-- One counterexample-guided step per stage: if the current observer is
saturated, stop (return it unchanged); otherwise admit the probe the
selector picks. Classical choice decides the branch (declared; hence
`noncomputable`). -/
noncomputable def adaptRun (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) : Nat → (X → X → Prop)
  | 0 => E₀
  | n + 1 =>
    if Saturated M d (adaptRun M d σ E₀ n) then adaptRun M d σ E₀ n
    else witnessUpdate M (d (σ (adaptRun M d σ E₀ n))) (adaptRun M d σ E₀ n)

open Classical in
/-- The probes actually admitted through stage `n`, in admission order. -/
noncomputable def adaptTrace (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) : Nat → List I
  | 0 => []
  | n + 1 =>
    if Saturated M d (adaptRun M d σ E₀ n) then adaptTrace M d σ E₀ n
    else adaptTrace M d σ E₀ n ++ [σ (adaptRun M d σ E₀ n)]

/-- Selector soundness: whenever the observer is unsaturated, the selected
probe is strict at it. -/
def Progressive (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) : Prop :=
  ∀ E : X → X → Prop, ¬ Saturated M d E → strictAt M d E (σ E)

theorem adaptRun_zero (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) :
    adaptRun M d σ E₀ 0 = E₀ :=
  rfl

theorem adaptRun_succ_of_saturated (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    {n : Nat} (h : Saturated M d (adaptRun M d σ E₀ n)) :
    adaptRun M d σ E₀ (n + 1) = adaptRun M d σ E₀ n := by
  simp only [adaptRun]
  rw [if_pos h]

theorem adaptRun_succ_of_not_saturated (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    {n : Nat} (h : ¬ Saturated M d (adaptRun M d σ E₀ n)) :
    adaptRun M d σ E₀ (n + 1) =
      witnessUpdate M (d (σ (adaptRun M d σ E₀ n))) (adaptRun M d σ E₀ n) := by
  simp only [adaptRun]
  rw [if_neg h]

theorem adaptTrace_succ_of_saturated (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    {n : Nat} (h : Saturated M d (adaptRun M d σ E₀ n)) :
    adaptTrace M d σ E₀ (n + 1) = adaptTrace M d σ E₀ n := by
  simp only [adaptTrace]
  rw [if_pos h]

theorem adaptTrace_succ_of_not_saturated (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    {n : Nat} (h : ¬ Saturated M d (adaptRun M d σ E₀ n)) :
    adaptTrace M d σ E₀ (n + 1) =
      adaptTrace M d σ E₀ n ++ [σ (adaptRun M d σ E₀ n)] := by
  simp only [adaptTrace]
  rw [if_neg h]

/-! ## G3a — the selector spec is satisfiable -/

open Classical in
/-- The greedy selector: pick (by choice) a strict probe when one exists,
anything admitted otherwise. Noncomputable by construction — this is the
declared classical face of the packet, not a hidden one. -/
noncomputable def greedySelector (M : MAction C X) (d : (i : I) → X → O i)
    (hI : Nonempty I) : (X → X → Prop) → I :=
  fun E =>
    if h : ∃ i, strictAt M d E i then Classical.choose h
    else Classical.choice hI

theorem greedySelector_progressive (M : MAction C X)
    (d : (i : I) → X → O i) (hI : Nonempty I) :
    Progressive M d (greedySelector M d hI) := by
  intro E hns
  have h : ∃ i, strictAt M d E i :=
    (not_saturated_iff_exists_strictAt M d E).mp hns
  simp only [greedySelector]
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **G3a.** A progressive selector exists whenever the admitted index set is
inhabited. -/
theorem progressive_exists (M : MAction C X) (d : (i : I) → X → O i)
    (hI : Nonempty I) : ∃ σ, Progressive M d σ :=
  ⟨greedySelector M d hI, greedySelector_progressive M d hI⟩

/-! ## Run invariants -/

/-- **G3b.** An equivalence seed stays an equivalence at every stage. -/
theorem adaptRun_equivalence (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) (hE₀ : Equivalence E₀) :
    ∀ n, Equivalence (adaptRun M d σ E₀ n)
  | 0 => hE₀
  | n + 1 => by
    by_cases h : Saturated M d (adaptRun M d σ E₀ n)
    · rw [adaptRun_succ_of_saturated M d σ E₀ h]
      exact adaptRun_equivalence M d σ E₀ hE₀ n
    · rw [adaptRun_succ_of_not_saturated M d σ E₀ h]
      exact witnessUpdate_equivalence M _
        (adaptRun_equivalence M d σ E₀ hE₀ n)

/-- **G3c.** No stage of an adaptive run cuts below the admitted-universe
congruence: `B_I` stays inside the observer forever. This is the mechanized
face of T13 — because the selector is typed into `I`, every update it can
cause preserves the `B_I` lower bound (G0g), so no unadmitted distinction is
ever used. -/
theorem adaptRun_bI_lower (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    (hBE : Sub (bI M d) E₀) :
    ∀ n, Sub (bI M d) (adaptRun M d σ E₀ n)
  | 0 => hBE
  | n + 1 => by
    by_cases h : Saturated M d (adaptRun M d σ E₀ n)
    · rw [adaptRun_succ_of_saturated M d σ E₀ h]
      exact adaptRun_bI_lower M d σ E₀ hBE n
    · rw [adaptRun_succ_of_not_saturated M d σ E₀ h]
      exact witnessUpdate_preserves_bI_lower M d
        (adaptRun_bI_lower M d σ E₀ hBE n) _

/-- **G3d.** The run descends. -/
theorem adaptRun_sub_succ (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) (n : Nat) :
    Sub (adaptRun M d σ E₀ (n + 1)) (adaptRun M d σ E₀ n) := by
  by_cases h : Saturated M d (adaptRun M d σ E₀ n)
  · rw [adaptRun_succ_of_saturated M d σ E₀ h]
    exact Sub.refl _
  · rw [adaptRun_succ_of_not_saturated M d σ E₀ h]
    exact witnessUpdate_sub M _ _

/-- **G3e.** Once saturated, the run is LITERALLY constant (`=`, not merely
`RelEq`): the loop has terminated, not merely stalled. -/
theorem adaptRun_saturated_stable (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    {n : Nat} (h : Saturated M d (adaptRun M d σ E₀ n)) :
    ∀ m, n ≤ m → adaptRun M d σ E₀ m = adaptRun M d σ E₀ n := by
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : n = 0 := Nat.le_zero.mp hm
    rw [h0]
  | succ k ih =>
    intro hm
    by_cases hk : n = k + 1
    · rw [hk]
    · have hnk : n ≤ k := by omega
      have hik := ih hnk
      have hsatk : Saturated M d (adaptRun M d σ E₀ k) := by
        rw [hik]
        exact h
      rw [adaptRun_succ_of_saturated M d σ E₀ hsatk, hik]

/-! ## The run–trace correspondence -/

/-- Folding distributes over append (definitional induction). -/
theorem updateFold_append (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l₁ l₂ : List I) (E : X → X → Prop),
      updateFold M d E (l₁ ++ l₂) = updateFold M d (updateFold M d E l₁) l₂
  | [], _, _ => rfl
  | i :: l₁, l₂, E => updateFold_append M d l₁ l₂ (witnessUpdate M (d i) E)

/-- `AllStrict` splits across append at the folded midpoint. -/
theorem AllStrict_append (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l₁ l₂ : List I) (E : X → X → Prop),
      AllStrict M d E (l₁ ++ l₂) ↔
        AllStrict M d E l₁ ∧ AllStrict M d (updateFold M d E l₁) l₂
  | [], _, _ => ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | _ :: l₁, l₂, _ =>
    ⟨fun h =>
      ⟨⟨h.1, ((AllStrict_append M d l₁ l₂ _).mp h.2).1⟩,
       ((AllStrict_append M d l₁ l₂ _).mp h.2).2⟩,
     fun h => ⟨h.1.1, (AllStrict_append M d l₁ l₂ _).mpr ⟨h.1.2, h.2⟩⟩⟩

/-- The adaptive run IS the fold of its trace. -/
theorem adaptRun_eq_fold (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) :
    ∀ n, adaptRun M d σ E₀ n = updateFold M d E₀ (adaptTrace M d σ E₀ n)
  | 0 => rfl
  | n + 1 => by
    by_cases h : Saturated M d (adaptRun M d σ E₀ n)
    · rw [adaptRun_succ_of_saturated M d σ E₀ h,
        adaptTrace_succ_of_saturated M d σ E₀ h]
      exact adaptRun_eq_fold M d σ E₀ n
    · rw [adaptRun_succ_of_not_saturated M d σ E₀ h,
        adaptTrace_succ_of_not_saturated M d σ E₀ h,
        updateFold_append M d (adaptTrace M d σ E₀ n)
          [σ (adaptRun M d σ E₀ n)] E₀,
        ← adaptRun_eq_fold M d σ E₀ n]
      rfl

/-- While unsaturated, the trace grows by exactly one probe per stage. -/
theorem adaptTrace_length_of_no_saturation (M : MAction C X)
    (d : (i : I) → X → O i) (σ : (X → X → Prop) → I) (E₀ : X → X → Prop) :
    ∀ n, (∀ m, m < n → ¬ Saturated M d (adaptRun M d σ E₀ m)) →
      (adaptTrace M d σ E₀ n).length = n
  | 0, _ => rfl
  | n + 1, h => by
    rw [adaptTrace_succ_of_not_saturated M d σ E₀ (h n (Nat.lt_succ_self n)),
      List.length_append,
      adaptTrace_length_of_no_saturation M d σ E₀ n
        (fun m hm => h m (Nat.lt_succ_of_lt hm))]
    simp only [List.length_cons, List.length_nil]

/-- While unsaturated under a progressive selector, the trace is strict at
every stage — so the adaptive run is its OWN compressed run. -/
theorem adaptTrace_allStrict (M : MAction C X) (d : (i : I) → X → O i)
    (σ : (X → X → Prop) → I) (E₀ : X → X → Prop)
    (hσ : Progressive M d σ) :
    ∀ n, (∀ m, m < n → ¬ Saturated M d (adaptRun M d σ E₀ m)) →
      AllStrict M d E₀ (adaptTrace M d σ E₀ n)
  | 0, _ => True.intro
  | n + 1, h => by
    have hn : ¬ Saturated M d (adaptRun M d σ E₀ n) :=
      h n (Nat.lt_succ_self n)
    rw [adaptTrace_succ_of_not_saturated M d σ E₀ hn]
    refine (AllStrict_append M d _ _ E₀).mpr
      ⟨adaptTrace_allStrict M d σ E₀ hσ n
        (fun m hm => h m (Nat.lt_succ_of_lt hm)), ?_⟩
    rw [← adaptRun_eq_fold M d σ E₀ n]
    exact ⟨hσ _ hn, True.intro⟩

/-! ## G3f — finite adaptive completion -/

/-- **G3f (BOXED — finite adaptive runs reach `B_I`).** Over a complete
finite listing, an adaptive run with a progressive selector, from an
equivalence seed containing the target, SATURATES within the
partition-height budget and its endpoint is exactly `B_I`:

    `∃ n, n + k₀ ≤ |X| ∧ Saturated (run n) ∧ run n = B_I  (pointwise)`.

Existence is classical (the budget is what is constructive about it): if no
stage within the budget were saturated, the trace up to the budget's
successor would be strict at every stage (`adaptTrace_allStrict`) and one
probe longer than the counting engine allows (G2h) — contradiction. -/
theorem adaptive_reaches_target (M : MAction C X) (d : (i : I) → X → O i)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs)
    (σ : (X → X → Prop) → I) (hσ : Progressive M d σ)
    (E₀ : X → X → Prop) [inst : DecidableRel E₀]
    (hE₀ : Equivalence E₀) (hBE : Sub (bI M d) E₀) :
    ∃ n, n + (reps E₀ xs).length ≤ xs.length ∧
      Saturated M d (adaptRun M d σ E₀ n) ∧
      RelEq (adaptRun M d σ E₀ n) (bI M d) := by
  have hk0 : (reps E₀ xs).length ≤ xs.length := reps_length_le E₀ xs
  apply Classical.byContradiction
  intro hcon
  have hns : ∀ n, n + (reps E₀ xs).length ≤ xs.length →
      ¬ Saturated M d (adaptRun M d σ E₀ n) := by
    intro n hn hsat
    exact hcon ⟨n, hn, hsat,
      (terminal_iff_target M d (adaptRun_bI_lower M d σ E₀ hBE n)).mp hsat⟩
  have hallns : ∀ m, m < xs.length + 1 - (reps E₀ xs).length →
      ¬ Saturated M d (adaptRun M d σ E₀ m) := by
    intro m hm
    exact hns m (by omega)
  have htrace := adaptTrace_allStrict M d σ E₀ hσ
    (xs.length + 1 - (reps E₀ xs).length) hallns
  have hlen := adaptTrace_length_of_no_saturation M d σ E₀
    (xs.length + 1 - (reps E₀ xs).length) hallns
  have hbound := allStrict_length_bound' M d xs hxs
    (adaptTrace M d σ E₀ (xs.length + 1 - (reps E₀ xs).length)) E₀ hE₀ htrace
  rw [hlen] at hbound
  omega

/-! ## G3g/G3h — endpoint order-independence -/

/-- **G3g (BOXED — endpoint order-independence).** Any two saturated
observers above the target are pointwise equal: BOTH are `B_I` (G1c). So the
endpoint of a maximal run does not depend on the selector, the witness
order, the schedule, or even the seed — only on the admitted probe universe
and the context action. -/
theorem saturated_endpoints_agree (M : MAction C X) (d : (i : I) → X → O i)
    {E F : X → X → Prop}
    (hE : Sub (bI M d) E) (hF : Sub (bI M d) F)
    (hsatE : Saturated M d E) (hsatF : Saturated M d F) : RelEq E F :=
  RelEq.trans' ((terminal_iff_target M d hE).mp hsatE)
    (RelEq.symm' ((terminal_iff_target M d hF).mp hsatF))

/-- **G3h.** G3g at two adaptive runs: different selectors, different seeds,
different stopping stages — relation-equivalent endpoints. -/
theorem adaptive_endpoints_agree (M : MAction C X) (d : (i : I) → X → O i)
    (σ₁ σ₂ : (X → X → Prop) → I) (E₁ E₂ : X → X → Prop)
    (hB₁ : Sub (bI M d) E₁) (hB₂ : Sub (bI M d) E₂) {n₁ n₂ : Nat}
    (h₁ : Saturated M d (adaptRun M d σ₁ E₁ n₁))
    (h₂ : Saturated M d (adaptRun M d σ₂ E₂ n₂)) :
    RelEq (adaptRun M d σ₁ E₁ n₁) (adaptRun M d σ₂ E₂ n₂) :=
  saturated_endpoints_agree M d
    (adaptRun_bI_lower M d σ₁ E₁ hB₁ n₁)
    (adaptRun_bI_lower M d σ₂ E₂ hB₂ n₂) h₁ h₂

/-- Jointly separating probes terminate at EQUALITY: with `B_I` the diagonal
(W6a), every saturated observer above it is the diagonal. Termination is
faithful exactly when the admitted universe separates — the boundary the
relative fences of Setting G4 and T10/T12 mark from the other side. -/
theorem separating_saturated_eq_diagonal (M : MAction C X)
    (d : (i : I) → X → O i) (hsep : JointlySeparating M d)
    {E : X → X → Prop} (hBE : Sub (bI M d) E) (hsat : Saturated M d E) :
    RelEq E (fun x y => x = y) :=
  RelEq.trans' ((terminal_iff_target M d hBE).mp hsat)
    ((bI_eq_diagonal_iff M d).mpr hsep)

end CGOC
