/-
  LpBell — Discovery/Cogops piece 7 (LP/Bell recompute).

  Sources (statement-level; inventory piece 7, OWNER_RECOVERY.md):
    * 020_contextual_prediction_and_self_certification — contextuality
      LP: d(e) = min_{p in simplex} ||A p - e||_1 (raw L1, UNHALVED),
      dual ||y||_inf <= 1, <y,e> - max_g <y,A delta_g> = d(e);
      five rational fixtures 0, 2, 4/5, 1/25000000, triangle 2;
      Bland simplex + checker (Thm 1a/1b), Farkas/ray soundness
      (Thm 1c/1d); full-support table 17/40, 3/40, CHSH 14/5.
    * 040_bell_positive_extensions_and_projection_residuals — repair
      residual R_pi halved pi-weighted (uniform CHSH: R = d/8),
      isotropic line R = [2v-1]+/4, N_min = [2v-1]+/2 = 2R,
      CF vs N_min, 3x3 CF = 4N, 5x5 CF = 698/925, N = 167/925.
    * 010/020 scalar minimax 112/143 -> 31/2; 160 LP/tangent
      release (supplied census); rsi_and_bell custody docs.

  Canonical owners recovered FIRST (statement level, main 49e1c47d;
  OWNER_RECOVERY.md piece 7). Most finite values are ALREADY OWNED
  in fm/lean and are NOT rebuilt here:
    * ContextualFractionCertificates — l1 weak duality, certificate
      optima, all five 020 defect fixtures, CF packing/signed,
      p*/Q_{5/8} separation + ranking reversal, 5x5 values,
      3x3 chained line at rational v.
    * ChshRepairFloor — local bound, repair floor |S|-2 <= 8 TV,
      signed negativity floor, finite stochastic-local iff,
      isotropic line at rational v.
    * CfNegativeMassFixtures — packing/N_min certificate optima.
    * FiberMinimax / DecoderMinimax / FibreRadius — scalar minimax
      incl. 112/143 fixture (three owners).
    * EmpiricalRepair.weak_duality — Int weak duality;
      Optimization Farkas.alternative — general Farkas alternative
      (Mathlib, inequality form); RationalRepairMinima — annulus 9.
    * Pfp Gluing/FiniteObstruction (PR #1276) — support obstruction
      + cochain weak duality shape; LP distance there is a priced
      Term. Cited, not duplicated.
  Restated shapes are a fence, not a new owner. Promotion replaces
  this file's bridges with imports of the owners above.

  What is built (the residue), exact rational core only:
    1. Rat weak duality + certificate optimality + equality-form
       Farkas soundness + ray soundness (020 Thm 1c/1d form; the
       estate owners are Int-form / Mathlib inequality-form, so the
       Rat equality-form bridge is the residue). Solver correctness,
       strong duality, attainment over reals: NOT proved here —
       compactness/Hahn-Banach are priced Terms, supplied.
    2. Bool certificate checker + soundness. Kernel `decide` on Rat
       sums is blocked by Rat normalization (well-founded recursion
       does not reduce in the kernel on either toolchain, checked
       piece 7), so concrete certificates are discharged by `grind`
       on the hypotheses and evaluated by the exact Python checker
       in controls; the checker Bool itself is not kernel-evaluated.
    3. Normalization bridges the owners do not state in Cogops
       units: d(e) unhalved vs R_pi halved pi-weighted
       (uniform CHSH R = d/8), weight bounds, isotropic R/N/CF
       arithmetic, signed negative-mass identity.
    4. Full-support 17/40 table arithmetic (positivity + S = 14/5),
       deterministic assignment wins an odd number (1 or 3) of PR
    contexts, hence violates at least one,
       TV transfer finite form (020 Thm 6 shadow).
  Analytic residue stays supplied: integral local model, Tsirelson/
  POVM/density, state contraction, tangent cone, Euclidean
  projection, quantum realizability/unboundedness, real-parameter
  lines, manuscript censuses (656/55/60, +75/256, LFS archives).
  AuthorityEffect: None.
-/

namespace Aleph.Discovery.Cogops.LpBell

/-! ## 1. Finite sums over Rat (core only) -/

/-- Sum of `f` over a list of indices. -/
def sumRat {α : Type} (l : List α) (f : α → Rat) : Rat := (l.map f).sum

theorem sumRat_add {α : Type} (l : List α) (f g : α → Rat) :
    sumRat l (fun a => f a + g a) = sumRat l f + sumRat l g := by
  induction l with
  | nil => simp [sumRat]; grind
  | cons a l ih => simp [sumRat] at ih ⊢; grind

theorem sumRat_sub {α : Type} (l : List α) (f g : α → Rat) :
    sumRat l (fun a => f a - g a) = sumRat l f - sumRat l g := by
  induction l with
  | nil => simp [sumRat]; grind
  | cons a l ih => simp [sumRat] at ih ⊢; grind

theorem sumRat_neg {α : Type} (l : List α) (f : α → Rat) :
    sumRat l (fun a => -f a) = -sumRat l f := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat] at ih ⊢; grind

theorem sumRat_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumRat l (fun a => c * f a) = c * sumRat l f := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat] at ih ⊢; grind [Rat.mul_add]

theorem sumRat_mul_right {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumRat l (fun a => f a * c) = sumRat l f * c := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat] at ih ⊢; grind [Rat.add_mul]

theorem sumRat_nonneg {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ sumRat l f := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp [sumRat] at hl ⊢; grind

theorem sumRat_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, f a ≤ g a) : sumRat l f ≤ sumRat l g := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp [sumRat] at hl ⊢; grind

theorem sumRat_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, f a = g a) : sumRat l f = sumRat l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp [sumRat] at hl ⊢; grind

theorem sumRat_interchange {α β : Type} (l : List α) (k : List β)
    (f : α → β → Rat) :
    sumRat l (fun a => sumRat k (f a))
      = sumRat k (fun b => sumRat l (fun a => f a b)) := by
  induction l with
  | nil =>
    have hz : sumRat k (fun _ => (0 : Rat)) = 0 := by
      induction k with
      | nil => rfl
      | cons b k ih => simp [sumRat] at ih ⊢; grind
    exact hz.symm
  | cons a l ih =>
    have h1 : sumRat (a :: l) (fun a => sumRat k (f a))
        = sumRat k (f a) + sumRat l (fun a => sumRat k (f a)) := rfl
    have h2 : sumRat k (fun b => sumRat (a :: l) (fun a => f a b))
        = sumRat k (fun b => f a b + sumRat l (fun a => f a b)) := rfl
    rw [h1, h2, sumRat_add, ih]

/-! ## 2. Rat weak duality, certificate optimality, Farkas, ray

    Primal: min c·x s.t. A x ≥ b (rows I), x ≥ 0 (columns K).
    Dual certificate y ≥ 0 with Aᵀy ≤ c.  Weak duality is the only
    duality direction proved; strong duality / attainment over
    reals is a priced Term (compactness/Hahn–Banach), supplied.
    Owners: `EmpiricalRepair.weak_duality` (Int form),
    `ContextualFractionCertificates.l1_weak_duality` (slack form).
    The Rat equality-form Farkas/ray soundness below is the
    020 Thm 1c/1d shape; the general Farkas *alternative* is owned
    by `Math/Optimization/.../Farkas.alternative` (Mathlib). -/

theorem weak_duality_rat {ι κ : Type} (I : List ι) (K : List κ)
    (A : ι → κ → Rat) (b : ι → Rat) (c : κ → Rat)
    (x : κ → Rat) (y : ι → Rat)
    (hy : ∀ i ∈ I, 0 ≤ y i) (hx : ∀ j ∈ K, 0 ≤ x j)
    (hrow : ∀ i ∈ I, b i ≤ sumRat K (fun j => A i j * x j))
    (hcol : ∀ j ∈ K, sumRat I (fun i => y i * A i j) ≤ c j) :
    sumRat I (fun i => y i * b i) ≤ sumRat K (fun j => c j * x j) := by
  have step1 : sumRat I (fun i => y i * b i)
      ≤ sumRat I (fun i => y i * sumRat K (fun j => A i j * x j)) :=
    sumRat_le I _ _ (fun i hi =>
      Rat.mul_le_mul_of_nonneg_left (hrow i hi) (hy i hi))
  have step2 : sumRat I (fun i => y i * sumRat K (fun j => A i j * x j))
      = sumRat K (fun j => sumRat I (fun i => y i * A i j) * x j) := by
    have h := sumRat_interchange I K (fun i j => y i * (A i j * x j))
    simp only [← sumRat_mul_left] at h ⊢
    rw [h]
    apply congrArg
    funext j
    rw [← sumRat_mul_right]
    apply congrArg
    funext i
    grind [Rat.mul_assoc]
  have step3 : sumRat K (fun j => sumRat I (fun i => y i * A i j) * x j)
      ≤ sumRat K (fun j => c j * x j) :=
    sumRat_le K _ _ (fun j hj =>
      Rat.mul_le_mul_of_nonneg_right (hcol j hj) (hx j hj))
  grind

/-- Certificate optimality: a feasible primal point whose objective
    equals a dual certificate's bound is optimal against every
    feasible competitor.  This is the soundness half of 020 Thm 1a;
    that a solver *finds* such a pair (Bland completeness, budget
    accounting) is supplied, not proved here. -/
theorem certificate_optimal {ι κ : Type} (I : List ι) (K : List κ)
    (A : ι → κ → Rat) (b : ι → Rat) (c : κ → Rat)
    (x : κ → Rat) (y : ι → Rat)
    (hy : ∀ i ∈ I, 0 ≤ y i) (_hx : ∀ j ∈ K, 0 ≤ x j)
    (_hrow : ∀ i ∈ I, b i ≤ sumRat K (fun j => A i j * x j))
    (hcol : ∀ j ∈ K, sumRat I (fun i => y i * A i j) ≤ c j)
    (hgap : sumRat I (fun i => y i * b i) = sumRat K (fun j => c j * x j))
    (x' : κ → Rat) (hx' : ∀ j ∈ K, 0 ≤ x' j)
    (hrow' : ∀ i ∈ I, b i ≤ sumRat K (fun j => A i j * x' j)) :
    sumRat K (fun j => c j * x j) ≤ sumRat K (fun j => c j * x' j) := by
  have h := weak_duality_rat I K A b c x' y hy hx' hrow' hcol
  grind

/-- Farkas soundness, equality form (020 Thm 1c): `Aᵀy ≥ 0` and
    `b·y < 0` exclude every `x ≥ 0` with `A x = b`.  No sign
    restriction on `y`.  The converse alternative is owned
    (Mathlib Farkas, inequality form) and not restated. -/
theorem farkas_equality_sound {ι κ : Type} (I : List ι) (K : List κ)
    (A : ι → κ → Rat) (b : ι → Rat) (y : ι → Rat)
    (hcol : ∀ j ∈ K, 0 ≤ sumRat I (fun i => y i * A i j))
    (hb : sumRat I (fun i => y i * b i) < 0)
    (x : κ → Rat) (hx : ∀ j ∈ K, 0 ≤ x j)
    (heq : ∀ i ∈ I, sumRat K (fun j => A i j * x j) = b i) : False := by
  have hnn : 0 ≤ sumRat K (fun j => sumRat I (fun i => y i * A i j) * x j) :=
    sumRat_nonneg K _ (fun j hj =>
      Rat.mul_nonneg (hcol j hj) (hx j hj))
  have hid : sumRat K (fun j => sumRat I (fun i => y i * A i j) * x j)
      = sumRat I (fun i => y i * b i) := by
    have h := sumRat_interchange I K (fun i j => y i * (A i j * x j))
    have e1 : sumRat K (fun j => sumRat I (fun i => y i * A i j) * x j)
        = sumRat K (fun j => sumRat I (fun i => y i * (A i j * x j))) := by
      apply congrArg; funext j
      rw [← sumRat_mul_right]
      apply congrArg; funext i; grind [Rat.mul_assoc]
    have e2 : sumRat I (fun i => sumRat K (fun j => y i * (A i j * x j)))
        = sumRat I (fun i => y i * b i) :=
      sumRat_congr I _ _ (fun i hi => by
        rw [sumRat_mul_left, heq i hi])
    rw [e1, ← h, e2]
  grind

/-- Ray soundness (020 Thm 1d): feasible base point plus a feasible
    descent ray gives feasible points of strictly smaller objective
    for every `t > 0`.  The base point is essential — see
    `ray_without_base` below. -/
theorem ray_sound {ι κ : Type} (I : List ι) (K : List κ)
    (A : ι → κ → Rat) (b : ι → Rat) (c : κ → Rat)
    (x₀ d : κ → Rat)
    (hx₀ : ∀ j ∈ K, 0 ≤ x₀ j) (hd : ∀ j ∈ K, 0 ≤ d j)
    (heq : ∀ i ∈ I, sumRat K (fun j => A i j * x₀ j) = b i)
    (hAd : ∀ i ∈ I, sumRat K (fun j => A i j * d j) = 0)
    (hcd : sumRat K (fun j => c j * d j) < 0)
    (t : Rat) (ht : 0 < t) :
    (∀ j ∈ K, 0 ≤ x₀ j + t * d j)
    ∧ (∀ i ∈ I, sumRat K (fun j => A i j * (x₀ j + t * d j)) = b i)
    ∧ sumRat K (fun j => c j * (x₀ j + t * d j))
        = sumRat K (fun j => c j * x₀ j)
          + t * sumRat K (fun j => c j * d j)
    ∧ sumRat K (fun j => c j * (x₀ j + t * d j))
        < sumRat K (fun j => c j * x₀ j) := by
  refine ⟨fun j hj => by
    have := Rat.mul_nonneg (by grind : (0:Rat) ≤ t) (hd j hj)
    grind, fun i hi => ?_, ?_, ?_⟩
  · have e : sumRat K (fun j => A i j * (x₀ j + t * d j))
        = sumRat K (fun j => A i j * x₀ j)
          + t * sumRat K (fun j => A i j * d j) := by
      rw [← sumRat_mul_left, ← sumRat_add]
      apply congrArg; funext j; grind [Rat.mul_add, Rat.mul_assoc]
    rw [e, heq i hi, hAd i hi]; grind
  · rw [← sumRat_mul_left, ← sumRat_add]
    apply congrArg; funext j; grind [Rat.mul_add, Rat.mul_assoc]
  · have hobj : sumRat K (fun j => c j * (x₀ j + t * d j))
        = sumRat K (fun j => c j * x₀ j)
          + t * sumRat K (fun j => c j * d j) := by
      rw [← sumRat_mul_left, ← sumRat_add]
      apply congrArg; funext j; grind [Rat.mul_add, Rat.mul_assoc]
    rw [hobj]
    have : t * sumRat K (fun j => c j * d j) < 0 :=
      by have := Rat.mul_pos ht (show (0:Rat) < -sumRat K (fun j => c j * d j) by grind); grind
    grind

/-- Base point essential: a descent direction alone, with no
    feasible base point, certifies nothing — here `d ≥ 0`,
    `A d = 0`, `c·d < 0`, yet no feasible point exists at all
    (Farkas witness `y = -1`). -/
theorem ray_without_base :
    ∃ (A : Fin 1 → Fin 1 → Rat) (b : Fin 1 → Rat) (c : Fin 1 → Rat)
      (d : Fin 1 → Rat),
      (∀ j ∈ List.finRange 1, 0 ≤ d j)
      ∧ (∀ i ∈ List.finRange 1,
          sumRat (List.finRange 1) (fun j => A i j * d j) = 0)
      ∧ sumRat (List.finRange 1) (fun j => c j * d j) < 0
      ∧ ∀ x : Fin 1 → Rat, (∀ j ∈ List.finRange 1, 0 ≤ x j) →
          ¬ (∀ i ∈ List.finRange 1,
            sumRat (List.finRange 1) (fun j => A i j * x j) = b i) := by
  refine ⟨fun _ _ => 0, fun _ => 1, fun _ => -1, fun _ => 1,
    fun j _ => by grind, fun i _ => by simp [sumRat, List.finRange]; grind, by simp [sumRat, List.finRange]; grind,
    fun x _ h => ?_⟩
  have h0 := h 0 (by simp)
  simp [sumRat, List.finRange] at h0; grind

/-! ## 3. Bool certificate checker + soundness

    `ratLeB` compares by cross-multiplication on `num`/`den`
    (Int-decidable).  Soundness is generic; concrete certificates
    are evaluated by the exact Python checker in controls, because
    kernel reduction of Rat sums is blocked by normalization. -/

def ratLeB (a b : Rat) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem ratLeB_sound {a b : Rat} (h : ratLeB a b = true) : a ≤ b := by
  unfold ratLeB at h
  rw [Rat.le_iff]
  exact of_decide_eq_true h

theorem ratLeB_complete {a b : Rat} (h : a ≤ b) : ratLeB a b = true := by
  unfold ratLeB
  rw [Rat.le_iff] at h
  exact decide_eq_true h

/-- Certificate checker over finite index types: primal feasible,
    dual feasible, objectives equal (both directions). -/
def checkCert {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat)
    (c : Fin n → Rat) (x : Fin n → Rat) (y : Fin m → Rat) : Bool :=
  (List.finRange n).all (fun j => ratLeB 0 (x j))
  && (List.finRange m).all (fun i =>
      ratLeB (b i) (sumRat (List.finRange n) (fun j => A i j * x j)))
  && (List.finRange m).all (fun i => ratLeB 0 (y i))
  && (List.finRange n).all (fun j =>
      ratLeB (sumRat (List.finRange m) (fun i => y i * A i j)) (c j))
  && ratLeB (sumRat (List.finRange m) (fun i => y i * b i))
       (sumRat (List.finRange n) (fun j => c j * x j))
  && ratLeB (sumRat (List.finRange n) (fun j => c j * x j))
       (sumRat (List.finRange m) (fun i => y i * b i))

theorem checkCert_sound {m n : Nat} {A : Fin m → Fin n → Rat}
    {b : Fin m → Rat} {c : Fin n → Rat} {x : Fin n → Rat}
    {y : Fin m → Rat} (h : checkCert A b c x y = true)
    (x' : Fin n → Rat) (hx' : ∀ j ∈ List.finRange n, 0 ≤ x' j)
    (hrow' : ∀ i ∈ List.finRange m,
      b i ≤ sumRat (List.finRange n) (fun j => A i j * x' j)) :
    sumRat (List.finRange n) (fun j => c j * x j)
      ≤ sumRat (List.finRange n) (fun j => c j * x' j) := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hx, hrow⟩, hy⟩, hcol⟩, hgap1⟩, hgap2⟩ := h
  have hgap : sumRat (List.finRange m) (fun i => y i * b i)
      = sumRat (List.finRange n) (fun j => c j * x j) :=
    by have h1 := ratLeB_sound hgap1; have h2 := ratLeB_sound hgap2; grind
  exact certificate_optimal (List.finRange m) (List.finRange n) A b c x y
    (fun i hi => ratLeB_sound (hy i hi))
    (fun j hj => ratLeB_sound (hx j hj))
    (fun i hi => ratLeB_sound (hrow i hi))
    (fun j hj => ratLeB_sound (hcol j hj))
    hgap x' hx' hrow'

/-- Positive detection, kernel side: any certificate whose primal
    and dual objectives differ (`c·x ≠ b·y`, either direction) is
    refused — the checker's two objective conjuncts
    (`b·y ≤ c·x` and `c·x ≤ b·y`) cannot both hold.  (Fourth
    review R4-04: the earlier form assumed only `c·x < b·y` while
    its docstring described the opposite direction, dual objective
    strictly below primal; the `≠` form covers both and the
    direction confusion with it.) -/
theorem checkCert_refuses_gap {m n : Nat} {A : Fin m → Fin n → Rat}
    {b : Fin m → Rat} {c : Fin n → Rat} {x : Fin n → Rat}
    {y : Fin m → Rat}
    (hgap : sumRat (List.finRange n) (fun j => c j * x j)
      ≠ sumRat (List.finRange m) (fun i => y i * b i)) :
    checkCert A b c x y = false := by
  by_cases h : checkCert A b c x y = true
  · exfalso
    unfold checkCert at h
    simp only [Bool.and_eq_true] at h
    have hle₁ := ratLeB_sound h.1.2
    have hle₂ := ratLeB_sound h.2
    exact hgap (by grind)
  · cases hc : checkCert A b c x y with
    | false => rfl
    | true => exact absurd hc h

/-! ## 4. Normalization bridges: d(e) unhalved vs R_π halved

    020: `d(e) = Σ_C ||A p − e||_1` over contexts (raw L1).
    040: `R_π = (1/2) Σ_C π_C ||p − ℓ||_1,C`, `Σ π = 1`.
    Uniform CHSH weights π = 1/4 give `R = d/8`.  The owned optima
    (`chsh_pr_defect` d=2, `iso_matched`, repair floor) are cited;
    only the unit conversion is built here. -/

/-- Weighted repair residual from per-context L1 errors. -/
def repairWeighted {ι : Type} (I : List ι) (π l : ι → Rat) : Rat :=
  (1/2) * sumRat I (fun i => π i * l i)

/-- Unweighted defect from per-context L1 errors. -/
def defectOf {ι : Type} (I : List ι) (l : ι → Rat) : Rat :=
  sumRat I l

theorem repair_uniform_bridge {ι : Type} (I : List ι) (l : ι → Rat) :
    repairWeighted I (fun _ => 1/4) l = defectOf I l / 8 := by
  unfold repairWeighted defectOf
  rw [sumRat_mul_left]; grind

theorem repair_le_of_weight_le {ι : Type} (I : List ι) (π l : ι → Rat)
    (M : Rat) (hπ : ∀ i ∈ I, π i ≤ M) (hl : ∀ i ∈ I, 0 ≤ l i)
    (_hM : 0 ≤ M) :
    repairWeighted I π l ≤ (M/2) * defectOf I l := by
  unfold repairWeighted defectOf
  have h : sumRat I (fun i => π i * l i) ≤ sumRat I (fun i => M * l i) :=
    sumRat_le I _ _ (fun i hi =>
      Rat.mul_le_mul_of_nonneg_right (hπ i hi) (hl i hi))
  rw [sumRat_mul_left] at h
  have := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ 1/2)
  grind

theorem repair_ge_of_le_weight {ι : Type} (I : List ι) (π l : ι → Rat)
    (m : Rat) (hπ : ∀ i ∈ I, m ≤ π i) (hl : ∀ i ∈ I, 0 ≤ l i) :
    (m/2) * defectOf I l ≤ repairWeighted I π l := by
  unfold repairWeighted defectOf
  have h : sumRat I (fun i => m * l i) ≤ sumRat I (fun i => π i * l i) :=
    sumRat_le I _ _ (fun i hi =>
      Rat.mul_le_mul_of_nonneg_right (hπ i hi) (hl i hi))
  rw [sumRat_mul_left] at h
  have := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ 1/2)
  grind

/-- Fixture bridges (owned defect values, unit conversion only):
    PR d=2 ↦ R=1/4; near-Tsirelson d=4/5 ↦ R=1/10;
    boundary d=1/25000000 ↦ R=1/200000000; classical d=0 ↦ R=0. -/
theorem bridge_pr : (2 : Rat) / 8 = 1/4 := by grind
theorem bridge_near : (4/5 : Rat) / 8 = 1/10 := by grind
theorem bridge_boundary : (1/25000000 : Rat) / 8 = 1/200000000 := by grind
theorem bridge_classical : (0 : Rat) / 8 = 0 := by grind

/-- Isotropic line arithmetic (040 eq. 12/14, rational v):
    R(v) = [2v−1]₊/4, N(v) = [2v−1]₊/2, hence N = 2R at every
    rational v; the repair optimum itself is owned
    (`ChshRepairFloor.iso_matched`). -/
def isoR (v : Rat) : Rat := max 0 (2*v - 1) / 4
def isoN (v : Rat) : Rat := max 0 (2*v - 1) / 2

theorem isoN_eq_two_isoR (v : Rat) : isoN v = 2 * isoR v := by
  unfold isoN isoR; grind

theorem iso_values :
    isoR 1 = 1/4 ∧ isoN 1 = 1/2
    ∧ isoR (7/10) = 1/10 ∧ isoN (7/10) = 1/5
    ∧ isoR (1/2) = 0 ∧ isoN (1/2) = 0
    ∧ isoR 0 = 0 ∧ isoN 0 = 0 := by
  unfold isoR isoN; grind

theorem isoR_mono {v w : Rat} (h : v ≤ w) : isoR v ≤ isoR w := by
  unfold isoR; grind

/-- Absolute value on Rat (core Init has no `abs` notation here). -/
def ratAbs (q : Rat) : Rat := max q (-q)

theorem ratAbs_choice (q : Rat) : ratAbs q = q ∨ ratAbs q = -q := by
  unfold ratAbs; grind

theorem ratAbs_neg (q : Rat) : ratAbs (-q) = ratAbs q := by
  unfold ratAbs; grind

/-- Signed negative-mass identity: for weights summing to 1,
    `ΣratAbs q = 1 + 2 Σ[−q]₊`, i.e. `N(q) = (‖q‖₁ − 1)/2`
    (040 §4 definition; optima owned by CfNegativeMassFixtures). -/
def negPart (q : Rat) : Rat := max 0 (-q)

theorem abs_eq_add_two_negPart (q : Rat) :
    ratAbs q = q + 2 * negPart q := by
  unfold ratAbs negPart; grind

theorem negMass_identity {ι : Type} (I : List ι) (q : ι → Rat)
    (hq : sumRat I q = 1) :
    sumRat I (fun i => ratAbs (q i)) = 1 + 2 * sumRat I (fun i => negPart (q i)) := by
  have h : sumRat I (fun i => ratAbs (q i))
      = sumRat I (fun i => q i + 2 * negPart (q i)) :=
    sumRat_congr I _ _ (fun i _ => abs_eq_add_two_negPart (q i))
  rw [h, sumRat_add, hq, ← sumRat_mul_left]

/-! ## 5. CHSH finite tables (arithmetic residue)

    Deterministic bound and PR value are owned
    (`EmpiricalModel`, `ChshRepairFloor.mixture_bound`); built here:
    exactly-one-forbidden-context count, isotropic correlator sum,
    full-support 17/40 table positivity + S = 14/5. -/

/-- Every deterministic assignment wins an odd number (1 or 3)
    of the four PR contexts `a_x xor b_y = x ∧ y`, hence violates
    at least one — and the all-equal assignment violates exactly
    one.  (Win count exactly 3 for every assignment is FALSE:
    a=(0,0), b=(1,0) wins only context (0,1).  Checked piece 7.)
    The at-least-one count is the indicator-witness step behind
    d(PR) = 2 (owned optimum `chsh_pr_defect`). -/
theorem pr_win_count_odd (a0 a1 b0 b1 : Bool) :
    (if (a0 ^^ b0) = false then 1 else 0)
    + (if (a0 ^^ b1) = false then 1 else 0)
    + (if (a1 ^^ b0) = false then 1 else 0)
    + (if (a1 ^^ b1) = true then 1 else 0) = 1
    ∨ (if (a0 ^^ b0) = false then 1 else 0)
    + (if (a0 ^^ b1) = false then 1 else 0)
    + (if (a1 ^^ b0) = false then 1 else 0)
    + (if (a1 ^^ b1) = true then 1 else 0) = 3 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- Isotropic correlator sum: E_xy = v·(−1)^(xy) gives S = 4v. -/
theorem iso_chsh (v : Rat) : v + v + v - (-v) = 4 * v := by grind

theorem iso_chsh_values :
    4 * (7/10 : Rat) = 14/5 ∧ 4 * (1/2 : Rat) = 2 ∧ 4 * (1 : Rat) = 4 := by
  grind

/-- Full-support table (020 §2.3): cells 17/40 on PR-allowed
    outcomes, 3/40 on forbidden, exchanged in the final context.
    Every cell is strictly positive (full support) yet S = 14/5 > 2:
    probability incompatibility without support absence. -/
def fullSupportCell (x y a b : Bool) : Rat :=
  if (a ^^ b) = (x && y) then 17/40 else 3/40

theorem fullSupport_pos (x y a b : Bool) : 0 < fullSupportCell x y a b := by
  unfold fullSupportCell
  by_cases h : (a ^^ b) = (x && y) <;> simp [h] <;> grind

theorem fullSupport_normalized (x y : Bool) :
    fullSupportCell x y false false + fullSupportCell x y false true
    + fullSupportCell x y true false + fullSupportCell x y true true = 1 := by
  cases x <;> cases y <;> simp [fullSupportCell] <;> grind

/-- Correlator E_xy = Σ_ab (−1)^(a xor b) p(a,b|x,y), sign form:
    E = p00 − p01 − p10 + p11. -/
def correlator (x y : Bool) : Rat :=
  fullSupportCell x y false false - fullSupportCell x y false true
  - fullSupportCell x y true false + fullSupportCell x y true true

theorem fullSupport_chsh :
    correlator false false + correlator false true
    + correlator true false - correlator true true = 14/5 := by
  simp [correlator, fullSupportCell]; grind

theorem fullSupport_chsh_gt_two :
    2 < correlator false false + correlator false true
      + correlator true false - correlator true true := by
  rw [fullSupport_chsh]; grind

/-! ## 6. TV transfer, finite form (020 Thm 6 shadow)

    `|Σ (p−q) L| ≤ TV(p,q) = (1/2) Σ |p−q|` for `0 ≤ L ≤ 1`,
    `Σ p = Σ q = 1`.  Deficiency optimizer and quantum comparison
    (CP/ancilla Terms) remain supplied/open. -/

theorem tv_transfer {ι : Type} (I : List ι) (p q L : ι → Rat)
    (hp : sumRat I p = 1) (hq : sumRat I q = 1)
    (hL0 : ∀ i ∈ I, 0 ≤ L i) (hL1 : ∀ i ∈ I, L i ≤ 1) :
    ratAbs (sumRat I (fun i => (p i - q i) * L i))
      ≤ (1/2) * sumRat I (fun i => ratAbs (p i - q i)) := by
  have hpos : sumRat I (fun i => (p i - q i) * L i)
      ≤ (1/2) * sumRat I (fun i => ratAbs (p i - q i)) := by
    have h1 : sumRat I (fun i => (p i - q i) * L i)
        ≤ sumRat I (fun i => max 0 (p i - q i)) :=
      sumRat_le I _ _ (fun i hi => by
        by_cases h : 0 ≤ p i - q i
        · have := Rat.mul_le_mul_of_nonneg_left (hL1 i hi) h
          grind
        · have h2 : (p i - q i) * L i ≤ 0 :=
            by have := Rat.mul_nonneg (show (0:Rat) ≤ -(p i - q i) by grind) (hL0 i hi); grind
          grind)
    have h2 : sumRat I (fun i => max 0 (p i - q i))
        = (1/2) * sumRat I (fun i => ratAbs (p i - q i)) := by
      have e : ∀ i, ratAbs (p i - q i)
          = (p i - q i) + 2 * max 0 (q i - p i) := by
        intro i
        have := abs_eq_add_two_negPart (p i - q i)
        unfold negPart at this
        grind
      have hsum : sumRat I (fun i => ratAbs (p i - q i))
          = 2 * sumRat I (fun i => max 0 (q i - p i)) := by
        rw [sumRat_congr I _ _ (fun i _ => e i), sumRat_add,
          ← sumRat_mul_left]
        have hdiff : sumRat I (fun i => p i - q i) = 0 := by
          have : sumRat I (fun i => p i - q i)
              = sumRat I p - sumRat I q := by
            rw [sumRat_sub]
          rw [this, hp, hq]; grind
        grind
      have hswap : sumRat I (fun i => max 0 (p i - q i))
          = sumRat I (fun i => max 0 (q i - p i)) := by
        have e2 : ∀ i, max 0 (p i - q i) - max 0 (q i - p i) = p i - q i := by
          intro i; grind
        have hdiff : sumRat I (fun i => p i - q i) = 0 := by
          have : sumRat I (fun i => p i - q i)
              = sumRat I p - sumRat I q := by
            rw [sumRat_sub]
          rw [this, hp, hq]; grind
        have := sumRat_congr I (fun i => max 0 (p i - q i) - max 0 (q i - p i))
          (fun i => p i - q i) (fun i _ => e2 i)
        rw [hdiff] at this
        have hadd : sumRat I (fun i => max 0 (p i - q i) - max 0 (q i - p i))
            = sumRat I (fun i => max 0 (p i - q i))
              - sumRat I (fun i => max 0 (q i - p i)) := by
          rw [sumRat_sub]
        grind
      grind
    grind
  have hneg : -sumRat I (fun i => (p i - q i) * L i)
      ≤ (1/2) * sumRat I (fun i => ratAbs (p i - q i)) := by
    have h := hpos
    -- apply the same bound with p,q swapped via the identity
    -- Σ(q−p)L = −Σ(p−q)L and |q−p| = |p−q|, proved inline:
    have hswap : sumRat I (fun i => (q i - p i) * L i)
        ≤ (1/2) * sumRat I (fun i => ratAbs (q i - p i)) := by
      have h1 : sumRat I (fun i => (q i - p i) * L i)
          ≤ sumRat I (fun i => max 0 (q i - p i)) :=
        sumRat_le I _ _ (fun i hi => by
          by_cases hh : 0 ≤ q i - p i
          · have := Rat.mul_le_mul_of_nonneg_left (hL1 i hi) hh
            grind
          · have h2 : (q i - p i) * L i ≤ 0 :=
              by have := Rat.mul_nonneg (show (0:Rat) ≤ -(q i - p i) by grind) (hL0 i hi); grind
            grind)
      have h2 : sumRat I (fun i => max 0 (q i - p i))
          = (1/2) * sumRat I (fun i => ratAbs (q i - p i)) := by
        have e : ∀ i, ratAbs (q i - p i)
            = (q i - p i) + 2 * max 0 (p i - q i) := by
          intro i
          have := abs_eq_add_two_negPart (q i - p i)
          unfold negPart at this
          grind
        have hdiff : sumRat I (fun i => q i - p i) = 0 := by
          have : sumRat I (fun i => q i - p i)
              = sumRat I q - sumRat I p := by
            rw [sumRat_sub]
          rw [this, hp, hq]; grind
        have hsum : sumRat I (fun i => ratAbs (q i - p i))
            = 2 * sumRat I (fun i => max 0 (p i - q i)) := by
          rw [sumRat_congr I _ _ (fun i _ => e i), sumRat_add,
            ← sumRat_mul_left, hdiff]
          grind
        have hswap2 : sumRat I (fun i => max 0 (q i - p i))
            = sumRat I (fun i => max 0 (p i - q i)) := by
          have e2 : ∀ i, max 0 (q i - p i) - max 0 (p i - q i)
              = q i - p i := by
            intro i
            by_cases hh : 0 ≤ q i - p i
            · have h1 : max 0 (q i - p i) = q i - p i := by grind
              have h2 : max 0 (p i - q i) = 0 := by simp only [Rat.max_def]; split <;> grind
              grind
            · have h1 : max 0 (q i - p i) = 0 := by grind
              have h2 : max 0 (p i - q i) = p i - q i := by grind
              grind
          have hcc := sumRat_congr I
            (fun i => max 0 (q i - p i) - max 0 (p i - q i))
            (fun i => q i - p i) (fun i _ => e2 i)
          rw [hdiff] at hcc
          have hadd : sumRat I (fun i => max 0 (q i - p i) - max 0 (p i - q i))
              = sumRat I (fun i => max 0 (q i - p i))
                - sumRat I (fun i => max 0 (p i - q i)) := by
            rw [sumRat_sub]
          grind
        grind
      grind
    have e3 : sumRat I (fun i => (q i - p i) * L i)
        = -sumRat I (fun i => (p i - q i) * L i) := by
      rw [sumRat_congr I _ (fun i => -((p i - q i) * L i))
        (fun i _ => by grind), sumRat_neg]
    have e4 : sumRat I (fun i => ratAbs (q i - p i))
        = sumRat I (fun i => ratAbs (p i - q i)) :=
      sumRat_congr I _ _ (fun i _ => by have := ratAbs_neg (p i - q i); grind)
    rw [← e3, ← e4]; exact hswap
  unfold ratAbs
  by_cases h : 0 ≤ sumRat I (fun i => (p i - q i) * L i)
  · have hm : max (sumRat I (fun i => (p i - q i) * L i))
        (-sumRat I (fun i => (p i - q i) * L i))
        = sumRat I (fun i => (p i - q i) * L i) := by grind
    rw [hm]; exact hpos
  · have hm : max (sumRat I (fun i => (p i - q i) * L i))
        (-sumRat I (fun i => (p i - q i) * L i))
        = -sumRat I (fun i => (p i - q i) * L i) := by grind
    rw [hm]; exact hneg

/-! ## 7. Degenerate boundaries -/

/-- Empty context family: defect and repair are both 0 by the
    sum definition (no convention smuggled — empty sum). -/
theorem empty_contexts :
    defectOf ([] : List Nat) (fun _ => 1) = 0
    ∧ repairWeighted ([] : List Nat) (fun _ => 1) (fun _ => 1) = 0 := by
  simp [defectOf, repairWeighted, sumRat]

/-- Zero mismatch: a table already local has d = 0 and R = 0;
    the dichotomy's joint-exists side (owned fixtures: classical
    mixture defect 0).  Arithmetic shadow only. -/
theorem zero_mismatch_bridge :
    repairWeighted [0, 1, 2, 3] (fun _ => 1/4) (fun _ => 0) = 0 := by
  simp [repairWeighted, sumRat]; grind

end Aleph.Discovery.Cogops.LpBell

#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_add
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_sub
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_neg
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_mul_left
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_mul_right
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_nonneg
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_le
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_congr
#print axioms Aleph.Discovery.Cogops.LpBell.sumRat_interchange
#print axioms Aleph.Discovery.Cogops.LpBell.weak_duality_rat
#print axioms Aleph.Discovery.Cogops.LpBell.certificate_optimal
#print axioms Aleph.Discovery.Cogops.LpBell.farkas_equality_sound
#print axioms Aleph.Discovery.Cogops.LpBell.ray_sound
#print axioms Aleph.Discovery.Cogops.LpBell.ray_without_base
#print axioms Aleph.Discovery.Cogops.LpBell.ratLeB_sound
#print axioms Aleph.Discovery.Cogops.LpBell.ratLeB_complete
#print axioms Aleph.Discovery.Cogops.LpBell.checkCert_sound
#print axioms Aleph.Discovery.Cogops.LpBell.checkCert_refuses_gap
#print axioms Aleph.Discovery.Cogops.LpBell.repair_uniform_bridge
#print axioms Aleph.Discovery.Cogops.LpBell.repair_le_of_weight_le
#print axioms Aleph.Discovery.Cogops.LpBell.repair_ge_of_le_weight
#print axioms Aleph.Discovery.Cogops.LpBell.bridge_pr
#print axioms Aleph.Discovery.Cogops.LpBell.bridge_near
#print axioms Aleph.Discovery.Cogops.LpBell.bridge_boundary
#print axioms Aleph.Discovery.Cogops.LpBell.bridge_classical
#print axioms Aleph.Discovery.Cogops.LpBell.isoN_eq_two_isoR
#print axioms Aleph.Discovery.Cogops.LpBell.iso_values
#print axioms Aleph.Discovery.Cogops.LpBell.isoR_mono
#print axioms Aleph.Discovery.Cogops.LpBell.ratAbs_choice
#print axioms Aleph.Discovery.Cogops.LpBell.ratAbs_neg
#print axioms Aleph.Discovery.Cogops.LpBell.abs_eq_add_two_negPart
#print axioms Aleph.Discovery.Cogops.LpBell.negMass_identity
#print axioms Aleph.Discovery.Cogops.LpBell.pr_win_count_odd
#print axioms Aleph.Discovery.Cogops.LpBell.iso_chsh
#print axioms Aleph.Discovery.Cogops.LpBell.iso_chsh_values
#print axioms Aleph.Discovery.Cogops.LpBell.fullSupport_pos
#print axioms Aleph.Discovery.Cogops.LpBell.fullSupport_normalized
#print axioms Aleph.Discovery.Cogops.LpBell.fullSupport_chsh
#print axioms Aleph.Discovery.Cogops.LpBell.fullSupport_chsh_gt_two
#print axioms Aleph.Discovery.Cogops.LpBell.tv_transfer
#print axioms Aleph.Discovery.Cogops.LpBell.empty_contexts
#print axioms Aleph.Discovery.Cogops.LpBell.zero_mismatch_bridge
