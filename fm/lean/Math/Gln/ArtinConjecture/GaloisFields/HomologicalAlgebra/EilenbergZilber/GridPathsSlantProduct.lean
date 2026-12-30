import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.ShuffleBoundary
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EilenbergZilberSlant
variable {n i j : ℕ} {V V' A : Type} [AddCommGroup A]

def IsGridPath (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : Prop :=
  (P 0).1.val = 0 ∧ (P 0).2.val = 0 ∧ ∀ k : Fin n,
    (P k.castSucc).1 ≤ (P k.succ).1 ∧ (P k.castSucc).2 ≤ (P k.succ).2 ∧
    (P k.succ).1.val + (P k.succ).2.val = (P k.castSucc).1.val + (P k.castSucc).2.val + 1

def gridPaths (n i j : ℕ) : Finset (Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) :=
  Finset.univ.filter IsGridPath

def fst' (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) (k : Fin n) : Prop :=
  (P k.castSucc).1 ≠ (P k.succ).1

def nf (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : ℕ :=
  ∑ k : Fin n, if fst' P k then 1 else 0

def pathInversionNumber (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : ℕ :=
  ∑ k : Fin n, ∑ l : Fin n, if k < l ∧ ¬ fst' P k ∧ fst' P l then 1 else 0

def consFstStep (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : Fin (n + 2) → Fin (i + 2) × Fin (j + 1) :=
  Fin.cons (0, 0) fun k => ((Q k).1.succ, (Q k).2)

def consSndStep (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : Fin (n + 2) → Fin (i + 1) × Fin (j + 2) :=
  Fin.cons (0, 0) fun k => ((Q k).1, (Q k).2.succ)

theorem isGridPath_consFstStep (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : IsGridPath (consFstStep Q) ↔ IsGridPath Q := by
  constructor
  · rintro ⟨-, -, h⟩
    have h0 := h 0
    simp [consFstStep, Fin.le_def] at h0
    refine ⟨by omega, by omega, fun k => ?_⟩
    have hk := h k.succ
    simp only [consFstStep, ← Fin.succ_castSucc, Fin.cons_succ, Fin.le_def, Fin.val_succ] at hk
    simp only [Fin.le_def]
    omega
  · rintro ⟨h0, h0', h⟩
    refine ⟨rfl, rfl, fun k => ?_⟩
    induction k using Fin.cases with
    | zero => simp [consFstStep, Fin.le_def]; omega
    | succ k =>
      have hk := h k
      simp only [Fin.le_def] at hk
      simp only [consFstStep, ← Fin.succ_castSucc, Fin.cons_succ, Fin.le_def, Fin.val_succ]
      omega

theorem isGridPath_consSndStep (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : IsGridPath (consSndStep Q) ↔ IsGridPath Q := by
  constructor
  · rintro ⟨-, -, h⟩
    have h0 := h 0
    simp [consSndStep, Fin.le_def] at h0
    refine ⟨by omega, by omega, fun k => ?_⟩
    have hk := h k.succ
    simp only [consSndStep, ← Fin.succ_castSucc, Fin.cons_succ, Fin.le_def, Fin.val_succ] at hk
    simp only [Fin.le_def]
    omega
  · rintro ⟨h0, h0', h⟩
    refine ⟨rfl, rfl, fun k => ?_⟩
    induction k using Fin.cases with
    | zero => simp [consSndStep, Fin.le_def]; omega
    | succ k =>
      have hk := h k
      simp only [Fin.le_def] at hk
      simp only [consSndStep, ← Fin.succ_castSucc, Fin.cons_succ, Fin.le_def, Fin.val_succ]
      omega

theorem first_step {P : Fin (n + 2) → Fin (i + 1) × Fin (j + 1)} (hP : IsGridPath P) :
    (fst' P 0 → ∀ k : Fin (n + 1), 1 ≤ (P k.succ).1.val) ∧
    (¬ fst' P 0 → ∀ k : Fin (n + 1), 1 ≤ (P k.succ).2.val) := by
  obtain ⟨h0, h0', h⟩ := hP
  have hs := h 0
  simp only [Fin.le_def, Fin.castSucc_zero] at hs
  constructor
  · intro hf k
    induction k using Fin.induction with
    | zero =>
      simp only [fst', ne_eq, Fin.ext_iff, Fin.castSucc_zero] at hf
      omega
    | succ k ih =>
      have hk := h k.succ
      simp only [Fin.le_def, ← Fin.succ_castSucc] at hk
      omega
  · intro hf k
    induction k using Fin.induction with
    | zero =>
      simp only [fst', ne_eq, not_not, Fin.ext_iff, Fin.castSucc_zero] at hf
      omega
    | succ k ih =>
      have hk := h k.succ
      simp only [Fin.le_def, ← Fin.succ_castSucc] at hk
      omega

theorem exists_consFstStep_eq {P : Fin (n + 2) → Fin (i + 2) × Fin (j + 1)} (hP : IsGridPath P) (hf : fst' P 0) :
    ∃ Q, consFstStep Q = P := by
  have h := (first_step hP).1 hf
  refine ⟨fun k => (⟨(P k.succ).1.val - 1, by have := (P k.succ).1.isLt; omega⟩, (P k.succ).2), ?_⟩
  funext k
  induction k using Fin.cases with
  | zero => exact Prod.ext (Fin.ext hP.1.symm) (Fin.ext hP.2.1.symm)
  | succ k =>
    simp only [consFstStep, Fin.cons_succ]
    refine Prod.ext (Fin.ext ?_) rfl
    have := h k
    simp only [Fin.val_succ]
    omega

theorem exists_consSndStep_eq {P : Fin (n + 2) → Fin (i + 1) × Fin (j + 2)} (hP : IsGridPath P) (hf : ¬ fst' P 0) :
    ∃ Q, consSndStep Q = P := by
  have h := (first_step hP).2 hf
  refine ⟨fun k => ((P k.succ).1, ⟨(P k.succ).2.val - 1, by have := (P k.succ).2.isLt; omega⟩), ?_⟩
  funext k
  induction k using Fin.cases with
  | zero => exact Prod.ext (Fin.ext hP.1.symm) (Fin.ext hP.2.1.symm)
  | succ k =>
    simp only [consSndStep, Fin.cons_succ]
    refine Prod.ext rfl (Fin.ext ?_)
    have := h k
    simp only [Fin.val_succ]
    omega

theorem fst_consFstStep_zero {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} : fst' (consFstStep Q) 0 := by
  simp [fst', consFstStep, (Fin.succ_ne_zero _).symm]

theorem fst_consFstStep_succ {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} (k : Fin n) :
    fst' (consFstStep Q) k.succ ↔ fst' Q k := by
  simp [fst', consFstStep, ← Fin.succ_castSucc]

theorem not_fst_consSndStep_zero {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} (hQ : IsGridPath Q) : ¬ fst' (consSndStep Q) 0 := by
  simp [fst', consSndStep, ← Fin.val_inj, hQ.1]

theorem fst_consSndStep_succ {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} (k : Fin n) :
    fst' (consSndStep Q) k.succ ↔ fst' Q k := by
  simp [fst', consSndStep, ← Fin.succ_castSucc]

theorem numFstSteps_consFstStep (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : nf (consFstStep Q) = nf Q + 1 := by
  simp [-Finset.sum_boole, nf, Fin.sum_univ_succ, fst_consFstStep_zero, fst_consFstStep_succ, add_comm]

theorem numFstSteps_consSndStep {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} (hQ : IsGridPath Q) :
    nf (consSndStep Q) = nf Q := by
  simp [-Finset.sum_boole, nf, Fin.sum_univ_succ, not_fst_consSndStep_zero hQ, fst_consSndStep_succ]

theorem ninv_consA_eq (Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : pathInversionNumber (consFstStep Q) = pathInversionNumber Q := by
  simp [-Finset.sum_boole, pathInversionNumber, Fin.sum_univ_succ, fst_consFstStep_zero, fst_consFstStep_succ]

theorem ninv_consB_eq_nf_add {Q : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)} (hQ : IsGridPath Q) :
    pathInversionNumber (consSndStep Q) = nf Q + pathInversionNumber Q := by
  simp [-Finset.sum_boole, pathInversionNumber, nf, Fin.sum_univ_succ, not_fst_consSndStep_zero hQ, fst_consSndStep_succ]

theorem nf_eq : ∀ (n i j : ℕ) (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)),
    n = i + j → IsGridPath P → nf P = i := by
  intro n
  induction n with
  | zero => intro i j P h _; simp [nf]; omega
  | succ n ih =>
    intro i j P h hP
    by_cases hf : fst' P 0
    · rcases i with _ | i
      · exact absurd (Fin.ext (by omega)) hf
      · obtain ⟨Q, rfl⟩ := exists_consFstStep_eq hP hf
        rw [numFstSteps_consFstStep, ih i j Q (by omega) ((isGridPath_consFstStep Q).1 hP)]
    · rcases j with _ | j
      · have := (first_step hP).2 hf 0
        have := (P (Fin.succ 0)).2.isLt
        omega
      · obtain ⟨Q, rfl⟩ := exists_consSndStep_eq hP hf
        have hQ := (isGridPath_consSndStep Q).1 hP
        rw [numFstSteps_consSndStep hQ, ih i j Q (by omega) hQ]

def gridSlant (n i j : ℕ) (c : List (V × V') → A) (τ : Fin (i + 1) → V) (θ : Fin (j + 1) → V') : A :=
  ∑ P ∈ gridPaths n i j, ((-1 : ℤ) ^ pathInversionNumber P) • c (List.ofFn fun k => (τ (P k).1, θ (P k).2))

theorem sum_first (c : List (V × V') → A) (τ : Fin (i + 2) → V) (θ : Fin (j + 1) → V') :
    (∑ P ∈ (gridPaths (n + 1) (i + 1) j).filter (fun P => fst' P 0),
      ((-1 : ℤ) ^ pathInversionNumber P) • c (List.ofFn fun k => (τ (P k).1, θ (P k).2))) =
    gridSlant n i j (fun l => c ((τ 0, θ 0) :: l)) (τ ∘ Fin.succ) θ := by
  symm
  refine Finset.sum_nbij consFstStep ?_ ?_ ?_ ?_
  · intro Q hQ
    simp [gridPaths] at hQ
    simp [gridPaths, isGridPath_consFstStep, hQ, fst_consFstStep_zero]
  · intro Q _ Q' _ h
    funext k
    have := congrFun h k.succ
    simpa [consFstStep, Prod.ext_iff] using this
  · intro P hP
    simp [gridPaths] at hP
    obtain ⟨Q, rfl⟩ := exists_consFstStep_eq hP.1 hP.2
    exact ⟨Q, by simp [gridPaths, (isGridPath_consFstStep Q).1 hP.1], rfl⟩
  · intro Q _
    rw [ninv_consA_eq, List.ofFn_succ]
    simp [consFstStep, List.ofFn_succ]

theorem sum_second (h : n = i + j) (c : List (V × V') → A) (τ : Fin (i + 1) → V) (θ : Fin (j + 2) → V') :
    (∑ P ∈ (gridPaths (n + 1) i (j + 1)).filter (fun P => ¬ fst' P 0),
      ((-1 : ℤ) ^ pathInversionNumber P) • c (List.ofFn fun k => (τ (P k).1, θ (P k).2))) =
    ((-1 : ℤ) ^ i) • gridSlant n i j (fun l => c ((τ 0, θ 0) :: l)) τ (θ ∘ Fin.succ) := by
  rw [gridSlant, Finset.smul_sum]
  symm
  refine Finset.sum_nbij consSndStep ?_ ?_ ?_ ?_
  · intro Q hQ
    simp [gridPaths] at hQ
    simp [gridPaths, isGridPath_consSndStep, hQ, not_fst_consSndStep_zero hQ]
  · intro Q _ Q' _ h
    funext k
    have := congrFun h k.succ
    simpa [consSndStep, Prod.ext_iff] using this
  · intro P hP
    simp [gridPaths] at hP
    obtain ⟨Q, rfl⟩ := exists_consSndStep_eq hP.1 hP.2
    exact ⟨Q, by simp [gridPaths, (isGridPath_consSndStep Q).1 hP.1], rfl⟩
  · intro Q hQ
    simp [gridPaths] at hQ
    rw [ninv_consB_eq_nf_add hQ, nf_eq n i j Q h hQ, smul_smul, ← pow_add, List.ofFn_succ]
    simp [consSndStep, List.ofFn_succ]

theorem gridSlant_eq : ∀ (n i j : ℕ) (c : List (V × V') → A) (τ : Fin (i + 1) → V) (θ : Fin (j + 1) → V'),
    n = i + j → gridSlant n i j c τ θ = sh (List.ofFn τ) (List.ofFn θ) c := by
  intro n
  induction n with
  | zero =>
    intro i j c τ θ h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have hu : gridPaths 0 0 0 = Finset.univ := by
      ext P
      simp [gridPaths, IsGridPath, Fin.val_eq_zero]
    rw [gridSlant, hu, Finset.sum_eq_single (fun _ => ((0 : Fin 1), (0 : Fin 1)))]
    · simp [pathInversionNumber, sh_cons, sh_nil_left, sh_nil_right, List.ofFn_succ]
    · intro P _ hP
      exact absurd (funext fun _ => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hP
    · simp
  | succ n ih =>
    intro i j c τ θ h
    rw [gridSlant, ← Finset.sum_filter_add_sum_filter_not (gridPaths (n + 1) i j) (fun P => fst' P 0),
      List.ofFn_succ (f := τ), List.ofFn_succ (f := θ), sh_cons, ← List.ofFn_succ (f := τ), ← List.ofFn_succ (f := θ),
      List.length_ofFn, List.length_ofFn, if_neg (by omega), zero_add]
    congr 1
    · rcases i with _ | i
      · rw [Finset.sum_eq_zero]
        · simp [sh_nil_left]
        · intro P hP
          exact absurd (Fin.ext (by omega)) (Finset.mem_filter.1 hP).2
      · rw [sum_first, ih i j _ _ _ (by omega)]
        rfl
    · rcases j with _ | j
      · rw [Finset.sum_eq_zero]
        · simp [sh_nil_right]
        · intro P hP
          simp [gridPaths] at hP
          have := (first_step hP.1).2 hP.2 0
          have := (P (Fin.succ 0)).2.isLt
          omega
      · rw [sum_second (by omega), ih i j _ _ _ (by omega)]
        rfl

theorem slant_eq {a b : ℕ} (β : List (V × V') → A) (τ : Fin (a + 1) → V) (θ : Fin (b + 1) → V') :
    ArtinGalois.RelativeCocycleSlantOperator.slant β τ θ = sh (List.ofFn τ) (List.ofFn θ) β := by
  rw [← gridSlant_eq (a + b) a b β τ θ rfl, ArtinGalois.RelativeCocycleSlantOperator.slant, gridSlant]
  refine Finset.sum_congr ?_ fun P _ => ?_
  · ext P
    simp [ArtinGalois.RelativeCocycleSlantOperator.paths, gridPaths, IsGridPath]
  · congr 1
    rw [ArtinGalois.RelativeCocycleSlantOperator.sgn, Finset.card_filter, pathInversionNumber, ← Fintype.sum_prod_type']
    congr 1


end ArtinGaloisProofs.EilenbergZilberSlant
