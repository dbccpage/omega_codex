import Mathlib

universe u v w

namespace RobustObstructionTheory

/-!
## 1. Compatibility, Obstructions, and Minimal Obstruction Hypergraphs
-/

def Compatible {M : Type u} {Y : Type v} (Acc : M → Y → Prop) (S : Set M) : Prop :=
  ∃ y : Y, ∀ m ∈ S, Acc m y

def IsObstruction {M : Type u} {Y : Type v} (Acc : M → Y → Prop) (S : Set M) : Prop :=
  ¬ Compatible Acc S

def Obs {M : Type u} {Y : Type v} (Acc : M → Y → Prop) : Set (Set M) :=
  { S : Set M | IsObstruction Acc S }

def IsMinObstruction {M : Type u} {Y : Type v} (Acc : M → Y → Prop) (S : Set M) : Prop :=
  IsObstruction Acc S ∧ ∀ T : Set M, T ⊂ S → Compatible Acc T

def MinObs {M : Type u} {Y : Type v} (Acc : M → Y → Prop) : Set (Set M) :=
  { S : Set M | IsMinObstruction Acc S }

def WellFoundedObstructions {M : Type u} {Y : Type v} (Acc : M → Y → Prop) : Prop :=
  ∀ S : Set M, IsObstruction Acc S → ∃ K : Set M, K ⊆ S ∧ IsMinObstruction Acc K

theorem Compatible.anti {M : Type u} {Y : Type v} {Acc : M → Y → Prop}
    {S₁ S₂ : Set M} (hsub : S₁ ⊆ S₂) (h : Compatible Acc S₂) : Compatible Acc S₁ :=
  let ⟨y, hy⟩ := h; ⟨y, fun m hm => hy m (hsub hm)⟩

theorem IsObstruction.mono {M : Type u} {Y : Type v} {Acc : M → Y → Prop}
    {S₁ S₂ : Set M} (hsub : S₁ ⊆ S₂) (h : IsObstruction Acc S₁) : IsObstruction Acc S₂ :=
  fun hc => h (hc.anti hsub)

theorem Compatible.mono_acc {M : Type u} {Y : Type v} {Acc₁ Acc₂ : M → Y → Prop}
    (hle : ∀ m y, Acc₁ m y → Acc₂ m y) {S : Set M} (h : Compatible Acc₁ S) : Compatible Acc₂ S :=
  let ⟨y, hy⟩ := h; ⟨y, fun m hm => hle m y (hy m hm)⟩

theorem IsObstruction.anti_acc {M : Type u} {Y : Type v} {Acc₁ Acc₂ : M → Y → Prop}
    (hle : ∀ m y, Acc₁ m y → Acc₂ m y) {S : Set M} (h : IsObstruction Acc₂ S) :
    IsObstruction Acc₁ S :=
  fun hc => h (hc.mono_acc hle)

-- Constructive implication: equal obstruction families always yield equal minimal hypergraphs.
theorem minObs_eq_of_obs_eq {M : Type u} {Y : Type v} {Acc₁ Acc₂ : M → Y → Prop}
    (h : Obs Acc₁ = Obs Acc₂) : MinObs Acc₁ = MinObs Acc₂ := by
  have hiff : ∀ S : Set M, IsObstruction Acc₁ S ↔ IsObstruction Acc₂ S :=
    fun S => by change S ∈ Obs Acc₁ ↔ S ∈ Obs Acc₂; rw [h]
  ext S
  simp only [MinObs, Set.mem_setOf_eq, IsMinObstruction]
  constructor
  · rintro ⟨hobs, hmin⟩
    refine ⟨(hiff S).mp hobs, fun T hT => ?_⟩
    by_contra hobs2
    exact ((hiff T).mpr hobs2) (hmin T hT)
  · rintro ⟨hobs, hmin⟩
    refine ⟨(hiff S).mpr hobs, fun T hT => ?_⟩
    by_contra hobs1
    exact ((hiff T).mp hobs1) (hmin T hT)

-- Exact equivalence between `MinObs` equality and `Obs` equality under well-foundedness.
theorem minObs_eq_iff_obs_eq_of_wellFounded {M : Type u} {Y : Type v} {Acc₁ Acc₂ : M → Y → Prop}
    (hwf₁ : WellFoundedObstructions Acc₁) (hwf₂ : WellFoundedObstructions Acc₂) :
    MinObs Acc₁ = MinObs Acc₂ ↔ Obs Acc₁ = Obs Acc₂ := by
  refine ⟨fun h => ?_, minObs_eq_of_obs_eq⟩
  ext S
  constructor
  · intro hS
    rcases hwf₁ S hS with ⟨K, hKS, hKmin⟩
    have hKmin2 : IsMinObstruction Acc₂ K := by
      change K ∈ MinObs Acc₂
      rw [← h]
      exact hKmin
    exact hKmin2.1.mono hKS
  · intro hS
    rcases hwf₂ S hS with ⟨K, hKS, hKmin⟩
    have hKmin1 : IsMinObstruction Acc₁ K := by
      change K ∈ MinObs Acc₁
      rw [h]
      exact hKmin
    exact hKmin1.1.mono hKS

-- Shrinking any finite obstruction to an inclusion-minimal obstruction.
theorem exists_minObstruction_of_finite {M : Type u} {Y : Type v} {Acc : M → Y → Prop}
    {F : Set M} (hfin : F.Finite) (hobs : IsObstruction Acc F) :
    ∃ K : Set M, K ⊆ F ∧ IsMinObstruction Acc K := by
  classical
  have hmain : ∀ n : ℕ, ∀ G : Finset M, G.card = n → IsObstruction Acc (G : Set M) →
      ∃ K : Set M, K ⊆ (G : Set M) ∧ IsMinObstruction Acc K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hcard hG
      by_cases hred : ∃ T : Set M, T ⊂ (G : Set M) ∧ IsObstruction Acc T
      · rcases hred with ⟨T, hTssub, hTobs⟩
        have hTfin : T.Finite := G.finite_toSet.subset hTssub.1
        let G' : Finset M := hTfin.toFinset
        have hG'coe : (G' : Set M) = T := hTfin.coe_toFinset
        have hG'ssub : G' ⊂ G := Finset.coe_ssubset.mp (hG'coe.symm ▸ hTssub)
        rcases ih G'.card (hcard ▸ Finset.card_lt_card hG'ssub) G' rfl (hG'coe.symm ▸ hTobs) with
          ⟨K, hKG', hKmin⟩
        exact ⟨K, hKG'.trans (hG'coe.symm ▸ hTssub.1), hKmin⟩
      · refine ⟨(G : Set M), subset_rfl, hG, fun T hTssub => ?_⟩
        by_contra hTobs
        exact hred ⟨T, hTssub, hTobs⟩
  rcases hmain hfin.toFinset.card hfin.toFinset rfl (by rwa [hfin.coe_toFinset]) with
    ⟨K, hKF, hKmin⟩
  rw [hfin.coe_toFinset] at hKF
  exact ⟨K, hKF, hKmin⟩

theorem wellFoundedObstructions_of_finite_modes {M : Type u} {Y : Type v} [Finite M]
    (Acc : M → Y → Prop) : WellFoundedObstructions Acc :=
  fun S hS => exists_minObstruction_of_finite (Set.toFinite S) hS

theorem wellFoundedObstructions_of_finite_answers {M : Type u} {Y : Type v} [Finite Y]
    (Acc : M → Y → Prop) : WellFoundedObstructions Acc := by
  intro S hS
  have hpick : ∀ y : Y, ∃ m ∈ S, ¬ Acc m y := by
    intro y
    have hnot : ¬ ∀ m ∈ S, Acc m y := fun hy => hS ⟨y, hy⟩
    rcases Classical.not_forall.mp hnot with ⟨m, hm⟩
    exact ⟨m, Classical.not_imp.mp hm⟩
  let pick : Y → M := fun y => Classical.choose (hpick y)
  let F : Set M := Set.range pick
  have hFsub : F ⊆ S := by
    rintro _ ⟨y, rfl⟩
    exact (Classical.choose_spec (hpick y)).1
  have hFobs : IsObstruction Acc F := by
    rintro ⟨y, hy⟩
    exact (Classical.choose_spec (hpick y)).2 (hy (pick y) ⟨y, rfl⟩)
  rcases exists_minObstruction_of_finite (Set.finite_range pick) hFobs with ⟨K, hKF, hKmin⟩
  exact ⟨K, hKF.trans hFsub, hKmin⟩

-- Answer-dominance characterization of obstruction containment (holds on arbitrary M, Y).
theorem obs_subset_iff_answer_dominance {M : Type u} {Y : Type v}
    (Acc₁ Acc₂ : M → Y → Prop) :
    Obs Acc₂ ⊆ Obs Acc₁ ↔ ∀ y : Y, ∃ y' : Y, ∀ m : M, Acc₁ m y → Acc₂ m y' := by
  constructor
  · intro hsub y
    let S : Set M := { m : M | Acc₁ m y }
    have hcomp1 : Compatible Acc₁ S := ⟨y, fun _ hm => hm⟩
    have hcomp2 : Compatible Acc₂ S := by
      by_contra hobs2
      exact hsub hobs2 hcomp1
    exact hcomp2
  · intro hdom S hobs2 hcomp1
    rcases hcomp1 with ⟨y, hy⟩
    rcases hdom y with ⟨y', hy'⟩
    exact hobs2 ⟨y', fun m hm => hy' m (hy m hm)⟩

theorem obs_subset_iff_minObs_survive {M : Type u} {Y : Type v}
    {Acc₁ Acc₂ : M → Y → Prop} (hwf₂ : WellFoundedObstructions Acc₂) :
    Obs Acc₂ ⊆ Obs Acc₁ ↔ ∀ K ∈ MinObs Acc₂, IsObstruction Acc₁ K := by
  constructor
  · intro hsub K hK
    exact hsub hK.1
  · intro hmin S hS
    rcases hwf₂ S hS with ⟨K, hKS, hKmin⟩
    exact (hmin K hKmin).mono hKS

/-!
## 2. Threshold Acceptance Systems and Exact Perturbation Stability Conditions
-/

section OrderedGroupThreshold

variable {K : Type w} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

def AccGe {M : Type u} {Y : Type v} (s : M → Y → K) (τ : K) (m : M) (y : Y) : Prop :=
  τ ≤ s m y

def AccGt {M : Type u} {Y : Type v} (s : M → Y → K) (τ : K) (m : M) (y : Y) : Prop :=
  τ < s m y

def PerturbLe {M : Type u} {Y : Type v} (s : M → Y → K) (ε : K) (s' : M → Y → K) : Prop :=
  ∀ m y, |s' m y - s m y| ≤ ε

def PerturbLt {M : Type u} {Y : Type v} (s : M → Y → K) (ε : K) (s' : M → Y → K) : Prop :=
  ∀ m y, |s' m y - s m y| < ε

def IsClosedStableGe {M : Type u} {Y : Type v} (s : M → Y → K) (τ ε : K) : Prop :=
  ∀ s' : M → Y → K, PerturbLe s ε s' → Obs (AccGe s' τ) = Obs (AccGe s τ)

def IsOpenStableGe {M : Type u} {Y : Type v} (s : M → Y → K) (τ ε : K) : Prop :=
  ∀ s' : M → Y → K, PerturbLt s ε s' → Obs (AccGe s' τ) = Obs (AccGe s τ)

def IsClosedStableGt {M : Type u} {Y : Type v} (s : M → Y → K) (τ ε : K) : Prop :=
  ∀ s' : M → Y → K, PerturbLe s ε s' → Obs (AccGt s' τ) = Obs (AccGt s τ)

def IsOpenStableGt {M : Type u} {Y : Type v} (s : M → Y → K) (τ ε : K) : Prop :=
  ∀ s' : M → Y → K, PerturbLt s ε s' → Obs (AccGt s' τ) = Obs (AccGt s τ)

-- Basic monotonicity and zero-radius facts.
theorem perturbLe_refl {M : Type u} {Y : Type v} (s : M → Y → K) {ε : K} (hε : 0 ≤ ε) :
    PerturbLe s ε s :=
  fun m y => by simpa using hε

theorem perturbLe_sub_const {M : Type u} {Y : Type v} (s : M → Y → K) {ε : K} (hε : 0 ≤ ε) :
    PerturbLe s ε (fun m y => s m y - ε) := by
  intro m y
  have h : s m y - ε - s m y = -ε := by abel
  rw [h, abs_neg, abs_of_nonneg hε]

theorem perturbLe_add_const {M : Type u} {Y : Type v} (s : M → Y → K) {ε : K} (hε : 0 ≤ ε) :
    PerturbLe s ε (fun m y => s m y + ε) := by
  intro m y
  have h : s m y + ε - s m y = ε := by abel
  rw [h, abs_of_nonneg hε]

theorem perturbLe_mono {M : Type u} {Y : Type v} {s s' : M → Y → K} {ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : PerturbLe s ε₁ s') : PerturbLe s ε₂ s' :=
  fun m y => le_trans (h m y) hle

theorem perturbLt_mono {M : Type u} {Y : Type v} {s s' : M → Y → K} {ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : PerturbLt s ε₁ s') : PerturbLt s ε₂ s' :=
  fun m y => lt_of_lt_of_le (h m y) hle

theorem perturbLe_of_perturbLt {M : Type u} {Y : Type v} {s s' : M → Y → K} {ε : K}
    (h : PerturbLt s ε s') : PerturbLe s ε s' :=
  fun m y => le_of_lt (h m y)

theorem perturbLt_of_perturbLe_lt {M : Type u} {Y : Type v} {s s' : M → Y → K} {ε₁ ε₂ : K}
    (hlt : ε₁ < ε₂) (h : PerturbLe s ε₁ s') : PerturbLt s ε₂ s' :=
  fun m y => lt_of_le_of_lt (h m y) hlt

theorem isClosedStableGe_zero {M : Type u} {Y : Type v} (s : M → Y → K) (τ : K) :
    IsClosedStableGe s τ 0 := by
  intro s' h
  have hEq : s' = s := by
    funext m y
    have h0 : |s' m y - s m y| = 0 := le_antisymm (h m y) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [hEq]

theorem isClosedStableGt_zero {M : Type u} {Y : Type v} (s : M → Y → K) (τ : K) :
    IsClosedStableGt s τ 0 := by
  intro s' h
  have hEq : s' = s := by
    funext m y
    have h0 : |s' m y - s m y| = 0 := le_antisymm (h m y) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [hEq]

theorem isClosedStableGe_anti {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : IsClosedStableGe s τ ε₂) : IsClosedStableGe s τ ε₁ :=
  fun s' hp => h s' (perturbLe_mono hle hp)

theorem isOpenStableGe_anti {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : IsOpenStableGe s τ ε₂) : IsOpenStableGe s τ ε₁ :=
  fun s' hp => h s' (perturbLt_mono hle hp)

theorem isOpenStableGe_of_closed {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε : K}
    (h : IsClosedStableGe s τ ε) : IsOpenStableGe s τ ε :=
  fun s' hp => h s' (perturbLe_of_perturbLt hp)

theorem isClosedStableGe_of_open_lt {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hlt : ε₁ < ε₂) (h : IsOpenStableGe s τ ε₂) : IsClosedStableGe s τ ε₁ :=
  fun s' hp => h s' (perturbLt_of_perturbLe_lt hlt hp)

theorem isClosedStableGt_anti {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : IsClosedStableGt s τ ε₂) : IsClosedStableGt s τ ε₁ :=
  fun s' hp => h s' (perturbLe_mono hle hp)

theorem isOpenStableGt_anti {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hle : ε₁ ≤ ε₂) (h : IsOpenStableGt s τ ε₂) : IsOpenStableGt s τ ε₁ :=
  fun s' hp => h s' (perturbLt_mono hle hp)

theorem isOpenStableGt_of_closed {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε : K}
    (h : IsClosedStableGt s τ ε) : IsOpenStableGt s τ ε :=
  fun s' hp => h s' (perturbLe_of_perturbLt hp)

theorem isClosedStableGt_of_open_lt {M : Type u} {Y : Type v} {s : M → Y → K} {τ ε₁ ε₂ : K}
    (hlt : ε₁ < ε₂) (h : IsOpenStableGt s τ ε₂) : IsClosedStableGt s τ ε₁ :=
  fun s' hp => h s' (perturbLt_of_perturbLe_lt hlt hp)

-- Exact necessary and sufficient condition: Closed threshold `AccGe` + Closed ball `PerturbLe`.
theorem isClosedStableGe_iff_sandwich {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 ≤ ε) :
    IsClosedStableGe s τ ε ↔
      Obs (AccGe (fun m y => s m y - ε) τ) = Obs (AccGe (fun m y => s m y + ε) τ) := by
  let sMin : M → Y → K := fun m y => s m y - ε
  let sMax : M → Y → K := fun m y => s m y + ε
  constructor
  · intro h
    have h1 := h sMin (perturbLe_sub_const s hε)
    have h2 := h sMax (perturbLe_add_const s hε)
    exact h1.trans h2.symm
  · intro heq s' hp
    have hle_low : ∀ m y, AccGe sMin τ m y → AccGe s' τ m y := by
      intro m y hmy
      have habs := (abs_le.mp (hp m y)).1
      exact le_trans hmy (by exact sub_le_iff_le_add'.mp habs |> fun h => by
        have h1 : s m y - ε ≤ s' m y := by
          have := add_le_add_right habs (s m y)
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
        exact h1)
    have hle_high : ∀ m y, AccGe s' τ m y → AccGe sMax τ m y := by
      intro m y hmy
      have habs := (abs_le.mp (hp m y)).2
      have h1 : s' m y ≤ s m y + ε := by
        have := add_le_add_right habs (s m y)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact le_trans hmy h1
    have hle_s_low : ∀ m y, AccGe sMin τ m y → AccGe s τ m y := by
      intro m y hmy
      have h1 : s m y - ε ≤ s m y := sub_le_self _ hε
      exact le_trans hmy h1
    have hle_s_high : ∀ m y, AccGe s τ m y → AccGe sMax τ m y := by
      intro m y hmy
      have h1 : s m y ≤ s m y + ε := le_add_of_nonneg_right hε
      exact le_trans hmy h1
    have hs'_sub : Obs (AccGe s' τ) ⊆ Obs (AccGe sMin τ) := fun S hS => hS.anti_acc hle_low
    have hMax_sub_s' : Obs (AccGe sMax τ) ⊆ Obs (AccGe s' τ) := fun S hS => hS.anti_acc hle_high
    have hs_sub : Obs (AccGe s τ) ⊆ Obs (AccGe sMin τ) := fun S hS => hS.anti_acc hle_s_low
    have hMax_sub_s : Obs (AccGe sMax τ) ⊆ Obs (AccGe s τ) := fun S hS => hS.anti_acc hle_s_high
    have hs'_eq : Obs (AccGe s' τ) = Obs (AccGe sMax τ) :=
      Set.Subset.antisymm (heq ▸ hs'_sub) hMax_sub_s'
    have hs_eq : Obs (AccGe s τ) = Obs (AccGe sMax τ) :=
      Set.Subset.antisymm (heq ▸ hs_sub) hMax_sub_s
    exact hs'_eq.trans hs_eq.symm

-- Master exact characterization: Closed threshold `AccGe` + Closed ball `PerturbLe`.
theorem isClosedStableGe_iff_dominance {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 ≤ ε) :
    IsClosedStableGe s τ ε ↔
      ∀ y : Y, ∃ y' : Y, ∀ m : M, τ - ε ≤ s m y → τ + ε ≤ s m y' := by
  rw [isClosedStableGe_iff_sandwich s τ hε]
  let sMin : M → Y → K := fun m y => s m y - ε
  let sMax : M → Y → K := fun m y => s m y + ε
  have hsub_triv : Obs (AccGe sMax τ) ⊆ Obs (AccGe sMin τ) := by
    intro S hS
    refine hS.anti_acc (fun m y hmy => le_trans hmy ?_)
    exact le_trans (sub_le_self _ hε) (le_add_of_nonneg_right hε)
  have hiff : Obs (AccGe sMin τ) = Obs (AccGe sMax τ) ↔
      Obs (AccGe sMin τ) ⊆ Obs (AccGe sMax τ) :=
    ⟨fun h => h.subset, fun h => Set.Subset.antisymm h hsub_triv⟩
  rw [hiff, obs_subset_iff_answer_dominance]
  constructor
  · intro h y
    rcases h y with ⟨y', hy'⟩
    refine ⟨y', fun m hm => ?_⟩
    have h1 : τ ≤ s m y + ε := by
      have := add_le_add_right hm ε
      simpa [sub_eq_add_neg, add_assoc] using this
    have h2 : τ ≤ s m y' - ε := hy' m h1
    have := add_le_add_right h2 ε
    simpa [sub_eq_add_neg, add_assoc] using this
  · intro h y
    rcases h y with ⟨y', hy'⟩
    refine ⟨y', fun m hm => ?_⟩
    have h1 : τ - ε ≤ s m y := by
      have := add_le_add_right hm (-ε)
      simpa [sub_eq_add_neg, add_assoc] using this
    have h2 : τ + ε ≤ s m y' := hy' m h1
    have := add_le_add_right h2 (-ε)
    simpa [sub_eq_add_neg, add_assoc] using this

-- Exact split into downward compatibility margin and upward minimal-obstruction survival.
theorem isClosedStableGe_iff_compat_and_minObs {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 ≤ ε)
    (hwf : WellFoundedObstructions (AccGe s τ)) :
    IsClosedStableGe s τ ε ↔
      (∀ y : Y, ∃ y' : Y, ∀ m : M, τ ≤ s m y → τ + ε ≤ s m y') ∧
      (∀ Kset ∈ MinObs (AccGe s τ), ∀ y : Y, ∃ m ∈ Kset, s m y < τ - ε) := by
  rw [isClosedStableGe_iff_dominance s τ hε]
  constructor
  · intro h
    refine ⟨fun y => ?_, fun Kset hK y => ?_⟩
    · rcases h y with ⟨y', hy'⟩
      exact ⟨y', fun m hm => hy' m (le_trans (sub_le_self τ hε) hm)⟩
    · by_contra hnone
      have hall : ∀ m ∈ Kset, τ - ε ≤ s m y := fun m hm =>
        not_lt.mp (fun hlt => hnone ⟨m, hm, hlt⟩)
      rcases h y with ⟨y', hy'⟩
      refine hK.1 ⟨y', fun m hm => le_trans (le_add_of_nonneg_right hε) (hy' m (hall m hm))⟩
  · rintro ⟨hcompat, hobs⟩ y
    have hS : Compatible (AccGe s τ) { m : M | τ - ε ≤ s m y } := by
      by_contra hobsS
      rcases hwf _ hobsS with ⟨Kset, hKS, hKmin⟩
      rcases hobs Kset hKmin y with ⟨m, hmK, hlt⟩
      exact not_lt_of_ge (hKS hmK) hlt
    rcases hS with ⟨y₁, hy₁⟩
    rcases hcompat y₁ with ⟨y', hy'⟩
    exact ⟨y', fun m hm => hy' m (hy₁ m hm)⟩

-- Exact necessary and sufficient condition: Strict threshold `AccGt` + Closed ball `PerturbLe`.
theorem isClosedStableGt_iff_dominance {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 ≤ ε) :
    IsClosedStableGt s τ ε ↔
      ∀ y : Y, ∃ y' : Y, ∀ m : M, τ - ε < s m y → τ + ε < s m y' := by
  let sMin : M → Y → K := fun m y => s m y - ε
  let sMax : M → Y → K := fun m y => s m y + ε
  have hsub_triv : Obs (AccGt sMax τ) ⊆ Obs (AccGt sMin τ) := by
    intro S hS
    refine hS.anti_acc (fun m y hmy => lt_of_lt_of_le hmy ?_)
    exact le_trans (sub_le_self _ hε) (le_add_of_nonneg_right hε)
  constructor
  · intro h
    have h1 := h sMin (perturbLe_sub_const s hε)
    have h2 := h sMax (perturbLe_add_const s hε)
    have heq : Obs (AccGt sMin τ) = Obs (AccGt sMax τ) := h1.trans h2.symm
    have hdom := (obs_subset_iff_answer_dominance (AccGt sMax τ) (AccGt sMin τ)).mp heq.subset
    intro y
    rcases hdom y with ⟨y', hy'⟩
    refine ⟨y', fun m hm => ?_⟩
    have h1' : τ < s m y + ε := by
      have := add_lt_add_right hm ε
      simpa [sub_eq_add_neg, add_assoc] using this
    have h2' : τ < s m y' - ε := hy' m h1'
    have := add_lt_add_right h2' ε
    simpa [sub_eq_add_neg, add_assoc] using this
  · intro h s' hp
    have hdom : Obs (AccGt sMin τ) ⊆ Obs (AccGt sMax τ) := by
      rw [obs_subset_iff_answer_dominance]
      intro y
      rcases h y with ⟨y', hy'⟩
      refine ⟨y', fun m hm => ?_⟩
      have h1' : τ - ε < s m y := by
        have := add_lt_add_right hm (-ε)
        simpa [sub_eq_add_neg, add_assoc] using this
      have h2' : τ + ε < s m y' := hy' m h1'
      have := add_lt_add_right h2' (-ε)
      simpa [sub_eq_add_neg, add_assoc] using this
    have heq : Obs (AccGt sMin τ) = Obs (AccGt sMax τ) := Set.Subset.antisymm hdom hsub_triv
    have hle_low : ∀ m y, AccGt sMin τ m y → AccGt s' τ m y := fun m y hmy => by
      have habs := (abs_le.mp (hp m y)).1
      have h1 : s m y - ε ≤ s' m y := by
        have := add_le_add_right habs (s m y)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact lt_of_lt_of_le hmy h1
    have hle_high : ∀ m y, AccGt s' τ m y → AccGt sMax τ m y := fun m y hmy => by
      have habs := (abs_le.mp (hp m y)).2
      have h1 : s' m y ≤ s m y + ε := by
        have := add_le_add_right habs (s m y)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact lt_of_lt_of_le hmy h1
    have hle_s_low : ∀ m y, AccGt sMin τ m y → AccGt s τ m y :=
      fun m y hmy => lt_of_lt_of_le hmy (sub_le_self _ hε)
    have hle_s_high : ∀ m y, AccGt s τ m y → AccGt sMax τ m y :=
      fun m y hmy => lt_of_lt_of_le hmy (le_add_of_nonneg_right hε)
    have hs'_eq : Obs (AccGt s' τ) = Obs (AccGt sMax τ) :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_low)
        (fun S hS => hS.anti_acc hle_high)
    have hs_eq : Obs (AccGt s τ) = Obs (AccGt sMax τ) :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_s_low)
        (fun S hS => hS.anti_acc hle_s_high)
    exact hs'_eq.trans hs_eq.symm

-- Minimal obstruction hypergraph invariance Equivalence (finite M or finite Y).
theorem minObs_closedStableGe_iff_isClosedStableGe {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K)
    (hwf : ∀ s' : M → Y → K, WellFoundedObstructions (AccGe s' τ)) (ε : K) :
    (∀ s' : M → Y → K, PerturbLe s ε s' → MinObs (AccGe s' τ) = MinObs (AccGe s τ)) ↔
      IsClosedStableGe s τ ε :=
  ⟨fun h s' hp => (minObs_eq_iff_obs_eq_of_wellFounded (hwf s') (hwf s)).mp (h s' hp),
   fun h s' hp => minObs_eq_of_obs_eq (h s' hp)⟩

theorem minObs_openStableGe_iff_isOpenStableGe {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K)
    (hwf : ∀ s' : M → Y → K, WellFoundedObstructions (AccGe s' τ)) (ε : K) :
    (∀ s' : M → Y → K, PerturbLt s ε s' → MinObs (AccGe s' τ) = MinObs (AccGe s τ)) ↔
      IsOpenStableGe s τ ε :=
  ⟨fun h s' hp => (minObs_eq_iff_obs_eq_of_wellFounded (hwf s') (hwf s)).mp (h s' hp),
   fun h s' hp => minObs_eq_of_obs_eq (h s' hp)⟩

-- Key algebraic gap equivalence.
theorem imp_iff_le_max_gap (a b τ ε : K) :
    (τ - ε < a → τ + ε ≤ b) ↔ ε ≤ max (τ - a) (b - τ) := by
  rw [le_max_iff]
  constructor
  · intro h
    by_cases hlt : τ - ε < a
    · right
      have h1 := add_le_add_right (h hlt) (-τ)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h1
    · left
      have hle : a ≤ τ - ε := not_lt.mp hlt
      have h1 := add_le_add_right hle (ε - a)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h1
  · rintro (h1 | h2) hlt
    · exfalso
      have hle : a ≤ τ - ε := by
        have := add_le_add_right h1 (a - ε)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact not_lt_of_ge hle hlt
    · have := add_le_add_right h2 τ
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

end OrderedGroupThreshold

/-!
## 3. Open-Ball Threshold Boundary Characterization (Over Ordered Fields)
-/

section OrderedFieldOpenBall

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- Exact necessary and sufficient condition: Closed threshold `AccGe` + Open ball `PerturbLt`.
theorem isOpenStableGe_iff_dominance {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 < ε) :
    IsOpenStableGe s τ ε ↔
      ∀ y : Y, ∃ y' : Y, ∀ m : M, τ - ε < s m y → τ + ε ≤ s m y' := by
  let AccLow : M → Y → Prop := fun m y => τ + ε ≤ s m y
  let AccHigh : M → Y → Prop := fun m y => τ - ε < s m y
  have hsub_triv : Obs AccHigh ⊆ Obs AccLow :=
    fun S hS => hS.anti_acc (fun m y hmy => by linarith)
  constructor
  · intro h
    let sDown : M → Y → K := fun m y =>
      if τ ≤ s m y ∧ s m y < τ + ε then s m y - ((s m y - τ) + ε) / 2 else s m y
    let sUp : M → Y → K := fun m y =>
      if τ - ε < s m y ∧ s m y < τ then τ else s m y
    have hpDown : PerturbLt s ε sDown := by
      intro m y
      dsimp only [sDown]
      split_ifs with hc
      · rw [abs_lt]
        constructor <;> linarith
      · simp [hε]
    have hpUp : PerturbLt s ε sUp := by
      intro m y
      dsimp only [sUp]
      split_ifs with hc
      · rw [abs_lt]
        constructor <;> linarith
      · simp [hε]
    have hAccDown : AccGe sDown τ = AccLow := by
      funext m y
      apply propext
      dsimp only [AccGe, AccLow, sDown]
      split_ifs with hc
      · constructor <;> intro h1 <;> linarith
      · constructor
        · intro h1
          by_contra hlt
          exact hc ⟨h1, not_le.mp hlt⟩
        · intro h1; linarith
    have hAccUp : AccGe sUp τ = AccHigh := by
      funext m y
      apply propext
      dsimp only [AccGe, AccHigh, sUp]
      split_ifs with hc
      · exact ⟨fun _ => hc.1, fun _ => le_rfl⟩
      · constructor
        · intro h1; linarith
        · intro h1
          by_contra hlt
          exact hc ⟨h1, not_le.mp hlt⟩
    have h1 := h sDown hpDown
    have h2 := h sUp hpUp
    rw [hAccDown] at h1
    rw [hAccUp] at h2
    have heq : Obs AccLow = Obs AccHigh := h1.trans h2.symm
    exact (obs_subset_iff_answer_dominance AccHigh AccLow).mp heq.subset
  · intro h s' hp
    have hdom : Obs AccLow ⊆ Obs AccHigh := (obs_subset_iff_answer_dominance AccHigh AccLow).mpr h
    have heq : Obs AccLow = Obs AccHigh := Set.Subset.antisymm hdom hsub_triv
    have hle_low : ∀ m y, AccLow m y → AccGe s' τ m y := fun m y hmy => by
      have habs := (abs_lt.mp (hp m y)).1
      dsimp only [AccGe]
      linarith
    have hle_high : ∀ m y, AccGe s' τ m y → AccHigh m y := fun m y hmy => by
      have habs := (abs_lt.mp (hp m y)).2
      dsimp only [AccHigh]
      linarith
    have hle_s_low : ∀ m y, AccLow m y → AccGe s τ m y := fun m y hmy => by
      dsimp only [AccGe]; linarith
    have hle_s_high : ∀ m y, AccGe s τ m y → AccHigh m y := fun m y hmy => by
      dsimp only [AccHigh]; linarith
    have hs'_eq : Obs (AccGe s' τ) = Obs AccHigh :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_low)
        (fun S hS => hS.anti_acc hle_high)
    have hs_eq : Obs (AccGe s τ) = Obs AccHigh :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_s_low)
        (fun S hS => hS.anti_acc hle_s_high)
    exact hs'_eq.trans hs_eq.symm

-- Exact necessary and sufficient condition: Strict threshold `AccGt` + Open ball `PerturbLt`.
theorem isOpenStableGt_iff_dominance {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 < ε) :
    IsOpenStableGt s τ ε ↔
      ∀ y : Y, ∃ y' : Y, ∀ m : M, τ - ε < s m y → τ + ε ≤ s m y' := by
  let AccLow : M → Y → Prop := fun m y => τ + ε ≤ s m y
  let AccHigh : M → Y → Prop := fun m y => τ - ε < s m y
  have hsub_triv : Obs AccHigh ⊆ Obs AccLow :=
    fun S hS => hS.anti_acc (fun m y hmy => by linarith)
  constructor
  · intro h
    let sDown : M → Y → K := fun m y =>
      if τ < s m y ∧ s m y < τ + ε then τ else s m y
    let sUp : M → Y → K := fun m y =>
      if τ - ε < s m y ∧ s m y ≤ τ then s m y + ((τ - s m y) + ε) / 2 else s m y
    have hpDown : PerturbLt s ε sDown := by
      intro m y
      dsimp only [sDown]
      split_ifs with hc
      · rw [abs_lt]
        constructor <;> linarith
      · simp [hε]
    have hpUp : PerturbLt s ε sUp := by
      intro m y
      dsimp only [sUp]
      split_ifs with hc
      · rw [abs_lt]
        constructor <;> linarith
      · simp [hε]
    have hAccDown : AccGt sDown τ = AccLow := by
      funext m y
      apply propext
      dsimp only [AccGt, AccLow, sDown]
      split_ifs with hc
      · constructor <;> intro h1 <;> linarith
      · constructor
        · intro h1
          by_contra hlt
          exact hc ⟨h1, not_le.mp hlt⟩
        · intro h1; linarith
    have hAccUp : AccGt sUp τ = AccHigh := by
      funext m y
      apply propext
      dsimp only [AccGt, AccHigh, sUp]
      split_ifs with hc
      · constructor <;> intro h1 <;> linarith
      · constructor
        · intro h1; linarith
        · intro h1
          by_contra hle
          exact hc ⟨h1, not_lt.mp hle⟩
    have h1 := h sDown hpDown
    have h2 := h sUp hpUp
    rw [hAccDown] at h1
    rw [hAccUp] at h2
    have heq : Obs AccLow = Obs AccHigh := h1.trans h2.symm
    exact (obs_subset_iff_answer_dominance AccHigh AccLow).mp heq.subset
  · intro h s' hp
    have hdom : Obs AccLow ⊆ Obs AccHigh := (obs_subset_iff_answer_dominance AccHigh AccLow).mpr h
    have heq : Obs AccLow = Obs AccHigh := Set.Subset.antisymm hdom hsub_triv
    have hle_low : ∀ m y, AccLow m y → AccGt s' τ m y := fun m y hmy => by
      have habs := (abs_lt.mp (hp m y)).1
      dsimp only [AccGt]
      linarith
    have hle_high : ∀ m y, AccGt s' τ m y → AccHigh m y := fun m y hmy => by
      have habs := (abs_lt.mp (hp m y)).2
      dsimp only [AccHigh]
      linarith
    have hle_s_low : ∀ m y, AccLow m y → AccGt s τ m y := fun m y hmy => by
      dsimp only [AccGt]; linarith
    have hle_s_high : ∀ m y, AccGt s τ m y → AccHigh m y := fun m y hmy => by
      dsimp only [AccHigh]; linarith
    have hs'_eq : Obs (AccGt s' τ) = Obs AccHigh :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_low)
        (fun S hS => hS.anti_acc hle_high)
    have hs_eq : Obs (AccGt s τ) = Obs AccHigh :=
      Set.Subset.antisymm (heq ▸ fun S hS => hS.anti_acc hle_s_low)
        (fun S hS => hS.anti_acc hle_s_high)
    exact hs'_eq.trans hs_eq.symm

-- Theorem: On open balls (`0 < ε`), closed-threshold and strict-threshold stability coincide.
theorem isOpenStableGe_iff_isOpenStableGt {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 < ε) :
    IsOpenStableGe s τ ε ↔ IsOpenStableGt s τ ε :=
  (isOpenStableGe_iff_dominance s τ hε).trans (isOpenStableGt_iff_dominance s τ hε).symm

theorem isOpenStableGe_iff_maxGap {M : Type u} {Y : Type v}
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 < ε) :
    IsOpenStableGe s τ ε ↔
      ∀ y : Y, ∃ y' : Y, ∀ m : M, ε ≤ max (τ - s m y) (s m y' - τ) := by
  rw [isOpenStableGe_iff_dominance s τ hε]
  simp only [imp_iff_le_max_gap]

-- Effective computable exact stability radius on finite `M, Y` (zero Classical.choice).
private theorem le_sup'_iff_linearOrder {α : Type*} {L : Type*} [LinearOrder L]
    (s : Finset α) (hs : s.Nonempty) (f : α → L) (a : L) :
    a ≤ s.sup' hs f ↔ ∃ x ∈ s, a ≤ f x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    simp
  | cons x t hx ht ih =>
    rw [Finset.sup'_cons, le_sup_iff, ih]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨x, Finset.mem_cons_self x t, h⟩
      · exact ⟨y, Finset.mem_cons.mpr (Or.inr hy), h⟩
    · rintro ⟨y, hy, h⟩
      rcases Finset.mem_cons.mp hy with rfl | hyt
      · exact Or.inl h
      · exact Or.inr ⟨y, hyt, h⟩

def computableRadius {M : Type u} {Y : Type v} [Fintype M] [Fintype Y]
    (s : M → Y → K) (τ : K) : WithTop K :=
  Finset.univ.inf (fun y : Y =>
    if hY : (Finset.univ : Finset Y).Nonempty then
      Finset.univ.sup' hY (fun y' : Y =>
        Finset.univ.inf (fun m : M => (max (τ - s m y) (s m y' - τ) : WithTop K)))
    else ⊤)

theorem isOpenStableGe_iff_le_computableRadius {M : Type u} {Y : Type v} [Fintype M] [Fintype Y]
    (s : M → Y → K) (τ : K) {ε : K} (hε : 0 < ε) :
    IsOpenStableGe s τ ε ↔ (ε : WithTop K) ≤ computableRadius s τ := by
  rw [isOpenStableGe_iff_maxGap s τ hε]
  unfold computableRadius
  rw [Finset.le_inf_iff]
  constructor
  · intro h y _
    have hY : (Finset.univ : Finset Y).Nonempty := ⟨y, Finset.mem_univ y⟩
    rw [dif_pos hY, le_sup'_iff_linearOrder]
    rcases h y with ⟨y', hy'⟩
    refine ⟨y', Finset.mem_univ y', ?_⟩
    rw [Finset.le_inf_iff]
    exact fun m _ => WithTop.coe_le_coe.mpr (hy' m)
  · intro h y
    have hY : (Finset.univ : Finset Y).Nonempty := ⟨y, Finset.mem_univ y⟩
    have hy := h y (Finset.mem_univ y)
    rw [dif_pos hY, le_sup'_iff_linearOrder] at hy
    rcases hy with ⟨y', _, hy'⟩
    rw [Finset.le_inf_iff] at hy'
    exact ⟨y', fun m => WithTop.coe_le_coe.mp (hy' m (Finset.mem_univ m))⟩

end OrderedFieldOpenBall

/-!
## 4. Real Stability Radius: Exact Minimax Formula, Hypergraph Split, and Boundary Behavior
-/

section RealStabilityRadius

noncomputable def stabilityRadius {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  sSup { r : ENNReal | ∃ ε : ℝ, 0 ≤ ε ∧ r = ENNReal.ofReal ε ∧ IsOpenStableGe s τ ε }

noncomputable def stabilityRadiusClosedGe {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  sSup { r : ENNReal | ∃ ε : ℝ, 0 ≤ ε ∧ r = ENNReal.ofReal ε ∧ IsClosedStableGe s τ ε }

noncomputable def stabilityRadiusOpenGt {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  sSup { r : ENNReal | ∃ ε : ℝ, 0 ≤ ε ∧ r = ENNReal.ofReal ε ∧ IsOpenStableGt s τ ε }

noncomputable def stabilityRadiusClosedGt {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  sSup { r : ENNReal | ∃ ε : ℝ, 0 ≤ ε ∧ r = ENNReal.ofReal ε ∧ IsClosedStableGt s τ ε }

noncomputable def minimaxMargin {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  ⨅ y : Y, ⨆ y' : Y, ⨅ m : M, ENNReal.ofReal (max (τ - s m y) (s m y' - τ))

noncomputable def pointwiseMargin {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  ⨅ y : Y, ⨅ m : M, ENNReal.ofReal |s m y - τ|

noncomputable def compatRadius {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  ⨅ y : Y, ⨆ y' : Y, ⨅ m : { m : M // τ ≤ s m y }, ENNReal.ofReal (s m.1 y' - τ)

noncomputable def obsRadius {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) : ENNReal :=
  ⨅ Kset : { Kset : Set M // IsMinObstruction (AccGe s τ) Kset },
    ⨅ y : Y, ⨆ m : { m : M // m ∈ Kset.1 }, ENNReal.ofReal (τ - s m.1 y)

private theorem ennreal_le_of_forall_ofReal_lt_le {a b : ENNReal}
    (h : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal ε < b → ENNReal.ofReal ε ≤ a) : b ≤ a := by
  by_contra hlt
  have hab : a < b := not_le.mp hlt
  have ha_ne : a ≠ ⊤ := ne_top_of_lt hab
  by_cases hb : b = ⊤
  · have hpos : 0 < a.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := a)]
    have hltb : ENNReal.ofReal (a.toReal + 1) < b := hb ▸ ENNReal.ofReal_lt_top
    have hle := h (a.toReal + 1) hpos hltb
    rw [← ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    linarith
  · have hto : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha_ne hb).mpr hab
    let mid : ℝ := (a.toReal + b.toReal) / 2
    have hpos : 0 < mid := by linarith [ENNReal.toReal_nonneg (a := a)]
    have hlt1 : a.toReal < mid := by linarith
    have hlt2 : mid < b.toReal := by linarith
    have hltb : ENNReal.ofReal mid < b := by
      rw [← ENNReal.ofReal_toReal hb, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      exact hlt2
    have hle := h mid hpos hltb
    rw [← ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    linarith

-- Principal Theorem 1: Exact closed-form minimax formula for the stability radius (arbitrary M, Y).
theorem stabilityRadius_eq_minimaxMargin {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) :
    stabilityRadius s τ = minimaxMargin s τ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro r ⟨ε, hε0, rfl, hopen⟩
    rcases lt_or_eq_of_le hε0 with hε | rfl
    · have hgap := (isOpenStableGe_iff_maxGap s τ hε).mp hopen
      refine le_iInf (fun y => ?_)
      rcases hgap y with ⟨y', hy'⟩
      refine le_trans ?_ (le_iSup (fun y'' : Y =>
        ⨅ m : M, ENNReal.ofReal (max (τ - s m y) (s m y'' - τ))) y')
      exact le_iInf (fun m => ENNReal.ofReal_le_ofReal (hy' m))
    · simp
  · refine ennreal_le_of_forall_ofReal_lt_le (fun ε hε hlt => ?_)
    have hopen : IsOpenStableGe s τ ε := by
      rw [isOpenStableGe_iff_maxGap s τ hε]
      intro y
      have hlt_y : ENNReal.ofReal ε <
          ⨆ y' : Y, ⨅ m : M, ENNReal.ofReal (max (τ - s m y) (s m y' - τ)) :=
        lt_of_lt_of_le hlt (iInf_le _ y)
      rcases lt_iSup_iff.mp hlt_y with ⟨y', hy'⟩
      refine ⟨y', fun m => ?_⟩
      have hle : ENNReal.ofReal ε ≤ ENNReal.ofReal (max (τ - s m y) (s m y' - τ)) :=
        le_of_lt (lt_of_lt_of_le hy' (iInf_le _ m))
      have hnonneg : 0 ≤ max (τ - s m y) (s m y' - τ) := by
        by_contra hneg
        have h0 : ENNReal.ofReal (max (τ - s m y) (s m y' - τ)) = 0 :=
          ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp hneg))
        rw [h0] at hle
        exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hε)
      exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle
    exact le_sSup ⟨ε, le_of_lt hε, rfl, hopen⟩

-- Principal Theorem 2: All four stability radii (open/closed ball × Ge/Gt threshold) are identical.
theorem all_four_stabilityRadii_eq {M : Type u} {Y : Type v} (s : M → Y → ℝ) (τ : ℝ) :
    stabilityRadiusClosedGe s τ = stabilityRadius s τ ∧
    stabilityRadiusOpenGt s τ = stabilityRadius s τ ∧
    stabilityRadiusClosedGt s τ = stabilityRadius s τ := by
  have h1 : stabilityRadiusClosedGe s τ = stabilityRadius s τ := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro r ⟨ε, hε, rfl, hcl⟩
      exact le_sSup ⟨ε, hε, rfl, isOpenStableGe_of_closed hcl⟩
    · refine ennreal_le_of_forall_ofReal_lt_le (fun ε hε hlt => ?_)
      rcases lt_sSup_iff.mp hlt with ⟨r, ⟨ε', _, rfl, hopen'⟩, hlt'⟩
      have hεlt : ε < ε' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hε)).mp hlt'
      exact le_sSup ⟨ε, le_of_lt hε, rfl, isClosedStableGe_of_open_lt hεlt hopen'⟩
  have h2 : stabilityRadiusOpenGt s τ = stabilityRadius s τ := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro r ⟨ε, hε, rfl, hopen⟩
      rcases lt_or_eq_of_le hε with hpos | rfl
      · exact le_sSup ⟨ε, hε, rfl, (isOpenStableGe_iff_isOpenStableGt s τ hpos).mpr hopen⟩
      · simp
    · refine sSup_le ?_
      rintro r ⟨ε, hε, rfl, hopen⟩
      rcases lt_or_eq_of_le hε with hpos | rfl
      · exact le_sSup ⟨ε, hε, rfl, (isOpenStableGe_iff_isOpenStableGt s τ hpos).mp hopen⟩
      · simp
  have h3 : stabilityRadiusClosedGt s τ = stabilityRadius s τ := by
    rw [← h2]
    apply le_antisymm
    · refine sSup_le ?_
      rintro r ⟨ε, hε, rfl, hcl⟩
      exact le_sSup ⟨ε, hε, rfl, isOpenStableGt_of_closed hcl⟩
    · refine ennreal_le_of_forall_ofReal_lt_le (fun ε hε hlt => ?_)
      rcases lt_sSup_iff.mp hlt with ⟨r, ⟨ε', _, rfl, hopen'⟩, hlt'⟩
      have hεlt : ε < ε' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hε)).mp hlt'
      exact le_sSup ⟨ε, le_of_lt hε, rfl, isClosedStableGt_of_open_lt hεlt hopen'⟩
  exact ⟨h1, h2, h3⟩

-- Sub-radius sufficiency and super-radius failure.
theorem stable_of_lt_stabilityRadius {M : Type u} {Y : Type v}
    {s : M → Y → ℝ} {τ ε : ℝ} (hε : 0 ≤ ε) (hlt : ENNReal.ofReal ε < stabilityRadius s τ) :
    IsClosedStableGe s τ ε ∧ IsOpenStableGe s τ ε ∧
    IsClosedStableGt s τ ε ∧ IsOpenStableGt s τ ε := by
  rcases lt_sSup_iff.mp hlt with ⟨r, ⟨ε', _, rfl, hopen'⟩, hlt'⟩
  have hεlt : ε < ε' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).mp hlt'
  have hε'pos : 0 < ε' := lt_of_le_of_lt hε hεlt
  have hopenGt' : IsOpenStableGt s τ ε' := (isOpenStableGe_iff_isOpenStableGt s τ hε'pos).mp hopen'
  have hclGe := isClosedStableGe_of_open_lt hεlt hopen'
  have hclGt := isClosedStableGt_of_open_lt hεlt hopenGt'
  exact ⟨hclGe, isOpenStableGe_of_closed hclGe, hclGt, isOpenStableGt_of_closed hclGt⟩

theorem not_stable_of_stabilityRadius_lt {M : Type u} {Y : Type v}
    {s : M → Y → ℝ} {τ ε : ℝ} (hε : 0 < ε) (hlt : stabilityRadius s τ < ENNReal.ofReal ε) :
    ¬ IsOpenStableGe s τ ε ∧ ¬ IsClosedStableGe s τ ε ∧
    ¬ IsOpenStableGt s τ ε ∧ ¬ IsClosedStableGt s τ ε := by
  have hnotOpenGe : ¬ IsOpenStableGe s τ ε := fun h =>
    not_lt_of_ge (le_sSup ⟨ε, le_of_lt hε, rfl, h⟩) hlt
  have hnotOpenGt : ¬ IsOpenStableGt s τ ε := fun h =>
    hnotOpenGe ((isOpenStableGe_iff_isOpenStableGt s τ hε).mpr h)
  exact ⟨hnotOpenGe, fun h => hnotOpenGe (isOpenStableGe_of_closed h),
    hnotOpenGt, fun h => hnotOpenGt (isOpenStableGt_of_closed h)⟩

-- Pointwise gap lower bound (sufficient, not necessary — strict inequality in Countermodel 1).
theorem pointwiseMargin_le_stabilityRadius {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) :
    pointwiseMargin s τ ≤ stabilityRadius s τ := by
  rw [stabilityRadius_eq_minimaxMargin]
  refine le_iInf (fun y => ?_)
  refine le_trans (iInf_le _ y) ?_
  refine le_trans ?_ (le_iSup (fun y' : Y =>
    ⨅ m : M, ENNReal.ofReal (max (τ - s m y) (s m y' - τ))) y)
  refine le_iInf (fun m => ?_)
  have hle := iInf_le (fun m' : M => ENNReal.ofReal |s m' y - τ|) m
  have habs : |s m y - τ| = max (τ - s m y) (s m y - τ) := by
    rw [abs_eq_max_neg, max_comm]
    congr 1
    ring
  rwa [habs] at hle

-- Principal Theorem 3: Hypergraph decomposition `stabilityRadius = min compatRadius obsRadius`.
theorem stabilityRadius_eq_min_compat_obs {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) (hwf : WellFoundedObstructions (AccGe s τ)) :
    stabilityRadius s τ = min (compatRadius s τ) (obsRadius s τ) := by
  rw [← (all_four_stabilityRadii_eq s τ).1]
  apply le_antisymm
  · refine sSup_le ?_
    rintro r ⟨ε, hε0, rfl, hcl⟩
    have hsplit := (isClosedStableGe_iff_compat_and_minObs s τ hε0 hwf).mp hcl
    refine le_min ?_ ?_
    · refine le_iInf (fun y => ?_)
      rcases hsplit.1 y with ⟨y', hy'⟩
      refine le_trans ?_ (le_iSup (fun y'' : Y =>
        ⨅ m : { m : M // τ ≤ s m y }, ENNReal.ofReal (s m.1 y'' - τ)) y')
      refine le_iInf (fun ⟨m, hm⟩ => ENNReal.ofReal_le_ofReal ?_)
      linarith [hy' m hm]
    · refine le_iInf (fun ⟨Kset, hK⟩ => le_iInf (fun y => ?_))
      rcases hsplit.2 Kset hK y with ⟨m, hmK, hlt⟩
      refine le_trans (ENNReal.ofReal_le_ofReal (by linarith : ε ≤ τ - s m y)) ?_
      exact le_iSup (fun m' : { m' : M // m' ∈ Kset } => ENNReal.ofReal (τ - s m'.1 y)) ⟨m, hmK⟩
  · refine ennreal_le_of_forall_ofReal_lt_le (fun ε hε hlt => ?_)
    have hlt_c : ENNReal.ofReal ε < compatRadius s τ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_o : ENNReal.ofReal ε < obsRadius s τ := lt_of_lt_of_le hlt (min_le_right _ _)
    have hcl : IsClosedStableGe s τ ε := by
      rw [isClosedStableGe_iff_compat_and_minObs s τ (le_of_lt hε) hwf]
      constructor
      · intro y
        have hy : ENNReal.ofReal ε <
            ⨆ y' : Y, ⨅ m : { m : M // τ ≤ s m y }, ENNReal.ofReal (s m.1 y' - τ) :=
          lt_of_lt_of_le hlt_c (iInf_le _ y)
        rcases lt_iSup_iff.mp hy with ⟨y', hy'⟩
        refine ⟨y', fun m hm => ?_⟩
        have hle : ENNReal.ofReal ε ≤ ENNReal.ofReal (s m y' - τ) :=
          le_of_lt (lt_of_lt_of_le hy' (iInf_le _ ⟨m, hm⟩))
        have hnn : 0 ≤ s m y' - τ := by
          by_contra hneg
          rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp hneg))] at hle
          exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hε)
        linarith [(ENNReal.ofReal_le_ofReal_iff hnn).mp hle]
      · intro Kset hK y
        have hKy : ENNReal.ofReal ε <
            ⨆ m : { m : M // m ∈ Kset }, ENNReal.ofReal (τ - s m.1 y) :=
          lt_of_lt_of_le hlt_o (le_trans (iInf_le _ ⟨Kset, hK⟩) (iInf_le _ y))
        rcases lt_iSup_iff.mp hKy with ⟨⟨m, hmK⟩, hm⟩
        have hnn : 0 < τ - s m y := by
          by_contra hle0
          rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle0)] at hm
          exact not_lt_of_ge (zero_le _) hm
        have hlt_r : ε < τ - s m y := (ENNReal.ofReal_lt_ofReal_iff hnn).mp hm
        exact ⟨m, hmK, by linarith⟩
    exact le_sSup ⟨ε, le_of_lt hε, rfl, hcl⟩

-- Principal Theorem 4: Boundary open-ball attainment for finite `Y` (even with infinite `M`).
theorem isOpenStableGe_at_radius_of_finite_answers {M : Type u} {Y : Type v} [Finite Y]
    (s : M → Y → ℝ) (τ : ℝ) {r : ℝ} (hr : 0 < r) (hEq : stabilityRadius s τ = ENNReal.ofReal r) :
    IsOpenStableGe s τ r ∧ IsOpenStableGt s τ r := by
  have hge : IsOpenStableGe s τ r := by
    rw [isOpenStableGe_iff_dominance s τ hr]
    intro y
    let δ : ℕ → ℝ := fun n => r * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by
      dsimp only [δ]
      positivity
    have hδ_lt : ∀ n : ℕ, δ n < r := fun n => by
      dsimp only [δ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    have hpick : ∀ n : ℕ, ∃ y' : Y, ∀ m : M, τ - δ n < s m y → τ + δ n ≤ s m y' := by
      intro n
      have hlt : ENNReal.ofReal (δ n) < stabilityRadius s τ := by
        rw [hEq, ENNReal.ofReal_lt_ofReal_iff hr]
        exact hδ_lt n
      exact (isOpenStableGe_iff_dominance s τ (hδ_pos n)).mp
        (stable_of_lt_stabilityRadius (le_of_lt (hδ_pos n)) hlt).2.1 y
    let f : ℕ → Y := fun n => Classical.choose (hpick n)
    have hf : ∀ n : ℕ, ∀ m : M, τ - δ n < s m y → τ + δ n ≤ s m (f n) :=
      fun n => Classical.choose_spec (hpick n)
    have hinf_fiber : ∃ y' : Y, (f ⁻¹' {y'}).Infinite := by
      by_contra hall
      have hfin_each : ∀ y' : Y, (f ⁻¹' {y'}).Finite :=
        fun y' => Classical.not_not.mp (fun hinf => hall ⟨y', hinf⟩)
      have huniv : (Set.univ : Set ℕ) = ⋃ y' : Y, f ⁻¹' {y'} := by
        ext n
        simp
      have hfin_univ : (Set.univ : Set ℕ).Finite := by
        rw [huniv]
        exact Set.finite_iUnion hfin_each
      exact Set.infinite_univ hfin_univ
    rcases hinf_fiber with ⟨y', hy'inf⟩
    refine ⟨y', fun m hm => ?_⟩
    by_contra hlt_m
    have hgap1 : 0 < s m y - (τ - r) := by linarith
    have hgap2 : 0 < (τ + r) - s m y' := by linarith [not_le.mp hlt_m]
    let g : ℝ := min (s m y - (τ - r)) ((τ + r) - s m y')
    have hg : 0 < g := lt_min hgap1 hgap2
    rcases exists_nat_gt (r / g) with ⟨N, hN⟩
    have hdiff_inf : (f ⁻¹' {y'} \ Set.Iio N).Infinite := hy'inf.diff (Set.finite_Iio N)
    rcases hdiff_inf.nonempty with ⟨n, hfn, hnN⟩
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hnN
    have hfnEq : f n = y' := hfn
    have hr_sub : r - δ n < g := by
      have heq1 : r - δ n = r / ((n : ℝ) + 2) := by
        dsimp only [δ]
        field_simp
        ring
      rw [heq1, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hrg : r < g * (N : ℝ) := (div_lt_iff₀ hg).mp hN
      nlinarith
    have h1 : τ - δ n < s m y := by
      have : r - δ n < s m y - (τ - r) := lt_of_lt_of_le hr_sub (min_le_left _ _)
      linarith
    have h2 : τ + δ n ≤ s m y' := hfnEq ▸ hf n m h1
    have h3 : r - δ n < (τ + r) - s m y' := lt_of_lt_of_le hr_sub (min_le_right _ _)
    linarith
  exact ⟨hge, (isOpenStableGe_iff_isOpenStableGt s τ hr).mp hge⟩

-- Preservation & reflection under positive affine rescaling and answer-surjective pullback.
theorem stabilityRadius_affine_scale {M : Type u} {Y : Type v}
    (s : M → Y → ℝ) (τ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    stabilityRadius (fun m y => a * s m y + b) (a * τ + b) =
      ENNReal.ofReal a * stabilityRadius s τ := by
  rw [stabilityRadius_eq_minimaxMargin, stabilityRadius_eq_minimaxMargin]
  unfold minimaxMargin
  have hterm : ∀ y y' m,
      ENNReal.ofReal (max ((a * τ + b) - (a * s m y + b)) ((a * s m y' + b) - (a * τ + b))) =
        ENNReal.ofReal a * ENNReal.ofReal (max (τ - s m y) (s m y' - τ)) := by
    intro y y' m
    have h1 : (a * τ + b) - (a * s m y + b) = a * (τ - s m y) := by ring
    have h2 : (a * s m y' + b) - (a * τ + b) = a * (s m y' - τ) := by ring
    rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt ha), ENNReal.ofReal_mul (le_of_lt ha)]
  simp_rw [hterm]
  have ha0 : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hat : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_iInf ha0]
  refine iInf_congr (fun y => ?_)
  rw [ENNReal.mul_iSup]
  refine iSup_congr (fun y' => ?_)
  rw [ENNReal.mul_iInf ha0]

theorem stabilityRadius_pullback_surjective_answers {M : Type u} {Y₁ Y₂ : Type v}
    (s : M → Y₂ → ℝ) (τ : ℝ) {ψ : Y₁ → Y₂} (hψ : Function.Surjective ψ) :
    stabilityRadius (fun m y₁ => s m (ψ y₁)) τ = stabilityRadius s τ := by
  rw [stabilityRadius_eq_minimaxMargin, stabilityRadius_eq_minimaxMargin]
  unfold minimaxMargin
  apply le_antisymm
  · refine le_iInf (fun y₂ => ?_)
    rcases hψ y₂ with ⟨y₁, rfl⟩
    refine le_trans (iInf_le _ y₁) (iSup_le (fun y₁' => ?_))
    exact le_iSup (fun y₂' : Y₂ =>
      ⨅ m : M, ENNReal.ofReal (max (τ - s m (ψ y₁)) (s m y₂' - τ))) (ψ y₁')
  · refine le_iInf (fun y₁ => ?_)
    refine le_trans (iInf_le _ (ψ y₁)) (iSup_le (fun y₂' => ?_))
    rcases hψ y₂' with ⟨y₁', rfl⟩
    exact le_iSup (fun y₁'' : Y₁ =>
      ⨅ m : M, ENNReal.ofReal (max (τ - s m (ψ y₁)) (s m (ψ y₁'') - τ))) y₁'

-- Operational perturbation reachability vs equivalence closure.
def DegradeStep {M : Type u} {Y : Type v} (δ : ℝ) (s₁ s₂ : M → Y → ℝ) : Prop :=
  (∀ m y, s₂ m y ≤ s₁ m y) ∧ PerturbLe s₁ δ s₂

theorem degradeReachable_obs_mono {M : Type u} {Y : Type v} {δ : ℝ} {τ : ℝ}
    {s₁ s₂ : M → Y → ℝ} (h : Relation.ReflTransGen (DegradeStep δ) s₁ s₂) :
    Obs (AccGe s₁ τ) ⊆ Obs (AccGe s₂ τ) := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @tail b c _ hstep ih =>
    intro S hS
    exact (ih hS).anti_acc (fun m y hmy => le_trans hmy (hstep.1 m y))

end RealStabilityRadius

/-!
## 5. Explicit Countermodels and Threshold Boundary Separation
-/

-- Countermodel 1: Zero pointwise threshold gap yet strictly positive stability radius (0 < 2).
theorem cm1_zero_pointwise_gap_positive_stability_radius :
    let s : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 2
    pointwiseMargin s 0 = 0 ∧ stabilityRadius s 0 = ENNReal.ofReal 2 := by
  let s : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 2
  constructor
  · apply le_antisymm _ (zero_le _)
    have hle : pointwiseMargin s 0 ≤ ENNReal.ofReal |s () 0 - 0| :=
      le_trans (iInf_le _ 0) (iInf_le _ ())
    simpa [s] using hle
  · rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    apply le_antisymm
    · refine le_trans (iInf_le _ 1) (iSup_le (fun y' => le_trans (iInf_le _ ()) ?_))
      fin_cases y' <;> norm_num [s]
    · refine le_iInf (fun y => le_trans ?_ (le_iSup (fun y' : Fin 2 =>
        ⨅ m : Unit, ENNReal.ofReal (max (0 - s m y) (s m y' - 0))) 1))
      refine le_iInf (fun m => ENNReal.ofReal_le_ofReal ?_)
      fin_cases y <;> norm_num [s]

-- Countermodel 2: Complete four-way threshold-boundary separation at `ε = stabilityRadius = 1`
-- plus zero-radius threshold-hit model.
theorem cm2_threshold_boundary_four_way_separation :
    let sPos : Unit → Unit → ℝ := fun _ _ => 1
    let sNeg : Unit → Unit → ℝ := fun _ _ => -1
    let sBal : Fin 2 → Unit → ℝ := fun m _ => if m = 0 then 1 else -1
    let sZero : Unit → Unit → ℝ := fun _ _ => 0
    -- 2A: Super-threshold bottleneck (`s = τ + 1`)
    (stabilityRadius sPos 0 = ENNReal.ofReal 1 ∧
      IsClosedStableGe sPos 0 1 ∧ IsOpenStableGe sPos 0 1 ∧
      IsOpenStableGt sPos 0 1 ∧ ¬ IsClosedStableGt sPos 0 1) ∧
    -- 2B: Sub-threshold bottleneck (`s = τ - 1`)
    (stabilityRadius sNeg 0 = ENNReal.ofReal 1 ∧
      IsClosedStableGt sNeg 0 1 ∧ IsOpenStableGe sNeg 0 1 ∧
      IsOpenStableGt sNeg 0 1 ∧ ¬ IsClosedStableGe sNeg 0 1) ∧
    -- 2C: Two-sided bottleneck (`s = τ ± 1`)
    (stabilityRadius sBal 0 = ENNReal.ofReal 1 ∧
      IsOpenStableGe sBal 0 1 ∧ IsOpenStableGt sBal 0 1 ∧
      ¬ IsClosedStableGe sBal 0 1 ∧ ¬ IsClosedStableGt sBal 0 1) ∧
    -- 2D: Exact threshold hit (`s = τ`)
    (stabilityRadius sZero 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ¬ IsOpenStableGe sZero 0 ε ∧ ¬ IsClosedStableGe sZero 0 ε) := by
  let sPos : Unit → Unit → ℝ := fun _ _ => 1
  let sNeg : Unit → Unit → ℝ := fun _ _ => -1
  let sBal : Fin 2 → Unit → ℝ := fun m _ => if m = 0 then 1 else -1
  let sZero : Unit → Unit → ℝ := fun _ _ => 0
  have hPosR : stabilityRadius sPos 0 = ENNReal.ofReal 1 := by
    rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    simp [sPos]
  have hNegR : stabilityRadius sNeg 0 = ENNReal.ofReal 1 := by
    rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    simp [sNeg]
  have hBalR : stabilityRadius sBal 0 = ENNReal.ofReal 1 := by
    rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    apply le_antisymm
    · refine le_trans (iInf_le _ ()) (iSup_le (fun _ => le_trans (iInf_le _ 0) ?_))
      norm_num [sBal]
    · refine le_iInf (fun _ => le_trans ?_ (le_iSup (fun _ : Unit =>
        ⨅ m : Fin 2, ENNReal.ofReal (max (0 - sBal m ()) (sBal m () - 0))) ()))
      refine le_iInf (fun m => ?_)
      fin_cases m <;> norm_num [sBal]
  have hZeroR : stabilityRadius sZero 0 = 0 := by
    rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    simp [sZero]
  refine ⟨⟨hPosR, ?_, ?_, ?_, ?_⟩, ⟨hNegR, ?_, ?_, ?_, ?_⟩,
    ⟨hBalR, ?_, ?_, ?_, ?_⟩, ⟨hZeroR, fun ε hε => ?_⟩⟩
  · rw [isClosedStableGe_iff_dominance sPos 0 (by norm_num)]
    exact fun _ => ⟨(), fun _ _ => by norm_num [sPos]⟩
  · exact (isOpenStableGe_at_radius_of_finite_answers sPos 0 zero_lt_one hPosR).1
  · exact (isOpenStableGe_at_radius_of_finite_answers sPos 0 zero_lt_one hPosR).2
  · rw [isClosedStableGt_iff_dominance sPos 0 (by norm_num)]
    intro h
    rcases h () with ⟨_, hm⟩
    have hlt := hm () (by norm_num [sPos])
    norm_num [sPos] at hlt
  · rw [isClosedStableGt_iff_dominance sNeg 0 (by norm_num)]
    exact fun _ => ⟨(), fun _ hm => by norm_num [sNeg] at hm⟩
  · exact (isOpenStableGe_at_radius_of_finite_answers sNeg 0 zero_lt_one hNegR).1
  · exact (isOpenStableGe_at_radius_of_finite_answers sNeg 0 zero_lt_one hNegR).2
  · rw [isClosedStableGe_iff_dominance sNeg 0 (by norm_num)]
    intro h
    rcases h () with ⟨_, hm⟩
    have hle := hm () (by norm_num [sNeg])
    norm_num [sNeg] at hle
  · exact (isOpenStableGe_at_radius_of_finite_answers sBal 0 zero_lt_one hBalR).1
  · exact (isOpenStableGe_at_radius_of_finite_answers sBal 0 zero_lt_one hBalR).2
  · rw [isClosedStableGe_iff_dominance sBal 0 (by norm_num)]
    intro h
    rcases h () with ⟨_, hm⟩
    have hle := hm 1 (by norm_num [sBal])
    norm_num [sBal] at hle
  · rw [isClosedStableGt_iff_dominance sBal 0 (by norm_num)]
    intro h
    rcases h () with ⟨_, hm⟩
    have hlt := hm 0 (by norm_num [sBal])
    norm_num [sBal] at hlt
  · have hlt : stabilityRadius sZero 0 < ENNReal.ofReal ε := by
      rw [hZeroR]
      exact ENNReal.ofReal_pos.mpr hε
    exact ⟨(not_stable_of_stabilityRadius_lt hε hlt).1,
      (not_stable_of_stabilityRadius_lt hε hlt).2.1⟩

-- Countermodel 3: Infinite answer carrier breaks open-ball stability AT the stability radius `r = 1`
-- (contrasted with `isOpenStableGe_at_radius_of_finite_answers` for finite `Y`).
def cm3Score : Unit → ℕ → ℝ := fun _ n => 1 - 1 / ((n : ℝ) + 1)

theorem cm3_infinite_answers_open_ball_fails_at_radius :
    stabilityRadius cm3Score 0 = ENNReal.ofReal 1 ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → IsClosedStableGe cm3Score 0 δ) ∧
    ¬ IsOpenStableGe cm3Score 0 1 := by
  have hlt1 : ∀ n : ℕ, cm3Score () n < 1 := fun n => by
    dsimp only [cm3Score]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hR : stabilityRadius cm3Score 0 = ENNReal.ofReal 1 := by
    rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    apply le_antisymm
    · refine le_trans (iInf_le _ 0) (iSup_le (fun n' => le_trans (iInf_le _ ()) ?_))
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : cm3Score () 0 = 0 := by norm_num [cm3Score]
      rw [h0]
      exact max_le (by norm_num) (by linarith [hlt1 n'])
    · refine ennreal_le_of_forall_ofReal_lt_le (fun ε hε hlt => ?_)
      have hε1 : ε < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt
      rcases exists_nat_gt (1 / (1 - ε)) with ⟨N, hN⟩
      refine le_iInf (fun n => le_trans ?_ (le_iSup (fun n' : ℕ =>
        ⨅ m : Unit, ENNReal.ofReal (max (0 - cm3Score m n) (cm3Score m n' - 0))) N))
      refine le_iInf (fun _ => ENNReal.ofReal_le_ofReal ?_)
      refine le_max_of_le_right ?_
      have h1 : 1 < (1 - ε) * (N : ℝ) := (div_lt_iff₀ (by linarith : 0 < 1 - ε)).mp hN
      have h2 : 1 / ((N : ℝ) + 1) < 1 - ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        nlinarith
      dsimp only [cm3Score]
      linarith
  refine ⟨hR, fun δ hδ hδ1 => ?_, ?_⟩
  · have hlt : ENNReal.ofReal δ < stabilityRadius cm3Score 0 := by
      rw [hR, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hδ1
    exact (stable_of_lt_stabilityRadius hδ hlt).1
  · rw [isOpenStableGe_iff_dominance cm3Score 0 zero_lt_one]
    intro h
    rcases h 0 with ⟨n', hn'⟩
    have hle := hn' () (by norm_num [cm3Score])
    linarith [hlt1 n']

-- Countermodel 4: Infinite `M` and `Y` separate `MinObs` equality from `Obs` equality.
theorem cm4_infinite_carriers_minObs_eq_without_obs_eq :
    let Acc₁ : ℕ → ℕ → Prop := fun m y => m ≤ y
    let Acc₂ : ℕ → ℕ → Prop := fun _ _ => True
    MinObs Acc₁ = ∅ ∧ MinObs Acc₂ = ∅ ∧ MinObs Acc₁ = MinObs Acc₂ ∧ Obs Acc₁ ≠ Obs Acc₂ := by
  let Acc₁ : ℕ → ℕ → Prop := fun m y => m ≤ y
  let Acc₂ : ℕ → ℕ → Prop := fun _ _ => True
  have hfin_comp : ∀ F : Set ℕ, F.Finite → Compatible Acc₁ F := by
    intro F hF
    have hbd : ∀ s : Finset ℕ, ∃ B : ℕ, ∀ m ∈ s, m ≤ B := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun _ h => by cases h⟩
      | @insert a t _ ih =>
        rcases ih with ⟨B, hB⟩
        exact ⟨max a B, fun m hm => (Finset.mem_insert.mp hm).elim
          (fun h => h ▸ le_max_left a B) (fun h => le_trans (hB m h) (le_max_right a B))⟩
    rcases hbd hF.toFinset with ⟨B, hB⟩
    exact ⟨B, fun m hm => hB m (hF.mem_toFinset.mpr hm)⟩
  have hmin1 : MinObs Acc₁ = ∅ := by
    ext S
    simp only [MinObs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hSobs, hSmin⟩
    have hSinf : S.Infinite := fun hfin => hSobs (hfin_comp S hfin)
    rcases hSinf.nonempty with ⟨m₀, hm₀⟩
    have hTssub : S \ {m₀} ⊂ S := ⟨Set.diff_subset, fun hsub => (hsub hm₀).2 rfl⟩
    rcases hSmin (S \ {m₀}) hTssub with ⟨B, hB⟩
    apply hSobs
    refine ⟨max m₀ B, fun m hm => ?_⟩
    by_cases hEq : m = m₀
    · subst hEq; exact le_max_left m₀ B
    · exact le_trans (hB m ⟨hm, hEq⟩) (le_max_right m₀ B)
  have hmin2 : MinObs Acc₂ = ∅ := by
    ext S
    simp only [MinObs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hobs, _⟩
    exact hobs ⟨0, fun _ _ => trivial⟩
  have hobs_ne : Obs Acc₁ ≠ Obs Acc₂ := by
    intro hEq
    have h1 : (Set.univ : Set ℕ) ∈ Obs Acc₁ := by
      rintro ⟨B, hB⟩
      have hle : B + 1 ≤ B := hB (B + 1) trivial
      omega
    have h2 : (Set.univ : Set ℕ) ∈ Obs Acc₂ := hEq ▸ h1
    exact h2 ⟨0, fun _ _ => trivial⟩
  exact ⟨hmin1, hmin2, hmin1.trans hmin2.symm, hobs_ne⟩

-- Countermodel 5: Genuine 3-mode hypergraph (`MinObs = {Set.univ}`) with exact `compatRadius = 3`,
-- `obsRadius = 2`, and `stabilityRadius = min 3 2 = 2`.
def cm5Score : Fin 3 → Fin 3 → ℝ := fun m y => if m = y then -2 else 3

theorem cm5_hypergraph_three_mode_exact_radius :
    MinObs (AccGe cm5Score 0) = {Set.univ} ∧
    compatRadius cm5Score 0 = ENNReal.ofReal 3 ∧
    obsRadius cm5Score 0 = ENNReal.ofReal 2 ∧
    stabilityRadius cm5Score 0 = ENNReal.ofReal 2 ∧
    IsOpenStableGe cm5Score 0 2 ∧
    ¬ IsClosedStableGe cm5Score 0 2 := by
  have huniv_obs : IsObstruction (AccGe cm5Score 0) (Set.univ : Set (Fin 3)) := by
    rintro ⟨y, hy⟩
    have h := hy y trivial
    dsimp only [AccGe, cm5Score] at h
    rw [if_pos rfl] at h
    linarith
  have hprop_compat : ∀ T : Set (Fin 3), T ⊂ Set.univ → Compatible (AccGe cm5Score 0) T := by
    intro T hT
    have hex : ∃ y : Fin 3, y ∉ T := by
      by_contra hall
      apply hT.2
      intro y _
      by_contra hnot
      exact hall ⟨y, hnot⟩
    rcases hex with ⟨y, hyT⟩
    refine ⟨y, fun m hm => ?_⟩
    have hne : m ≠ y := fun h => hyT (h ▸ hm)
    dsimp only [AccGe, cm5Score]
    rw [if_neg hne]
    norm_num
  have hmin_eq : MinObs (AccGe cm5Score 0) = {Set.univ} := by
    ext S
    simp only [MinObs, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hSobs, _⟩
      by_contra hne
      have hssub : S ⊂ Set.univ := ssubset_iff_subset_ne.mpr ⟨Set.subset_univ S, hne⟩
      exact hSobs (hprop_compat S hssub)
    · rintro rfl
      exact ⟨huniv_obs, hprop_compat⟩
  have hcompR : compatRadius cm5Score 0 = ENNReal.ofReal 3 := by
    unfold compatRadius
    apply le_antisymm
    · refine le_trans (iInf_le _ 0) (iSup_le (fun y' => ?_))
      fin_cases y'
      · exact le_trans (iInf_le _ ⟨1, by norm_num [cm5Score]⟩) (by norm_num [cm5Score])
      · exact le_trans (iInf_le _ ⟨1, by norm_num [cm5Score]⟩) (by norm_num [cm5Score])
      · exact le_trans (iInf_le _ ⟨2, by norm_num [cm5Score]⟩) (by norm_num [cm5Score])
    · refine le_iInf (fun y => le_trans ?_ (le_iSup (fun y' : Fin 3 =>
        ⨅ m : { m : Fin 3 // (0 : ℝ) ≤ cm5Score m y }, ENNReal.ofReal (cm5Score m.1 y' - 0)) y))
      refine le_iInf (fun ⟨m, hm⟩ => ?_)
      have hne : m ≠ y := by
        intro hEq
        subst hEq
        norm_num [cm5Score] at hm
      simp [cm5Score, hne]
  have hobsR : obsRadius cm5Score 0 = ENNReal.ofReal 2 := by
    unfold obsRadius
    apply le_antisymm
    · have huniv_min : IsMinObstruction (AccGe cm5Score 0) Set.univ := ⟨huniv_obs, hprop_compat⟩
      refine le_trans (iInf_le _ ⟨Set.univ, huniv_min⟩)
        (le_trans (iInf_le _ 0) (iSup_le (fun ⟨m, _⟩ => ?_)))
      fin_cases m <;> norm_num [cm5Score]
    · refine le_iInf (fun ⟨Kset, hK⟩ => le_iInf (fun y => ?_))
      have hKu : Kset = Set.univ := by
        have hmem : Kset ∈ MinObs (AccGe cm5Score 0) := hK
        rw [hmin_eq] at hmem
        exact hmem
      have hyK : y ∈ Kset := hKu ▸ trivial
      refine le_trans ?_ (le_iSup (fun m : { m : Fin 3 // m ∈ Kset } =>
        ENNReal.ofReal (0 - cm5Score m.1 y)) ⟨y, hyK⟩)
      norm_num [cm5Score]
  have hR : stabilityRadius cm5Score 0 = ENNReal.ofReal 2 := by
    rw [stabilityRadius_eq_min_compat_obs cm5Score 0 (wellFoundedObstructions_of_finite_modes _),
      hcompR, hobsR, min_eq_right (ENNReal.ofReal_le_ofReal (by norm_num))]
  have hopen2 : IsOpenStableGe cm5Score 0 2 :=
    (isOpenStableGe_at_radius_of_finite_answers cm5Score 0 (by norm_num) hR).1
  have hnotcl2 : ¬ IsClosedStableGe cm5Score 0 2 := by
    rw [isClosedStableGe_iff_dominance cm5Score 0 (by norm_num)]
    intro h
    rcases h 0 with ⟨y', hy'⟩
    have hle := hy' y' (by fin_cases y' <;> norm_num [cm5Score])
    norm_num [cm5Score] at hle
  exact ⟨hmin_eq, hcompR, hobsR, hR, hopen2, hnotcl2⟩

-- Countermodel 6: Empty carriers (`stabilityRadius = ⊤`) and operational `DegradeStep` ≠ `EqvGen`.
theorem cm6_empty_carriers_and_degrade_ne_eqv :
    (let sM : Empty → Unit → ℝ := fun m => Empty.elim m
     stabilityRadius sM 0 = ⊤) ∧
    (let sY : Unit → Empty → ℝ := fun _ y => Empty.elim y
     stabilityRadius sY 0 = ⊤) ∧
    (let s₁ : Unit → Unit → ℝ := fun _ _ => 1
     let s₂ : Unit → Unit → ℝ := fun _ _ => -1
     DegradeStep 2 s₁ s₂ ∧
     Relation.EqvGen (DegradeStep 2) s₂ s₁ ∧
     ¬ Relation.ReflTransGen (DegradeStep 2) s₂ s₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    simp
  · rw [stabilityRadius_eq_minimaxMargin]
    unfold minimaxMargin
    simp
  · let s₁ : Unit → Unit → ℝ := fun _ _ => 1
    let s₂ : Unit → Unit → ℝ := fun _ _ => -1
    have hstep : DegradeStep 2 s₁ s₂ :=
      ⟨fun _ _ => by norm_num [s₁, s₂], fun _ _ => by norm_num [s₁, s₂]⟩
    have heqv : Relation.EqvGen (DegradeStep 2) s₂ s₁ :=
      Relation.EqvGen.symm s₁ s₂ (Relation.EqvGen.rel s₁ s₂ hstep)
    have hnot : ¬ Relation.ReflTransGen (DegradeStep 2) s₂ s₁ := by
      intro hr
      have hsub := degradeReachable_obs_mono (τ := 0) hr
      have h2 : (Set.univ : Set Unit) ∈ Obs (AccGe s₂ 0) := by
        rintro ⟨_, hy⟩
        have h := hy () trivial
        norm_num [AccGe, s₂] at h
      have h1 : (Set.univ : Set Unit) ∈ Obs (AccGe s₁ 0) := hsub h2
      exact h1 ⟨(), fun _ _ => by norm_num [AccGe, s₁]⟩
    exact ⟨hstep, heqv, hnot⟩

end RobustObstructionTheory

#print axioms RobustObstructionTheory.minObs_eq_of_obs_eq
#print axioms RobustObstructionTheory.minObs_eq_iff_obs_eq_of_wellFounded
#print axioms RobustObstructionTheory.wellFoundedObstructions_of_finite_modes
#print axioms RobustObstructionTheory.wellFoundedObstructions_of_finite_answers
#print axioms RobustObstructionTheory.obs_subset_iff_answer_dominance
#print axioms RobustObstructionTheory.isClosedStableGe_iff_dominance
#print axioms RobustObstructionTheory.isClosedStableGe_iff_compat_and_minObs
#print axioms RobustObstructionTheory.isClosedStableGt_iff_dominance
#print axioms RobustObstructionTheory.isOpenStableGe_iff_dominance
#print axioms RobustObstructionTheory.isOpenStableGt_iff_dominance
#print axioms RobustObstructionTheory.isOpenStableGe_iff_isOpenStableGt
#print axioms RobustObstructionTheory.isOpenStableGe_iff_le_computableRadius
#print axioms RobustObstructionTheory.stabilityRadius_eq_minimaxMargin
#print axioms RobustObstructionTheory.all_four_stabilityRadii_eq
#print axioms RobustObstructionTheory.stable_of_lt_stabilityRadius
#print axioms RobustObstructionTheory.not_stable_of_stabilityRadius_lt
#print axioms RobustObstructionTheory.pointwiseMargin_le_stabilityRadius
#print axioms RobustObstructionTheory.stabilityRadius_eq_min_compat_obs
#print axioms RobustObstructionTheory.isOpenStableGe_at_radius_of_finite_answers
#print axioms RobustObstructionTheory.stabilityRadius_affine_scale
#print axioms RobustObstructionTheory.stabilityRadius_pullback_surjective_answers
#print axioms RobustObstructionTheory.degradeReachable_obs_mono
#print axioms RobustObstructionTheory.cm1_zero_pointwise_gap_positive_stability_radius
#print axioms RobustObstructionTheory.cm2_threshold_boundary_four_way_separation
#print axioms RobustObstructionTheory.cm3_infinite_answers_open_ball_fails_at_radius
#print axioms RobustObstructionTheory.cm4_infinite_carriers_minObs_eq_without_obs_eq
#print axioms RobustObstructionTheory.cm5_hypergraph_three_mode_exact_radius
#print axioms RobustObstructionTheory.cm6_empty_carriers_and_degrade_ne_eqv