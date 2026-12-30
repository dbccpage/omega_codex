import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.LeadingCocycle

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

variable {A} (Λ : KernelMeasureFiltration A)
theorem snd_eq_one_of_lastCuspConj_mul_mem {j : ℕ} {t : ℤ_[p]} {b : lastCuspAutGroup A} (h : lastCuspConj A t * b ∈ trivialModFiltrationAut Λ j) : b.1.2 = 1 := (one_mul b.1.2).symm.trans h.1
theorem commute_lastCuspConj {b : lastCuspAutGroup A} (h : b.1.2 = 1) (t : ℤ_[p]) : b * lastCuspConj A t = lastCuspConj A t * b := by
  rw [mul_lastCuspConj, h]; simp
theorem lastCuspConj_neg (t : ℤ_[p]) : lastCuspConj A (-t) = (lastCuspConj A t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← lastCuspConj_add, neg_add_cancel, lastCuspConj_zero]
theorem lastCuspConj_add_mul_mul {a b : lastCuspAutGroup A} (h : a.1.2 = 1) (s t : ℤ_[p]) : lastCuspConj A (s + t) * (a * b) = lastCuspConj A s * a * (lastCuspConj A t * b) := by
  rw [lastCuspConj_add, mul_assoc, ← mul_assoc (lastCuspConj A t), ← commute_lastCuspConj h]; simp only [mul_assoc]
theorem lastCuspConj_mul_conj (σ b : lastCuspAutGroup A) (t : ℤ_[p]) : lastCuspConj A (σ.1.2.2 * t) * (σ * b * σ⁻¹) = σ * (lastCuspConj A t * b) * σ⁻¹ := by
  rw [← mul_assoc, ← mul_assoc, ← mul_lastCuspConj]; simp only [mul_assoc]

def filtrationModLastCuspConj (j : ℕ) : Subgroup (lastCuspAutGroup A) where
  carrier := {b | ∃ t, lastCuspConj A t * b ∈ trivialModFiltrationAut Λ j}
  one_mem' := ⟨0, by rw [lastCuspConj_zero, one_mul]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, by rw [lastCuspConj_add_mul_mul (snd_eq_one_of_lastCuspConj_mul_mem Λ hs)]; exact mul_mem hs ht⟩
  inv_mem' := by
    rintro a ⟨s, hs⟩
    refine ⟨-s, ?_⟩
    rw [lastCuspConj_neg, ← mul_inv_rev, commute_lastCuspConj (snd_eq_one_of_lastCuspConj_mul_mem Λ hs)]
    exact inv_mem hs
def massRemovedBoundingMeasure (j : ℕ) (b : lastCuspAutGroup A) : TestFunctionFunctional p (Fin (j + 1) → F) := fun k φ => boundingMeasure Λ j b k φ - boundingMeasure Λ j b k (LocallyConstant.const _ (φ 1))
def gsR : ∀ j, lastCuspAutGroup A → TestFunctionFunctional p (Fin j → F)
  | 0 => fun _ _ _ => 0
  | j + 1 => fun b => massRemovedBoundingMeasure Λ j (lastCuspConj A (Classical.epsilon fun t => lastCuspConj A t * b ∈ trivialModFiltrationAut Λ (j + 1)) * b)
variable {Λ}

theorem lastCuspConj_sub_mem_trivialModFiltrationAut {j : ℕ} {s t : ℤ_[p]} {b : lastCuspAutGroup A} (hs : lastCuspConj A s * b ∈ trivialModFiltrationAut Λ j) (ht : lastCuspConj A t * b ∈ trivialModFiltrationAut Λ j) :
    lastCuspConj A (s - t) ∈ trivialModFiltrationAut Λ j := by
  have := mul_mem hs (inv_mem ht)
  rw [sub_eq_add_neg, lastCuspConj_add, lastCuspConj_neg]
  simpa [mul_assoc] using this
theorem massRemovedBoundingMeasure_mul (bm : FilledCuspLemma3) {j : ℕ} {a b : lastCuspAutGroup A} (ha : a ∈ trivialModFiltrationAut Λ (j + 1)) (hb : b ∈ trivialModFiltrationAut Λ (j + 1)) (k φ) :
    massRemovedBoundingMeasure Λ j (a * b) k φ = massRemovedBoundingMeasure Λ j a k φ + massRemovedBoundingMeasure Λ j b k φ := by
  simp only [massRemovedBoundingMeasure, boundingMeasure_mul bm ha hb]; ring
theorem eq_massRemovedBoundingMeasure_lastCuspConj_mul (bm : FilledCuspLemma3) {j : ℕ} {t : ℤ_[p]} {b : lastCuspAutGroup A} (ht : lastCuspConj A t * b ∈ trivialModFiltrationAut Λ (j + 1)) :
    gsR Λ (j + 1) b = massRemovedBoundingMeasure Λ j (lastCuspConj A t * b) := by
  have hs := Classical.epsilon_spec (p := fun t => lastCuspConj A t * b ∈ trivialModFiltrationAut Λ (j + 1)) ⟨t, ht⟩
  change massRemovedBoundingMeasure Λ j (lastCuspConj A (Classical.epsilon fun t => lastCuspConj A t * b ∈ trivialModFiltrationAut Λ (j + 1)) * b) = _
  generalize (Classical.epsilon fun t => lastCuspConj A t * b ∈ trivialModFiltrationAut Λ (j + 1)) = s at hs
  have hd := lastCuspConj_sub_mem_trivialModFiltrationAut hs ht
  cases j with
  | zero =>
    funext k φ
    rw [show lastCuspConj A s * b = lastCuspConj A (s - t) * (lastCuspConj A t * b) by rw [← mul_assoc, ← lastCuspConj_add, sub_add_cancel], massRemovedBoundingMeasure_mul bm hd ht]
    simp [massRemovedBoundingMeasure, boundingMeasure_lastCuspConj bm]
  | succ j => rw [sub_eq_zero.1 (eq_zero_of_lastCuspConj_mem_filtration_two bm (trivialModFiltrationAut_antitone Λ (by omega) hd))]

theorem exists_lastCuspConj_mul_mem_of_massRemoved_eq_zero (bm : FilledCuspLemma3) [Infinite F] {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 1)) (h0 : ∀ k φ, massRemovedBoundingMeasure Λ j b k φ = 0) :
    ∃ a, lastCuspConj A a * b ∈ trivialModFiltrationAut Λ (j + 2) := by
  obtain ⟨a, ha⟩ := Mz_exists_total_mass (boundsLeadingCocycle_boundingMeasure bm h).1
  have ha' : ∀ k φ, boundingMeasure Λ j b k φ = PadicInt.toZModPow k a * φ 1 := fun k φ => (sub_eq_zero.1 (h0 k φ)).trans (ha _ _)
  cases j with
  | zero =>
    have hI : lastCuspConj A a ∈ trivialModFiltrationAut Λ (0 + 1) := (mem_trivialModFiltrationAut_one_iff Λ _).2 rfl
    refine ⟨a, (mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero bm (mul_mem hI h)).2 fun k φ => ?_⟩
    rw [boundingMeasure_mul bm hI h, boundingMeasure_lastCuspConj bm, ha', map_neg]; ring
  | succ j =>
    refine ⟨0, ?_⟩
    rw [lastCuspConj_zero, one_mul]
    refine (mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero bm h).2 fun k φ => ?_
    rw [ha', eq_zero_of_boundingMeasure_eq_smul_dirac bm h a ha', map_zero, zero_mul]

theorem filledCuspFiltrationLemma_of : CentralisersProcyclicMalnormal → FilledCuspLemma1 → HyperbolicSurfaceCuspLemma → InfiniteProfiniteGroupLemma → FilledCuspLemma2 → FilledCuspLemma3 → FilledCuspFiltrationLemma := by
  intro cz qs cu sj fi bm p _ g n P F _ _ _ _ _ _ A
  obtain ⟨Λ⟩ := fi p g n P F A
  obtain ⟨S, -⟩ := qs p g n P F A
  obtain ⟨x, hx⟩ := exists_dense_closure_range_generators cu S A.hyp
  have := infinite_of_two_lt_two_mul_genus_add cz cu S A.hyp
  refine ⟨lastCuspAutGroup A, ⟨filtrationModLastCuspConj Λ, gsR Λ, ?_, ?_, ?_, continuous_lastCuspAutGroup_induced A, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => Iff.rfl, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨congrArg Prod.snd (snd_eq_one_of_lastCuspConj_mul_mem Λ ht), congrArg Prod.fst (snd_eq_one_of_lastCuspConj_mul_mem Λ ht)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨0, by rw [lastCuspConj_zero, one_mul]; exact (mem_trivialModFiltrationAut_one_iff Λ b).2 (Prod.ext h2 h1)⟩
  · rintro j b ⟨t, ht⟩
    exact ⟨t, trivialModFiltrationAut_antitone Λ (by omega) ht⟩
  · refine fun j => ⟨?_⟩
    rintro b ⟨t, ht⟩ σ
    exact ⟨_, by rw [lastCuspConj_mul_conj]; exact conj_mem_trivialModFiltrationAut Λ j σ _ ht⟩
  · exact fun σ U => exists_pow_aut_trivial_mod_openSubgroup x hx σ.1.2.1 (fun r => continuous_lastCuspAutGroup_induced A (σ ^ r)) U
  · rintro (_ | j) k φ a ⟨s, hs⟩ b ⟨t, ht⟩
    · exact (add_zero _).symm
    · rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm hs, eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht, eq_massRemovedBoundingMeasure_lastCuspConj_mul bm (t := s + t) (by rw [lastCuspConj_add_mul_mul (snd_eq_one_of_lastCuspConj_mul_mem Λ hs)]; exact mul_mem hs ht),
        lastCuspConj_add_mul_mul (snd_eq_one_of_lastCuspConj_mul_mem Λ hs), massRemovedBoundingMeasure_mul bm hs ht]
  · rintro (_ | j) b ⟨t, ht⟩
    · exact ⟨fun _ _ _ => (add_zero _).symm, fun _ _ θ _ _ _ => θ.map_zero.symm⟩
    · rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht]
      have hm := (boundsLeadingCocycle_boundingMeasure bm ht).1
      refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩
      · have e : LocallyConstant.const (Fin (j + 1) → F) ((φ + ψ) 1) = LocallyConstant.const _ (φ 1) + LocallyConstant.const _ (ψ 1) := rfl
        simp only [massRemovedBoundingMeasure, e, hm.1]; ring
      · simp only [massRemovedBoundingMeasure, map_sub]
        rw [hm.2 k k' θ φ ψ h, hm.2 k k' θ (LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (ψ 1)) fun _ => h 1]
  · rintro (_ | j) b ⟨t, ht⟩
    · exact ⟨fun _ _ _ => rfl, fun _ => ⟨t, (mem_trivialModFiltrationAut_one_iff Λ _).2 ht.1⟩⟩
    · constructor
      · rintro ⟨s, hs⟩ k φ
        have hs' := trivialModFiltrationAut_antitone Λ (Nat.le_succ _) hs
        rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm hs']
        simp only [massRemovedBoundingMeasure, (mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero bm hs').1 hs, sub_self]
      · rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht]
        intro h0
        obtain ⟨a, ha⟩ := exists_lastCuspConj_mul_mem_of_massRemoved_eq_zero bm ht h0
        exact ⟨a + t, by rw [lastCuspConj_add, mul_assoc]; exact ha⟩
  · rintro σ (_ | j) b ⟨t, ht⟩ k φ ψ h
    · rfl
    · rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht, eq_massRemovedBoundingMeasure_lastCuspConj_mul bm (t := (σ.1.2.2 : ℤ_[p]) * t) (by rw [lastCuspConj_mul_conj]; exact conj_mem_trivialModFiltrationAut Λ _ σ _ ht), lastCuspConj_mul_conj]
      simp only [massRemovedBoundingMeasure]
      rw [boundingMeasure_conj bm σ ht k φ ψ h, boundingMeasure_conj bm σ ht k (LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (ψ 1))]
      intro s
      refine (h 1).trans (congrArg (_ * φ ·) ?_)
      funext i
      exact map_one σ.1.2.1
  · rintro (_ | j) b ⟨t, ht⟩ k r
    · rfl
    · rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm ht]; exact sub_self _
  · intro b
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h 2
      have hj : ∀ j, lastCuspConj A t * b ∈ trivialModFiltrationAut Λ j := fun j => by
        obtain ⟨s, hs⟩ := h (j + 2)
        rw [← sub_eq_zero.1 (eq_zero_of_lastCuspConj_mem_filtration_two bm (lastCuspConj_sub_mem_trivialModFiltrationAut (trivialModFiltrationAut_antitone Λ (by omega) hs) ht))]
        exact trivialModFiltrationAut_antitone Λ (by omega) hs
      have e : lastCuspConj A t * b = 1 := Subtype.ext (Prod.ext (MulEquiv.ext fun q =>
        mul_inv_eq_one.1 (Λ.sep _ fun j => (hj j).2 q)) ht.1)
      refine ⟨-t, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e, ← lastCuspConj_neg]; rfl
    · rintro ⟨t, ht⟩ j
      refine ⟨-t, ?_⟩
      rw [show b = lastCuspConj A t from Subtype.ext ht, lastCuspConj_neg, inv_mul_cancel]
      exact one_mem _
  · rintro Z _ β (_ | j) hc h k φ
    · exact IsLocallyConstant.const 0
    have h1 : ∀ z, β z ∈ trivialModFiltrationAut Λ (0 + 1) := fun z => (mem_trivialModFiltrationAut_one_iff Λ _).2 (snd_eq_one_of_lastCuspConj_mul_mem Λ (h z).choose_spec)
    obtain ⟨t, hct, ht⟩ : ∃ t : Z → ℤ_[p], Continuous t ∧ ∀ z, lastCuspConj A (t z) * β z ∈ trivialModFiltrationAut Λ (j + 1) := by
      cases j with
      | zero => exact ⟨fun _ => 0, continuous_const, fun z => by rw [lastCuspConj_zero, one_mul]; exact h1 z⟩
      | succ j =>
        choose t ht using h
        refine ⟨t, continuous_of_isLocallyConstant_toZModPow₂ t fun k => ?_, ht⟩
        convert isLocallyConstant_boundingMeasure bm sj x hx S.pro β 0 hc h1 k (LocallyConstant.const _ 1) with z
        have hI : lastCuspConj A (t z) ∈ trivialModFiltrationAut Λ (0 + 1) := (mem_trivialModFiltrationAut_one_iff Λ _).2 rfl
        have := (mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero bm (mul_mem hI (h1 z))).1 (trivialModFiltrationAut_antitone Λ (by omega) (ht z)) k (LocallyConstant.const _ 1)
        rw [boundingMeasure_mul bm hI (h1 z), boundingMeasure_lastCuspConj bm, map_neg, LocallyConstant.coe_const, Function.const_apply, mul_one] at this
        exact neg_add_eq_zero.1 this
    have hc' : ∀ q, Continuous fun z => (lastCuspConj A (t z) * β z).1.1 q := fun q =>
      (((continuous_lastCusp A).comp hct).mul (hc q)).mul ((continuous_lastCusp A).comp hct).inv
    have e : (fun z => gsR Λ (j + 1) (β z) k φ) = fun z => massRemovedBoundingMeasure Λ j (lastCuspConj A (t z) * β z) k φ := funext fun z => by rw [eq_massRemovedBoundingMeasure_lastCuspConj_mul bm (ht z)]
    change IsLocallyConstant fun z => gsR Λ (j + 1) (β z) k φ
    rw [e]
    exact (isLocallyConstant_boundingMeasure bm sj x hx S.pro _ j hc' ht k φ).sub (isLocallyConstant_boundingMeasure bm sj x hx S.pro _ j hc' ht k _)
end ProPGrothendieck.CuspidalExtension
