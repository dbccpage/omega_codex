import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ClosedFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ShuffleSums

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F}

theorem exists_gradedQuotient_pr_locallyConstant (cz : CentralisersProcyclicMalnormal) (qs : FilledCuspLemma1) (cu : HyperbolicSurfaceCuspLemma) (sj : InfiniteProfiniteGroupLemma) (bm : FilledCuspLemma3) (Λ : KernelMeasureFiltration A) :
    ∃ Γ : MeasureFilteredGroup₂ (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp (lastCuspAutGroup A).subtype) (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp (lastCuspAutGroup A).subtype),
    Γ.H = filtrationModLastCuspConj Λ ∧ Γ.pr = gsR Λ ∧ (∀ b : lastCuspAutGroup A, (∀ j, b ∈ Γ.H j) ↔ ∃ t, b.1 = (MulAut.conj (A.c t), 1, 1)) ∧
    ∀ (Z : Type) [TopologicalSpace Z] (β : Z → lastCuspAutGroup A) (j : ℕ), (∀ q, Continuous fun z => (β z).1.1 q) → (∀ z, β z ∈ Γ.H j) → ∀ k φ, IsLocallyConstant fun z => Γ.pr j (β z) k φ := by
  obtain ⟨S, -⟩ := qs p g n P F A
  obtain ⟨x, hx⟩ := exists_dense_closure_range_generators cu S A.hyp
  have := infinite_of_two_lt_two_mul_genus_add cz cu S A.hyp
  refine ⟨⟨filtrationModLastCuspConj Λ, gsR Λ, ?_, ?_, ?_, continuous_lastCuspAutGroup_induced A, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_⟩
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

theorem gradedQuotients_GX_of_FJ_CZ_QS_CU_SJ_BM_TL : FiltrationBracketsExactImage → CentralisersProcyclicMalnormal → FilledCuspLemma1 → HyperbolicSurfaceCuspLemma → InfiniteProfiniteGroupLemma → FilledCuspLemma3 → ProcyclicSubgroupLemma → ExactImageCompactModel := by
  intro fj cz qs cu sj bm tl p _ g n P F _ _ _ _ _ _ A
  obtain ⟨Λ, h1, h2, -, h4⟩ := fj p g n P F A
  obtain ⟨Γ, e1, e2, g1, g2⟩ := exists_gradedQuotient_pr_locallyConstant cz qs cu sj bm Λ
  obtain ⟨S, -⟩ := qs p g n P F A
  have := infinite_of_two_lt_two_mul_genus_add cz cu S A.hyp
  obtain ⟨d, hd⟩ := exists_ne (1 : F)
  obtain ⟨c, hc, -⟩ := cz p g n F S d A.hyp hd
  letI := pointwiseAutTopology A
  refine ⟨lastCuspAutGroup A, Γ, pointwiseAutTopology A, profinite_pointwise_aut A cu, fun _ => Iff.rfl, g1, continuous_lastCuspAutGroup_eval A, continuous_aut_unit_component A cu, fun j => e1 ▸ isClosed_aut_filtration A cu Λ j, fun Z _ => continuous_lastCuspAutGroup_of_eval A,
    fun j => g2 _ Subtype.val j (fun q => (continuous_eval_lastCuspAutGroup A q).comp continuous_subtype_val) fun b => b.2, ?_⟩
  have h0 : ∀ j, ∀ b ∈ Γ.H j, M0 (Γ.pr j b) := fun j b hb => ⟨Γ.ms j b hb, Γ.co j b hb⟩
  rw [e1, e2] at h0 ⊢
  exact Nj_iff_exists_mem_filtration bm qs cu tl h1 h2 h4 c hc h0
end ProPGrothendieck.CuspidalExtension
