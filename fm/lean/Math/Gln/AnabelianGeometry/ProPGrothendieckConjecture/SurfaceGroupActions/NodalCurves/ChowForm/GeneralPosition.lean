import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_relation_iff_mul_dotProduct_key {D J : Type} [Field D] [Fintype J] {n : ℕ} {y : Fin n → J → D} (h : HasOneQuadraticRelationHalfRank y) :
    ∃ c : Fin n → D, (∀ j, c j ≠ 0) ∧ ∀ u : Fin n → D,
      ∑ j, u j • y j = 0 ↔ ∃ φ : J → D, ∀ j, u j = c j * (y j ⬝ᵥ φ) := by
  obtain ⟨-, hr, c, hc, hq⟩ := h
  refine ⟨c, hc, ?_⟩
  let M : Matrix (Fin n) J D := Matrix.of y
  let T : (Fin n → D) →ₗ[D] (J → D) := Fintype.linearCombination D y
  let S : (J → D) →ₗ[D] (Fin n → D) := (Matrix.diagonal c * M).mulVecLin
  have hS : ∀ φ j, S φ j = c j * (y j ⬝ᵥ φ) := by
    intro φ j
    simp only [S, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rfl
  have hT : ∀ u, T u = ∑ j, u j • y j := fun u => Fintype.linearCombination_apply D y u
  have hle : LinearMap.range S ≤ LinearMap.ker T := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker, hT]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hS, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have := congrArg (· * φ i) (hq i l)
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : Module.finrank D (LinearMap.range S) = Module.finrank D (Submodule.span D (Set.range y)) := by
    have hu : IsUnit (Matrix.diagonal c).det := by
      rw [Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.2 fun j _ => hc j).isUnit
    have := Matrix.rank_mul_eq_right_of_isUnit_det (Matrix.diagonal c) M hu
    rw [Matrix.rank_eq_finrank_span_row M] at this
    exact this
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  rw [show LinearMap.range T = Submodule.span D (Set.range y) from Fintype.range_linearCombination D y,
    Module.finrank_fin_fun] at h2
  have he : LinearMap.range S = LinearMap.ker T :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro u
  rw [← hT, ← LinearMap.mem_ker, ← he]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, hS φ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, funext fun j => by rw [hS, hφ]⟩

theorem exists_dotProduct_ne_zero_of_proportional {D J : Type} [Field D] [Fintype J] {n : ℕ} {y : Fin n → J → D} (h : HasOneQuadraticRelationHalfRank y)
    {j l : Fin n} (hne : j ≠ l) {a : D} (ha : y j = a • y l) :
    ∃ φ : J → D, y j ⬝ᵥ φ ≠ 0 ∧ ∀ m, m ≠ j → m ≠ l → y m ⬝ᵥ φ = 0 := by
  obtain ⟨c, hc, hk⟩ := exists_relation_iff_mul_dotProduct_key h
  obtain ⟨φ, hφ⟩ := (hk (Pi.single j 1 - Pi.single l a)).1 (by
    simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, ha])
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    have := hφ j
    simp [h0, hne] at this
  · intro m h1 h2
    have := hφ m
    simpa [h1, h2, hc m] using this

theorem dotProduct_eq_zero_of_forall_ne {D J : Type} [Field D] [Fintype J] {n : ℕ} {y : Fin n → J → D} (h : HasOneQuadraticRelationHalfRank y)
    {j : Fin n} {φ : J → D} (hφ : ∀ m, m ≠ j → y m ⬝ᵥ φ = 0) : y j ⬝ᵥ φ = 0 := by
  obtain ⟨c, hc, hk⟩ := exists_relation_iff_mul_dotProduct_key h
  have := (hk _).2 ⟨φ, fun _ => rfl⟩
  rw [Finset.sum_eq_single j (fun m _ hm => by simp [hφ m hm]) (by simp)] at this
  simpa [hc j, h.1 j] using this

theorem ncard_proportional_le_two {D J : Type} [Field D] [Fintype J] {n : ℕ} {y : Fin n → J → D} (h : HasOneQuadraticRelationHalfRank y) (v : J → D) :
    {l | ∃ c : D, y l = c • v}.ncard ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨j, l, m, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, h1, h2, h3⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).1 hc
  have hb0 : b ≠ 0 := by rintro rfl; exact h.1 l (by simpa using hb)
  have hc0 : c ≠ 0 := by rintro rfl; exact h.1 m (by simpa using hc)
  obtain ⟨φ, p1, p2⟩ := exists_dotProduct_ne_zero_of_proportional h h1 (a := a / b) (by rw [ha, hb, smul_smul, div_mul_cancel₀ _ hb0])
  have := p2 m h2.symm h3.symm
  rw [hc, smul_dotProduct, smul_eq_mul] at this
  rw [ha, smul_dotProduct, smul_eq_mul, (mul_eq_zero.1 this).resolve_left hc0, mul_zero] at p1
  exact p1 rfl

theorem ncard_proportional_le_ncard_proportional {D J : Type} [Field D] [Fintype J] {n : ℕ} {y y' : Fin n → J → D} (h : HasOneQuadraticRelationHalfRank y) (h' : HasOneQuadraticRelationHalfRank y')
    (H : ∀ j, ∃ (l : _) (c : D), y j = c • y' l) (H' : ∀ l, ∃ (j : _) (c : D), y' l = c • y j) (v : J → D) :
    {l | ∃ c : D, y l = c • v}.ncard ≤ {l | ∃ c : D, y' l = c • v}.ncard := by
  rcases Set.eq_empty_or_nonempty {l | ∃ c : D, y l = c • v} with he | ⟨j, a, ha⟩
  · rw [he]; simp
  obtain ⟨j', e, he⟩ := H j
  have he0 : e ≠ 0 := by rintro rfl; exact h.1 j (by simpa using he)
  have hj' : j' ∈ {l | ∃ c : D, y' l = c • v} :=
    ⟨e⁻¹ * a, by rw [← smul_smul, ← ha, he, smul_smul, inv_mul_cancel₀ he0, one_smul]⟩
  by_cases h1 : ∃ l, l ≠ j ∧ ∃ c : D, y l = c • v
  · obtain ⟨l, hl, b, hb⟩ := h1
    have hb0 : b ≠ 0 := by rintro rfl; exact h.1 l (by simpa using hb)
    obtain ⟨φ, p1, p2⟩ := exists_dotProduct_ne_zero_of_proportional h hl.symm (a := a / b) (by rw [ha, hb, smul_smul, div_mul_cancel₀ _ hb0])
    refine (ncard_proportional_le_two h v).trans ?_
    by_contra hc
    push Not at hc
    have hs := (Set.ncard_le_one (Set.toFinite _)).1 (Nat.lt_succ_iff.1 hc)
    have : y' j' ⬝ᵥ φ = 0 := by
      apply dotProduct_eq_zero_of_forall_ne h'
      intro m hm
      obtain ⟨k, d, hd⟩ := H' m
      have : k ≠ j ∧ k ≠ l := by
        constructor
        · rintro rfl
          exact hm (hs m ⟨d * a, by rw [hd, ha, smul_smul]⟩ j' hj')
        · rintro rfl
          exact hm (hs m ⟨d * b, by rw [hd, hb, smul_smul]⟩ j' hj')
      rw [hd, smul_dotProduct, p2 k this.1 this.2, smul_zero]
    apply p1
    rw [he, smul_dotProduct, this, smul_zero]
  · push Not at h1
    have : {l | ∃ c : D, y l = c • v}.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
      rintro p ⟨_, hp⟩ q ⟨_, hq⟩
      have e1 : p = j := by by_contra hh; exact h1 p hh _ hp
      have e2 : q = j := by by_contra hh; exact h1 q hh _ hq
      rw [e1, e2]
    exact this.trans ((Set.ncard_pos (Set.toFinite _)).2 ⟨j', hj'⟩)

theorem span_singleton_eq_iff_exists_smul {D J : Type} [Field D] {w v : J → D} (hw : w ≠ 0) :
    Submodule.span D {w} = Submodule.span D {v} ↔ ∃ c : D, w = c • v := by
  constructor
  · intro h
    have : w ∈ Submodule.span D {v} := h ▸ Submodule.mem_span_singleton_self w
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    have : c ≠ 0 := by rintro rfl; simp at hw
    exact Submodule.span_singleton_smul_eq this.isUnit v

theorem multiplicityFromSet₂ : MultiplicityFromSet := by
  intro D J _ _ n y h
  refine ⟨fun j => ncard_proportional_le_two h (y j), ?_⟩
  intro y' h' H H'
  have E : ∀ L : Submodule D (J → D),
      Nonempty ({j // Submodule.span D {y j} = L} ≃ {j // Submodule.span D {y' j} = L}) := by
    intro L
    by_cases hL : ∃ v, Submodule.span D {v} = L
    · obtain ⟨v, rfl⟩ := hL
      simp only [span_singleton_eq_iff_exists_smul (h.1 _), span_singleton_eq_iff_exists_smul (h'.1 _)]
      rw [← Finite.card_eq]
      exact le_antisymm (ncard_proportional_le_ncard_proportional h h' H H' v) (ncard_proportional_le_ncard_proportional h' h H' H v)
    · push Not at hL
      have : IsEmpty {j // Submodule.span D {y j} = L} := ⟨fun j => hL _ j.2⟩
      have : IsEmpty {j // Submodule.span D {y' j} = L} := ⟨fun j => hL _ j.2⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let σ := Equiv.ofFiberEquiv (f := fun j => Submodule.span D {y j}) (g := fun j => Submodule.span D {y' j})
    fun L => (E L).some
  have hσ : ∀ j, ∃ c : D, y j = c • y' (σ j) := fun j =>
    (span_singleton_eq_iff_exists_smul (h.1 j)).1 (Equiv.ofFiberEquiv_map (f := fun j => Submodule.span D {y j})
      (g := fun j => Submodule.span D {y' j}) (fun L => (E L).some) j).symm
  choose c hc using hσ
  exact ⟨σ, c, hc⟩

end ProPGrothendieck.NodalCurveReduction
