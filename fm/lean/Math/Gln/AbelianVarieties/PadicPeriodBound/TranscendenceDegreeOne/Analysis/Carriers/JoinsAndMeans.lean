import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.EquivalentSums

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems JetModuleSystems.S Classical Rc JetTheory.FiniteVariables
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : PeriodBoundJetGap.Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F}
  {σ σ' σ₁ σ₂ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] {e : c.Fm σ} {f : ℕ → σ → NameSampleSpace → ℤ} {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ}
theorem linearIndependent_sumElim_one_rows {L : Type} [DecidableEq L] {U : σ₁ → L} {V : σ₂ → L} {w : σ₂ → L → ℤ} {m : ℤ} (i : U.Injective) (o : ∀ t t', U t ≠ V t') (m0 : m ≠ 0)
    (q : ∀ t t', w t (V t') = if t = t' then m else 0) : LinearIndependent ℤ (Sum.elim (fun t => (1 : Matrix L L ℤ) (U t)) w) :=
  Fintype.linearIndependent_iff.2 fun a z => by
    have b : ∀ t, a (.inr t) = 0 := fun t => by simpa [sum_sum_type, one_apply, o, q, m0] using congrFun z (V t)
    rintro (t | t)
    exacts [by simpa [sum_sum_type, b, one_apply, i.eq_iff] using congrFun z (U t), b t]
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem xa_nil [IsEmpty σ] : xa v e f = 0 := nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by
  rw [xa_nrm H I ⟨Adm.ad ⟨0, .of_forall fun _ => ⟨∅, isEmptyElim, by simp⟩⟩, .of_forall fun _ => ⟨linearIndependent_empty_type, isEmptyElim⟩⟩]; simp))
variable (h : c.Sm' e f)
include h
theorem w_join {i₁ : σ₁ → σ} {i₂ : σ₂ → σ} (b : (Sum.elim i₁ i₂).Bijective) {x₁ x₂} (e₁ : x₁ = xa v (fun j α => e j (i₁ α)) fun j α => f j (i₁ α))
    (e₂ : x₂ = xa v (fun j α => e j (i₂ α)) fun j α => f j (i₂ α)) (p : c.Pv Y) (p' : c.Pv Y') (i : ∀ᶠ j in c.UU, Indep (Y j) (Y' j)) :
    pp v (pr2 Y Y') ⊞₂ xa v e f = (pp v Y ⊞₂ x₁) ⊞₂ (pp v Y' ⊞₂ x₂) ∧ ip (pp v Y ⊞₂ x₁) (pp v Y' ⊞₂ x₂) = 0 := by
  obtain ⟨a, o, q⟩ := xa_join H I h b e₁ e₂
  have t := pt_indep (S := c.K.S) (ι := WindowMonomialIndex v) (small_of_variable_property p) (small_of_variable_property p') i
  have := q.prod (point_mem_convexHull p) (point_mem_convexHull p') (sub_co _ (.inl rfl)) (sub_co _ (.inr rfl))
  exact ⟨by rw [this.2.2, a, ← t.2], by rw [this.2.1, o, t.1, add_zero]⟩
omit h in
theorem w_mean {e' : ℕ → c.Fm σ'} {f' : ℕ → ℕ → σ' → NameSampleSpace → ℤ} (h : ∀ n, c.Sm' (σ := σ ⊕ Fin n × σ') (fun j => Sum.elim (e j) fun p => e' p.1 j p.2)
    fun j => Sum.elim (f j) fun p => f' p.1 j p.2) (p : c.Pv Y) {V : ℕ → Vr Δ} {Θ : ℕ → ℕ → Type} {R : ∀ a, Vr (Θ a)} {B : ℝ}
    (q : ∀ a, c.Pv (V a) ∧ nrm (pp v (V a)) ^ 2 ≤ B ∧ ∀ᶠ j in c.UU, Indep (V a j) (R a j) ∧ FunOf (Y j) (R a j) ∧ ∀ b < a, FunOf (V b j) (R a j)) :
    InClosedConvexHull (fun a => (pp v Y ⊞₂ xa v e f) ⊞₂ (pp v (V a) ⊞₂ xa v (e' a) (f' a))) (pp v Y ⊞₂ xa v e f) := by
  have t : ∀ a, ∃ C, IsClosedUnderAddSmul C ∧ pp v Y ⊞₂ xa v e f ∈ C ∧ (∀ b < a, pp v (V b) ⊞₂ xa v (e' b) (f' b) ∈ C) ∧
      (∀ z ∈ C, ip (pp v (V a) ⊞₂ xa v (e' a) (f' a)) z = 0) ∧ nrm (pp v (V a) ⊞₂ xa v (e' a) (f' a)) ^ 2 ≤ B + card σ' * al c := fun a => by
    obtain ⟨C, c₁, c₂, c₃⟩ := pt_perp (S := c.K.S) (ι := WindowMonomialIndex v) (small_of_variable_property (q a).1) ((q a).2.2.mono fun _ a => a.1)
    have s := h (a + 1)
    have r := rx H I s
    set a' := a1 v (σ := σ ⊕ Fin (a + 1) × σ') (fun j => Sum.elim (e j) fun p => e' p.1 j p.2) fun j => Sum.elim (f j) fun p => f' p.1 j p.2
    have j : ∀ b : Fin (a + 1), Function.Injective fun α : σ' => (.inr (b, α) : σ ⊕ Fin (a + 1) × σ') := fun b _ _ e => by simpa using e
    have m := fun b => xa_sub H I s (j b)
    have m₀ := xa_sub H I s Sum.inl_injective
    have o : ∀ y : _ × _, (∀ α, y.1 ≠ Sum.inr (.last a, α)) → ip (xa v (e' a) (f' a)) (a' y) = 0 := fun y n => (coneInner_comm _ _).trans
      (((m (.last a)).2 _ (sub_co _ ⟨y, rfl⟩)).trans (Finset.sum_eq_zero fun z _ => r.flat.2 _ _ fun e => n _ (congrArg Prod.fst e)))
    refine ⟨{z | ∃ p ∈ C ∩ co (Pts v), ∃ x ∈ co (Set.range a'), ip (xa v (e' a) (f' a)) x = 0 ∧ z = p ⊞₂ x},
      ⟨⟨0, ⟨c₁.zero, (cone_convexHull _).zero⟩, 0, (cone_convexHull _).zero, by simp, by simp⟩, ?_, ?_⟩,
      ⟨_, ⟨c₃ (small_of_variable_property p) ((q a).2.2.mono fun _ a => a.2.1), point_mem_convexHull p⟩, _, m₀.1, (m₀.2 _ (m (.last a)).1).trans (Finset.sum_eq_zero fun z _ => o _ (by simp)), rfl⟩,
      fun b l => ⟨_, ⟨c₃ (small_of_variable_property (q b).1) ((q a).2.2.mono fun _ a => a.2.2 b l), point_mem_convexHull (q b).1⟩, _, (m ⟨b, by omega⟩).1,
        ((m _).2 _ (m (.last a)).1).trans (Finset.sum_eq_zero fun z _ => o _ (by simp [Fin.ext_iff, l.ne])), rfl⟩, ?_,
      ((w_nrm H I (equivalentSums_comp_injective s (j (.last a))) (point_mem_convexHull (q a).1)).2).trans_le (by linarith [(q a).2.1])⟩
    · rintro t _ ⟨p, a, x, b, d, rfl⟩
      exact ⟨_, ⟨c₁.smul t a.1, (cone_convexHull _).smul t a.2⟩, _, (cone_convexHull _).smul t b, by rw [coneInner_smul_right, d, mul_zero], smul_box _ _ _⟩
    · rintro _ ⟨p, a, x, b, d, rfl⟩ _ ⟨p', a', x', b', d', rfl⟩
      exact ⟨_, ⟨c₁.box a.1 a'.1, (cone_convexHull _).box a.2 a'.2⟩, _, (cone_convexHull _).box b b', (r.flat.1.inner_box_add_of_flat b b' (m (.last _)).1).trans (by
        rw [← add_zero 0]; exact congrArg₂ _ d d'), (r.perp.symm.prod a.2 a'.2 b b').2.2⟩
    · rintro _ ⟨p, a', x, b, d, rfl⟩
      exact (r.perp.symm.prod (point_mem_convexHull (q a).1) a'.2 (m (.last _)).1 b).2.1.trans (by rw [← add_zero 0]; exact congrArg₂ _ (c₂ p a'.1) d)
  choose C t using t
  exact inClosedConvexHull_of_bounds (fun a => by rw [coneInner_comm, HadamardCones.inner_box_self₄, coneInner_comm, (t a).2.2.2.1 _ (t a).2.1, add_zero]) fun n => (mean_le n fun a _ => t a).1

end TranscendenceDegreeOne.E.Ca
