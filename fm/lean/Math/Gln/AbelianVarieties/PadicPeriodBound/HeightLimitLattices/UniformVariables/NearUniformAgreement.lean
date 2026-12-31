import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.FlatsAndTails

open Fintype Finset
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Nm
open AbcFoundations HCone Classical
variable {F : Type} [Field F] {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

theorem unif_fst (k : ℕ) : Unif (Prod.fst : Γ × Fin k → Γ) := fun a b => by
  refine Finset.card_bijective (Prod.map (Equiv.swap a b) id) ((Equiv.swap a b).bijective.prodMap Function.bijective_id) fun w => ?_
  simp [Equiv.swap_apply_eq_iff]

theorem couple [Nonempty Ω] {f : Ω → Γ} {ε : ℝ} (hd : card Γ ∣ card Ω) (h : IsNearUniform ε f) :
    ∃ f' : Ω → Γ, Unif f' ∧ FiniteEntropy₂.pr (fun ω => f ω ≠ f' ω) ≤ ε := by
  obtain ⟨k, hk⟩ := hd
  have k0 : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hk
  have : Nonempty (Fin k) := ⟨⟨0, k0⟩⟩
  have ex : ∀ a, ∃ (s : Finset Ω) (j : Ω → Fin k), s ⊆ univ.filter (fun ω => f ω = a) ∧
      s.card = min (univ.filter fun ω => f ω = a).card k ∧ Set.InjOn j s := fun a => by
    obtain ⟨s, h1, h2⟩ := Finset.exists_subset_card_eq (s := univ.filter fun ω => f ω = a) (min_le_left _ k)
    obtain ⟨j⟩ : Nonempty (s ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simp [h2])
    refine ⟨s, Function.extend Subtype.val j (fun _ => ⟨0, k0⟩), h1, h2, fun x hx y hy e => ?_⟩
    rw [show x = (⟨x, hx⟩ : s).1 from rfl, show y = (⟨y, hy⟩ : s).1 from rfl, Subtype.val_injective.extend_apply,
      Subtype.val_injective.extend_apply] at e
    exact congrArg Subtype.val (j.injective e)
  choose s j hs hc hj using ex
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := (univ : Finset (Γ × Fin k))) (by simpa using hk)
    (s := {ω | ω ∈ s (f ω)}) (f := fun ω => (f ω, j (f ω) ω)) (fun _ _ => by simp) (fun x hx y hy e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      dsimp only at e1 e2
      have hx' : x ∈ s (f x) := hx
      rw [e1] at e2 hx'
      exact hj _ hx' hy e2)
  refine ⟨fun ω => (g ω).1.1, (unif_equiv (g.trans (Equiv.subtypeUnivEquiv mem_univ))).compP (unif_fst k), le_trans ?_ h⟩
  have c0 : (0 : ℝ) < card Ω := by exact_mod_cast Fintype.card_pos
  have hk' : (card Ω : ℝ) = card Γ * k := by exact_mod_cast hk
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have g0 : (card Γ : ℝ) ≠ 0 := fun e => by simp [e] at hk'
  have sub : (univ.filter fun ω => f ω ≠ (g ω).1.1) ⊆ univ.biUnion fun a => (univ.filter fun ω => f ω = a) \ s a := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_sdiff] at hω ⊢
    exact ⟨_, rfl, fun m => hω (by rw [hg ω m])⟩
  have le : ((univ.filter fun ω => f ω ≠ (g ω).1.1).card : ℝ) ≤
      ∑ a, (((univ.filter fun ω => f ω = a) \ s a).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  unfold FiniteEntropy₂.pr
  rw [div_le_iff₀ c0, Finset.sum_mul]
  refine le_trans (by convert le) (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.cast_card_sdiff (hs a), hc, ← abs_of_pos c0, ← abs_mul, abs_of_pos c0, sub_mul, div_mul_cancel₀ _ c0.ne',
    show 1 / (card Γ : ℝ) * card Ω = k by rw [hk']; field_simp]
  push_cast
  rcases le_total ((univ.filter fun ω => f ω = a).card : ℝ) k with l | l
  · rw [min_eq_left l, sub_self]; exact abs_nonneg _
  · rw [min_eq_right l]; exact le_abs_self _

theorem NU.fst {f : Ω → Γ} {ε : ℝ} {k : ℕ} (hk : k ≠ 0) (h : IsNearUniform ε f) : IsNearUniform ε fun ω : Ω × Fin k => f ω.1 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  have : (univ.filter fun ω : Ω × Fin k => f ω.1 = a) = (univ.filter fun ω => f ω = a) ×ˢ univ := by ext; simp
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [this, card_product, card_prod, card_univ, Fintype.card_fin]
  push_cast
  rw [mul_div_mul_right _ _ k0]

theorem couple' [Nonempty Γ] {w : ℕ} (ν : UniformizingLabelling Ω w) {f : Ω → Γ} {ε : ℝ} (hw : card Γ ≤ w) (h : IsNearUniform ε f) :
    ∃ f' : Ω × Fin w.factorial → Γ, Unif f' ∧ FiniteEntropy₂.pr (fun ω => f ω.1 ≠ f' ω) ≤ ε := by
  have : Nonempty (Ω × Fin w.factorial) := ⟨ν.e 0⟩
  refine couple ?_ (NU.fst w.factorial_ne_zero h)
  rw [card_prod, Fintype.card_fin]
  exact (Nat.dvd_factorial Fintype.card_pos hw).mul_left _

theorem probability_mono_of_imp {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : FiniteEntropy₂.pr p ≤ FiniteEntropy₂.pr q := by
  unfold FiniteEntropy₂.pr
  gcongr
  exact h _

theorem ent_near {I : Finset Name} (e : Wd I ≃ Ω) {f f' : Ω → Γ} {ε : ℝ} (h : FiniteEntropy₂.pr (fun ω => f ω ≠ f' ω) ≤ ε) :
    ent I (vr e (Setoid.ker f ⊓ Setoid.ker f')) - ent I (vr e (Setoid.ker f')) ≤ ε * Real.log (card Γ) + 1 := by
  have h1 := FiniteEntropy₂.fano f f' id
  have h2 : ent I (vr e (Setoid.ker f ⊓ Setoid.ker f')) = FiniteEntropy₂.H fun ω => (f ω, f' ω) := by
    rw [entropy_partitionVariable]
    refine FiniteEntropy₂.H_congr fun a b => ?_
    rw [Quotient.eq, Prod.ext_iff]; rfl
  have h3 : ent I (vr e (Setoid.ker f')) = FiniteEntropy₂.H f' := by
    rw [entropy_partitionVariable]
    exact FiniteEntropy₂.H_congr fun a b => by rw [Quotient.eq]; rfl
  have h4 := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (card Γ))
  have h5 := Real.binEntropy_le_log_two (p := FiniteEntropy₂.pr fun ω => f ω ≠ f' ω)
  rw [h2, h3]
  simp only [FiniteEntropy₂.condH, id] at h1
  linarith [Real.log_two_lt_d9]

theorem dist_near (W : LeveledPartitionPartyModel F) {I : Finset Name} (e : Wd I ≃ Ω) {f f' : Ω → Γ} {ε : ℝ}
    (h : FiniteEntropy₂.pr (fun ω => f ω ≠ f' ω) ≤ ε) : dist (W.F (LeveledPartitionParty.F (vr e (Setoid.ker f)))) (W.F (LeveledPartitionParty.F (vr e (Setoid.ker f')))) ≤
      2 * √(ε * Real.log (card Γ) + 1) := by
  refine (W.dist_F_le (partitionVariable_on e _) (partitionVariable_on e _)).trans ?_
  have h₁ := ent_near e h
  have h₂ := ent_near e (f := f') (f' := f) ((probability_mono_of_imp fun _ => Ne.symm).trans h)
  rw [inf_comm] at h₂
  rw [two_mul]
  exact add_le_add (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)

end HeightLimitLattices.Nm
