import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Filter Topology Multiplicative

private theorem exists_addMonoidHom_apply_ne_zero (F W : Type) [Field F] [AddCommGroup W] [Module F W] (w : W) (h : w ≠ 0) : ∃ m : W →+ F, m w ≠ 0 := by
  obtain ⟨m, hm⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff F w).1 h)
  exact ⟨m.toAddMonoidHom, hm⟩

private theorem exists_additive_on_closedBall_vanishing_on_ball (p : ℕ) [Fact p.Prime] (z₀ : ℂ_[p]) (hz : 0 < ‖z₀‖) : ∃ l : ℂ_[p] → ZMod p, l z₀ ≠ 0 ∧
    (∀ a b, ‖a‖ ≤ ‖z₀‖ → ‖b‖ ≤ ‖z₀‖ → l (a + b) = l a + l b) ∧ ∀ a, ‖a‖ < ‖z₀‖ → l a = 0 := by
  classical
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    have : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  let A : AddSubgroup ℂ_[p] :=
    { carrier := {z | ‖z‖ ≤ ‖z₀‖}
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun ha => by simpa using ha }
  let N : AddSubgroup A :=
    { carrier := {z | ‖z.1‖ < ‖z₀‖}
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simpa using hz
      neg_mem' := fun ha => by simpa using ha }
  have hN : ∀ x : A, p • x ∈ N := fun x => by
    change ‖p • x.1‖ < ‖z₀‖
    rw [nsmul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left x.2 (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left hz hp)
  have h0 : z₀ ∈ A := le_refl ‖z₀‖
  have h1 : (QuotientAddGroup.mk ⟨z₀, h0⟩ : A ⧸ N) ≠ 0 := fun h =>
    lt_irrefl ‖z₀‖ ((QuotientAddGroup.eq_zero_iff _).1 h)
  obtain ⟨m, hm⟩ := @exists_addMonoidHom_apply_ne_zero (ZMod p) (A ⧸ N) _ _ (QuotientAddGroup.zmodModule hN) _ h1
  refine ⟨fun z => if h : z ∈ A then m (QuotientAddGroup.mk ⟨z, h⟩) else 0, by simpa [h0] using hm, fun a b ha hb => ?_, fun a ha => ?_⟩
  · have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    simp only [dif_pos ha', dif_pos hb', dif_pos (add_mem ha' hb')]
    rw [← map_add, ← QuotientAddGroup.mk_add]
    rfl
  · have ha' : a ∈ A := ha.le
    simp only [dif_pos ha']
    rw [(QuotientAddGroup.eq_zero_iff _).2 (show (⟨a, ha'⟩ : A) ∈ N from ha), map_zero]

theorem IB_holds : FinitePointsBoundAlmostInvariant := by
  intro p _ X _ _ _ t S hfin
  have hy : ∀ φ : X →ₜ* Multiplicative (ZMod p), ∃ y, φ y = 1 → ∀ x, φ x = 1 := fun φ => by
    by_cases h : ∀ x, φ x = 1
    · exact ⟨1, fun _ => h⟩
    · obtain ⟨x, hx⟩ := not_forall.1 h
      exact ⟨x, fun h' => absurd h' hx⟩
  choose Y hY using hy
  obtain ⟨n, E, -, hE⟩ := hfin.fin_param
  refine ⟨n, fun j => Y (E j), fun f e c hc he hf hadd hS ht hj => ?_⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : X), trivial⟩ hf.norm.continuousOn
  have hm : ∀ x, ‖f x‖ ≤ ‖f x₀‖ := fun x => hx₀ (Set.mem_univ x)
  by_contra hcon
  have hs : c < ‖f x₀‖ := not_le.1 fun h => hcon fun x => (hm x).trans h
  have hs0 := hc.trans_lt hs
  obtain ⟨l, h0, h1, h2⟩ := exists_additive_on_closedBall_vanishing_on_ball p (f x₀) hs0
  have h3 : ∀ x y, ‖f y - f x‖ < ‖f x₀‖ → l (f y) = l (f x) := fun x y h => by
    have := h1 _ _ h.le (hm x)
    rwa [sub_add_cancel, h2 _ h, zero_add] at this
  have hlc : IsLocallyConstant fun x => ofAdd (l (f x)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ < ‖f x₀‖ :=
      ((hf.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const (by simpa using hs0)
    exact this.mono fun y h => by rw [h3 _ _ h]
  let φ : X →ₜ* Multiplicative (ZMod p) :=
    { MonoidHom.mk' (fun x => ofAdd (l (f x))) (fun a b => by
        rw [hadd, h1 _ _ (hm a) (hm b), ofAdd_add]) with
      continuous_toFun := hlc.continuous }
  have hφ : ∀ x, φ x = ofAdd (l (f x)) := fun _ => rfl
  have hmem : φ ∈ Set.range E := by
    rw [hE]
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [hφ, hφ, h3 x (t x)]
      have : f (t x) - f x = (f (t x) - e * f x) + (e - 1) * f x := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((ht x).trans_lt hs) ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left hs0 he)
    · rw [hφ, h2 _ (by rw [hS x hx]; simpa using hs0), ofAdd_zero]
  obtain ⟨j, hjφ⟩ := hmem
  have := hY φ (by rw [hφ, h2 _ (by rw [← hjφ]; exact (hj j).trans_lt hs), ofAdd_zero]) x₀
  exact h0 (by simpa [hφ] using this)
end ProPGrothendieck.KummerCharacters₂.E
