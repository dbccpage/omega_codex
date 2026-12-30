import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace SeparatedConfigurationPath
open NestedConfigurationExpansion Filter Topology

theorem exists_path_preserving_coincidences (cn : ConfigurationFact) {I : Type} [Finite I] (f g : I → ℂ) (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ p : unitInterval → I → ℂ, Continuous p ∧ p 0 = f ∧ p 1 = g ∧
      ∀ t i j, p t i = p t j ↔ f i = f j := by
  let J := Quotient (Setoid.ker f)
  have : Finite J := Quotient.finite _
  have := (cn J).1
  let a : PlaneConfiguration J := ⟨Quotient.lift f (fun _ _ e => e), by
    rintro ⟨i⟩ ⟨j⟩ e
    exact Quotient.sound e⟩
  let b : PlaneConfiguration J := ⟨Quotient.lift g (fun _ _ e => (h _ _).1 e), by
    rintro ⟨i⟩ ⟨j⟩ e
    exact Quotient.sound ((h _ _).2 e)⟩
  let γ := PathConnectedSpace.somePath a b
  refine ⟨fun t i => (γ t).1 (Quotient.mk _ i), ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp γ.continuous)
  · funext i
    beta_reduce
    rw [γ.source]; rfl
  · funext i
    beta_reduce
    rw [γ.target]; rfl
  · intro t i j
    exact (γ t).2.eq_iff.trans Quotient.eq

theorem pth (cn : ConfigurationFact) {I : Type} [Finite I] (S : Set I) (f g : I → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, f i = f j ↔ g i = g j) :
    ∃ p : unitInterval → I → ℂ, Continuous p ∧ p 0 = f ∧ (∀ i ∈ S, p 1 i = g i) ∧
      ∀ t, ∀ i ∈ S, ∀ j ∈ S, p t i = p t j ↔ f i = f j := by
  classical
  obtain ⟨p, hc, h0, h1, hk⟩ := exists_path_preserving_coincidences cn (fun i : S => f i) (fun i : S => g i)
    (fun i j => h i i.2 j j.2)
  refine ⟨fun t i => if hi : i ∈ S then p t ⟨i, hi⟩ else f i, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : i ∈ S
    · simp only [dif_pos hi]; exact (continuous_apply _).comp hc
    · simp only [dif_neg hi]; exact continuous_const
  · funext i
    by_cases hi : i ∈ S <;> simp [hi, h0]
  · intro i hi
    simp [hi, h1]
  · intro t i hi j hj
    simp only [dif_pos hi, dif_pos hj]
    exact hk t _ _

theorem tgt {I : Type} (o : I ↪ ℝ) (L : List (Set I)) (hI : ∀ A ∈ L, Itv o A) (A : Set I)
    (f : I → ℂ) (hf : ∀ i ∈ A, ∀ j ∈ A, f i = f j ↔ Sib L A i j) :
    ∃ g : I → ℝ, ∀ i ∈ A, ∀ j ∈ A, (f i = f j ↔ (g i : ℂ) = g j) ∧
      (f i ≠ f j → o i < o j → g i < g j) := by
  classical
  have cv : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, f i = f k → o i ≤ o j → o j ≤ o k → f i = f j := by
    intro i hi j hj k hk e h1 h2
    rcases (hf i hi k hk).1 e with rfl | ⟨B, hB, hBA, hiB, hkB⟩
    · rw [o.injective (le_antisymm h1 h2)]
    · exact (hf i hi j hj).2 (Or.inr ⟨B, hB, hBA, hiB, hI B hB i hiB k hkB j h1 h2⟩)
  have ex : ∀ v : ℂ, ∃ x : ℝ, (∃ i ∈ A, f i = v) → ∃ r ∈ A, f r = v ∧ x = o r := by
    intro v
    by_cases h : ∃ i ∈ A, f i = v
    · obtain ⟨i, hi, e⟩ := h
      exact ⟨o i, fun _ => ⟨i, hi, e, rfl⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using ex
  refine ⟨fun i => x (f i), fun i hi j hj => ?_⟩
  obtain ⟨r, hr, er, xr⟩ := hx (f i) ⟨i, hi, rfl⟩
  obtain ⟨s, hs, es, xs⟩ := hx (f j) ⟨j, hj, rfl⟩
  refine ⟨⟨fun e => by simp only [e], fun e => ?_⟩, fun ne lt => ?_⟩
  · have e' : x (f i) = x (f j) := Complex.ofReal_injective e
    rw [xr, xs] at e'
    rw [← er, ← es, o.injective e']
  · show x (f i) < x (f j)
    rw [xr, xs]
    have h1 : o r < o j := by
      by_contra h
      exact ne (cv i hi j hj r hr er.symm lt.le (not_lt.1 h))
    by_contra h
    have := cv s hs r hr j hj es (not_lt.1 h) h1.le
    exact ne (er.symm.trans (this.symm.trans es))

theorem sm (u v : unitInterval → ℝ) (hu : Continuous u) (hv : Continuous v) (h : ∀ t, 0 < v t) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t, u t * ε < v t := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε (t : unitInterval) => u t * ε < v t) (fun t _ => by
      refine (isOpen_lt (f := fun z : ℝ × unitInterval => u z.2 * z.1) (g := fun z => v z.2)
        (by fun_prop) (by fun_prop)).mem_nhds ?_
      simpa using h t)
  exact this.mono fun ε h t => h t trivial

theorem eps {I : Type} [Finite I] (L : List (Set I)) (p : unitInterval → Set I → I → ℂ)
    (hp : Continuous p) (ha : ∀ t, Adm L (p t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ t, Tm L (p t) (fun _ => (ε : ℂ)) := by
  classical
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ (A A' : Set I) (i j k : I),
      (A ∈ nd L ∧ j ∈ A ∧ k ∈ A ∧ ¬ Sib L A j k) →
      ∀ t, 16 * ((nd L).card : ℝ) * ‖p t A' i‖ * ε < ‖p t A j - p t A k‖ := by
    simp only [eventually_all]
    rintro A A' i j k ⟨hA, hj, hk, hs⟩
    refine sm _ _ (by fun_prop) (by fun_prop) fun t => ?_
    exact norm_pos_iff.2 (sub_ne_zero.2 fun e => hs ((ha t A hA j hj k hk).1 e))
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, ⟨e0, e1⟩, h⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε, e0, e1, fun t => ⟨fun _ => Complex.ofReal_ne_zero.2 e0.ne', ?_⟩⟩
  intro A hA A' hA' hlt i hi j hj k hk _ hs
  refine le_trans ?_ (h A A' i j k ⟨hA, hj, hk, hs⟩ t).le
  rw [norm_mul, ← mul_assoc, Finset.prod_const, norm_pow, Complex.norm_real, Real.norm_of_nonneg e0.le]
  refine mul_le_mul_of_nonneg_left (pow_le_of_le_one e0.le e1.le ?_) (by positivity)
  refine Finset.card_ne_zero.2 ⟨A', ?_⟩
  simp only [Finset.mem_filter]
  exact ⟨hA', subset_rfl, hlt⟩

theorem pos (x y : ℝ) (h : 8 * ‖(x : ℂ) - y‖ ≤ ‖(y : ℂ)‖) (hy : y < 0) : x < 0 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg hy] at h
  have := le_abs_self (x - y)
  linarith

end SeparatedConfigurationPath
open NestedConfigurationExpansion SeparatedConfigurationPath

theorem SeparatedConfigurationPath.main (cn : ConfigurationFact) (s1 : WindingAndOrder.S1) : WindingAndOrder.S3 := by
  classical
  intro I _ o L c hL hI hA hT b hb
  have ex : ∀ A : Set I, ∃ (g : I → ℝ) (p : unitInterval → I → ℂ), Continuous p ∧ p 0 = c A ∧
      (A ∈ nd L → (∀ i ∈ A, p 1 i = g i) ∧
      (∀ t, ∀ i ∈ A, ∀ j ∈ A, p t i = p t j ↔ c A i = c A j) ∧
      ∀ i ∈ A, ∀ j ∈ A, c A i ≠ c A j → o i < o j → g i < g j) := by
    intro A
    by_cases h : A ∈ nd L
    · obtain ⟨g, hg⟩ := tgt o L hI A (c A) (hA A h)
      obtain ⟨p, h1, h2, h3, h4⟩ := pth cn A (c A) (fun i => g i) fun i hi j hj => (hg i hi j hj).1
      exact ⟨g, p, h1, h2, fun _ => ⟨h3, h4, fun i hi j hj => (hg i hi j hj).2⟩⟩
    · exact ⟨0, fun _ => c A, continuous_const, rfl, fun h' => (h h').elim⟩
  choose g p0 hc h0 hr using ex
  let p : unitInterval → Set I → I → ℂ := fun t A => p0 A t
  have hp : Continuous p := continuous_pi hc
  have hp0 : p 0 = c := funext h0
  have ha : ∀ t, Adm L (p t) := fun t A h i hi j hj =>
    ((hr A h).2.1 t i hi j hj).trans (hA A h i hi j hj)
  obtain ⟨ε, e0, e1, hε⟩ := eps L p hp ha
  let X : Set ((Set I → I → ℂ) × ℝ) := {x | Adm L x.1 ∧ Tm L x.1 fun _ => (x.2 : ℂ)}
  have j1 : JoinedIn X (c, ε) (p 1, ε) :=
    ⟨⟨⟨fun t => (p t, ε), by fun_prop⟩, by simp [hp0], rfl⟩, fun t => ⟨ha t, hε t⟩⟩
  have j2 : JoinedIn X (c, ε) (c, 1) := by
    refine ⟨⟨⟨fun t => (c, ε + t * (1 - ε)), by fun_prop⟩, by simp, by simp⟩,
      fun t => ⟨hA, hT _ fun _ => ?_⟩⟩
    have t0 := t.2.1
    have t1 := t.2.2
    have : 0 < ε + t * (1 - ε) := by nlinarith
    show ((ε + t * (1 - ε) : ℝ) : ℂ) ≠ 0 ∧ ‖((ε + t * (1 - ε) : ℝ) : ℂ)‖ ≤ 1
    refine ⟨Complex.ofReal_ne_zero.2 this.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg this.le]
    nlinarith
  obtain ⟨γ, hγ⟩ := j1.symm.trans j2
  have γc := γ.continuous
  have S := fun t => s1 I L _ _ hL (hγ t).1 (hγ t).2
  have S0 := s1 I L _ _ hL (ha 1) (hε 1)
  have hs : ∀ A, ∃ r : ℝ, 0 < r ∧ scale₃ L (fun _ => (ε : ℂ)) A = r := fun A =>
    ⟨ε ^ _, pow_pos e0 _, by rw [scale₃, Finset.prod_const, Complex.ofReal_pow]⟩
  choose r r0 hs using hs
  have hF : ∀ i, ∃ x : ℝ, F L (p 1) (fun _ => (ε : ℂ)) i = x := by
    intro i
    refine ⟨∑ A ∈ (nd L).filter (i ∈ ·), g A i * r A, ?_⟩
    rw [F, Complex.ofReal_sum]
    refine Finset.sum_congr (by congr) fun A h => ?_
    rw [Finset.mem_filter] at h
    rw [hs, Complex.ofReal_mul]
    exact congrArg (· * _) ((hr A h.1).1 i h.2)
  choose x hx using hF
  have mono : ∀ i j, o i < o j → x i < x j := by
    intro i j h
    obtain ⟨A, hAn, hi, hj, hS, -, he⟩ := S0.1 i j (fun e => by simp [e] at h)
    have a1 : p 1 A i = g A i := (hr A hAn).1 i hi
    have a2 : p 1 A j = g A j := (hr A hAn).1 j hj
    have a3 := (hr A hAn).2.2 i hi j hj (fun e => hS ((hA A hAn i hi j hj).1 e)) h
    rw [hx, hx, hs, a1, a2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at he
    have := pos _ _ he (mul_neg_of_pos_of_neg (r0 A) (sub_neg.2 a3))
    linarith
  have inj : Function.Injective x := fun i j e => S0.2.1 (by rw [hx, hx, e])
  refine ⟨⟨x, inj⟩, ⟨⟨fun t => ⟨_, (S t).2.1⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold F scale₃
    fun_prop
  · refine Subtype.ext (funext fun i => ?_)
    show F L (γ 0).1 (fun _ => ((γ 0).2 : ℂ)) i = x i
    rw [γ.source, hx]
  · refine Subtype.ext (funext fun i => ?_)
    show F L (γ 1).1 (fun _ => ((γ 1).2 : ℂ)) i = b.1 i
    rw [γ.target, hb]
    rfl
  · intro i j
    refine ⟨mono i j, fun h => ?_⟩
    have h : x i < x j := h
    rcases lt_trichotomy (o i) (o j) with h' | h' | h'
    · exact h'
    · rw [o.injective h'] at h; exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (mono _ _ h')).elim
  · intro A hAL
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
    · exact ⟨0, fun s i hi => hi.elim⟩
    have hn : A ∈ nd L := by simp [nd, hAL]
    refine ⟨⟨fun t => wc L (γ t).1 (fun _ => ((γ t).2 : ℂ)) A a, ?_⟩, fun s i hi k hk =>
      (S s).2.2.2.2.1 A hn a haA i hi k hk⟩
    unfold wc scale₃
    fun_prop

end PadicSections.GrothendieckTeichmullerTheory
