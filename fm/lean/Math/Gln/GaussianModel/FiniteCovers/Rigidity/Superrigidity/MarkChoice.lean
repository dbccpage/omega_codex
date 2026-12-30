import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.PossibleValues
import Gln.GaussianModel.FiniteCovers.Shadows.Defs
import Gln.GaussianModel.FiniteCovers.Averages.Calculus

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology

variable {ι F X : Type} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace X]

theorem measurable_pick {g : F → X → ℝ} {τ : X → F} (h : ∀ t, Measurable (g t)) (m : Measurable τ) : Measurable fun x => g (τ x) x :=
  (measurable_from_prod_countable_right (f := uncurry g) h).comp (m.prodMk measurable_id)

theorem bddReal_pick {g : F → X → ℝ} {τ : X → F} (h : ∀ t, BddReal (g t)) (m : Measurable τ) : BddReal fun x => g (τ x) x := by
  choose B b using fun t => (h t).2
  exact ⟨measurable_pick (h · |>.1) m, (Finite.exists_le B).imp fun _ l x => (b _ x).trans (l _)⟩

theorem exists_least [Nonempty F] {g : F → X → ℝ} (h : ∀ t, Measurable (g t)) : ∃ τ : X → F, Measurable τ ∧ ∀ t x, g (τ x) x ≤ g t x := by
  suffices ∀ s : Finset F, ∃ τ : X → F, Measurable τ ∧ ∀ t ∈ s, ∀ x, g (τ x) x ≤ g t x by simpa using this .univ
  refine Finset.cons_induction ⟨fun _ => Classical.arbitrary F, measurable_const, by simp⟩ fun a s _ ⟨τ, m, l⟩ =>
    ⟨fun x => if g a x ≤ g (τ x) x then a else τ x, .ite (measurableSet_le (h a) (measurable_pick h m)) measurable_const m, by grind⟩

variable {L : Lin} [World L] {Z : Flow} (W : Loads Z ι) {σ : ι → Z → F} {m : F → ι → Z → L.SubspaceFlag} {κ : Z → ℝ} {ε : ℝ}

theorem bddFlags_pick {g : F → X → L.SubspaceFlag} {τ : X → F} (h : ∀ t, BddFlags (g t)) (m : Measurable τ) : BddFlags fun x => g (τ x) x :=
  .of_le (.choice (h · |>.1) m) (fun _ => le_rfl) (bddReal_pick (h · |>.norm) m)

open Classical in
@[simps -fullyApplied] def pick (k : ∀ i, Measurable (σ i)) : Loads Z (ι × F) where
  index := W.index ×ˢ .univ
  κ p := {ζ | σ p.1 ζ = p.2}.indicator (W.κ p.1)
  price := W.price
  confined _ := (W.confined _).indicator (k _ (.singleton _))
  nonneg _ := Set.indicator_nonneg fun _ _ => W.nonneg ..
  price_pos := W.price_pos
  leStrengthBoundPrice ζ := by simpa [Finset.sum_product, Set.indicator_apply] using W.leStrengthBoundPrice ζ

theorem sum_pick (k : ∀ i, Measurable (σ i)) (i ζ) : ∑ t, (pick W k).κ (i, t) ζ = W.κ i ζ := by classical simp [Set.indicator_apply]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z)

theorem mixed_pick (k : ∀ i, Measurable (σ i)) (h : ∀ t i, BddFlags (m t i)) (t z) :
    T.mixed (pick W k) (fun p => m p.2 p.1) t z = T.mixed W (fun i ζ => m (σ i ζ) i ζ) t z := by
  classical
  refine (T.isAverage _ (fun _ => h _ _) t z).unique (T.isAverage W (fun i => bddFlags_pick (h · i) (k i)) t z) fun y _ => ?_
  simp only [Frobenius.gain, pick_index, pick_price, Finset.sum_product, Frobenius.respond]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ fun a _ => T.integrable_respond ((pick W k).confined (i, a)) (h a i) z y]; simp [Set.indicator_apply]

theorem exists_gains [Principle T] (C : ℝ) (p : 0 < ε) : ∃ ρ > 0, ∀ (ι F : Type) [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F]
    (W : Loads Z ι) (s) (m : F → ι → Z → L.SubspaceFlag) (κ) (z : ℕ → Z) (τ : ℕ → Z → F), (∀ i, W.κ i = κ) → Continuous κ → (∀ ζ, κ ζ ≤ C) →
    (∀ ζ, κ ζ ≠ 0 → |Z.pos ζ| ≤ C) → s ⊆ W.index → s.card * Fintype.card F ≤ C → (W.index.card * C + 1) ^ 8 ≤ ρ * W.price →
    (∀ t, ConstantMarks C (m t)) → (∀ t i, Continuous fun ζ => Sq.mk (m t i ζ)) → (∀ i ∉ s, ∀ t t', m t i = m t' i) →
    Tendsto (fun j => Z.pos (z j)) atTop atTop → (∀ j, Measurable (τ j)) → ∃ (g₀ : ℝ) (g : F → Z → ℝ), (∀ t, Continuous (g t) ∧ BddReal (g t)) ∧
      (∃ᶠ j in atTop, ‖T.mixed W (fun i ζ => m (τ j ζ) i ζ) (Z.pos (z j)) (z j)‖ ^ 2 ≤ g₀ + T.total (fun ζ => κ ζ * g (τ j ζ) ζ) (z j) + ε) ∧
        ∀ τ : Z → F, Measurable τ → g₀ + ∫ ζ, κ ζ * g (τ ζ) ζ ≤ T.remoteBandCoherence W fun i ζ => m (τ ζ) i ζ := by
  classical
  obtain ⟨ρ, q, P⟩ := Principle.out (T := T) C p
  refine ⟨ρ, q, fun ι F _ _ _ ⟨t₀⟩ W s m κ z τ e k b sup sub card price h c same r M => ?_⟩
  have S {τ : Z → F} (h : Measurable τ) (i) : Measurable fun ζ => if i ∈ s then τ ζ else t₀ := .ite (.const _) h measurable_const
  have n ζ {i} (_ : i ∈ W.index) : 0 ≤ κ ζ := e i ▸ W.nonneg i ζ
  have V {τ} (h : Measurable τ) : (pick W (S (measurable_const (a := t₀)))).Varies (s ×ˢ .univ) C (pick W (S h)) :=
    ⟨rfl, rfl, by simp +contextual, fun ζ i => by
      simpa [e] using (Set.indicator_le_self' (fun ζ _ => n ζ (sub (Finset.mem_product.1 i).1)) ζ).trans (b ζ),
      fun _ i => sup _ fun o => i (by simp [e, o])⟩
  have E {τ} (M : Measurable τ) (t z) : T.mixed (pick W (S M)) (fun p => m p.2 p.1) t z = T.mixed W (fun i ζ => m (τ ζ) i ζ) t z := by
    rw [mixed_pick W T _ (h · |>.bddFlags)]; congr 1; ext i ζ : 2; split_ifs with o; exacts [rfl, congrFun (same i o _ _) ζ]
  obtain ⟨g₀, g, G, f, l⟩ := P _ _ _ (fun p : ι × F => m p.2 p.1) z _ (by
    refine ⟨⟨fun _ => (h _).1 _, fun _ => (h _).2 _, fun _ => (h _).3 _, fun _ => (h _).4 _⟩, Finset.product_subset_product_left sub, by simpa,
      fun _ _ => .of_forall fun _ => (c ..).continuousAt, fun i _ _ => .of_forall fun _ => Continuous.continuousAt ?_,
      fun _ _ i => sup _ fun o => i (by simp [e, o]), fun ζ => le_trans ?_ price⟩
    · by_cases o : t₀ = i.2 <;> simp [e, o, k, continuous_const]
    · simp only [pick_index, Finset.sum_product, sum_pick]
      gcongr (?_ + _) ^ _
      · linarith [Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => W.nonneg i ζ]
      · exact (sub_le_self _ (Finset.sum_nonneg fun _ _ => W.nonneg ..)).trans (by simp only [e, Finset.sum_const, nsmul_eq_mul]; gcongr; exact b ζ))
    r fun j => V (M j)
  have B i := (Confined.of_continuous (G i).1 (G i).2).toBddReal
  have sum {τ} (M : Measurable τ) ζ : ∑ i ∈ s ×ˢ .univ, (pick W (S M)).κ i ζ * g i ζ = κ ζ * ∑ i ∈ s, g (i, τ ζ) ζ := by
    simp +contextual [Finset.sum_product, Set.indicator_apply, e, Finset.mul_sum]
  refine ⟨g₀, fun t ζ => ∑ i ∈ s, g (i, t) ζ, fun t => ⟨continuous_finsetSum _ fun _ _ => (G _).1, ?_⟩, f.mono fun j u => ?_, fun τ M => ?_⟩
  · simpa only [Finset.sum_fn] using Finset.sum_induction (s := s) (fun i => g (i, t)) BddReal (fun _ _ => .add) (.const 0) fun _ _ => B _
  · simp only [E (M j), Frobenius.total] at u ⊢
    rw [← integral_finsetSum _ fun i _ => T.integrable_total ((Loads.confined _ i).mul (B i)) _] at u; simpa only [sum (M j)] using u
  · have u := l _ (V M)
    rw [← integral_finsetSum _ fun i _ => ((Loads.confined _ i).mul (B i)).integrable_volume] at u; simpa only [sum M, Frobenius.remoteBandCoherence, E M] using u

variable {T} {𝕜 : Type} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {z : ℕ → Z} {ψ : ℕ → Z → 𝕜} {φ : Z → 𝕜}

theorem Possible.exists_choice (h : Possible T z ψ φ) (k : IsRegion κ) (r : Tendsto (fun j => Z.pos (z j)) atTop atTop) (p : 0 < ε) :
    ∃ η > 0, ∀ (F : Type) [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F] (v : F → 𝕜) (g : F → Z → ℝ) (τ : ℕ → Z → F)
    (S : ℕ → Set Z) (x : ℝ), (∀ t, Continuous (g t) ∧ BddReal (g t)) → (∀ j, Measurable (τ j)) → (∀ j, MeasurableSet (S j)) →
    Tendsto (fun j => T.total (fun ζ => κ ζ * (S j).indicator 1 ζ) (z j)) atTop (𝓝 0) → (∀ j, ∀ ζ ∉ S j, dist (v (τ j ζ)) (ψ j (ζ * z j)) ≤ η) →
    (∃ᶠ j in atTop, x ≤ T.total (fun ζ => κ ζ * g (τ j ζ) ζ) (z j) + η) → (∀ τ : Z → F, Measurable τ → ∫ ζ, κ ζ * g (τ ζ) ζ ≤ x) →
      ∃ τ : Z → F, Measurable τ ∧ x + ∫ ζ, κ ζ * min (dist (v (τ ζ)) (φ ζ)) 1 ≤ (∫ ζ, κ ζ * g (τ ζ) ζ) + ε := by
  obtain ⟨η, q, P⟩ := h.le k _ (half_pos p)
  obtain ⟨a, o, a₁, a₂⟩ : ∃ a > 0, 5 * a ≤ η ∧ 5 * a ≤ ε := ⟨min η ε / 5, by positivity, by grind, by grind⟩
  refine ⟨a, o, fun F _ _ _ _ v g τ S x G M m rare near often best => ?_⟩
  have K := Confined.of_continuous k.smooth.continuous k.compact
  obtain ⟨σ, s, top⟩ := exists_least fun t => (G t).2.1.neg
  simp only [Pi.neg_apply, neg_le_neg_iff] at top
  have B {τ : Z → F} (h : Measurable τ) := bddReal_pick (G · |>.2) h
  have C : Continuous fun ζ => g (σ ζ) ζ := (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => (G t).1).congr fun ζ =>
    le_antisymm (Finset.sup'_le _ _ fun t _ => top t ζ) (Finset.le_sup' (g · ζ) (Finset.mem_univ _))
  have lim := ((T.tendsto_total (K.mul (B s)) (.of_forall fun _ => (k.smooth.continuous.mul C).continuousAt)).comp
    (tendsto_comap_iff.2 r)).eventually_le_const (lt_add_of_pos_right _ o)
  let f t ζ y := g (σ ζ) ζ - g t ζ + min (dist (v t) y) 1
  let H ζ y := Finset.univ.inf' Finset.univ_nonempty (f · ζ y)
  have le t ζ y : H ζ y ≤ f t ζ y := Finset.inf'_le _ (Finset.mem_univ t)
  have nn ζ y : 0 ≤ H ζ y := Finset.le_inf' _ _ fun t _ => add_nonneg (sub_nonneg.2 (top t ζ)) (by positivity)
  have small := P H (fun y => .finset_inf'_apply _ fun t _ => (C.sub (G t).1).add continuous_const)
    (fun ζ => .of_le_add fun y y' => by
      obtain ⟨t, -, e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (f · ζ y')
      refine (le t ζ y).trans ?_; simp only [H, e]; simp only [f]; have := dist_triangle_right (v t) y y'; have := dist_nonneg (x := y) (y := y')
      rcases min_cases (dist (v t) y') 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [min_le_left (dist (v t) y) 1, min_le_right (dist (v t) y) 1])
    (fun ζ y => ⟨nn ζ y, (le (σ ζ) ζ y).trans (by simp [f])⟩) (often.mp (by
      filter_upwards [lim, rare.eventually_le_const o, ((T.tendsto_total K (.of_forall fun _ => k.smooth.continuous.continuousAt)).comp
        (tendsto_comap_iff.2 r)).eventually_le_const (k.integral.trans_lt one_lt_two)] with j lim rare two often
      have I : BddReal ((S j).indicator 1) := (BddReal.const 1).indicator (m j)
      have J := K.mul ((I.mul (.const 1)).add (.const a))
      have : T.total (fun ζ => κ ζ * H ζ (ψ j (ζ * z j))) (z j) ≤ T.total (fun ζ => κ ζ * g (σ ζ) ζ - κ ζ * g (τ j ζ) ζ + κ ζ * ((S j).indicator 1 ζ * 1 + a)) (z j) :=
        integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (k.nonneg _) (nn ..)) (T.integrable_total (((K.mul (B s)).sub (K.mul (B (M j)))).add J) _)
          (.of_forall fun ω => by
            dsimp only; generalize T.θ ω * (z j)⁻¹ = ζ
            rw [← mul_sub, ← mul_add]; refine mul_le_mul_of_nonneg_left ((le (τ j ζ) ..).trans (add_le_add le_rfl ?_)) (k.nonneg _)
            by_cases i : ζ ∈ S j <;> simp [i, o.le, near j ζ])
      rw [T.total_add ((K.mul (B s)).sub (K.mul (B (M j)))) J, T.total_sub (K.mul (B s)) (K.mul (B (M j)))] at this
      simp only [mul_add, mul_one, comp_apply] at this lim two
      rw [T.total_add (K.mul I) (K.mul (.const a)), T.total_mul_const] at this
      nlinarith [best σ s]))
  have d t : BddReal fun ζ => min (dist (v t) (φ ζ)) 1 :=
    ⟨((continuous_const.dist continuous_id).measurable.comp h.measurable).min measurable_const, 1, fun _ => (abs_of_nonneg (by positivity)).trans_le (min_le_right ..)⟩
  obtain ⟨χ, c, least⟩ := exists_least (g := fun t ζ => f t ζ (φ ζ)) fun t => (((B s).sub (G t).2).add (d t)).1
  have e ζ : H ζ (φ ζ) = f (χ ζ) ζ (φ ζ) := (le ..).antisymm (Finset.le_inf' _ _ fun t _ => least t ζ)
  simp only [e, f, mul_add, mul_sub] at small
  rw [integral_add ((K.mul (B s)).sub (K.mul (B c))).integrable_volume (K.mul (bddReal_pick d c)).integrable_volume,
    integral_sub (K.mul (B s)).integrable_volume (K.mul (B c)).integrable_volume] at small
  obtain ⟨j, often, lim⟩ := (often.and_eventually lim).exists
  simp only [comp_apply] at lim
  exact ⟨χ, c, by linarith [T.total_mono (K.mul (B (M j))) (K.mul (B s)) (fun ζ => mul_le_mul_of_nonneg_left (top _ ζ) (k.nonneg ζ)) (z j)]⟩

end FiniteCoverTheory.Rigid
