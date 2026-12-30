import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.ForMathlib.Compatibility.Statements
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem tendsto_majorantNormSq_upper_plane_zero {ζ : ℕ → PlacewiseMatrixTwo F} (hs : IsSiegelStandardSeq ζ) (w : InfinitePlace F) (a : Fin 2 → ℂ) :
    Tendsto (fun m => majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a 0)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn : 0 ≤ euclideanNormSqTwo a := by unfold euclideanNormSqTwo; positivity
  have hR : 0 < 2 * (euclideanNormSqTwo a + 1) / ε := by positivity
  filter_upwards [hs.top w (2 * (euclideanNormSqTwo a + 1) / ε)] with m hm
  have hQ := hs.dom m w
  have hf := quad_nonneg hQ.inv a
  rw [majorantNormSq_fromRows_elim_zero _ hQ, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 := inv_le hQ hR hm a
  set f := quadFormTwo (-(ζ m w + (ζ m w)ᴴ))⁻¹ a
  have h2 : 2 * (euclideanNormSqTwo a + 1) * f ≤ euclideanNormSqTwo a * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
    exact h1
  by_contra hc
  push Not at hc
  nlinarith

theorem q1_lim {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) :
    Tendsto (fun m => ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re) atTop (𝓝 (-2 * (z w).re)) := by
  simp only [diag_re]
  exact ((Complex.continuous_re.tendsto _).comp (hs.lim w)).const_mul _

theorem q0_top {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) :
    Tendsto (fun m => ((-(ζ m w + (ζ m w)ᴴ)) 0 0).re) atTop atTop := by
  simp only [diag_re]
  exact (hs.top w).const_mul_atBot_of_neg (by norm_num)

theorem r_bound {ζ : ℕ → PlacewiseMatrixTwo F} {C : ℝ} (hC : ∀ m w, ‖ζ m w 0 1‖ ≤ C ∧ ‖ζ m w 1 0‖ ≤ C ∧ |(ζ m w 0 0).im| ≤ C)
    (m : ℕ) (w : InfinitePlace F) : ‖(-(ζ m w + (ζ m w)ᴴ)) 0 1‖ ≤ 2 * C := by
  have := off_norm (ζ m w)
  have h1 := (hC m w).1
  have h2 := (hC m w).2.1
  linarith

theorem tendsto_majorantNormSq_upper_line_zero {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) (c : ℂ) :
    Tendsto (fun m => majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim ![c, 0] 0)) atTop (𝓝 0) := by
  set Q : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun m => -(ζ m w + (ζ m w)ᴴ) with hQd
  have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
  set μ := -(z w).re with hμd
  obtain ⟨C, hC⟩ := hs.bdd
  have h1 : ∀ᶠ m in atTop, μ < (Q m 1 1).re :=
    (q1_lim hs w).eventually_const_lt (by rw [hμd]; linarith)
  have hK : 0 ≤ 4 * C ^ 2 / μ := by positivity
  have hT : Tendsto (fun m => hermitianDet₂ (Q m) / (Q m 1 1).re) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(4 * C ^ 2 / μ)) (q0_top hs w))
    filter_upwards [h1] with m hm
    have hq : 0 < (Q m 1 1).re := hμ.trans hm
    rw [le_div_iff₀ hq, hermitianDet₂]
    have hr := r_bound hC m w
    have hr0 := norm_nonneg (Q m 0 1)
    have hr2 : ‖Q m 0 1‖ ^ 2 ≤ 4 * C ^ 2 := by
      have : ‖Q m 0 1‖ ≤ 2 * C := hr
      nlinarith
    have hKq : 4 * C ^ 2 ≤ 4 * C ^ 2 / μ * (Q m 1 1).re := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      have := sq_nonneg C
      nlinarith
    simp only [hQd] at *
    nlinarith
  have e : ∀ m, majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim ![c, 0] 0) =
      2 * ‖c‖ ^ 2 * (hermitianDet₂ (Q m) / (Q m 1 1).re)⁻¹ := by
    intro m
    have hP : (Q m).PosDef := hs.dom m w
    have hD := det_pos' hP
    have I := inv_quad hP ![c, 0]
    simp at I
    rw [majorantNormSq_fromRows_elim_zero _ hP, inv_div, eq_comm, ← mul_div_assoc, div_eq_iff hD.ne']
    simp only [hQd] at *
    linear_combination (-2) * I
  simp only [e]
  have := (tendsto_inv_atTop_zero.comp hT).const_mul (2 * ‖c‖ ^ 2)
  simpa using this

theorem eventually_half_normSq_le_majorantNormSq {ζ : ℕ → PlacewiseMatrixTwo F} (hs : IsSiegelStandardSeq ζ) (w : InfinitePlace F) : ∀ᶠ m in atTop, ∀ a b : Fin 2 → ℂ,
    1 / 2 * euclideanNormSqTwo b ≤ majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b) := by
  filter_upwards [hs.top w 1] with m hm a b
  have h1 := quad_ge hm b
  have h2 := half_quadFormTwo_le_majorantNormSq _ (hs.dom m w) a b
  linarith

theorem majorantNormSq_lower_bounds_klingen {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) : ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ m in atTop, ∀ a b : Fin 2 → ℂ,
      κ * euclideanNormSqTwo b ≤ majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b) ∧
      (b = 0 → κ * ‖a 1‖ ^ 2 ≤ majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b)) := by
  have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
  set μ := -(z w).re with hμd
  obtain ⟨C, hC⟩ := hs.bdd
  have h1 : ∀ᶠ m in atTop, μ < ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re :=
    (q1_lim hs w).eventually_const_lt (by rw [hμd]; linarith)
  have h2 : ∀ᶠ m in atTop, ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re < 3 * μ :=
    (q1_lim hs w).eventually_lt_const (by rw [hμd]; linarith)
  have hκ₀ : 0 < μ / 2 := by positivity
  set κ₀ := μ / 2 with hκd
  set K := (2 * C) ^ 2 / κ₀ with hKd
  have hKκ : K * κ₀ = (2 * C) ^ 2 := by rw [hKd]; field_simp
  have h3 : ∀ᶠ m in atTop, K + κ₀ ≤ ((-(ζ m w + (ζ m w)ᴴ)) 0 0).re :=
    (tendsto_atTop.1 (q0_top hs w)) _
  have hpos : 0 < 2 / (3 * μ) := by positivity
  refine ⟨min (κ₀ / 2) (2 / (3 * μ)), lt_min (by positivity) hpos, ?_⟩
  filter_upwards [h1, h2, h3] with m m1 m2 m3 a b
  have hP : (-(ζ m w + (ζ m w)ᴴ)).PosDef := hs.dom m w
  constructor
  · refine le_trans ?_ (half_quadFormTwo_le_majorantNormSq _ hP a b)
    rw [quad_herm hP.1]
    set Q := -(ζ m w + (ζ m w)ᴴ) with hQd
    have hr : ‖Q 0 1‖ ≤ 2 * C := r_bound hC m w
    have hr0 := norm_nonneg (Q 0 1)
    have hT : |(star (b 0) * Q 0 1 * b 1).re| ≤ ‖b 0‖ * (2 * C) * ‖b 1‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      gcongr
    set T := (star (b 0) * Q 0 1 * b 1).re
    set x := ‖b 0‖ with hx
    set y := ‖b 1‖ with hy
    have hx0 : 0 ≤ x := norm_nonneg _
    have hy0 : 0 ≤ y := norm_nonneg _
    have hT' := (abs_le.1 hT).1
    have h4 : 2 * (x * (2 * C) * y) ≤ K * x ^ 2 + κ₀ * y ^ 2 := by
      have e : κ₀ * (K * x ^ 2 + κ₀ * y ^ 2 - 2 * (x * (2 * C) * y)) = ((2 * C) * x - κ₀ * y) ^ 2 := by
        linear_combination x ^ 2 * hKκ
      have : 0 ≤ κ₀ * (K * x ^ 2 + κ₀ * y ^ 2 - 2 * (x * (2 * C) * y)) := by rw [e]; positivity
      have := nonneg_of_mul_nonneg_right this hκ₀
      linarith
    have hmin : min (κ₀ / 2) (2 / (3 * μ)) ≤ κ₀ / 2 := min_le_left _ _
    have hb : 0 ≤ euclideanNormSqTwo b := by unfold euclideanNormSqTwo; positivity
    have h5 : κ₀ * euclideanNormSqTwo b ≤ (Q 0 0).re * x ^ 2 + (Q 1 1).re * y ^ 2 + 2 * T := by
      unfold euclideanNormSqTwo
      have e1 : (K + κ₀) * x ^ 2 ≤ (Q 0 0).re * x ^ 2 := by gcongr
      have e2 : μ * y ^ 2 ≤ (Q 1 1).re * y ^ 2 := by gcongr
      have e3 : μ = 2 * κ₀ := by rw [hκd]; ring
      nlinarith
    calc min (κ₀ / 2) (2 / (3 * μ)) * euclideanNormSqTwo b ≤ κ₀ / 2 * euclideanNormSqTwo b := by gcongr
      _ ≤ _ := by linarith
  · rintro rfl
    rw [majorantNormSq_fromRows_elim_zero _ hP]
    have i1 := inv_low hP a
    have hf := quad_nonneg hP.inv a
    set f := quadFormTwo (-(ζ m w + (ζ m w)ᴴ))⁻¹ a
    have i2 : ‖a 1‖ ^ 2 ≤ 3 * μ * f := i1.trans (by gcongr)
    calc min (κ₀ / 2) (2 / (3 * μ)) * ‖a 1‖ ^ 2 ≤ 2 / (3 * μ) * (3 * μ * f) := by
          gcongr
          exact min_le_right _ _
      _ = 2 * f := by field_simp

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem norm_ge_one (y : 𝓞 F) (hy : y ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, ‖w.embedding (algebraMap (𝓞 F) F y)‖ ^ 2 := by
  have h := InfinitePlace.prod_eq_abs_norm (algebraMap (𝓞 F) F y)
  have e : ∏ w : InfinitePlace F, ‖w.embedding (algebraMap (𝓞 F) F y)‖ ^ 2 =
      ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F y) ^ w.mult := by
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.norm_embedding_eq, IsTotallyComplex.mult_eq]
  rw [e, h]
  have : (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)
  have e2 : ((Algebra.norm ℚ (algebraMap (𝓞 F) F y) : ℚ) : ℝ) = ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    have := Algebra.coe_norm_int (K := F) y
    rw [show (y : F) = algebraMap (𝓞 F) F y from rfl] at this
    rw [← this]; simp
  rw [Rat.cast_abs, e2]
  exact this

theorem lat_low (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hΛ : Λ.FG) : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Λ, ∀ i, v i ≠ 0 →
    c ≤ ∏ w : InfinitePlace F, ‖w.embedding (v i)‖ ^ 2 := by
  obtain ⟨s, hs⟩ := hΛ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (R := 𝓞 F) (S := F) (nonZeroDivisors (𝓞 F))
    (s ×ˢ (Finset.univ : Finset RankFourIndex)) (fun p => p.1 p.2)
  have hb0 : (b : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b.2
  set β : F := algebraMap (𝓞 F) F (b : 𝓞 F) with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ]; simp [hb0]
  have hI : ∀ v ∈ Λ, ∀ i, ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = β * v i := by
    intro v hv i
    rw [← hs] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hb (x, i) (by simp [Finset.mem_coe.mp hx])
      exact ⟨y, by rw [hy, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨p, hp⟩ := ihx
      obtain ⟨q, hq⟩ := ihy
      exact ⟨p + q, by rw [map_add, hp, hq, Pi.add_apply, mul_add]⟩
    | smul a x _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨a * p, ?_⟩
      rw [map_mul, hp, Pi.smul_apply, Algebra.smul_def]
      ring
  have hP : 0 < ∏ w : InfinitePlace F, ‖w.embedding β‖ ^ 2 :=
    Finset.prod_pos fun w _ => by
      have : w.embedding β ≠ 0 := (map_ne_zero _).mpr hβ0
      positivity
  refine ⟨(∏ w : InfinitePlace F, ‖w.embedding β‖ ^ 2)⁻¹, inv_pos.mpr hP, fun v hv i hvi => ?_⟩
  obtain ⟨y, hy⟩ := hI v hv i
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    exact hy.elim hβ0 hvi
  have h1 := norm_ge_one y hy0
  rw [hy] at h1
  simp only [map_mul, norm_mul, mul_pow, Finset.prod_mul_distrib] at h1
  rw [inv_eq_one_div, div_le_iff₀ hP, mul_comm]
  exact h1

theorem mem_two (v : RankFourIndex → F) : v ∈ standardIsotropicSubspace₂ F false ↔ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0 := by
  unfold standardIsotropicSubspace₂
  simp only [Bool.false_eq_true, if_false]
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨v (Sum.inl 0), v (Sum.inl 1), ?_⟩
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [h0, h1]

theorem mem_one (v : RankFourIndex → F) :
    v ∈ standardIsotropicSubspace₂ F true ↔ v (Sum.inl 1) = 0 ∧ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0 := by
  unfold standardIsotropicSubspace₂
  simp only [if_true]
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨h0, h1, h2⟩
    refine ⟨v (Sum.inl 0), ?_⟩
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [h0, h1, h2]

theorem place_split (x : RankFourIndex → ℂ) : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
  ext i; rcases i with i | i <;> rfl

theorem short_top {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) (v : RankFourIndex → F) (hv : v ∈ standardIsotropicSubspace₂ F δ.isSome) :
    Tendsto (fun m => nrmF (standardFrame₂ (ζ m)) v) atTop (𝓝 0) := by
  have each : ∀ w : InfinitePlace F,
      Tendsto (fun m => majorantNormSq₂ (standardFrame₂ (ζ m) w) (fun i => w.embedding (v i))) atTop (𝓝 0) := by
    intro w
    cases δ with
    | none =>
      obtain ⟨h0, h1⟩ := (mem_two v).mp hv
      have e : (fun i => w.embedding (v i)) = Sum.elim (fun i => w.embedding (v (Sum.inl i))) 0 := by
        ext i; rcases i with i | i
        · rfl
        · fin_cases i <;> simp [h0, h1]
      rw [e]
      exact tendsto_majorantNormSq_upper_plane_zero h w _
    | some z =>
      obtain ⟨h0, h1, h2⟩ := (mem_one v).mp hv
      have e : (fun i => w.embedding (v i)) = Sum.elim ![w.embedding (v (Sum.inl 0)), 0] 0 := by
        ext i; rcases i with i | i <;> fin_cases i <;> simp [h0, h1, h2]
      rw [e]
      exact tendsto_majorantNormSq_upper_line_zero h w _
  have := tendsto_finsetProd Finset.univ (fun w _ => each w)
  have e0 : ∏ _w : InfinitePlace F, (0 : ℝ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)) rfl
  rw [e0] at this
  exact this

theorem short_comb (ζ : ℕ → PlacewiseMatrixTwo F) (W : Submodule F (RankFourIndex → F)) (G : (RankFourIndex → F) → RankFourIndex → Prop)
    (hG : ∀ v, v ∉ W → ∃ i, v i ≠ 0 ∧ G v i)
    (H : ∀ w : InfinitePlace F, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m in atTop, ∀ v i, G v i →
      κ * ‖w.embedding (v i)‖ ^ 2 ≤ majorantNormSq₂ (standardFrame₂ (ζ m) w) (fun j => w.embedding (v j)))
    (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hΛ : Λ.FG) :
    ∃ c > 0, ∀ᶠ m in atTop, ∀ v ∈ Λ, v ∉ W → c ≤ nrmF (standardFrame₂ (ζ m)) v := by
  choose κ hκ ev using H
  obtain ⟨c₀, hc₀, hl⟩ := lat_low Λ hΛ
  have hprod : 0 < ∏ w, κ w := Finset.prod_pos fun w _ => hκ w
  refine ⟨(∏ w, κ w) * c₀, mul_pos hprod hc₀, ?_⟩
  filter_upwards [eventually_all.2 ev] with m hm v hv hvW
  obtain ⟨i, hi, hg⟩ := hG v hvW
  calc (∏ w, κ w) * c₀ ≤ (∏ w, κ w) * ∏ w : InfinitePlace F, ‖w.embedding (v i)‖ ^ 2 := by
        gcongr
        exact hl v hv i hi
    _ = ∏ w : InfinitePlace F, (κ w * ‖w.embedding (v i)‖ ^ 2) := Finset.prod_mul_distrib.symm
    _ ≤ nrmF (standardFrame₂ (ζ m)) v := by
        refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => hm w v i hg)
        have := hκ w
        positivity

end MajorantStandardSequence

theorem stdShortA (F : Type) [Field F] [NumberField F] [IsCMField F] : TStdShort F := by
  intro Λ ζ δ hΛ h
  refine ⟨fun v hv => MajorantStandardSequence.short_top h v hv, ?_⟩
  cases δ with
  | none =>
    refine MajorantStandardSequence.short_comb ζ _ (fun _ i => i = Sum.inr 0 ∨ i = Sum.inr 1) ?_ ?_ Λ hΛ
    · intro v hv
      simp only [Option.isSome_none] at hv
      rw [MajorantStandardSequence.mem_two] at hv
      by_cases h0 : v (Sum.inr 0) = 0
      · exact ⟨Sum.inr 1, fun h1 => hv ⟨h0, h1⟩, Or.inr rfl⟩
      · exact ⟨Sum.inr 0, h0, Or.inl rfl⟩
    · intro w
      refine ⟨1 / 2, by norm_num, ?_⟩
      filter_upwards [MajorantStandardSequence.eventually_half_normSq_le_majorantNormSq h w] with m hm v i hg
      have e := MajorantStandardSequence.place_split (fun j => w.embedding (v j))
      have h2 := hm (fun i => w.embedding (v (Sum.inl i))) (fun i => w.embedding (v (Sum.inr i)))
      rw [← e] at h2
      refine le_trans ?_ h2
      rcases hg with rfl | rfl
      · exact mul_le_mul_of_nonneg_left (MajorantStandardSequence.norm_zero_sq_le_euclideanNormSqTwo (fun i => w.embedding (v (Sum.inr i)))) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (MajorantStandardSequence.norm_one_sq_le_euclideanNormSqTwo (fun i => w.embedding (v (Sum.inr i)))) (by norm_num)
  | some z =>
    refine MajorantStandardSequence.short_comb ζ _ (fun v i => i = Sum.inr 0 ∨ i = Sum.inr 1 ∨
      (i = Sum.inl 1 ∧ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0)) ?_ ?_ Λ hΛ
    · intro v hv
      simp only [Option.isSome_some] at hv
      rw [MajorantStandardSequence.mem_one] at hv
      by_cases h0 : v (Sum.inr 0) = 0
      · by_cases h1 : v (Sum.inr 1) = 0
        · exact ⟨Sum.inl 1, fun h2 => hv ⟨h2, h0, h1⟩, Or.inr (Or.inr ⟨rfl, h0, h1⟩)⟩
        · exact ⟨Sum.inr 1, h1, Or.inr (Or.inl rfl)⟩
      · exact ⟨Sum.inr 0, h0, Or.inl rfl⟩
    · intro w
      obtain ⟨κ, hκ, ev⟩ := MajorantStandardSequence.majorantNormSq_lower_bounds_klingen h w
      refine ⟨κ, hκ, ?_⟩
      filter_upwards [ev] with m hm v i hg
      have e := MajorantStandardSequence.place_split (fun j => w.embedding (v j))
      have h2 := hm (fun i => w.embedding (v (Sum.inl i))) (fun i => w.embedding (v (Sum.inr i)))
      rw [← e] at h2
      rcases hg with rfl | rfl | ⟨rfl, g0, g1⟩
      · exact le_trans (mul_le_mul_of_nonneg_left (MajorantStandardSequence.norm_zero_sq_le_euclideanNormSqTwo (fun i => w.embedding (v (Sum.inr i)))) hκ.le) h2.1
      · exact le_trans (mul_le_mul_of_nonneg_left (MajorantStandardSequence.norm_one_sq_le_euclideanNormSqTwo (fun i => w.embedding (v (Sum.inr i)))) hκ.le) h2.1
      · refine h2.2 ?_
        ext j; fin_cases j <;> simp [g0, g1]

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conj_place (w : InfinitePlace F) (x : F) : w.embedding (cmConj F x) = star (w.embedding x) := by
  have := IsCMField.complexEmbedding_complexConj F w.embedding x
  simpa [cmConj] using this

theorem splitForm_map_place_embedding₂ (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  unfold Sfm
  rw [fromBlocks_map]
  simp

theorem uni_place {g : GL RankFourIndex F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have h := congrArg (fun M => M.map w.embedding) hg
  have e : ((g.val.map (cmConj F))ᵀ).map w.embedding = (g.val.map w.embedding)ᴴ := by
    ext i j
    simp [conj_place]
  simp only [Matrix.map_mul, e, splitForm_map_place_embedding₂] at h
  exact h

theorem form_act (P : Matrix RankFourIndex RankFourIndex ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) :
    (P * Z)ᴴ * Sfm ℂ * (P * Z) = Zᴴ * Sfm ℂ * Z := by
  rw [conjTranspose_mul]
  calc Zᴴ * Pᴴ * Sfm ℂ * (P * Z) = Zᴴ * (Pᴴ * Sfm ℂ * P) * Z := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU]

theorem act_neg {g : GL RankFourIndex F} (hg : IsUni g) {Z : Frame₃ F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have := form_act _ (uni_place hg w) (Z w)
  simp only [actF]
  rw [this]
  exact hZ w

theorem std_neg {ζ : PlacewiseMatrixTwo F} (h : InDom ζ) : IsNeg (standardFrame₂ ζ) := by
  intro w
  simp only [standardFrame₂]
  rw [std_form]
  exact h w

theorem det_place {h : PlacewiseMatrixTwo F} (hd : detProd h ≠ 0) (w : InfinitePlace F) : (h w).det ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hd) w (Finset.mem_univ w)

theorem isNeg_changeFrame_of_detProd_ne_zero {Z : Frame₃ F} {h : PlacewiseMatrixTwo F} (hd : detProd h ≠ 0) (hZ : IsNeg Z) : IsNeg (changeFrame₃ Z h) :=
  fun w => chg_neg _ _ (det_place hd w) (hZ w)

def upM (P : Matrix RankFourIndex RankFourIndex ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toRows₁
def lowerBlockMatrix₂ (P : Matrix RankFourIndex RankFourIndex ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toRows₂
def transformedCoordinate (P : Matrix RankFourIndex RankFourIndex ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  upM P ζ * (lowerBlockMatrix₂ P ζ)⁻¹

theorem stab_place (P : Matrix RankFourIndex RankFourIndex ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : (-(ζ + ζᴴ)).PosDef) : (lowerBlockMatrix₂ P ζ).det ≠ 0 ∧
      P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        fromRows (transformedCoordinate P ζ) (1 : Matrix (Fin 2) (Fin 2) ℂ) * lowerBlockMatrix₂ P ζ ∧
      (-(transformedCoordinate P ζ + (transformedCoordinate P ζ)ᴴ)).PosDef := by
  have hn : (-((P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ *
      (P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)))).PosDef := by
    rw [form_act P hU, std_form]; exact hQ
  have := frame_split _ hn
  exact ⟨neg_low_det _ hn, this.1, this.2⟩

theorem stab_seq {p : GL RankFourIndex F} (hp : IsUni p) {ζ : ℕ → PlacewiseMatrixTwo F} (hd : ∀ m, InDom (ζ m)) :
    (∀ m, InDom (fun w => transformedCoordinate (p.val.map w.embedding) (ζ m w))) ∧
    (∀ m, detProd (fun w => lowerBlockMatrix₂ (p.val.map w.embedding) (ζ m w)) ≠ 0) ∧
    ∀ m, actF p.val (standardFrame₂ (ζ m)) = changeFrame₃ (standardFrame₂ (fun w => transformedCoordinate (p.val.map w.embedding) (ζ m w)))
      (fun w => lowerBlockMatrix₂ (p.val.map w.embedding) (ζ m w)) := by
  refine ⟨fun m w => (stab_place _ (uni_place hp w) _ (hd m w)).2.2, fun m => ?_, fun m => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => (stab_place _ (uni_place hp w) _ (hd m w)).1
  · funext w
    exact (stab_place _ (uni_place hp w) _ (hd m w)).2.1

theorem posdef_of_quad {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (h : ∀ x : Fin 2 → ℂ, x ≠ 0 → 0 < quadFormTwo M x) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hM fun x hx => ?_
  have him := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h x hx, him.symm⟩

theorem herm_sub_smul {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.IsHermitian) (R : ℝ) :
    (Q - (R : ℂ) • 1).IsHermitian := by
  refine hQ.sub ?_
  rw [IsHermitian, conjTranspose_smul]
  simp

theorem exists_euclideanNormSqTwo_mulVec_le (D : Matrix (Fin 2) (Fin 2) ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, euclideanNormSqTwo (D *ᵥ y) ≤ K * euclideanNormSqTwo y := by
  refine ⟨2 * (‖D 0 0‖ ^ 2 + ‖D 0 1‖ ^ 2 + ‖D 1 0‖ ^ 2 + ‖D 1 1‖ ^ 2), by positivity, fun y => ?_⟩
  have key : ∀ p q r s : ℂ, ‖p * q + r * s‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 * ‖q‖ ^ 2 + ‖r‖ ^ 2 * ‖s‖ ^ 2) := by
    intro p q r s
    have h1 := norm_add_le (p * q) (r * s)
    have h2 := norm_nonneg (p * q + r * s)
    rw [norm_mul, norm_mul] at h1
    have h3 := sq_nonneg (‖p‖ * ‖q‖ - ‖r‖ * ‖s‖)
    nlinarith
  have e0 : (D *ᵥ y) 0 = D 0 0 * y 0 + D 0 1 * y 1 := by simp [mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (D *ᵥ y) 1 = D 1 0 * y 0 + D 1 1 * y 1 := by simp [mulVec, dotProduct, Fin.sum_univ_two]
  unfold euclideanNormSqTwo
  rw [e0, e1]
  have k0 := key (D 0 0) (y 0) (D 0 1) (y 1)
  have k1 := key (D 1 0) (y 0) (D 1 1) (y 1)
  have p1 : 0 ≤ ‖D 0 0‖ ^ 2 * ‖y 1‖ ^ 2 := by positivity
  have p2 : 0 ≤ ‖D 0 1‖ ^ 2 * ‖y 0‖ ^ 2 := by positivity
  have p3 : 0 ≤ ‖D 1 0‖ ^ 2 * ‖y 1‖ ^ 2 := by positivity
  have p4 : 0 ≤ ‖D 1 1‖ ^ 2 * ‖y 0‖ ^ 2 := by positivity
  nlinarith

theorem entry_bound (A B : Matrix (Fin 2) (Fin 2) ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (C : ℝ),
    (∀ i j, ‖X i j‖ ≤ C) → ∀ i j, ‖(A * X * B) i j‖ ≤ K * C := by
  set a := ∑ i, ∑ k, ‖A i k‖ with ha
  set b := ∑ i, ∑ k, ‖B i k‖ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hA : ∀ i k, ‖A i k‖ ≤ a := fun i k =>
    (Finset.single_le_sum (f := fun k => ‖A i k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, ‖A i k‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  have hB : ∀ i k, ‖B i k‖ ≤ b := fun i k =>
    (Finset.single_le_sum (f := fun k => ‖B i k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, ‖B i k‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  refine ⟨4 * (a * b), by positivity, fun X C hX i j => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hX 0 0)
  have term : ∀ k l, ‖A i k * X k l * B l j‖ ≤ a * b * C := by
    intro k l
    rw [norm_mul, norm_mul]
    calc ‖A i k‖ * ‖X k l‖ * ‖B l j‖ ≤ a * C * b := by
          gcongr
          · exact hA i k
          · exact hX k l
          · exact hB l j
      _ = a * b * C := by ring
  have e : (A * X * B) i j = A i 0 * X 0 0 * B 0 j + A i 1 * X 1 0 * B 0 j +
      (A i 0 * X 0 1 * B 1 j + A i 1 * X 1 1 * B 1 j) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e]
  have t1 := term 0 0
  have t2 := term 1 0
  have t3 := term 0 1
  have t4 := term 1 1
  refine (norm_add_le _ _).trans ?_
  have u1 := norm_add_le (A i 0 * X 0 0 * B 0 j) (A i 1 * X 1 0 * B 0 j)
  have u2 := norm_add_le (A i 0 * X 0 1 * B 1 j) (A i 1 * X 1 1 * B 1 j)
  linarith

theorem finite_bound (c : InfinitePlace F → ℝ) : ∃ C : ℝ, ∀ w, c w ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun w => hC ⟨w, rfl⟩⟩

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem sieg_blocks {A B D : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : (fromBlocks A B 0 D)ᴴ * Sfm ℂ * fromBlocks A B 0 D = Sfm ℂ) :
    Aᴴ * D = 1 ∧ Bᴴ * D + Dᴴ * B = 0 := by
  unfold Sfm at hU
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hU
  have h1 := congrArg toBlocks₁₂ hU
  have h2 := congrArg toBlocks₂₂ hU
  simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at h1 h2
  simp at h1 h2
  exact ⟨h1, by rw [add_comm]; exact h2⟩

theorem sieg_new {A B D : Matrix (Fin 2) (Fin 2) ℂ} (h1 : Aᴴ * D = 1) (h2 : Bᴴ * D + Dᴴ * B = 0)
    (ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    transformedCoordinate (fromBlocks A B 0 D) ζ = A * ζ * Aᴴ + B * Aᴴ ∧ B * Aᴴ + (B * Aᴴ)ᴴ = 0 ∧ D * Aᴴ = 1 := by
  have h3 : D * Aᴴ = 1 := mul_eq_one_comm.mp h1
  have h4 : A * Dᴴ = 1 := by
    have := congrArg conjTranspose h3
    simpa [conjTranspose_mul] using this
  have hi : D⁻¹ = Aᴴ := Matrix.inv_eq_left_inv h1
  refine ⟨?_, ?_, h3⟩
  · unfold transformedCoordinate upM lowerBlockMatrix₂
    rw [fromBlocks_mul_fromRows, toRows₁_fromRows, toRows₂_fromRows]
    simp only [Matrix.zero_mul, Matrix.mul_one, zero_add, hi, Matrix.add_mul]
  · have e := congrArg (fun M => A * M * Aᴴ) h2
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at e
    rw [conjTranspose_mul, conjTranspose_conjTranspose, add_comm]
    calc A * Bᴴ + B * Aᴴ = A * Bᴴ * (D * Aᴴ) + (A * Dᴴ) * B * Aᴴ := by rw [h3, h4]; simp
      _ = A * (Bᴴ * D) * Aᴴ + A * (Dᴴ * B) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := e

theorem quad_conj (A Q : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    quadFormTwo (A * Q * Aᴴ) x = quadFormTwo Q (Aᴴ *ᵥ x) := by
  unfold quadFormTwo
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

theorem col_zero {p : GL RankFourIndex F} (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace₂ F false ↔ v ∈ standardIsotropicSubspace₂ F false) (j k : Fin 2) :
    p.val (Sum.inr j) (Sum.inl k) = 0 := by
  have h := (hW (Pi.single (Sum.inl k) 1)).mpr ((mem_two _).mpr (by simp))
  rw [mem_two, mulVec_single_one] at h
  fin_cases j
  · exact h.1
  · exact h.2

theorem sieg_exists {p : GL RankFourIndex F} (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace₂ F false ↔ v ∈ standardIsotropicSubspace₂ F false)
    (w : InfinitePlace F) : ∃ A B D : Matrix (Fin 2) (Fin 2) ℂ, p.val.map w.embedding = fromBlocks A B 0 D := by
  refine ⟨(p.val.map w.embedding).toBlocks₁₁, (p.val.map w.embedding).toBlocks₁₂,
    (p.val.map w.embedding).toBlocks₂₂, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks (p.val.map w.embedding)]
  congr 1
  ext j k
  simp [toBlocks₂₁, col_zero hW]

theorem stab_two {p : GL RankFourIndex F} (hp : IsUni p) (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace₂ F false ↔ v ∈ standardIsotropicSubspace₂ F false)
    {ζ : ℕ → PlacewiseMatrixTwo F} (hs : IsSiegelStandardSeq ζ) : IsSiegelStandardSeq (fun m w => transformedCoordinate (p.val.map w.embedding) (ζ m w)) := by
  choose A B D hP using sieg_exists hW
  have hU : ∀ w, (fromBlocks (A w) (B w) 0 (D w))ᴴ * Sfm ℂ * fromBlocks (A w) (B w) 0 (D w) = Sfm ℂ := by
    intro w; rw [← hP w]; exact uni_place hp w
  have hb := fun w => sieg_blocks (hU w)
  have hN := fun w ζ₀ => sieg_new (hb w).1 (hb w).2 ζ₀
  have hsum : ∀ (w) (ζ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      -(transformedCoordinate (p.val.map w.embedding) ζ₀ + (transformedCoordinate (p.val.map w.embedding) ζ₀)ᴴ) = A w * -(ζ₀ + ζ₀ᴴ) * (A w)ᴴ := by
    intro w ζ₀
    rw [hP w, (hN w ζ₀).1]
    have e := (hN w ζ₀).2.1
    have e2 : (A w * ζ₀ * (A w)ᴴ)ᴴ = A w * ζ₀ᴴ * (A w)ᴴ := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [conjTranspose_add, e2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, neg_inj]
    calc _ = A w * ζ₀ * (A w)ᴴ + A w * ζ₀ᴴ * (A w)ᴴ + (B w * (A w)ᴴ + (B w * (A w)ᴴ)ᴴ) := by abel
      _ = _ := by rw [e, add_zero]
  have hdif : ∀ (w) (ζ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      transformedCoordinate (p.val.map w.embedding) ζ₀ - (transformedCoordinate (p.val.map w.embedding) ζ₀)ᴴ =
        A w * (ζ₀ - ζ₀ᴴ) * (A w)ᴴ + (B w * (A w)ᴴ - (B w * (A w)ᴴ)ᴴ) := by
    intro w ζ₀
    rw [hP w, (hN w ζ₀).1]
    have e2 : (A w * ζ₀ * (A w)ᴴ)ᴴ = A w * ζ₀ᴴ * (A w)ᴴ := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [conjTranspose_add, e2]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  refine ⟨(stab_seq hp hs.dom).1, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hs.bdd
    choose K hK0 hK using fun w => entry_bound (A w) (A w)ᴴ
    obtain ⟨C', hC'⟩ := finite_bound (fun w =>
      K w * C + ∑ i, ∑ j, ‖(B w * (A w)ᴴ - (B w * (A w)ᴴ)ᴴ) i j‖)
    refine ⟨C', fun m w i j => ?_⟩
    rw [hdif w, Matrix.add_apply]
    refine (norm_add_le _ _).trans (le_trans ?_ (hC' w))
    refine add_le_add (hK w _ C (hC m w) i j) ?_
    exact (Finset.single_le_sum (f := fun j => ‖(B w * (A w)ᴴ - (B w * (A w)ᴴ)ᴴ) i j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(B w * (A w)ᴴ - (B w * (A w)ᴴ)ᴴ) i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  · intro w R
    obtain ⟨K, hK0, hK⟩ := exists_euclideanNormSqTwo_mulVec_le (D w)
    filter_upwards [hs.top w (|R| * K)] with m hm
    have hdm := (stab_seq hp hs.dom).1 m w
    simp only at hdm ⊢
    refine posdef_of_quad (herm_sub_smul hdm.1 R) fun x hx => ?_
    rw [quad_sub_smul, hsum w, quad_conj]
    set Q := -(ζ m w + (ζ m w)ᴴ)
    set y := (A w)ᴴ *ᵥ x with hy
    have hDy : D w *ᵥ y = x := by
      rw [hy, mulVec_mulVec, (hN w 0).2.2, one_mulVec]
    have hy0 : y ≠ 0 := by
      intro h0
      apply hx
      rw [← hDy, h0, mulVec_zero]
    have h1 := hm.re_dotProduct_pos hy0
    have h2 : 0 < quadFormTwo (Q - ((|R| * K : ℝ) : ℂ) • 1) y := h1
    rw [quad_sub_smul] at h2
    have h3 := hK y
    rw [hDy] at h3
    have h4 : 0 ≤ euclideanNormSqTwo x := by unfold euclideanNormSqTwo; positivity
    have h5 : R * euclideanNormSqTwo x ≤ |R| * euclideanNormSqTwo x := by gcongr; exact le_abs_self R
    have h6 : |R| * euclideanNormSqTwo x ≤ |R| * (K * euclideanNormSqTwo y) := by gcongr
    nlinarith

theorem smul_form (c : ℝ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    -((c : ℂ) • ζ + ((c : ℂ) • ζ)ᴴ) = (c : ℂ) • -(ζ + ζᴴ) := by
  rw [conjTranspose_smul]
  simp [smul_add]

theorem smul_posdef {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) :
    ((c : ℂ) • Q).PosDef := by
  refine posdef_of_quad (hQ.1.smul (by simp [IsSelfAdjoint])) fun x hx => ?_
  rw [quad_smul]
  exact mul_pos hc (hQ.re_dotProduct_pos hx)

theorem scale_two {ζ : ℕ → PlacewiseMatrixTwo F} (hs : IsSiegelStandardSeq ζ) (t : ℕ → ℝ) (a b : ℝ) (ha : 0 < a)
    (ht : ∀ m, a ≤ t m ∧ t m ≤ b) : ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (h : ℕ → PlacewiseMatrixTwo F), IsSiegelStandardSeq ζ' ∧ (∀ m, detProd (h m) ≠ 0) ∧
      ∀ m, complexFrameAction₂ (fun _ => diagonal fun i => ((t m : ℂ) ^ wtW false i)) (standardFrame₂ (ζ m)) = changeFrame₃ (standardFrame₂ (ζ' m)) (h m) := by
  have hpos : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hne : ∀ m, (t m : ℂ) ≠ 0 := fun m => by exact_mod_cast (hpos m).ne'
  refine ⟨fun m w => ((t m ^ 2 : ℝ) : ℂ) • ζ m w, fun m _ => (t m : ℂ)⁻¹ • 1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m w
    simp only
    rw [smul_form]
    exact smul_posdef (pow_pos (hpos m) 2) (hs.dom m w)
  · obtain ⟨C, hC⟩ := hs.bdd
    refine ⟨b ^ 2 * C, fun m w i j => ?_⟩
    have e : ((t m ^ 2 : ℝ) : ℂ) • ζ m w - (((t m ^ 2 : ℝ) : ℂ) • ζ m w)ᴴ =
        ((t m ^ 2 : ℝ) : ℂ) • (ζ m w - (ζ m w)ᴴ) := by
      rw [conjTranspose_smul]; simp [smul_sub]
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := hC m w i j
    have hC0 : 0 ≤ C := (norm_nonneg _).trans this
    have h2 : t m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (hpos m).le (ht m).2 2
    gcongr
  · intro w R
    filter_upwards [hs.top w (|R| / a ^ 2)] with m hm
    have hdm : (-(((t m ^ 2 : ℝ) : ℂ) • ζ m w + (((t m ^ 2 : ℝ) : ℂ) • ζ m w)ᴴ)).PosDef := by
      rw [smul_form]; exact smul_posdef (pow_pos (hpos m) 2) (hs.dom m w)
    refine posdef_of_quad (herm_sub_smul hdm.1 R) fun x hx => ?_
    rw [quad_sub_smul, smul_form, quad_smul]
    have h2 : 0 < quadFormTwo (-(ζ m w + (ζ m w)ᴴ) - ((|R| / a ^ 2 : ℝ) : ℂ) • 1) x := hm.re_dotProduct_pos hx
    rw [quad_sub_smul] at h2
    have hn : 0 ≤ euclideanNormSqTwo x := by unfold euclideanNormSqTwo; positivity
    have ht2 : a ^ 2 ≤ t m ^ 2 := pow_le_pow_left₀ ha.le (ht m).1 2
    have hr : R ≤ t m ^ 2 * (|R| / a ^ 2) := by
      have h3 : |R| ≤ t m ^ 2 * (|R| / a ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have := abs_nonneg R
        nlinarith
      exact (le_abs_self R).trans h3
    have hp2 : 0 < t m ^ 2 := pow_pos (hpos m) 2
    have h4 : t m ^ 2 * (|R| / a ^ 2 * euclideanNormSqTwo x) < t m ^ 2 * quadFormTwo (-(ζ m w + (ζ m w)ᴴ)) x := by
      gcongr; linarith
    have h5 : R * euclideanNormSqTwo x ≤ t m ^ 2 * (|R| / a ^ 2) * euclideanNormSqTwo x := by gcongr
    nlinarith
  · intro m
    refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    simp [det_smul, hne m]
  · intro m
    funext w
    ext i j
    simp only [complexFrameAction₂, standardFrame₂, changeFrame₃, diagonal_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    have := hne m
    rcases i with i | i
    · simp [wtW]
      field_simp
    · simp [wtW]

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_entry (P : Matrix RankFourIndex RankFourIndex ℂ) (i j : RankFourIndex) : (Pᴴ * Sfm ℂ * P) i j =
    star (P (Sum.inl 0) i) * P (Sum.inr 0) j + star (P (Sum.inl 1) i) * P (Sum.inr 1) j +
      star (P (Sum.inr 0) i) * P (Sum.inl 0) j + star (P (Sum.inr 1) i) * P (Sum.inl 1) j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Sfm, Matrix.one_apply]
  ring

theorem act_entry (P : Matrix RankFourIndex RankFourIndex ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) (i : RankFourIndex) (j : Fin 2) :
    (P * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      P i (Sum.inl 0) * ζ 0 j + P i (Sum.inl 1) * ζ 1 j + P i (Sum.inr j) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

theorem kl_row (P : Matrix RankFourIndex RankFourIndex ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ)
    (c1 : P (Sum.inl 1) (Sum.inl 0) = 0) (c2 : P (Sum.inr 0) (Sum.inl 0) = 0)
    (c3 : P (Sum.inr 1) (Sum.inl 0) = 0) :
    star (P (Sum.inl 0) (Sum.inl 0)) * P (Sum.inr 0) (Sum.inr 0) = 1 ∧
    P (Sum.inr 0) (Sum.inl 1) = 0 ∧ P (Sum.inr 0) (Sum.inr 1) = 0 ∧
    star (P (Sum.inl 1) (Sum.inl 1)) * P (Sum.inr 1) (Sum.inl 1) +
      star (P (Sum.inr 1) (Sum.inl 1)) * P (Sum.inl 1) (Sum.inl 1) = 0 ∧
    star (P (Sum.inl 1) (Sum.inr 1)) * P (Sum.inr 1) (Sum.inr 1) +
      star (P (Sum.inr 1) (Sum.inr 1)) * P (Sum.inl 1) (Sum.inr 1) = 0 ∧
    star (P (Sum.inl 1) (Sum.inl 1)) * P (Sum.inr 1) (Sum.inr 1) +
      star (P (Sum.inr 1) (Sum.inl 1)) * P (Sum.inl 1) (Sum.inr 1) = 1 := by
  have E : ∀ i j, (Sfm ℂ : Matrix RankFourIndex RankFourIndex ℂ) i j = star (P (Sum.inl 0) i) * P (Sum.inr 0) j +
      star (P (Sum.inl 1) i) * P (Sum.inr 1) j + star (P (Sum.inr 0) i) * P (Sum.inl 0) j +
      star (P (Sum.inr 1) i) * P (Sum.inl 1) j := fun i j => by rw [← uni_entry, hU]
  have e1 := E (Sum.inl 0) (Sum.inr 0)
  have e2 := E (Sum.inl 0) (Sum.inl 1)
  have e3 := E (Sum.inl 0) (Sum.inr 1)
  simp [c1, c2, c3, Sfm] at e1 e2 e3
  have hα : star (P (Sum.inl 0) (Sum.inl 0)) ≠ 0 := fun h => by
    have h' : (starRingEnd ℂ) (P (Sum.inl 0) (Sum.inl 0)) = 0 := h
    rw [h'] at e1
    simp at e1
  have hα' : (starRingEnd ℂ) (P (Sum.inl 0) (Sum.inl 0)) ≠ 0 := hα
  have r1 : P (Sum.inr 0) (Sum.inl 1) = 0 := by
    rcases e2 with h | h
    · exact absurd (by simp [h]) hα'
    · exact h
  have r2 : P (Sum.inr 0) (Sum.inr 1) = 0 := by
    rcases e3 with h | h
    · exact absurd (by simp [h]) hα'
    · exact h
  have e4 := E (Sum.inl 1) (Sum.inl 1)
  have e5 := E (Sum.inr 1) (Sum.inr 1)
  have e6 := E (Sum.inl 1) (Sum.inr 1)
  simp [r1, r2, Sfm] at e4 e5 e6
  exact ⟨e1.symm, r1, r2, e4.symm, e5.symm, e6.symm⟩

theorem newZ_entry_equations (P : Matrix RankFourIndex RankFourIndex ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ)
    (c3 : P (Sum.inr 1) (Sum.inl 0) = 0) (c2 : P (Sum.inr 0) (Sum.inl 0) = 0)
    (c1 : P (Sum.inl 1) (Sum.inl 0) = 0)
    (r1 : P (Sum.inr 0) (Sum.inl 1) = 0) (r2 : P (Sum.inr 0) (Sum.inr 1) = 0) (hd : (lowerBlockMatrix₂ P ζ).det ≠ 0) :
    P (Sum.inr 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inr 1) (Sum.inr 1) ≠ 0 ∧
    transformedCoordinate P ζ 1 1 * (P (Sum.inr 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inr 1) (Sum.inr 1)) =
      P (Sum.inl 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inl 1) (Sum.inr 1) ∧
    transformedCoordinate P ζ 0 1 * (P (Sum.inr 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inr 1) (Sum.inr 1)) =
      P (Sum.inl 0) (Sum.inl 0) * ζ 0 1 + P (Sum.inl 0) (Sum.inl 1) * ζ 1 1 + P (Sum.inl 0) (Sum.inr 1) ∧
    transformedCoordinate P ζ 1 0 * P (Sum.inr 0) (Sum.inr 0) +
        transformedCoordinate P ζ 1 1 * (P (Sum.inr 1) (Sum.inl 1) * ζ 1 0 + P (Sum.inr 1) (Sum.inr 0)) =
      P (Sum.inl 1) (Sum.inl 1) * ζ 1 0 + P (Sum.inl 1) (Sum.inr 0) ∧
    transformedCoordinate P ζ 0 0 * P (Sum.inr 0) (Sum.inr 0) +
        transformedCoordinate P ζ 0 1 * (P (Sum.inr 1) (Sum.inl 1) * ζ 1 0 + P (Sum.inr 1) (Sum.inr 0)) =
      P (Sum.inl 0) (Sum.inl 0) * ζ 0 0 + P (Sum.inl 0) (Sum.inl 1) * ζ 1 0 + P (Sum.inl 0) (Sum.inr 0) := by
  have L00 : lowerBlockMatrix₂ P ζ 0 0 = P (Sum.inr 0) (Sum.inr 0) := by
    simp [lowerBlockMatrix₂, toRows₂, act_entry, c2, r1]
  have L01 : lowerBlockMatrix₂ P ζ 0 1 = 0 := by
    simp [lowerBlockMatrix₂, toRows₂, act_entry, c2, r1, r2]
  have L10 : lowerBlockMatrix₂ P ζ 1 0 = P (Sum.inr 1) (Sum.inl 1) * ζ 1 0 + P (Sum.inr 1) (Sum.inr 0) := by
    simp [lowerBlockMatrix₂, toRows₂, act_entry, c3]
  have L11 : lowerBlockMatrix₂ P ζ 1 1 = P (Sum.inr 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inr 1) (Sum.inr 1) := by
    simp [lowerBlockMatrix₂, toRows₂, act_entry, c3]
  have hu : IsUnit (lowerBlockMatrix₂ P ζ).det := isUnit_iff_ne_zero.mpr hd
  have hNL : transformedCoordinate P ζ * lowerBlockMatrix₂ P ζ = upM P ζ := by
    rw [transformedCoordinate, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have E : ∀ i j, transformedCoordinate P ζ i 0 * lowerBlockMatrix₂ P ζ 0 j + transformedCoordinate P ζ i 1 * lowerBlockMatrix₂ P ζ 1 j = upM P ζ i j := by
    intro i j
    rw [← hNL, Matrix.mul_apply, Fin.sum_univ_two]
  have e00 := E 0 0
  have e01 := E 0 1
  have e10 := E 1 0
  have e11 := E 1 1
  rw [L01, L11] at e01 e11
  rw [L00, L10] at e00 e10
  simp only [upM, toRows₁, Matrix.of_apply, act_entry, zero_add, mul_zero, zero_mul, c1] at e00 e01 e10 e11
  have hne : P (Sum.inr 1) (Sum.inl 1) * ζ 1 1 + P (Sum.inr 1) (Sum.inr 1) ≠ 0 := by
    intro h0
    apply hd
    rw [det_fin_two, L01, L11, h0]
    simp
  exact ⟨hne, e11, e01, e10, e00⟩

theorem scale_one {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (t : ℕ → ℝ) (a b : ℝ) (ha : 0 < a)
    (ht : ∀ m, a ≤ t m ∧ t m ≤ b) : ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (h : ℕ → PlacewiseMatrixTwo F), IsKlingenStandardSeq ζ' z ∧ (∀ m, detProd (h m) ≠ 0) ∧
      ∀ m, complexFrameAction₂ (fun _ => diagonal fun i => ((t m : ℂ) ^ wtW true i)) (standardFrame₂ (ζ m)) = changeFrame₃ (standardFrame₂ (ζ' m)) (h m) := by
  have hpos : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hne : ∀ m, (t m : ℂ) ≠ 0 := fun m => by exact_mod_cast (hpos m).ne'
  set A : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun m => !![(t m : ℂ), 0; 0, 1] with hA
  have hAH : ∀ m, (A m)ᴴ = A m := by
    intro m
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA]
  have hAd : ∀ m, (A m).det ≠ 0 := by
    intro m
    simp [hA, det_fin_two, hne m]
  have ent : ∀ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ), (A m * X * A m) 0 0 = (t m : ℂ) ^ 2 * X 0 0 ∧
      (A m * X * A m) 0 1 = t m * X 0 1 ∧ (A m * X * A m) 1 0 = t m * X 1 0 ∧ (A m * X * A m) 1 1 = X 1 1 := by
    intro m X
    have a00 : A m 0 0 = t m := by simp [hA]
    have a01 : A m 0 1 = 0 := by simp [hA]
    have a10 : A m 1 0 = 0 := by simp [hA]
    have a11 : A m 1 1 = 1 := by simp [hA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11]
    refine ⟨by ring, by ring, by ring, by ring⟩
  obtain ⟨C, hC⟩ := hs.bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Classical.arbitrary _)).1
  have hb0 : 0 ≤ b := (hpos 0).le.trans (ht 0).2
  refine ⟨fun m w => A m * ζ m w * A m, fun m _ => !![(t m : ℂ)⁻¹, 0; 0, 1], ⟨?_, hs.neg, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m w
    have := (hs.dom m w).conjTranspose_mul_mul_same (inj_of_det _ (hAd m))
    rw [hAH] at this
    have e : -(A m * ζ m w * A m + (A m * ζ m w * A m)ᴴ) = A m * -(ζ m w + (ζ m w)ᴴ) * A m := by
      rw [conjTranspose_mul, conjTranspose_mul, hAH]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only
    rw [e]
    exact this
  · intro w
    simp only [(ent _ _).2.2.2]
    exact hs.lim w
  · refine ⟨(b + b ^ 2) * C, fun m w => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hC m w
    have hm := ht m
    have hp := hpos m
    have hb2 : 0 ≤ b ^ 2 * C := by positivity
    have hbC : 0 ≤ b * C := by positivity
    simp only [(ent m _).1, (ent m _).2.1, (ent m _).2.2.1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
    refine ⟨?_, ?_, ?_⟩
    · have : t m * ‖ζ m w 0 1‖ ≤ b * C := by gcongr; exact hm.2
      nlinarith
    · have : t m * ‖ζ m w 1 0‖ ≤ b * C := by gcongr; exact hm.2
      nlinarith
    · have e : ((t m : ℂ) ^ 2 * ζ m w 0 0).im = t m ^ 2 * (ζ m w 0 0).im := by
        rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      have h2 : t m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hp.le hm.2 2
      have : t m ^ 2 * |(ζ m w 0 0).im| ≤ b ^ 2 * C := by gcongr
      nlinarith
  · intro w
    have e : ∀ m, ((A m * ζ m w * A m) 0 0).re = t m ^ 2 * (ζ m w 0 0).re := by
      intro m
      rw [(ent m _).1, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    simp only [e]
    refine tendsto_atBot_mono' _ ?_ ((hs.top w).const_mul_atBot (pow_pos ha 2))
    filter_upwards [(tendsto_atBot.1 (hs.top w)) 0] with m hm
    have h2 : a ^ 2 ≤ t m ^ 2 := pow_le_pow_left₀ ha.le (ht m).1 2
    nlinarith
  · intro m
    refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    simp [det_fin_two, hne m]
  · intro m
    funext w
    ext i j
    simp only [complexFrameAction₂, standardFrame₂, changeFrame₃, diagonal_mul]
    have := hne m
    obtain ⟨z00, z01, z10, z11⟩ := ent m (ζ m w)
    generalize A m * ζ m w * A m = Z at z00 z01 z10 z11 ⊢
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [wtW, Matrix.mul_apply, Fin.sum_univ_two, z00, z01, z10, z11] <;> (try field_simp)

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def IsBoundedSequence₂ (u : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ m, ‖u m‖ ≤ C

theorem IsBoundedSequence₂.add {u v : ℕ → ℂ} (hu : IsBoundedSequence₂ u) (hv : IsBoundedSequence₂ v) : IsBoundedSequence₂ (fun m => u m + v m) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  exact ⟨C + D, fun m => (norm_add_le _ _).trans (add_le_add (hC m) (hD m))⟩

theorem IsBoundedSequence₂.mul {u v : ℕ → ℂ} (hu : IsBoundedSequence₂ u) (hv : IsBoundedSequence₂ v) : IsBoundedSequence₂ (fun m => u m * v m) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  refine ⟨C * D, fun m => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC m) (hD m) (norm_nonneg _) ((norm_nonneg _).trans (hC m))

theorem IsBoundedSequence₂.const (c : ℂ) : IsBoundedSequence₂ (fun _ => c) := ⟨‖c‖, fun _ => le_rfl⟩

theorem IsBoundedSequence₂.neg {u : ℕ → ℂ} (hu : IsBoundedSequence₂ u) : IsBoundedSequence₂ (fun m => -u m) := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, fun m => by simpa using hC m⟩

theorem IsBoundedSequence₂.of_tendsto {u : ℕ → ℂ} {l : ℂ} (h : Tendsto u atTop (𝓝 l)) : IsBoundedSequence₂ u := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u h).exists_norm_le
  exact ⟨C, fun m => hC _ ⟨m, rfl⟩⟩

theorem mobius_neg {a b c d z : ℂ} (m1 : star a * c + star c * a = 0) (m2 : star b * d + star d * b = 0)
    (m3 : star a * d + star c * b = 1) (hz : z.re < 0) :
    c * z + d ≠ 0 ∧ ((a * z + b) / (c * z + d)).re < 0 := by
  have m3' : star d * a + star b * c = 1 := by
    have := congrArg star m3
    simp only [star_add, star_mul', star_star, star_one] at this
    linear_combination this
  have sn : star (a * z + b) = star a * star z + star b := by simp only [star_add, star_mul']
  have se : star (c * z + d) = star c * star z + star d := by simp only [star_add, star_mul']
  set n := a * z + b with hn
  set e := c * z + d with he
  have hid : star n * e + star e * n = z + star z := by
    rw [sn, se, hn, he]
    linear_combination (z * star z) * m1 + star z * m3 + z * m3' + m2
  have hT : (star e * n).re = z.re := by
    have h1 := congrArg Complex.re hid
    have h2 : star n * e = star (star e * n) := by simp only [star_mul', star_star]; ring
    rw [h2] at h1
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h1
    simp only [Complex.star_def] at *
    linarith
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0] at hT
    simp at hT
    linarith
  refine ⟨he0, ?_⟩
  have hse : star e ≠ 0 := star_ne_zero.mpr he0
  have hns : ((Complex.normSq e : ℝ) : ℂ) = star e * e := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hq : n / e = (((Complex.normSq e)⁻¹ : ℝ) : ℂ) * (star e * n) := by
    rw [Complex.ofReal_inv, hns]
    field_simp
  rw [hq, Complex.re_ofReal_mul, hT]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Complex.normSq_pos.mpr he0)) hz

theorem kl_analytic (α β a b c d x1 x2 x3 y g z0 : ℂ) (N f : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hαβ : star α * β = 1)
    (m1 : star a * c + star c * a = 0) (m2 : star b * d + star d * b = 0)
    (m3 : star a * d + star c * b = 1)
    (hz : z0.re < 0) (hlim : Tendsto (fun m => f m 1 1) atTop (𝓝 z0))
    (hb : ∃ C : ℝ, ∀ m, ‖f m 0 1‖ ≤ C ∧ ‖f m 1 0‖ ≤ C ∧ |(f m 0 0).im| ≤ C)
    (htop : Tendsto (fun m => (f m 0 0).re) atTop atBot)
    (he : ∀ m, c * f m 1 1 + d ≠ 0)
    (n11 : ∀ m, N m 1 1 * (c * f m 1 1 + d) = a * f m 1 1 + b)
    (n01 : ∀ m, N m 0 1 * (c * f m 1 1 + d) = α * f m 0 1 + x1 * f m 1 1 + x3)
    (n10 : ∀ m, N m 1 0 * β + N m 1 1 * (c * f m 1 0 + g) = a * f m 1 0 + y)
    (n00 : ∀ m, N m 0 0 * β + N m 0 1 * (c * f m 1 0 + g) = α * f m 0 0 + x1 * f m 1 0 + x2) :
    ((a * z0 + b) / (c * z0 + d)).re < 0 ∧ Tendsto (fun m => N m 1 1) atTop (𝓝 ((a * z0 + b) / (c * z0 + d))) ∧
    (∃ C : ℝ, ∀ m, ‖N m 0 1‖ ≤ C ∧ ‖N m 1 0‖ ≤ C ∧ |(N m 0 0).im| ≤ C) ∧
    Tendsto (fun m => (N m 0 0).re) atTop atBot := by
  obtain ⟨he0, hneg⟩ := mobius_neg m1 m2 m3 hz
  have hE : Tendsto (fun m => c * f m 1 1 + d) atTop (𝓝 (c * z0 + d)) := (hlim.const_mul c).add_const d
  have e11 : ∀ m, N m 1 1 = (a * f m 1 1 + b) / (c * f m 1 1 + d) := fun m => eq_div_of_mul_eq (he m) (n11 m)
  have hN : Tendsto (fun m => N m 1 1) atTop (𝓝 ((a * z0 + b) / (c * z0 + d))) := by
    simp only [e11]
    exact ((hlim.const_mul a).add_const b).div hE he0
  obtain ⟨C, hC⟩ := hb
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hαβ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hαβ
  have hβi : β⁻¹ = star α := inv_eq_of_mul_eq_one_left hαβ
  have b11 : IsBoundedSequence₂ (fun m => f m 1 1) := IsBoundedSequence₂.of_tendsto hlim
  have b01 : IsBoundedSequence₂ (fun m => f m 0 1) := ⟨C, fun m => (hC m).1⟩
  have b10 : IsBoundedSequence₂ (fun m => f m 1 0) := ⟨C, fun m => (hC m).2.1⟩
  have bi : IsBoundedSequence₂ (fun m => (c * f m 1 1 + d)⁻¹) := IsBoundedSequence₂.of_tendsto (hE.inv₀ he0)
  have bN11 : IsBoundedSequence₂ (fun m => N m 1 1) := IsBoundedSequence₂.of_tendsto hN
  have bs : IsBoundedSequence₂ (fun m => c * f m 1 0 + g) := ((IsBoundedSequence₂.const c).mul b10).add (IsBoundedSequence₂.const g)
  have bN01 : IsBoundedSequence₂ (fun m => N m 0 1) := by
    have h := ((((IsBoundedSequence₂.const α).mul b01).add ((IsBoundedSequence₂.const x1).mul b11)).add (IsBoundedSequence₂.const x3)).mul bi
    obtain ⟨D, hD⟩ := h
    refine ⟨D, fun m => ?_⟩
    have e : N m 0 1 = (α * f m 0 1 + x1 * f m 1 1 + x3) * (c * f m 1 1 + d)⁻¹ := by
      rw [← n01 m]; field_simp [he m]
    show ‖N m 0 1‖ ≤ D
    rw [e]; exact hD m
  have bN10 : IsBoundedSequence₂ (fun m => N m 1 0) := by
    have h := ((((IsBoundedSequence₂.const a).mul b10).add (IsBoundedSequence₂.const y)).add (bN11.mul bs).neg).mul (IsBoundedSequence₂.const β⁻¹)
    obtain ⟨D, hD⟩ := h
    refine ⟨D, fun m => ?_⟩
    have e : N m 1 0 = (a * f m 1 0 + y + -(N m 1 1 * (c * f m 1 0 + g))) * β⁻¹ := by
      rw [← n10 m]; field_simp [hβ0]; ring
    show ‖N m 1 0‖ ≤ D
    rw [e]; exact hD m
  have bE : IsBoundedSequence₂ (fun m => (x1 * f m 1 0 + x2 + -(N m 0 1 * (c * f m 1 0 + g))) * β⁻¹) :=
    ((((IsBoundedSequence₂.const x1).mul b10).add (IsBoundedSequence₂.const x2)).add (bN01.mul bs).neg).mul (IsBoundedSequence₂.const β⁻¹)
  obtain ⟨CE, hCE⟩ := bE
  obtain ⟨C1, hC1⟩ := bN01
  obtain ⟨C2, hC2⟩ := bN10
  set ρ := Complex.normSq α with hρd
  have hρ : 0 < ρ := Complex.normSq_pos.mpr hα0
  have hρc : α * β⁻¹ = (ρ : ℂ) := by
    rw [hβi, Complex.star_def, Complex.mul_conj]
  set E : ℕ → ℂ := fun m => (x1 * f m 1 0 + x2 + -(N m 0 1 * (c * f m 1 0 + g))) * β⁻¹ with hEd
  have e00 : ∀ m, N m 0 0 = (ρ : ℂ) * f m 0 0 + E m := by
    intro m
    have h1 : N m 0 0 = (α * f m 0 0 + x1 * f m 1 0 + x2 + -(N m 0 1 * (c * f m 1 0 + g))) * β⁻¹ := by
      rw [← n00 m]; field_simp [hβ0]; ring
    rw [h1, ← hρc, hEd]
    ring
  refine ⟨hneg, hN, ⟨max C1 (max C2 (ρ * C + CE)), fun m => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · exact (hC1 m).trans (le_max_left _ _)
  · exact (hC2 m).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [e00, Complex.add_im, Complex.im_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_im_le_norm _).trans (hCE m)))
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hC m).2.2 hρ.le
  · refine tendsto_atBot_mono (fun m => ?_) (tendsto_atBot_add_const_right _ CE (htop.const_mul_atBot hρ))
    rw [e00, Complex.add_re, Complex.re_ofReal_mul]
    have := (Complex.re_le_norm (E m)).trans (hCE m)
    linarith

theorem stab_one {p : GL RankFourIndex F} (hp : IsUni p) (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace₂ F true ↔ v ∈ standardIsotropicSubspace₂ F true)
    {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) :
    ∃ z', IsKlingenStandardSeq (fun m w => transformedCoordinate (p.val.map w.embedding) (ζ m w)) z' := by
  have hcol := (hW (Pi.single (Sum.inl 0) 1)).mpr ((mem_one _).mpr (by simp))
  rw [mem_one, mulVec_single_one] at hcol
  obtain ⟨k1, k2, k3⟩ := hcol
  have place : ∀ w : InfinitePlace F, ∃ z' : ℂ, z'.re < 0 ∧
      Tendsto (fun m => transformedCoordinate (p.val.map w.embedding) (ζ m w) 1 1) atTop (𝓝 z') ∧
      (∃ C : ℝ, ∀ m, ‖transformedCoordinate (p.val.map w.embedding) (ζ m w) 0 1‖ ≤ C ∧
        ‖transformedCoordinate (p.val.map w.embedding) (ζ m w) 1 0‖ ≤ C ∧ |(transformedCoordinate (p.val.map w.embedding) (ζ m w) 0 0).im| ≤ C) ∧
      Tendsto (fun m => (transformedCoordinate (p.val.map w.embedding) (ζ m w) 0 0).re) atTop atBot := by
    intro w
    set P := p.val.map w.embedding with hPd
    have hU := uni_place hp w
    have c1 : P (Sum.inl 1) (Sum.inl 0) = 0 := by
      have : p.val (Sum.inl 1) (Sum.inl 0) = 0 := k1
      simp [hPd, this]
    have c2 : P (Sum.inr 0) (Sum.inl 0) = 0 := by
      have : p.val (Sum.inr 0) (Sum.inl 0) = 0 := k2
      simp [hPd, this]
    have c3 : P (Sum.inr 1) (Sum.inl 0) = 0 := by
      have : p.val (Sum.inr 1) (Sum.inl 0) = 0 := k3
      simp [hPd, this]
    obtain ⟨hαβ, r1, r2, m1, m2, m3⟩ := kl_row P hU c1 c2 c3
    have eqs := fun m => newZ_entry_equations P (ζ m w) c3 c2 c1 r1 r2 (stab_place P hU (ζ m w) (hs.dom m w)).1
    obtain ⟨y1, y2, y3, y4⟩ := kl_analytic _ _ _ _ _ _ (P (Sum.inl 0) (Sum.inl 1)) (P (Sum.inl 0) (Sum.inr 0))
      (P (Sum.inl 0) (Sum.inr 1)) (P (Sum.inl 1) (Sum.inr 0)) (P (Sum.inr 1) (Sum.inr 0)) (z w)
      (fun m => transformedCoordinate P (ζ m w)) (fun m => ζ m w) hαβ m1 m2 m3 (hs.neg w) (hs.lim w)
      (by
        obtain ⟨C, hC⟩ := hs.bdd
        exact ⟨C, fun m => hC m w⟩)
      (hs.top w) (fun m => (eqs m).1) (fun m => (eqs m).2.1) (fun m => (eqs m).2.2.1)
      (fun m => (eqs m).2.2.2.1) (fun m => (eqs m).2.2.2.2)
    exact ⟨_, y1, y2, y3, y4⟩
  choose z' h1 h2 h3 h4 using place
  choose C hC using h3
  obtain ⟨C', hC'⟩ := finite_bound C
  refine ⟨z', (stab_seq hp hs.dom).1, h1, h2, ⟨C', fun m w => ?_⟩, h4⟩
  obtain ⟨b1, b2, b3⟩ := hC w m
  exact ⟨b1.trans (hC' w), b2.trans (hC' w), b3.trans (hC' w)⟩

end MajorantStandardSequence

theorem stdStabA (F : Type) [Field F] [NumberField F] [IsCMField F] : TStdStab F := by
  intro ζ δ h
  cases δ with
  | none =>
    refine ⟨fun p hp hW => ?_, fun t a b ha ht => MajorantStandardSequence.scale_two h t a b ha ht⟩
    have hq := MajorantStandardSequence.stab_seq hp h.dom
    exact ⟨_, none, _, MajorantStandardSequence.stab_two hp hW h, rfl, hq.2.1, hq.2.2⟩
  | some z =>
    refine ⟨fun p hp hW => ?_, fun t a b ha ht => MajorantStandardSequence.scale_one h t a b ha ht⟩
    have hq := MajorantStandardSequence.stab_seq hp h.dom
    obtain ⟨z', hz⟩ := MajorantStandardSequence.stab_one hp hW h
    exact ⟨_, some z', _, hz, rfl, hq.2.1, hq.2.2⟩

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem val_mul_inv (a : GL RankFourIndex F) : a.val * a⁻¹.val = 1 := by
  rw [← Units.val_mul]; simp

theorem val_inv_mul (a : GL RankFourIndex F) : a⁻¹.val * a.val = 1 := by
  rw [← Units.val_mul]; simp

theorem uni_prod {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConj F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConj F))ᵀ * Sfm F * b.val = Sfm F := hb
  change ((a * b).val.map (cmConj F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']

theorem uni_inverse {a : GL RankFourIndex F} (ha : IsUni a) : IsUni a⁻¹ := by
  have ha' : (a.val.map (cmConj F))ᵀ * Sfm F * a.val = Sfm F := ha
  change ((a⁻¹).val.map (cmConj F))ᵀ * Sfm F * (a⁻¹).val = Sfm F
  have h1 : (a⁻¹.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, val_mul_inv]
    simp
  conv_lhs => rw [← ha']
  calc _ = ((a⁻¹.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ) * Sfm F * (a.val * a⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, val_mul_inv]; simp

theorem mem_cusp (k : GL RankFourIndex F) (one : Bool) (u : RankFourIndex → F) :
    k.val *ᵥ u ∈ cuspSubspace₂ k one ↔ u ∈ standardIsotropicSubspace₂ F one := by
  unfold cuspSubspace₂
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = u := by
      have := congrArg (fun x => k⁻¹.val *ᵥ x) he
      simpa [mulVec_mulVec, val_inv_mul] using this
    rwa [← h]
  · intro h
    exact ⟨u, h, rfl⟩

theorem majorantNormSq_unitary_invariant₂ (P : Matrix RankFourIndex RankFourIndex ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (z : Matrix RankFourIndex (Fin 2) ℂ)
    (x : RankFourIndex → ℂ) : majorantNormSq₂ (P * z) (P *ᵥ x) = majorantNormSq₂ z x := by
  have e : Pᴴ * majorantMatrix₂ (P * z) * P = majorantMatrix₂ z := by
    unfold majorantMatrix₂
    rw [form_act P hU]
    set W := (zᴴ * Sfm ℂ * z)⁻¹
    have e1 : Pᴴ * (Sfm ℂ * (P * z) * W * (P * z)ᴴ * Sfm ℂ) * P =
        (Pᴴ * Sfm ℂ * P) * z * W * zᴴ * (Pᴴ * Sfm ℂ * P) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hU] at e1
    rw [Matrix.mul_sub, Matrix.sub_mul, hU, Matrix.mul_smul, Matrix.smul_mul, e1]
  unfold majorantNormSq₂
  have e2 : star (P *ᵥ x) ⬝ᵥ (majorantMatrix₂ (P * z) *ᵥ (P *ᵥ x)) = star x ⬝ᵥ ((Pᴴ * majorantMatrix₂ (P * z) * P) *ᵥ x) := by
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [e2, e]

theorem nrm_act {g : GL RankFourIndex F} (hg : IsUni g) (Z : Frame₃ F) (u : RankFourIndex → F) :
    nrmF (actF g.val Z) (g.val *ᵥ u) = nrmF Z u := by
  unfold nrmF
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (fun i => w.embedding ((g.val *ᵥ u) i)) =
      g.val.map w.embedding *ᵥ (fun i => w.embedding (u i)) := by
    funext i
    exact RingHom.map_mulVec w.embedding g.val u i
  rw [e]
  exact majorantNormSq_unitary_invariant₂ _ (uni_place hg w) _ _

theorem lat_mul {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    (x : RankFourIndex → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • x ∈ Λ := by
  have hx : x ∈ Submodule.span F (Λ : Set (RankFourIndex → F)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d, hd, h1⟩ := ihx
    obtain ⟨e, he, h2⟩ := ihy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    have : (d * e) • (x + y) = e • (d • x) + d • (e • y) := by
      rw [smul_add, mul_smul, mul_comm, mul_smul, smul_comm d e x, smul_comm e d y]
    rw [this]
    exact Λ.add_mem (Λ.smul_mem _ h1) (Λ.smul_mem _ h2)
  | smul c x _ ih =>
    obtain ⟨d, hd, h1⟩ := ih
    obtain ⟨p, q, hq, hc⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqF : algebraMap (𝓞 F) F q ≠ 0 := by simpa using hq0
    refine ⟨q * d, mul_ne_zero hq0 hd, ?_⟩
    have : (q * d) • (c • x) = p • (d • x) := by
      ext i
      simp only [Pi.smul_apply]
      simp only [Algebra.smul_def, smul_eq_mul, map_mul, ← hc, Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
    rw [this]
    exact Λ.smul_mem _ h1

theorem std_dom {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) : ∀ m, InDom (ζ m) := by
  cases δ with
  | none => exact IsSiegelStandardSeq.dom h
  | some z => exact IsKlingenStandardSeq.dom h

theorem single_mem (one : Bool) : (Pi.single (Sum.inl 0) 1 : RankFourIndex → F) ∈ standardIsotropicSubspace₂ F one := by
  unfold standardIsotropicSubspace₂
  cases one
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

end MajorantStandardSequence

theorem standardSequencePropertiesOver_of_witt (F : Type) [Field F] [NumberField F] [IsCMField F] : THtInf F → WittIsotropicSubspaceIsCusp₂ F → StandardSequencePropertiesOver F := by
  intro hH _
  refine ⟨fun ζ hζ g hg => MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg hζ), fun Z g hg hZ => MajorantStandardSequence.act_neg hg hZ,
    fun Z h hd hZ => MajorantStandardSequence.isNeg_changeFrame_of_detProd_ne_zero hd hZ, ?_, ?_⟩
  · intro g g' ζ δ hg hg' hs hW
    have hp : IsUni (g'⁻¹ * g) := MajorantStandardSequence.uni_prod (MajorantStandardSequence.uni_inverse hg') hg
    have hg'p : g'.val * (g'⁻¹ * g).val = g.val := by
      rw [Units.val_mul, ← Matrix.mul_assoc, MajorantStandardSequence.val_mul_inv, Matrix.one_mul]
    have hstab : ∀ v, (g'⁻¹ * g).val *ᵥ v ∈ standardIsotropicSubspace₂ F δ.isSome ↔ v ∈ standardIsotropicSubspace₂ F δ.isSome := by
      intro v
      rw [← MajorantStandardSequence.mem_cusp g', mulVec_mulVec, hg'p, hW, MajorantStandardSequence.mem_cusp]
    obtain ⟨ζ', δ', h, hstd, hsome, hdet, heq⟩ := (stdStabA F ζ δ hs).1 _ hp hstab
    refine ⟨ζ', δ', h, hsome, hstd, fun m => ⟨hdet m, ?_⟩⟩
    have e1 : actF g.val (standardFrame₂ (ζ m)) = actF g'.val (actF (g'⁻¹ * g).val (standardFrame₂ (ζ m))) := by
      funext w
      simp only [actF]
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, hg'p]
    rw [e1, heq m]
    funext w
    simp only [actF, changeFrame₃, Matrix.mul_assoc]
  · intro Γ Λ n g ζ δ hA hg hs Z₀ φ γ h hZ₀ hφ hγ hdet hT
    obtain ⟨d, hd, hv⟩ := MajorantStandardSequence.lat_mul hA.span (g.val *ᵥ (Pi.single (Sum.inl 0) 1 : RankFourIndex → F))
    set u : RankFourIndex → F := d • (Pi.single (Sum.inl 0) 1 : RankFourIndex → F) with hu
    have hgu : g.val *ᵥ u = d • (g.val *ᵥ (Pi.single (Sum.inl 0) 1 : RankFourIndex → F)) := by
      ext i
      simp [hu, mulVec, dotProduct, Algebra.smul_def, Finset.mul_sum, Pi.single_apply]
      ring
    have hu0 : u ≠ 0 := by
      intro h0
      have := congrFun h0 (Sum.inl 0)
      simp [hu, hd] at this
    have hv0 : g.val *ᵥ u ≠ 0 := by
      intro h0
      apply hu0
      have := congrArg (fun x => g⁻¹.val *ᵥ x) h0
      simpa [mulVec_mulVec, MajorantStandardSequence.val_inv_mul] using this
    have huW : u ∈ standardIsotropicSubspace₂ F δ.isSome := by
      have h1 := MajorantStandardSequence.single_mem (F := F) δ.isSome
      have e : u = (algebraMap (𝓞 F) F d) • (Pi.single (Sum.inl 0) 1 : RankFourIndex → F) := by
        ext i
        simp [hu, Algebra.smul_def]
      rw [e]
      exact Submodule.smul_mem _ _ h1
    have hshort := (MajorantStandardSequence.short_top hs u huW).comp hφ.tendsto_atTop
    refine hH Γ Λ n hA (fun m => actF g.val (standardFrame₂ (ζ (φ m)))) (fun _ => g.val *ᵥ u)
      (fun m => MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg (MajorantStandardSequence.std_dom hs _)))
      (fun _ => ⟨by rw [hgu]; exact hv, hv0⟩) ?_
      ⟨fun m => ⟨γ m, hγ m⟩, h, Z₀, hZ₀, hdet, hT⟩
    simp only [MajorantStandardSequence.nrm_act hg]
    exact hshort

end UniformisedCompactification
end
end
