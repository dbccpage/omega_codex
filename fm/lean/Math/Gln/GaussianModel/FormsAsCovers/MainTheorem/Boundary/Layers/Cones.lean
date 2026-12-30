import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.DeepBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers.Family
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport
open Transport.Frame (power)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)
open Fibres (translate difference derive)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {F : Family X} {t t' : F.Tests} {D : F.I → Set (P → ℝ)} {u v R G U : P → ℝ} {a a' x y : ℝ}

def times (F : Family X) (u : P → ℝ) : Module.End ℝ F.Tests :=
  .pi fun i => LinearMap.lcomp ℝ ℝ (derive (F.H i) (Cox.const d 0) (.X (F.N i • u))) ∘ₗ .proj i

def cone (F : Family X) (u : P → ℝ) : Module.End ℝ F.Tests := .pi fun i => LinearMap.lcomp ℝ ℝ (translate (F.H i) (difference _ (F.N i • u))) ∘ₗ .proj i

omit [NeZero d] in
theorem cone_eq (k : F.Dom x u) (i) : F.cone u t i = t i - twisted (t i) (-k.deg i) := LinearMap.ext fun f => by
  have m : -(F.N i • u) ∈ Deg (F.H i) := (-k.deg i).2
  refine .trans (congrArg (t i) ?_) (map_sub ..)
  simp [Fibres.translate, difference, m]; rfl

theorem times_eq : F.times u t = F.cone u (Polynomial.aeval (F.cone u) (FormsAsCovers.Tests.exists_logPoly (2 * Cox.const d 0)).choose t) := by
  have (L : Polynomial ℝ) (t i) : Polynomial.aeval (F.cone u) L t i = t i ∘ₗ translate (F.H i) (Polynomial.aeval (difference _ (F.N i • u)) L) := by
    induction L using Polynomial.induction_on generalizing t with
    | C a => ext; simp [-AddMonoidAlgebra.coe_algebraMap]
    | add p q a b => simp [a, b, LinearMap.comp_add]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize Polynomial.C a * Polynomial.X ^ n = L at h
      rw [map_mul, Module.End.mul_apply, h, mul_comm L]; simp only [map_mul, Polynomial.aeval_X]; rfl
  funext i
  have := this (.X * (FormsAsCovers.Tests.exists_logPoly (2 * Cox.const d 0)).choose) t i
  rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply] at this
  rw [this]; exact congrArg (t i ∘ₗ Fibres.translate _ ·) (MvPolynomial.aeval_X ..)

theorem value_times (p : F.Dom x u) (q : F.Dom y v) (c : ℝ) {i} {Y : X.Over} (E : Y.Cx (F.H i)) :
    value (F.times (c • u + v) t i) E = c * value (F.times u t i) E + value (F.times v t i) E := by
  have div := Fibres.div_theory (F.H i) Y
  have test := (Y.all.cox (F.H i)).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular _) fun _ => True
  have e θ := Fibres.chi_eq_euler (F.H i) Y E ▸ Fibres.derive_eq div θ Period.Local.euler (Cox.ob E)
  refine .trans (congrArg (t i) (funext fun g => ?_)) ((map_add ..).trans (congrArg (· + _) (map_smul (t i) c _)))
  refine (congrFun (e _) g).trans (.trans ?_ congr(c * $(e _) g + $(e _) g).symm)
  rw [smul_add, smul_comm]
  exact (FormsAsCovers.Tests.Sheaves.thick_top.op_X_add test.1 trivial (div.ge (c • p.deg i).2) (div.ge (q.deg i).2)).trans
    (congrArg (· + _) (FormsAsCovers.Tests.Sheaves.thick_top.op_X_smul test trivial (div.ge (p.deg i).2) c))

variable (d) in
def tiny : ℝ := slight d / 2 / (power d * 2)

theorem tiny_pos : 0 < tiny d := by have := slight_pos d; unfold tiny power; positivity

theorem tiny_le : tiny d ≤ slight d / 2 := div_le_self (half_pos (slight_pos d)).le (mod_cast Nat.one_le_iff_ne_zero.2 (by simp [power]))

theorem Dom.one (k : F.Dom (tiny d) u) : F.Dom 1 u := k.mono (tiny_le.trans (by linarith [slight_le_one d]))

theorem Dom.power (k : F.Dom (tiny d) u) : F.Dom (slight d / 2) ((power d * 2) • u) := by
  have := k.smul (Nat.cast_nonneg (Frame.power d * 2))
  rwa [Nat.cast_smul_eq_nsmul, tiny, Nat.cast_mul, Nat.cast_two, mul_div_cancel₀ _ (by simp [Frame.power])] at this

theorem Small.bounded (s : F.Small D) (p : 0 ≤ u) (k : F.Dom (tiny d) u) {i} {ι : Type} [Fintype ι] {b θ : ι → ℝ} (w : Weighs b θ (1 / 8)) (a0 : 0 ≤ a)
    (h : Bounded X (t i) (F.add ((power d * 2) • u) D i) (F.h i) fun _ E => a * size (F.h i) E + gauges (F.h i) b θ E) : Bounded X (F.cone u t i) (D i) ((2 : ℝ) • F.h i)
      fun _ E => price d * cost d 1 * a * along (F.h i) (k.deg i) E + 2 * price d * (cost d 1 + 1) * gauges (F.h i) b (2 * θ ·) E := by
  have e : power d • 2 • k.deg i = k.power.deg i := Subtype.ext (by simp only [Dom.deg, Submodule.coe_smul_of_tower]; module)
  rw [cone_eq k]
  exact bounded_cone (Z := k.deg i) (F.ample i) (F.big i) (s i) (smul_nonneg (F.pos i).le p) (e ▸ (k.power.mono (half_le_self (slight_pos d).le)).dom i) (k.one i) w.mono a0 (by rwa [e])

omit [NeZero d] in
theorem gauges_mul {H} {h : Deg H} {Y : X.Over} {E : Y.Cx H} {ι : Type} [Fintype ι] {b θ : ι → ℝ} : gauges h (x * b ·) θ E = x * gauges h b θ E := by
  simp only [gauges, mul_assoc, Finset.mul_sum]

theorem Small.cone (s : F.Small D) (p : 0 ≤ u) (k : F.Dom (tiny d) u) (a0 : 0 ≤ a) (h : F.Deep t (F.add ((power d * 2) • u) D) a) :
    F.Deep (F.cone u t) D (price d ^ 2 * cost d 1 * (1 + cost d 1) * a) :=
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1
  bind h h (price d ^ 2 * cost d 1 * (1 + cost d 1)) (4 * price d ^ 2 * (cost d 1 + 1)) 2 (by positivity) (by positivity) two_pos fun i _ _ b θ w η η0 h _ Y E f => by
    have w' := w.mul two_pos (x := 1 / 2) (by norm_num)
    refine (Bounded.shorter (a := price d * cost d 1 * (a + η) * (1 + cost d 1)) (fun Y E f => (s.bounded p k w (by positivity) h f).trans ?_) (frames d) (F.big i) (F.ample i)
      (price_areSmall_inv_smul_of_areSmall (F.ample i) (s i)) (w'.heavier (a := 2 * price d * (cost d 1 + 1)) (by positivity)) (by positivity) f).trans ?_ <;> simp only [gauges_mul]
    · grw [along, loss_le_size (A := Y.all.rich _) (F.ample i).nef (a := k.deg i) (k.one i)]; linarith
    grw [← w'.gauges_nonneg]; linarith

theorem Small.even (s : F.Small D) (p : 0 ≤ R) (le : R ≤ G) (k : F.Dom (tiny d) R) {K : ℕ} (K0 : 0 < K) (wide : F.Dom (slight d) ((K : ℝ) • G)) (a0 : 0 ≤ a) (a1 : 0 ≤ a')
    (h : F.Deep t (F.add ((power d * 2) • R) D) (K * a)) (band : F.Deep (F.cone R t) (F.add ((K : ℝ) • G) D) a') :
    F.Deep (F.cone R t) D (1029 * cost d 1 ^ 2 * price d ^ 7 * (1 + cost d 2) * a + 145 * price d ^ 3 * a') := by
  have c1 := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 2
  have K1 : (1 : ℝ) ≤ K := mod_cast K0
  have g : F.Dom 1 G := by
    simpa [K0.ne'] using (wide.smul (c := (K : ℝ)⁻¹) (by simp)).mono ((mul_le_of_le_one_left (slight_pos d).le K.cast_inv_le_one).trans (slight_le_one d))
  refine bind h band (1029 * cost d 1 ^ 2 * price d ^ 7 * (1 + cost d 2) + 145 * price d ^ 3) (580 * price d ^ 3 * (2 * price d * (cost d 1 + 1))) 2 (by positivity)
    (by positivity) two_pos fun i _ _ b θ w η η0 h band Y E f => ?_
  have w' := w.mul two_pos (x := 1 / 2) (by norm_num)
  have e : K • g.deg i = wide.deg i := Subtype.ext (by simp only [Dom.deg, Submodule.coe_smul_of_tower]; module)
  refine (bounded_even (G := g.deg i) (a := price d * cost d 1 * (a + η) * (1 + cost d 2)) (a' := a' + η) (F.ample i) (F.big i) (s i) K0 (smul_nonneg (F.pos i).le (p.trans le))
    (e ▸ wide.dom i) (w'.heavier (a := 2 * price d * (cost d 1 + 1)) (by positivity)) (by positivity) (by positivity) w.mono
      (fun Y E f => (s.bounded p k w (by positivity) h f).trans ?_) (by rwa [e]) f).trans ?_ <;> simp only [gauges_mul]
  · have := loss_nonneg (F.h i) (g.deg i) (Y.all.of (g.deg i) 1) E
    grw [along_le_of_broad (Y := Y) (w := k.deg i) (g := g.deg i) (K := 2) (F.ample i).nef (smul_nonneg (F.pos i).le p) (((k.one.dom i).sub (g.dom i)).congr (by module) rfl)
      (Y.all.one (smul_nonneg (F.pos i).le (p.trans le))) (.mono (sub_nonneg.2 (smul_le_smul_of_nonneg_left le (F.pos i).le)) (.of_mem (zero_mem (convex P).Convex) (Y.all.one le_rfl)))]
    nth_grw 1 [le_mul_of_one_le_left η0.le K1]; linarith
  nth_grw 1 [le_mul_of_one_le_left w'.gauges_nonneg (show 1 ≤ 2 * price d * (cost d 1 + 1) by nlinarith)]; linarith

variable (d)

theorem exists_todd (L : Polynomial ℝ) : ∃ C ≥ (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃t D u a⦄, F.Small D → F.Dom 1 u → 0 ≤ a → F.Deep t D a →
    F.Deep (Polynomial.aeval (F.cone u) L t) D (C * a) := by
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1
  induction L using Polynomial.induction_on with
  | C x => exact ⟨|x|, abs_nonneg x, fun _ _ _ _ _ _ _ _ _ _ _ h => by simpa using smul h x⟩
  | add p q a b =>
    obtain ⟨⟨A, A0, p⟩, B, B0, q⟩ := And.intro a b
    exact ⟨A + B, by positivity, fun _ _ _ _ _ _ _ _ s k a0 h => by simpa [add_mul] using sum (p s k a0 h) (q s k a0 h)⟩
  | monomial n x ih =>
  obtain ⟨C, C0, ih⟩ := ih
  refine ⟨C * (1 + price d * cost d 1), by positivity, fun P _ X F t D u a s k a0 h => ?_⟩
  rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, Polynomial.aeval_X, mul_assoc C]
  refine ih s k (by positivity) ?_
  convert linear h (s.twisted h a0 k.neg) 1 (-1) using 1
  · funext i; rw [cone_eq k, show -k.deg i = k.neg.deg i from Subtype.ext (smul_neg ..).symm]; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp; ring

theorem exists_times : ∃ C ≥ (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃t D u a⦄, F.Small D → u ∈ F.base → 0 ≤ u → F.Dom (tiny d) u → 0 ≤ a →
    F.HasDeepNormOnLayer t D u a → F.Deep (F.times u t) D (C * a) := by
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1
  obtain ⟨C, C0, todd⟩ := exists_todd d (FormsAsCovers.Tests.exists_logPoly (2 * Cox.const d 0)).choose
  refine ⟨price d ^ 2 * cost d 1 * (1 + cost d 1) * C * (2 * price d ^ 3), by positivity, fun P _ X F t D u a s m p k a0 h => ?_⟩
  rw [times_eq]
  exact mono (s.cone p k (by positivity) (todd (s.add (nsmul_nonneg p _) (k.power.mono (half_le_self (slight_pos d).le))) k.one (by positivity)
    (s.deep (c := (power d * 2 : ℕ)) h a0 (nsmul_mem m _) (nsmul_nonneg p _) (by rw [posPart_of_nonneg p, Nat.cast_smul_eq_nsmul]) k.power))) (le_of_eq (by ring))

theorem exists_far : ∃ C ≥ (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃t D R G a w⦄ ⦃K : ℕ⦄, F.Small D → 0 < K → R ∈ F.base → G ∈ F.base →
    R ∈ Icc 0 G → F.Dom (tiny d / 2) R → F.Dom (tiny d / 2) ((K : ℝ) • G) → 0 ≤ a → 0 ≤ w → F.HasDeepNormOnLayer t D R a → F.HasDeepNormOnLayer t D (R ⊓ (G - R)) w →
      F.Deep ((K : ℝ) • F.times R t) D (C * (a + K * w)) := by
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 2; have t0 := tiny_pos (d := d); have half := half_le_self (slight_pos d).le
  obtain ⟨⟨T, T0, todd⟩, C, C0, times⟩ := And.intro (exists_todd d (FormsAsCovers.Tests.exists_logPoly (2 * Cox.const d 0)).choose) (exists_times d)
  refine ⟨(1029 * cost d 1 ^ 2 * price d ^ 7 * (1 + cost d 2) * T + 145 * price d ^ 3 * (2 * price d ^ 3) * C) * (2 * price d ^ 3), by positivity,
    fun P _ X F t D R G a w K s K0 mR mG ⟨R0, le⟩ dR dG a0 w0 strict wall => ?_⟩
  have mK : (K : ℝ) • G ∈ F.base := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem mG K
  have G0 : 0 ≤ (K : ℝ) • G := smul_nonneg K.cast_nonneg (R0.trans le)
  have g : F.Dom (tiny d / 2) G := by simpa [K0.ne'] using (dG.smul (c := (K : ℝ)⁻¹) (by simp)).mono (mul_le_of_le_one_left (by positivity) K.cast_inv_le_one)
  have gap : F.Dom (tiny d) (G - R) := by simpa [sub_eq_add_neg] using g.add dR.neg
  replace dR := dR.mono (half_le_self t0.le); replace dG := dG.mono (half_le_self t0.le)
  have near : F.HasDeepNormOnLayer ((K : ℝ) • F.times R t) D R (C * (a + K * w)) := by
    obtain ⟨x, x0, s', wall⟩ := s.nest wall mR (sub_mem mG mR)
    obtain ⟨y, ⟨y0, k⟩, strict⟩ := ((eventually_dom (F.posPart mR) (slight_pos d)).and (s.eventually strict (F.posPart mR) (posPart_nonneg R) (one_smul ..).ge)).exists
    refine (HasDeepNormOnLayer.add ⟨y, y0, times (s.add (smul_nonneg y0.le (posPart_nonneg R)) k) mK G0 dG a0 (.of strict)⟩
      ⟨x, x0, smul (times s' (sub_mem mG mR) (sub_nonneg.2 le) gap w0 wall) (-K)⟩ s mR).imp fun _ => .imp_right (imp · (by simp; linarith) fun i Y E f => ⟨f, ?_⟩)
    have p := value_times (t := t) g gap (-1) E; have q := value_times (t := t) dR gap 1 E; have r := value_times (t := t) g g (K - 1) E
    rw [one_smul, add_sub_cancel] at q; rw [sub_smul, one_smul, sub_add_cancel] at r
    change (K : ℝ) * value _ E = value _ E + -(K : ℝ) * value _ E
    rw [r, q]; ring
  have far : F.HasDeepNormOnLayer ((K : ℝ) • F.times R t) D (G - R) (C * (a + K * w)) := (s.nest (inf_comm R _ ▸ wall) (sub_mem mG mR) mR).imp fun _ => .imp_right fun h =>
    mono (smul (times h.1 mR R0 dR w0 h.2) K) (by simp; linarith [mul_nonneg C0 a0])
  have band := s.deep (c := K) (s.union near far (by positivity) mR (sub_mem mG mR)) (by positivity) mK G0
    (by simp [posPart_of_nonneg, R0, le, R0.trans le]) (dG.mono tiny_le)
  rw [times_eq, ← map_smul] at band ⊢
  refine mono (s.even (a := T * (2 * price d ^ 3 * (a + K * w))) R0 le dR K0 (dG.mono (tiny_le.trans half)) (by positivity) (by positivity) (mono (smul
    (todd (s.add (nsmul_nonneg R0 _) (dR.power.mono half)) dR.one (by positivity) (s.deep (c := (power d * 2 : ℕ)) strict a0 (nsmul_mem mR _) (nsmul_nonneg R0 _)
      (by rw [posPart_of_nonneg R0, Nat.cast_smul_eq_nsmul]) dR.power)) K) ?_) band) (le_of_eq (by ring))
  rw [Nat.abs_cast]; gcongr; exact le_add_of_nonneg_right (by positivity)

end FormsAsCovers.Summit.Layers.Family
