import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.TriangularDivisor
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Chamber

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology Set Module
open Bars (Whole)
variable {n d r : ℕ} {P : Type} [Meets d P] {ι α : Type} [Fintype ι] [Fintype α]

instance instSecondCountableTopologyGeneralLinearGroupFinReal : SecondCountableTopology (GL (Fin n) ℝ) :=
  (Function.LeftInverse.isEmbedding (f := realGL) (g := up) (realGL_joinGL · 1) continuous_realGL continuous_up).secondCountableTopology

theorem rees_span {z D R : P → ℝ} {S} {x : ι → P → ℝ} {f : α → P → ℝ} (v : IsVertical z D) (aff : IsAffine S) (card : Fintype.card ι = d) (two : 2 ≤ d)
    (unit : ∀ i, x i ∈ units P) (span : ∀ a, f a ∈ Submodule.span ℝ (range x)) (flat : FlatOn S R)
    (h : ∀ᶠ p in almost P, z p = 0 → 0 < D p → p ∈ S ∧ 0 ≤ R p ∧ IsLeast (range (f · p)) (D p + R p)) : ∀ᶠ p in almost P, z p = 0 → D p = 0 := by
  classical
  have this (a) : ∃ L : Dual ℝ (ι → ℝ), ∀ p, f a p = L (x · p) :=
    have ⟨w, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span a)
    ⟨∑ i, w i • .proj i, by simp [← e]⟩
  choose L eL using this
  simp only [eL] at h
  suffices ∀ᶠ p in almost P, ∀ t ∈ {t : (ι → ℝ) × ℝ | 0 ≤ t.2 ∧ ∃ μ > t.2, IsLeast (range (L · t.1)) μ}, t = ((x · p), R p) → z p = 0 → ¬0 < D p by
    filter_upwards [this, h] with p a b z
    exact (v.nonneg p).antisymm' (not_lt.1 fun l => a _ ⟨(b z l).2.1, _, lt_add_of_pos_left _ l, (b z l).2.2⟩ rfl z l)
  refine eventually_of_nhds fun ⟨y, t⟩ ⟨zt, μ, lt, least⟩ => ?_
  have zμ : 0 < μ := zt.trans_lt lt
  let Ω : ConvexCone ℝ (ι → ℝ) := ⟨{y | ∀ a, 0 < L a y}, fun c z y h a => by simpa using mul_pos z (h a), fun x p y q a => by simpa using add_pos (p a) (q a)⟩
  have op : IsOpen {y | ∀ a, 0 < L a y} := ofPred_forall _ ▸ isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (L a).continuous_of_finiteDimensional
  have my : y ∈ Ω := fun a => zμ.trans_le (least.2 ⟨a, rfl⟩)
  obtain ⟨κ, _, b, o, mem, pos, -⟩ := exists_simplex (Ω := Ω) (U := Ω) op op le_rfl ⟨y, my⟩ (by simpa [card]) my fun e => least.1.elim fun a k => by simp [← k, e] at zμ
  have : Nonempty κ := ⟨o⟩
  let l (k) : Dual ℝ (ι → ℝ) := (μ / b.coord k y) • b.coord k
  have F (k) : FlatOn S fun p => l k (x · p) - R p :=
    ((FlatOn.sum fun i _ => (FlatOn.of_unit (unit i)).const_mul _).congr fun p _ => .symm (((l k).pi_apply_eq_sum_univ _).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..))).sub flat
  obtain ⟨K, cK, eK⟩ := exists_concave F
  replace eK (p) (m : p ∈ S) : IsLeast (range fun k => l k (x · p) - R p) (-K p) :=
    have ⟨k, a⟩ := Finite.exists_min fun k => l k (x · p) - R p
    have : IsLeast (range fun k => l k (x · p) - R p) _ := ⟨⟨k, rfl⟩, forall_mem_range.2 a⟩
    eK p m _ this ▸ this
  have nonneg (p) : 0 ≤ min (D p) (max (-K p) 0) := le_min (v.nonneg p) (le_max_right ..)
  have v' := v.of_under (under_of_le v.mem (v.divisor.min (cK.isDivisor.neg.max .zero)) fun p => abs_le_abs_of_nonneg (nonneg p) (min_le_left ..)) nonneg
  have lab : IsLabel z D fun _ => () := fun u _ ⟨H, a⟩ _ => ⟨H, a.convex, fun f _ _ l => ⟨_, (a.shrink (l ())).1, fun _ _ => rfl⟩⟩
  have := v'.rees (o := ()) (r := 1) (C := 1) lab (fun p => by simp) aff (by simp [← finrank_eq_card_basis b, card]) F <| h.mono fun p h z _ p0 => by
    obtain ⟨m, zR, ⟨a, e⟩, -⟩ := h z (lt_min_iff.1 p0).1
    have zK : 0 < -K p := (lt_max_iff.1 (lt_min_iff.1 p0).2).resolve_right (lt_irrefl 0)
    suffices -K p + R p ≤ L a (x · p) from ⟨m, by rw [max_eq_left zK.le, min_eq_right (by linarith [e])]; exact eK p m⟩
    have sum (y) : L a y = ∑ k, b.coord k y * L a (b k) := (congrArg _ (b.sum_repr y).symm).trans (by simp only [map_sum, map_smul]; rfl)
    calc _ = (-K p + R p) / μ * μ := by field_simp
      _ ≤ (-K p + R p) / μ * L a y := by gcongr; exact least.2 ⟨a, rfl⟩
      _ ≤ _ := by
        rw [sum y, sum (x · p), Finset.mul_sum]
        gcongr 1 with k
        have := mem k a; have := pos k
        grw [(eK p m).2 ⟨k, rfl⟩]
        simp only [l, LinearMap.smul_apply, smul_eq_mul, sub_add_cancel]; exact le_of_eq (by field_simp)
  refine ⟨{t | ∀ k, t.2 < l k t.1}, eventually_all.2 fun k => continuous_snd.continuousAt.eventually_lt ((l k).continuous_of_finiteDimensional.comp continuous_fst).continuousAt
    (lt.trans_eq (div_mul_cancel₀ _ (pos k).ne').symm), ?_⟩
  filter_upwards [this, h] with p a b
  rintro _ m rfl z p0
  obtain ⟨k, e⟩ := (eK p (b z p0).1).1
  exact (lt_min p0 (lt_max_of_lt_left (e ▸ sub_pos.2 (m k)))).ne' (a z (by simp))

structure Family (c : P → Chain n) (F : Set P) (τ : P → ℝ) (I J : Fin (r + 1) → Fin n) (Ω : Set (GL (Fin n) ℝ)) : Prop where
  hasUnits : HasUnits c
  first : I 0 ≤ J 0
  whole : ∀ᶠ p in almost P, ∀ g : GL (Fin n) 𝔸, Whole (g • c p) ∧ (IsFinite (g • c p) → p ∈ F)
  flat : FlatOn F τ
  nonneg (p : P) : 0 ≤ τ p
  affine : ∀ u ∈ units P, ∃ φ W, FlatOn F W ∧ ∀ p ∈ F, |u p - (c p).val φ| ≤ W p
  paired : ∀ g ∈ Ω, ∀ p, Tri (c p) g → Paired ((up g)⁻¹ • c p) (range I) (range J)
  deep : ∀ᶠ p in almost P, 0 < (c p).zp 2 → ∀ g ∈ Ω, Tri (c p) g → ∀ ρ, Bar ((up g)⁻¹ • c p) ρ → ρ ≤ τ p + 3 * (c p).zp 2

namespace Family
variable {c : P → Chain n} {F : Set P} {τ : P → ℝ} {I J : Fin (r + 1) → Fin n} {Ω : Set (GL (Fin n) ℝ)} (h : Family c F τ I J Ω)
include h

theorem move (k : GL (Fin n) ℝ) : Family (fun p => (up k)⁻¹ • c p) F τ I J ((k * ·) ⁻¹' Ω) := by
  have e (g p) : (up g)⁻¹ • (up k)⁻¹ • c p = (up (k * g))⁻¹ • c p := by simp [mul_smul]
  refine ⟨h.1.smul _, h.first, h.whole.mono fun p a g => mul_smul g _ (c p) ▸ a _, h.flat, h.nonneg, fun u m => (h.affine u m).elim fun φ a => ⟨(up k)⁻¹ • φ, ?_⟩, ?_, ?_⟩
  · simpa only [smul_val, inv_smul_smul]
  · simpa only [Tri, e, mem_preimage] using fun g => h.paired (k * g)
  · simpa only [Tri, e, smul_fibreWeight, mem_preimage] using h.deep.mono fun p a z g => a z (k * g)

variable [NeZero n] (dim : d = 2 * r + 1) (zr : r ≠ 0)
include dim zr

theorem near_one {η : ℝ} (m : Ω ∈ 𝓝 1) (zη : 0 < η) :
    ∃ N ∈ 𝓝 1, ∀ᶠ p in almost P, ∀ g ∈ N, (c p).z = 0 → Tri (c p) g → ∀ ρ, Bar ((up g)⁻¹ • c p) ρ → ρ ≤ τ p + η * majorant p := by
  obtain ⟨k, U, fU, V, mV, bound, aff⟩ := h.1.exists_bound
  have dU : IsDivisor U := have ⟨_, _, a, _, e⟩ := fU; a.isDivisor.congr (e · trivial |>.1.symm)
  obtain ⟨M, -, size⟩ := dU.exists_le
  let X (i j : Fin n) : Exponent n := ⟨slabWave j - slabDiff i, by simp, by rw [← Test.mass_apply, map_sub]; simp⟩
  have lX (i j) : (X i j).level ∣ 2 := Test.level_sub_dvd (level_slabWave j) (level_diff i)
  obtain ⟨ε, zε, εC, εM⟩ : ∃ ε > 0, (X (I 0) (J 0)).1.sobolev k * ε ≤ 1 ∧ 5 * M * ε ≤ η :=
    have t (a : ℝ) := (continuous_const_mul a).tendsto' 0 0 (mul_zero a)
    (((t _).eventually_le_const one_pos).and ((t _).eventually_le_const zη)).exists_gt
  obtain ⟨V', mV', pen⟩ := exists_penalty n k zε
  have small : ∀ᶠ g in 𝓝 1, g ∈ V ∧ g ∈ V' ∧ g ∈ Ω ∧ ∀ p, Tri (c p) g → ∀ i j, |((up g)⁻¹ • c p).val (X i j) - (c p).val (X i j)| ≤ ε * U p := by
    filter_upwards [mV, mV', m, eventually_all.2 fun i => eventually_all.2 fun j => eventually_up (lX i j) (X i j).3 k zε] with g a b m s
    exact ⟨a, b, m, fun p t i j => by rw [smul_val, inv_inv]; exact s i j (bound g a p t)⟩
  obtain ⟨A, dA, tri, big⟩ := h.1.exists_patch small
  obtain ⟨Ψ, zero, pen⟩ := pen _ big
  obtain ⟨H, -, cH, -, eH⟩ := (h.flat.imp fun _ => .imp fun _ => .imp_right (.imp_right fun a p m => (a p m).1) : ∃ H K, IsConvex H ∧ IsConvex K ∧ ∀ p ∈ F, τ p = H p)
  let α := {a : Fin (r + 1) × Fin (r + 1) // I a.1 ≤ J a.2}
  have : Nonempty α := ⟨0, h.first⟩
  obtain ⟨μ, dμ, least⟩ : ∃ μ, IsDivisor μ ∧ ∀ p, IsLeast (range fun a : α => (c p).val (X (I a.1.1) (J a.1.2))) (μ p) :=
    ⟨_, .inf' Finset.univ_nonempty fun a : α => .of_unit (h.1.1 (X (I a.1.1) (J a.1.2))), fun p =>
      ⟨(Finset.exists_mem_eq_inf' ..).imp fun _ a => a.2.symm, forall_mem_range.2 fun a => Finset.inf'_le (fun a : α => (c p).val (X (I a.1.1) (J a.1.2))) (Finset.mem_univ a)⟩⟩
  let R (p) := 3 * ε * U p + (c p).G Ψ + H p
  let D (p) := max (min (μ p - R p) (min (A p) (μ p - 2 * ε * U p))) 0
  have dD : IsDivisor D := ((dμ.sub (((dU.const_mul _).add (.of_unit (h.1.1 _))).add cH.isDivisor)).min (dA.min (dμ.sub (dU.const_mul _)))).max .zero
  have key : ∀ᶠ p in almost P, (c p).z = 0 → 0 < D p → (p ∈ F ∧ ∃ g ∈ V, Tri (c p) g) ∧ 0 ≤ R p ∧ D p + R p = μ p ∧ (0 < (c p).zp 2 → D p ≤ 3 * (c p).zp 2) := by
    filter_upwards [h.whole, h.deep] with p w deep z pos
    replace w := one_smul (GL (Fin n) 𝔸) (c p) ▸ w 1
    simp only [D, lt_max_iff, lt_self_iff_false, or_false, lt_min_iff] at pos
    obtain ⟨z', g, ⟨gV, gV', gΩ, err⟩, low, t⟩ := tri p w.1 z pos.2.1
    have B := bound g gV p t
    have fin := w.2 ⟨z, z'⟩
    have zH := eH p fin ▸ h.nonneg p
    have top : μ p ≤ U p / ε := ((least p).2 ⟨⟨0, h.first⟩, rfl⟩).trans <| (le_of_abs_le (B.abs_le two_ne_zero _ (lX (I 0) (J 0)))).trans <|
      (le_div_iff₀ zε).2 (by linarith [mul_le_mul_of_nonneg_right εC B.1])
    have zU : 0 < ε * U p := mul_pos zε (B.1.lt_of_ne fun e => by simp only [← e, zero_div] at top pos; linarith)
    have bar {ρ} (z : 0 ≤ ρ) (l : ρ < μ p - ε * U p) := t.bar_of (h.paired g gΩ p t) z <| forall_mem_range.2 fun i => forall_mem_range.2 fun j a =>
      show ρ < Chain.val _ (X (I i) (J j)) by linarith [(abs_le.1 (err p t (I i) (J j))).1, show μ p ≤ (c p).val (X (I i) (J j)) from (least p).2 ⟨⟨(i, j), a⟩, rfl⟩]
    obtain ⟨one, two⟩ := pen g gV' low t B (bar zU.le (by linarith))
    replace bar := bar pos.2.2.le (by linarith)
    have := (not_not.1 (mt two (not_le.2 (by simp only [R] at pos; linarith)))) p _ t bar
    have e : D p = μ p - R p := by simp only [D]; rw [min_eq_right this, min_eq_left (by simp only [R]; linarith), max_eq_left pos.1.le]
    simp only [e, R]
    exact ⟨⟨fin, g, gV, t⟩, by linarith, by ring, fun z => by linarith [deep z g gΩ t _ bar, eH p fin]⟩
  have v : IsVertical (fun p => (c p).z) D := isVertical_of_le (Z := fun p => (c p).zp 2)
    (((IsConvex.of_unit (neg_mem (h.1.1 _))).max .zero).div_const (Real.log_pos one_lt_two).le) (fun _ => z_nonneg _) (fun _ => fibreWeight_nonneg ..) (Real.log_pos one_lt_two)
    (by convert h.1.1 (shrink (2 : ℕ) (origin n)) using 2 with p; rw [← anomaly, (c p).anomaly_nat two_ne_zero]; simp [mul_comm])
    (fun p => (mul_eq_zero.1 (z_mul_fibreWeight ..)).symm) dD (fun _ => le_max_right ..) (C := 3) <| key.mono fun p a z =>
      (le_or_gt (D p) 0).elim (by linarith [·]) fun l => (a ((mul_eq_zero.1 (z_mul_fibreWeight _ 2)).resolve_right z.ne') l).2.2.2 z
  let x : Fin (r + 1) ⊕ Fin r → P → ℝ := fun a p => (c p).G (a.elim (fun i => slabWave (J 0) - slabDiff (I i)) fun j => slabWave (J j.succ) - slabWave (J 0))
  have := rees_span (S := {p ∈ F | ∃ g ∈ V, Tri (c p) g}) (x := x) (R := R) (f := fun (a : α) p => (c p).val (X (I a.1.1) (J a.1.2))) v
    (fun u m => have ⟨φ, W, f, l⟩ := h.affine u m; have ⟨W', f', l'⟩ := aff φ
      ⟨_, (f.mono (sep_subset ..)).add (f'.mono (subset_univ _)), fun p ⟨m, g, a, t⟩ => by linarith [l p m, show |(c p).val φ| ≤ _ from l' g a p t, abs_sub_abs_le_abs_sub (u p) ((c p).val φ)]⟩)
    (by simp; omega) (by omega) (fun _ => h.1.1 _) (fun ⟨⟨i, j⟩, l⟩ => by
      have m (a) : x a ∈ Submodule.span ℝ (range x) := Submodule.subset_span ⟨a, rfl⟩
      cases j using Fin.cases with
      | zero => exact m (.inl i)
      | succ j => convert add_mem (m (.inr j)) (m (.inl i)) using 1; ext p; simp [x, X])
    ((((fU.mono (subset_univ _)).const_mul _).add (h.1.flat _)).add ((h.flat.congr eH).mono (sep_subset ..)))
    (key.mono fun p a z l => ⟨(a z l).1, (a z l).2.1, (a z l).2.2.1 ▸ least p⟩)
  refine ⟨_, small.and (big.and zero), ?_⟩
  filter_upwards [this, h.whole] with p e w g ⟨⟨gV, _, _, err⟩, big, zero⟩ z t ρ bar
  replace w := one_smul (GL (Fin n) 𝔸) (c p) ▸ w 1
  have B := bound g gV p t
  have : ρ - ε * U p ≤ μ p := (least p).1.elim fun a e => by
    linarith [show ρ ≤ Chain.val _ (X (I a.1.1) (J a.1.2)) from t.le_of_bar bar a.2, (abs_le.1 (err p t (I a.1.1) (J a.1.2))).2, e]
  have := mul_le_mul_of_nonneg_left (le_of_abs_le (size p)) zε.le
  have := mul_le_mul_of_nonneg_right εM (majorant_pos p).le
  have := mul_nonneg zε.le B.1; have := h.nonneg p; have := big p ρ t bar; have := zero t B
  by_contra! no
  have := eH p (w.2 ⟨z, (tri p w.1 z (by linarith)).1⟩)
  exact (lt_max_of_lt_left (lt_min (by simp only [R]; linarith) (lt_min (by linarith) (by linarith))) : 0 < D p).ne' (e z)

theorem le (o : IsOpen Ω) : ∀ᶠ p in almost P, ∀ g ∈ Ω, (c p).z = 0 → Tri (c p) g → ∀ ρ, Bar ((up g)⁻¹ • c p) ρ → ρ ≤ τ p := by
  have (j : ℕ) : ∀ᶠ p in almost P, ∀ g ∈ Ω, (c p).z = 0 → Tri (c p) g → ∀ ρ, Bar ((up g)⁻¹ • c p) ρ → ρ ≤ τ p + 1 / (j + 1) * majorant p :=
    eventually_of_nhds fun k m =>
      have ⟨N, a, b⟩ := (h.move k).near_one dim zr (η := 1 / (j + 1)) ((continuous_const_mul k).tendsto' 1 k (mul_one k) (o.mem_nhds m)) (by positivity)
      ⟨_, (continuous_const_mul k⁻¹).tendsto' k 1 (by simp) a, b.mono fun p b g m => by simpa [Tri, mul_smul] using b _ m⟩
  filter_upwards [eventually_countable_forall.2 this] with p a g m z t ρ b
  simpa using ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (majorant p)).const_add (τ p)) (a · g m z t ρ b)

end Family
end FormsAsCovers.Boundary.Lower
