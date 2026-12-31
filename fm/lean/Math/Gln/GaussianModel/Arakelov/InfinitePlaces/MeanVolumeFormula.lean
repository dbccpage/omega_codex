import Gln.GaussianModel.Arakelov.InfinitePlaces.AlmostExactSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current.Infinite.Sheaf
open Filter Topology Function MulOpposite QuaternionForms GaussianFoundations.Laurent Locus Finset
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
open Fintype (card)
variable {σ ι A F R E I : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E]
  [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} {H : 𝔓.Host Y} {D L : MetrisedLineBundle σ ι} {δ ε : ℝ} {q : ℕ+} {n : ℕ} {a d : ℚ}

theorem top_le_koszulInexactness {G Λ M : Type} [AddCommGroup G] [Ring Λ] [AddCommGroup M] [Module Λ M] (μ : Gauge Λ) (z : Fin (n + 1) → Module.End Λ M) (L : G → Submodule Λ M) (u a) :
    μ (L (a + u)) (⨆ j, (L a).map (z j)) ≤ koszulHomologySize μ z L u (a - n • u) := by
  refine μ.le_of_onto (.proj univ) (fun x m => ⟨Pi.single univ x, ⟨fun V _ => ?_, funext fun V => ?_⟩, by simp⟩) ?_
  · obtain rfl | ne := eq_or_ne V univ <;> simp [*, add_smul, ← add_assoc]
  · simp [kos_apply, fun j => (ne_of_mem_of_not_mem' (mem_univ j) (notMem_erase j V)).symm]
  rintro _ ⟨c, m, rfl⟩
  exact Set.mem_of_eq_of_mem (s := (⨆ j, (L a).map (z j) :)) (show kos z c univ = _ from kos_apply ..) (by exact sum_mem fun j _ => zsmul_mem (Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem (p := L a) (by simpa using m (univ.erase j) trivial))) _)

structure Divides (z : Fin (card σ + 1) → Y.tame τ) (L : MetrisedLineBundle σ ι) (ε : ℝ) : Prop where
  mem (j) : (z j).1 ∈ (Y.singles τ).deg L
  out {B f} : Y.Positive (B - (card σ + 1) • L) → B ∈ Y.bounded → f ∈ (Y.singles τ).deg (B + L) →
    ∃ g : _ → Single A τ, (∀ j, g j ∈ (Y.singles τ).deg (B + .const ε)) ∧ ∑ j, g j * z j = f

structure Fan (T : Sheaf H) (q : ℕ+) (n : ℕ) (ε : ℝ) where
  obj : ℚ → Submodule (𝒪 E)ᵐᵒᵖ H.M
  axis : Fin (card σ + 1) → Y.tame τ
  mem (j) : (axis j).1 ∈ (Y.singles τ).deg ((q : ℚ)⁻¹ • .unit)
  le (a : ℚ) : obj a ≤ T.obj (a • .unit)
  fixed : 𝔓.Fixed (half 0) obj
  roots : ∀ η > (0 : ℚ), ∃ z, Divides z (η • .unit) (η * ε) ∧ ∀ j, z j ∈ (keeps obj H.space.form).deg η
  opens {a : ℚ} : ∀ x ∈ obj a, ∀ᶠ d in 𝓝[≥] 0, ∀ f : Y.tame τ, f.1 ∈ (Y.singles τ).deg (d • .unit) → H.space.form f x ∈ obj (a + d)
  exact {a : ℚ} : |a| ≤ n + card σ → IsExact (H.space.form <| axis ·) obj (q : ℚ)⁻¹ a

theorem weaken {f} (h : f ∈ (Y.singles τ).deg D) (e : D.1 = L.1) (l : ∀ v : Y.sphere, D.2 v ≤ L.2 v) : f ∈ (Y.singles τ).deg L := mul_one f ▸ Graded.mul_mem h (one_mem e l)
theorem ray_mem : a • MetrisedLineBundle.unit ∈ Y.bounded := ray_eq (σ := σ) (ι := ι) a ▸ degree_mem _

theorem Divides.mono {z : _ → Y.tame τ} (h : Divides z L δ) (l : δ ≤ ε) : Divides z L ε :=
  ⟨h.1, fun p b m => (h.out p b m).imp fun _ => And.imp_left fun k j => weaken (k j) (by simp) (by simp [l])⟩

namespace Fan
variable {T : Sheaf H} (N : Fan T q n ε)

theorem stable (pos : 0 ≤ ε) {x} (m : x ∈ N.obj a) (p : 0 ≤ d) {c} (l : c + d * ε ≤ 0) {f : Y.tame τ} (h : f.1 ∈ (Y.singles τ).deg (d • .unit + .const c)) : H.space.form f x ∈ N.obj (a + d) := by
  obtain ⟨δ, (δ0 : 0 < δ), near⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (N.opens x m)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt δ0 (card σ + 2)
  obtain ⟨⟨z, div, keep⟩, k, le⟩ := And.intro (N.roots η η0) (exists_lt_nsmul η0 d)
  induction k generalizing d c f with
  | zero => simp [p.not_gt] at le
  | succ k ih =>
    obtain lt | big := lt_or_ge d δ
    · exact near ⟨p, lt⟩ f (weaken h (by simp) fun _ => by simpa using (le_add_of_nonneg_right (by positivity)).trans l)
    obtain ⟨g, mem, e⟩ := div.out (B := (d - η) • .unit + .const c) (((Positive.unit.smul (t := d - (card σ + 2) * η) (by linarith)).add (.const c)).cast (by module)) (add_mem ray_mem const_mem) (Graded.cast h (by module))
    rw [H.space.form_sum e (mem · |>.1) (z · |>.2)]
    exact sum_mem fun j _ => by simpa [add_assoc] using keep j _ _ (ih (d := d - η) (c := c + η * ε) (f := ⟨_, (mem j).1⟩) (by nlinarith [(card σ).cast_nonneg (α := ℚ)]) (by push_cast; linarith)
      (Graded.cast (mem j) (by ext <;> simp)) (by rw [succ_nsmul] at le; linarith))

def span (D : MetrisedLineBundle σ ι) := Submodule.span (𝒪 E)ᵐᵒᵖ {H.space.form f x | (f : Y.tame τ) (_ : f.1 ∈ (Y.singles τ).deg (D + n • .unit)) (x ∈ N.obj (-n))}
theorem span_le : N.span D ≤ T.obj D := Submodule.span_le.2 fun _ ⟨_, h, _, m, e⟩ => e ▸ T.cast (T.stable.mem h _ _ (N.le _ m)) (by module)

def hull : Sheaf H := ⟨N.span, ⟨And.left, fun {e f} h a => (Submodule.span_le (p := (N.span (a + e)).comap _)).2 fun _ ⟨g, k, x, m, eq⟩ =>
    Submodule.subset_span ⟨⟨f, h.1⟩ * g, Graded.mul_mem h k, x, m, eq ▸ congr($(H.space.form.map_mul ..) x)⟩⟩,
  fun t a => (Submodule.span_le (p := (N.span a).comap (Module.toModuleEnd _ _ (𝔓.consts _ t)))).2 fun _ ⟨g, k, x, m, e⟩ => Submodule.subset_span ⟨g, k, _, N.fixed t _ x m, e ▸ H.space.comm ..⟩,
  fun D m => (T.embeds D m).of _ (Submodule.inclusion_injective N.span_le)⟩

theorem base : N.obj (-n) ≤ N.hull.obj (-(n • .unit)) := fun x m => Submodule.subset_span ⟨1, Graded.cast (Graded.one_mem _), x, m, by simp⟩
theorem rough : N.hull.Rough q n N.axis := ⟨N.mem, fun _ => Submodule.span_mono fun _ ⟨f, h, x, m, e⟩ => ⟨f, h, x, N.base m, e⟩⟩

theorem hull_le (pos : 0 ≤ ε) (p : -n ≤ a) {c} (l : c + (a + n) * ε ≤ 0) : N.hull.obj (a • .unit + .const c) ≤ N.obj a := Submodule.span_le.2 fun _ ⟨f, h, _, m, e⟩ =>
  e ▸ by simpa using N.stable (d := a + n) (c := c) (f := f) pos m (by linarith) (mod_cast l) (Graded.cast h (by module))

theorem le_hull (h : ∃ z : ℤ, a = z / q) (p : -n ≤ a) (l : a ≤ n + (card σ + 1) / q) : N.obj a ≤ N.hull.obj (a • .unit) := by
  have u : (0 : ℚ) < (q : ℚ)⁻¹ ∧ (q : ℚ)⁻¹ ≤ 1 := ⟨by simp, Nat.cast_inv_le_one _⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -n + k * (q : ℚ)⁻¹ := by
    obtain ⟨z, rfl⟩ := h
    obtain ⟨k, e⟩ := Int.le.dest (show -n * q ≤ z from mod_cast (le_div_iff₀ (by simp)).1 p)
    exact ⟨k, by rw [← e]; push_cast; field_simp⟩
  clear h p
  induction k with
  | zero => simpa [Nat.cast_smul_eq_nsmul] using N.base
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc] at l ⊢; rw [div_eq_mul_inv] at l ih
    exact (Gauge.strict_eq_zero.1 (bot_unique ((top_le_koszulInexactness ..).trans (N.exact (abs_le.2 (by
      rw [nsmul_eq_mul]; constructor <;> nlinarith [k.cast_nonneg (α := ℚ), (card σ).cast_nonneg (α := ℚ)]))).le))).trans
        (iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun x m => N.hull.cast (N.hull.stable.mem (N.mem j) _ _ (ih (by linarith) m)) (by module))

theorem almost (pos : 0 ≤ ε) (small : δ / 2 + (2 * n + card σ + 1) * ε ≤ 0) (h : ∃ z : ℤ, a = z / q) (l : |a| ≤ n) :
    N.hull.Almost (H.space.form <| N.axis ·) (-δ / 2) (a • .unit + .const δ) ((q : ℚ)⁻¹ • .unit) := fun c m z => by
  have mem (t) := (small_varpi (Y := Y) (τ := τ) t).mem const_mem
  have comm (f c) : kos (H.space.form <| N.axis ·) (H.space.form f <| c ·) = (H.space.form f <| kos (H.space.form <| N.axis ·) c ·) := by
    ext; simp [kos_apply, ← Module.End.mul_apply, (H.space.commute f _).eq]
  have size (V : Finset (Fin (card σ + 1))) : 0 ≤ #V • (q : ℚ)⁻¹ ∧ #V • (q : ℚ)⁻¹ ≤ (card σ + 1) / q := ⟨by positivity, by grw [nsmul_eq_mul, card_finset_fin_le V]; simp [div_eq_mul_inv]⟩
  rw [abs_le] at l
  obtain ⟨b, i, e⟩ := isExact_iff.1 (N.exact (a := a) ((abs_le.2 l).trans (by simp))) (H.space.form ⟨_, (mem (δ / 2)).1⟩ <| c ·) (fun V t =>
    N.hull_le (c := δ / 2) pos (by linarith [size V]) (small.trans' (by
      gcongr _ + ?_ * _; exact_mod_cast show a + #V • (q : ℚ)⁻¹ + n ≤ 2 * n + card σ + 1 by linarith [size V, div_le_self (a := (card σ + 1 : ℚ)) (b := q) (by positivity) (mod_cast q.pos)]))
      (N.hull.cast (N.hull.stable.mem (mem _) _ _ (m V t)) (by ext <;> simp <;> ring))) (by rw [comm, z]; ext; simp)
  refine ⟨(H.space.form ⟨_, (mem (-δ / 2)).1⟩ <| b ·), fun V t => N.hull.cast (N.hull.stable.mem (mem _) _ _
    (N.le_hull (h.elim fun z e => ⟨z + #V, by simp [e]; ring⟩) (by linarith [size V]) (by linarith [size V]) (i V t))) (by ext <;> simp <;> ring), ?_⟩
  rw [comm, e]; exact funext fun _ => form_varpi _ (by ring)

def lower (z : Fin (card σ + 1) → Y.tame τ) := ⨆ j, (N.obj (-(q : ℚ)⁻¹)).map (H.space.form (z j))

theorem volume_near (pos : 0 ≤ ε) (big : 2 * card σ + 3 ≤ n) {f z} (neg : Y.Below (0, f) 0) (p : Y.Positive (MetrisedLineBundle.unit - (0, f))) (h : Divides z ((q : ℚ)⁻¹ • MetrisedLineBundle.unit + (0, f)) ε) :
    (∃ t, mulϖ t (N.obj 0) ≤ N.lower z) ∧ N.lower z ≤ T.obj 0 ∧ |volume N.hull.mod (0, f) + (Len (N.obj 0) (N.lower z)).toReal| ≤ (n + 1) * ε * (2 * T.rank 0) := by
  have u : (0 : ℚ) < (q : ℚ)⁻¹ ∧ (q : ℚ)⁻¹ ≤ 1 := ⟨by simp, Nat.cast_inv_le_one _⟩
  have r := (card σ).cast_nonneg (α := ℚ); qify at big
  have deep {D L t} (p : 0 ≤ t) (l : N.hull.obj D ≤ N.hull.obj (L + .const t)) : mulϖ t (N.hull.obj D) ≤ N.hull.obj L := fun _ m =>
    (((𝔓.tensorScalarPowerAction Y).within p).mem_mulϖ.1 m).elim fun _ h => h.2 ▸ N.hull.smul_mem p (l h.1)
  have a : N.obj 0 ≤ N.hull.obj 0 := by simpa using N.le_hull (a := 0) ⟨0, by simp⟩ (by simp) (by positivity)
  have b : N.lower z ≤ N.hull.obj (0, f) := iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun x m =>
    N.hull.cast (N.hull.stable.mem (h.mem j) _ _ (N.le_hull ⟨-1, by simp [neg_div]⟩ (by linarith) ((neg_nonpos.2 u.1.le).trans (by positivity)) m)) (by module)
  have a' : mulϖ ((n + 1) * ε) (N.hull.obj 0) ≤ N.obj 0 := (deep (by positivity) fun _ m => N.hull.cast m).trans (N.hull_le (c := -((n + 1) * ε)) pos (by simp) (by push_cast; linarith))
  have b' : mulϖ ((n + 1) * ε) (N.hull.obj (0, f)) ≤ N.lower z := (deep (L := (0, f) + MetrisedLineBundle.const (-((n + 1) * ε))) (by positivity) fun _ m => N.hull.cast m).trans <| Submodule.span_le.2 <| by
    rintro _ ⟨g, k, x, m, rfl⟩
    obtain ⟨g, mem, e⟩ := h.out (B := (n - (q : ℚ)⁻¹) • .unit + .const (-((n + 1) * ε))) ((((Positive.unit.smul (t := n - (card σ + 2) * (q : ℚ)⁻¹ - (card σ + 1)) (by nlinarith)).add
      (Y.cone.nsmul_mem p (card σ + 1))).add (.const (-((n + 1) * ε)))).cast (by module)) (add_mem ray_mem const_mem) (Graded.cast k (by ext <;> simp <;> ring))
    rw [H.space.form_sum e (mem · |>.1) (z · |>.2)]
    exact Submodule.sum_mem_iSup fun j => Submodule.mem_map_of_mem <| by
      simpa [sub_eq_add_neg] using N.stable (d := n - (q : ℚ)⁻¹) (c := -(n * ε)) (f := ⟨_, (mem j).1⟩) pos m (by linarith) (by grw [sub_le_self _ u.1.le]; simp)
        (Graded.cast (mem j) (by ext <;> simp; ring))
  refine ⟨?_, b.trans (N.span_le.trans (T.mono (one_mem rfl neg.le))), ?_⟩
  · obtain ⟨t, l, t0⟩ := (eventually_below neg.2 neg.1 rfl).exists
    exact ⟨_, (le_mulϖ_mulϖ (s := (n + 1) * ε) (by positivity) t0 (lt_add_one _)).trans (by grw [a, deep t0 (N.hull.mono (one_mem l.fst l.le)), b'])⟩
  have le := N.hull.mono (one_mem neg.fst neg.le)
  have gap : Locus.gap N.hull.mod (0, f) 0 = Len (N.hull.obj 0) (N.hull.obj (0, f)) := (Len.map_eq (Submodule.injective_subtype (N.hull.obj 0)) ..).symm.trans <| by
    rw [← LinearMap.range_comp, show _ ∘ₗ N.hull.mod.act (0, f) 0 1 = (N.hull.obj (0, f)).subtype from
      LinearMap.ext fun _ => (N.hull.stable.mod_act N.hull.fixed (one_mem neg.fst neg.le) 1 _).trans (by simp)]
    exact congrArg₂ _ (Submodule.map_subtype_top _) (Submodule.range_subtype _)
  have small {X Z} (l : X ≤ N.hull.obj 0) (k : mulϖ ((n + 1) * ε) X ≤ Z) : Len X Z ≤ .ofReal ((n + 1) * ε * T.rank 0) := by
    have e := ((T.embeds 0 (zero_mem _)).of _ (Submodule.inclusion_injective (l.trans N.span_le))).level (t := (n + 1) * ε) ⊤
    rw [← Len.map_eq X.injective_subtype, map_mulϖ, X.map_subtype_top, Rk.top_bot_subtype] at e
    grw [← k, e, l.trans N.span_le, ENNReal.ofReal_mul (p := _ * ε) (by positivity), rank, ENNReal.ofReal_toReal (T.rk_ne_top le_rfl _)]; rfl
  have x := (Len.mono_left a).trans ((Len.triangle ..).trans (add_le_add_right (small le b') _))
  have y := ((Len.anti_right b).trans (Len.triangle ..)).trans (add_le_add_left (small le_rfl a') _)
  have fin := gap ▸ N.hull.isLattice.gap_ne_top neg
  have vol := N.hull.isLattice.volume_sub neg; erw [gap, N.hull.isLattice.volume_degree] at vol
  replace y := ENNReal.toReal_le_add y (by simp) (ne_top_of_le_ne_top (by finiteness) x); replace x := ENNReal.toReal_le_add x fin (by simp)
  rw [ENNReal.toReal_ofReal (by unfold rank; positivity)] at x y; exact abs_le.2 ⟨by linarith, by linarith⟩

end Fan

variable [Y.Manifold] [Theta.Multipliers R]

variable (Y 𝔓 q) in
theorem eventually_hull : ∀ᶠ n in atTop, ∀ {H : 𝔓.Host Y} (T : Sheaf H) (p : Y.Probe), ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ N : Fan T q n ε, |mean p N.hull 0 - p.sum (volume N.hull.mod)| ≤ δ :=
  (eventually_mean Y 𝔓 q).mono fun n h _ T p δ pos => (eventually_comap.1 ((h (l := comap (Sigma.fst (β := Fan T q n)) (𝓝[>] 0)) (·.2.rough) (fun δ neg =>
    (tendsto_comap.eventually (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((show ContinuousAt (fun ε => δ / 2 + (2 * n + card σ + 1) * ε) 0 by fun_prop).eventually_le_const (u := 0) (by linarith))))).mono
      fun N l _ => N.2.almost (le_of_lt l.1) l.2) T (fun N _ => N.2.span_le) p).abs.eventually_le_const (u := δ) (by simpa))).mono fun ε h N => h ⟨ε, N⟩ rfl

theorem defect_near {S T : Sheaf H} (l : S.obj ≤ T.obj) {a : ι → ℚ} {ε} (h : ∀ k ≤ card σ + 1, Rk (T.obj (a + k, 0)) (S.obj (a + k, 0)) ≤ ε) :
    S.defect a ≤ T.defect a + 2 ^ (card σ + 1) * ε ∧ T.defect a ≤ S.defect a + 2 ^ (card σ + 1) * ε := by
  have le : chains (Fin (card σ + 1)) S.obj .unit (a, 0) ≤ chains _ T.obj .unit (a, 0) := Submodule.pi_mono fun _ _ => l _
  grw [← show Rk (chains (Fin (card σ + 1)) T.obj .unit (a, 0)) (chains _ S.obj .unit (a, 0)) ≤ _ * ε from (Rk.pi ..).trans_le
    ((sum_le_card_nsmul _ _ ε fun V _ => by rw [← natCast_zsmul, add_units, Int.cast_natCast]; exact h _ (card_finset_fin_le V)).trans (by simp))]
  exact ⟨(Rk.triangle ..).trans (add_le_add (Rk.mono_left (inf_le_inf_right _ le)) (Rk.map_le ..)),
    (Rk.triangle ..).trans ((add_comm ..).trans_le (add_le_add (Rk.anti_right (Submodule.map_mono le)) ((Rk.inf_inf ..).trans (by simp))))⟩

variable (H) in
theorem exists_lipschitz (p : Y.Probe) : ∃ C, ∀ {S S' T : Sheaf H} {ε}, 0 ≤ ε → S.obj ≤ T.obj → S'.obj ≤ T.obj → S.Good (-(𝔓.test Y).n) →
    (∀ k : ℤ, |k| ≤ (𝔓.test Y).n + card σ + 1 → Rk (T.obj (k, 0)) (S.obj (k, 0)) ≤ .ofReal ε ∧ Rk (S.obj (k, 0)) (S'.obj (k, 0)) = 0) → |mean p S 0 - mean p S' 0| ≤ C * ε := by
  obtain ⟨C, near⟩ := exists_near 𝔓 p
  refine ⟨2 * C * (2 * 2 ^ (card σ + 1)), fun {S S' T ε} pos l l' good h => ?_⟩
  have top (k : ℤ) (i : |k| ≤ (𝔓.test Y).n) : T.defect k ≤ 2 ^ (card σ + 1) * .ofReal ε := by
    simpa [good k fun _ => by simpa using (Int.cast_le (R := ℚ)).2 (abs_le.1 i).1] using (defect_near l (a := k) fun j _ => by simpa using (h (k + j) (by grind)).1).2
  have one {S : Sheaf H} (l : S.obj ≤ T.obj) (h : ∀ k : ℤ, |k| ≤ (𝔓.test Y).n + card σ + 1 → Rk (T.obj (k, 0)) (S.obj (k, 0)) ≤ .ofReal ε) : |mean p T 0 - mean p S 0| ≤ C * (2 * 2 ^ (card σ + 1) * ε) := by
    have e : ENNReal.ofReal (2 * 2 ^ (card σ + 1) * ε) = 2 ^ (card σ + 1) * .ofReal ε + 2 ^ (card σ + 1) * .ofReal ε := by simp [ENNReal.ofReal_mul' pos, ← two_mul, mul_assoc]
    simpa [(adds_mean p).zero (S := (⊥ : Sheaf H)) fun _ => rfl] using near (U := (⊥ : Sheaf H)) (a := 0) (ε := 2 * 2 ^ (card σ + 1) * ε) (.incl l) ⟨0, by simp, by simp, by simp⟩ (by positivity)
      injective_id (by simp) fun k i => by
        rw [e, zero_add]
        exact ⟨⟨(defect_near l fun j _ => by simpa using h (k + j) (by grind)).1.trans (add_le_add_left (top k i) _), le_add_left (top k i), (good_of_bot (fun _ => rfl) _ le_rfl).trans_le bot_le⟩, by simp,
          le_add_left (le_trans (by simpa using h k (by omega)) (le_mul_of_one_le_left' (one_le_pow₀ one_le_two)))⟩
  have a := one l (h · · |>.1); have b := one l' fun k i => by grw [Rk.triangle _ (S.obj (k, 0)), (h k i).1, (h k i).2, add_zero]
  grind

end Arakelov.Current.Infinite.Sheaf
