import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.BoundedLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport
open Transport.Frame (KilledByEquation killedByEquation_iff power)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

variable (X) in
structure Family where
  {I : Type}
  l : Filter I
  N : I → ℝ
  pos (i) : 0 < N i
  H : I → (convex P).Convex
  h (i) : Deg (H i)
  big (i) : X.IsBig (H i)
  ample (i) : IsAmple (X.self.all.rich (H i)) (h i)
  base : AddSubgroup (P → ℝ)
  posPart {u} : u ∈ base → u⁺ ∈ base
  scaled {u} : u ∈ base → ∃ x > (0 : ℝ), ∀ i, (convex P).Dominates (x • (h i).1) (N i • u)

omit [Divisors P] in
theorem exists_lattice (S : Tests.Space P) {s : Set (P → ℝ)} (count : s.Countable) (sub : s ⊆ S.Div) :
    ∃ B : AddSubgroup (P → ℝ), s ⊆ B ∧ (B : Set (P → ℝ)).Countable ∧ (B : Set (P → ℝ)) ⊆ S.Div ∧ ∀ u ∈ B, u⁺ ∈ B := by
  let B : ℕ → Submodule ℤ (P → ℝ) := Nat.rec (.span ℤ s) fun _ B => .span ℤ (B ∪ (·⁺) '' B)
  have mono : Monotone B := monotone_nat_of_le_succ fun _ _ m => Submodule.subset_span (.inl m)
  have span {s : Set (P → ℝ)} (h : s.Countable ∧ s ⊆ S.Div) : (Submodule.span ℤ s : Set (P → ℝ)).Countable ∧ (Submodule.span ℤ s : Set (P → ℝ)) ⊆ S.Div := by
    refine ⟨?_, (Submodule.span_le (p := S.Div.restrictScalars ℤ)).2 h.2⟩
    have := h.1.to_subtype
    rw [← Subtype.range_coe (s := s)]; exact countable_coe_iff.1 (inferInstanceAs (Countable (Submodule.span ℤ (range _))))
  have good (n : ℕ) : (SetLike.coe (B n)).Countable ∧ SetLike.coe (B n) ⊆ SetLike.coe S.Div := by
    induction n with
    | zero => exact span ⟨count, sub⟩
    | succ n h => exact span (s := (B n).carrier ∪ (·⁺) '' (B n).carrier) ⟨h.1.union (h.1.image _), union_subset h.2 (image_subset_iff.2 fun _ m => Tests.Space.sup_div (h.2 m) (zero_mem _))⟩
  have eq := Submodule.coe_iSup_of_directed B mono.directed_le
  exact ⟨(iSup B).toAddSubgroup, Submodule.subset_span.trans (le_iSup B 0), (countable_iUnion (good · |>.1)).mono eq.le, eq.le.trans (iUnion_subset (good · |>.2)),
    fun u m => let ⟨n, m⟩ := mem_iUnion.1 (eq.le m); le_iSup B (n + 1) (Submodule.subset_span (.inr ⟨u, m, rfl⟩))⟩

namespace Family
variable (F : Family X)

abbrev Tests := ∀ i, Test (F.H i)

def Dom (x : ℝ) (u : P → ℝ) : Prop := ∀ i, (convex P).Dominates (x • (F.h i).1) (F.N i • u)

abbrev Deep (t : F.Tests) (D : F.I → Set (P → ℝ)) (a : ℝ) : Prop := Transport.Deep X F.l t D F.h a

abbrev add (u : P → ℝ) (D : F.I → Set (P → ℝ)) (i : F.I) : Set (P → ℝ) := insert (F.N i • u) (D i)

def HasDeepNormOnLayer (t : F.Tests) (D : F.I → Set (P → ℝ)) (U : P → ℝ) (a : ℝ) : Prop := ∃ x > (0 : ℝ), F.Deep t (F.add (x • U⁺) D) a

variable {F} {t t' t'' : F.Tests} {D D' D'' : F.I → Set (P → ℝ)} {u v U V W : P → ℝ} {a a' c x y : ℝ}

theorem inf_mem (p : u ∈ F.base) (q : v ∈ F.base) : u ⊓ v ∈ F.base := inf_eq_sub_posPart_sub u v ▸ sub_mem p (F.posPart (sub_mem p q))

namespace Dom
variable (k : F.Dom x u)
include k

def deg (i) : Deg (F.H i) := ⟨F.N i • u, let ⟨c, _, b⟩ := (x • F.h i).2
  ⟨c, by convert add_mem b (k i).1 using 1; push_cast; abel, by convert add_mem b (k i).2 using 1; simp⟩⟩

theorem dom (i) : Transport.Dom (X.self.all.rich (F.H i)) (x • F.h i) (k.deg i) := k i

theorem mono (l : x ≤ y) : F.Dom y u := fun i => (k.dom i).of_le (F.ample i).nef l

theorem neg : F.Dom x (-u) := fun i => smul_neg (F.N i) u ▸ (k.dom i).neg

theorem smul (p : 0 ≤ c) : F.Dom (c * x) (c • u) := fun i => by rw [mul_smul, smul_comm (F.N i)]; exact (k.dom i).smul p

protected theorem add (l : F.Dom y v) : F.Dom (x + y) (u + v) := fun i => by rw [add_smul, smul_add]; exact (k.dom i).add (l.dom i)

end Dom

theorem eventually_mul (x : ℝ) (p : 0 < y) : ∀ᶠ c in 𝓝[>] 0, x * c < y := nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul x p)

theorem eventually_dom (m : u ∈ F.base) (p : 0 < y) : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ F.Dom y (c • u) := let ⟨x, _, k⟩ := F.scaled m
  (eventually_mem_nhdsWithin.and (eventually_mul x p)).mono fun c h => ⟨h.1, (Dom.smul k h.1.le).mono (by linarith [h.2])⟩

theorem bind (p : F.Deep t D a) (q : F.Deep t' D' a') (A B s : ℝ) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (s0 : 0 < s)
    (k : ∀ i ⦃ι : Type⦄ [Fintype ι] ⦃b θ : ι → ℝ⦄, Weighs b θ (1 / 8) → ∀ η > 0, Bounded X (t i) (D i) (F.h i) (fun _ E => (a + η) * size (F.h i) E + gauges (F.h i) b θ E) →
      Bounded X (t' i) (D' i) (F.h i) (fun _ E => (a' + η) * size (F.h i) E + gauges (F.h i) b θ E) →
      Bounded X (t'' i) (D'' i) (F.h i) fun _ E => (x + A * η) * size (F.h i) E + B * (gauges (F.h i) b (s * θ ·) E + gauges (F.h i) b (fun j => s * (s * θ j)) E)) :
    F.Deep t'' D'' x := fun ω lim ε ε0 => by
  obtain ⟨η, η0, l₁, l₂⟩ := ((Hall.Angles.Ordinary.small_mul A ε0).and (Hall.Angles.Ordinary.small_mul B ε0)).exists_gt
  obtain ⟨ι, _, b, θ, w, sum, h⟩ : ∃ (ι : Type) (_ : Fintype ι) (b θ : ι → ℝ), Weighs b θ (min (1 / 8) (min (ε / s) (ε / s / s))) ∧
      ∑ j, b j * (ω (s * θ j) + ω (s * (s * θ j))) ≤ η ∧ ∀ᶠ i in F.l, Bounded X (t i) (D i) (F.h i) (fun _ E => (a + η) * size (F.h i) E + gauges (F.h i) b θ E) ∧
      Bounded X (t' i) (D' i) (F.h i) fun _ E => (a' + η) * size (F.h i) E + gauges (F.h i) b θ E := by
    replace lim : Tendsto (fun x => ω (s * x) + ω (s * (s * x))) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_stretch lim 1 s0).add (tendsto_stretch lim 1 (mul_pos s0 s0))
    obtain ⟨δ, δ0, l, half⟩ : ∃ δ > 0, δ ≤ min (1 / 8) (min (ε / s) (ε / s / s)) ∧ δ ≤ η / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
    obtain ⟨⟨ι, _, b, θ, w, sum, p⟩, ι', _, b', θ', w', sum', q⟩ := And.intro (p lim δ δ0) (q lim δ δ0)
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim b b', Sum.elim θ θ', Weighs.mono ⟨(·.rec w.1 w'.1), (·.rec w.2 w'.2), (·.rec w.3 w'.3)⟩ l, ?_, ?_⟩
    · exact (Fintype.sum_sum_type _).trans_le ((add_le_add sum sum').trans (by linarith))
    filter_upwards [p, q] with i p q
    have e {Y : X.Over} (E : Y.Cx (F.H i)) : gauges (F.h i) (Sum.elim b b') (Sum.elim θ θ') E = gauges (F.h i) b θ E + gauges (F.h i) b' θ' E := Fintype.sum_sum_type _
    refine ⟨fun Y E f => (p f).trans ?_, fun Y E f => (q f).trans ?_⟩ <;> simp only [e] <;>
      linarith [w.gauges_nonneg (h := F.h i) (E := E), w'.gauges_nonneg (h := F.h i) (E := E), mul_le_mul_of_nonneg_right (half.trans (half_le_self η0.le)) (size_nonneg (F.h i) E)]
  have one := (w.mul s0 (x := ε) ((le_div_iff₀' s0).1 (by simp))).heavier B0
  have two := ((w.mul s0 (x := ε / s) ((le_div_iff₀' s0).1 (by simp))).mul s0 (mul_div_cancel₀ ε s0.ne').le).heavier B0
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim (B * b ·) (B * b ·), Sum.elim (s * θ ·) fun j => s * (s * θ j), ⟨(·.rec one.1 two.1), (·.rec one.2 two.2), (·.rec one.3 two.3)⟩, ?_,
    h.mono fun i h Y E f => (k i (w.mono (min_le_left ..)) η η0 h.1 h.2 f).trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (size_nonneg ..)) ?_)⟩
  · grw [← l₂, ← sum]; simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp [gauges, mul_add, Finset.mul_sum, mul_assoc]

theorem imp (p : F.Deep t D a) (l : a ≤ a') (k : ∀ i ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄, IsFine (D' i) (F.h i) E → IsFine (D i) (F.h i) E ∧ value (t' i) E = value (t i) E) :
    F.Deep t' D' a' := fun _ lim ε ε0 => let ⟨ι, _, b, θ, w, sum, h⟩ := p lim ε ε0
  ⟨ι, _, b, θ, w, sum, h.mono fun i h _ E f => (k i f).2 ▸ (h (k i f).1).trans (by have := size_nonneg (F.h i) E; dsimp only; gcongr)⟩

theorem mono (p : F.Deep t D a) (l : a ≤ a') (s : D ≤ D' := by exact le_rfl) : F.Deep t D' a' := imp p l fun i _ _ f => ⟨f.fewer (s i), rfl⟩

theorem linear (p : F.Deep t D a) (q : F.Deep t' D a') (x y : ℝ) : F.Deep (x • t + y • t') D (|x| * a + |y| * a') :=
  bind p q (|x| + |y|) ((|x| + |y|) / 2) 1 (by positivity) (by positivity) one_pos fun i _ _ b θ _ η _ p q Y E f => by
    change |x * value (t i) E + y * value (t' i) E| ≤ _
    grw [abs_add_le, abs_mul, abs_mul, p f, q f]; simp only [one_mul]; linarith

theorem smul (p : F.Deep t D a) (x : ℝ) : F.Deep (x • t) D (|x| * a) := by simpa using linear p p x 0

theorem sum (p : F.Deep t D a) (q : F.Deep t' D a') : F.Deep (t + t') D (a + a') := by simpa using linear p q 1 1

variable [NeZero d]

variable (F) in
def Small (D : F.I → Set (P → ℝ)) : Prop := ∀ i, AreSmall X.self (D i) (slight d • F.h i)

namespace Small
variable (s : F.Small D)
include s

theorem add (p : 0 ≤ u) (k : F.Dom (slight d) u) : F.Small (F.add u D) := fun i => small_insert (Z := k.deg i) (s i) (smul_nonneg (F.pos i).le p) (k i)

theorem killedByEquation_of_isFine (p : 0 ≤ u) (k : F.Dom (slight d) u) {i} {Y : X.Over} {E : Y.Cx (F.H i)} (f : IsFine (F.add u D i) (F.h i) E) : KilledByEquation (k.deg i) E :=
  let ⟨_, r⟩ := (frames d).2 (F.big i) (F.ample i) Y
  (killedByEquation_iff (Z := k.deg i) (smul_nonneg (F.pos i).le p)).2 (r.kills (price_areSmall_inv_smul_of_areSmall (X := X) (F.ample i) (s.add p k i)) f (.inl rfl))

theorem thinner (h : F.Deep t (F.add v D) a) (p : 0 ≤ u) (k : F.Dom (slight d) u) (l : u ≤ v) : F.Deep t (F.add u D) a := imp h le_rfl fun i _ _ f =>
  ⟨(f.fewer (subset_insert ..)).on (Z := k.deg i) (smul_nonneg (F.pos i).le p) (s.killedByEquation_of_isFine p k f) (smul_le_smul_of_nonneg_left l (F.pos i).le), rfl⟩

theorem chain (p : F.Deep t (F.add u D) a) (q : F.Deep t (F.add v D) a) (a0 : 0 ≤ a) {S : ℕ → P → ℝ} (k : ℕ) (zero : S 0 = 0) (up : Monotone S)
    (dom : ∀ j, F.Dom (slight d / 2) (S j)) (steps : ∀ j < k, S (j + 1) - S j = u ∨ S (j + 1) - S j = v) : F.Deep t (F.add (S k) D) (2 * price d ^ 3 * a) :=
  have := price_one_le_frameConstant d
  bind p q (2 * price d ^ 3) (168200 * k * price d ^ 5) 2 (by positivity) (by positivity) two_pos fun i _ _ b θ w η η0 p q Y E f => by
    have e j : ((dom (j + 1)).deg i - (dom j).deg i).1 = F.N i • (S (j + 1) - S j) := (smul_sub ..).symm
    refine (bounded_chain (S := (dom · |>.deg i)) (k := k) (a := a + η) (F.ample i) (F.big i) (s i) (Subtype.ext (by simp [Dom.deg, zero]))
      (fun j => e j ▸ smul_nonneg (F.pos i).le (sub_nonneg.2 (up j.le_succ))) (fun m n _ _ => (((dom n).dom i).sub ((dom m).dom i)).congr (by module) rfl) w.mono
      (by positivity) (fun j l => by obtain k | k := steps j l <;> rwa [e, k]) f).trans ?_
    dsimp only; grw [← ((w.mul two_pos le_rfl).mul two_pos le_rfl).gauges_nonneg]; linarith

theorem eventually (h : F.HasDeepNormOnLayer t D U a) (m : u ∈ F.base) (p : 0 ≤ u) (l : u ≤ c • U⁺) : ∀ᶠ y : ℝ in 𝓝[>] 0, F.Deep t (F.add (y • u) D) a := by
  obtain ⟨x, x0, h⟩ := h
  filter_upwards [eventually_dom m (slight_pos d), eventually_mul c x0] with y ⟨y0, k⟩ le
  exact s.thinner h (smul_nonneg y0.le p) k (by grw [l, smul_smul]; exact smul_le_smul_of_nonneg_right (by linarith) (posPart_nonneg U))

theorem on (h : F.HasDeepNormOnLayer t D U a) (m : W ∈ F.base) (c : ℝ) (l : W⁺ ≤ c • U⁺) : F.HasDeepNormOnLayer t D W a :=
  (eventually_mem_nhdsWithin.and (s.eventually h (F.posPart m) (posPart_nonneg W) l)).exists

theorem union (p : F.HasDeepNormOnLayer t D U a) (q : F.HasDeepNormOnLayer t D V a) (a0 : 0 ≤ a) (mU : U ∈ F.base) (mV : V ∈ F.base) : F.HasDeepNormOnLayer t D (U⁺ + V⁺) (2 * price d ^ 3 * a) := by
  have s0 := half_pos (slight_pos d)
  have each {U} (h : F.HasDeepNormOnLayer t D U a) (m : U ∈ F.base) := s.eventually h (F.posPart m) (posPart_nonneg U) (one_smul ..).ge
  obtain ⟨y, ⟨p, q⟩, ⟨y0, first⟩, -, last⟩ := (((each p mU).and (each q mV)).and
    ((eventually_dom (F.posPart mU) s0).and (eventually_dom (add_mem (F.posPart mU) (F.posPart mV)) s0))).exists
  refine ⟨y, y0, ?_⟩
  rw [posPart_of_nonneg (add_nonneg (posPart_nonneg U) (posPart_nonneg V))]
  refine s.chain p q a0 (S := fun | 0 => 0 | 1 => y • U⁺ | _ => y • (U⁺ + V⁺)) 2 rfl (monotone_nat_of_le_succ ?_) ?_ ?_ <;> rintro (_ | _ | j)
  exacts [smul_nonneg y0.le (posPart_nonneg U), smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (posPart_nonneg V)) y0.le, le_rfl,
    by simpa using (first.smul le_rfl).mono (y := slight d / 2) (by linarith), first, last, by simp, by simp, by omega]

theorem deep (h : F.HasDeepNormOnLayer t D U a) (a0 : 0 ≤ a) (m : u ∈ F.base) (p : 0 ≤ u) (l : u ≤ c • U⁺) (k : F.Dom (slight d / 2) u) : F.Deep t (F.add u D) (2 * price d ^ 3 * a) := by
  obtain ⟨n, h, n0⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (s.eventually h m p l)).and (eventually_gt_atTop 0)).exists
  simpa [n0.ne'] using s.chain h h a0 (S := fun j => ((min j n : ℕ) / n : ℝ) • u) n (by simp) (fun _ _ _ => smul_le_smul_of_nonneg_right (by gcongr) p)
    (fun j => (k.smul (by positivity)).mono (mul_le_of_le_one_left (half_pos (slight_pos d)).le (div_le_one_of_le₀ (by simp) n.cast_nonneg)))
    fun j l => .inl (by simp only [min_eq_left l.le, min_eq_left (Nat.add_one_le_of_lt l), Function.comp]; module)

theorem nest (h : F.HasDeepNormOnLayer t D (U ⊓ V) a) (mU : U ∈ F.base) (mV : V ∈ F.base) : ∃ x > (0 : ℝ), F.Small (F.add (x • U⁺) D) ∧ F.HasDeepNormOnLayer t (F.add (x • U⁺) D) V a := by
  obtain ⟨x, x0, h⟩ := h
  obtain ⟨y, ⟨⟨y0, j⟩, -, k⟩, l⟩ := (((eventually_dom (F.posPart mU) (slight_pos d)).and (eventually_dom (F.posPart mV) (slight_pos d))).and
    (eventually_mul 2 x0)).exists
  have pos (U : P → ℝ) := smul_nonneg y0.le (posPart_nonneg U)
  obtain ⟨_, -, both⟩ := F.scaled (F.posPart (inf_mem mU mV))
  refine ⟨y, y0, s.add (pos U) j, y, y0, imp h le_rfl fun i Y E f => ⟨?_, rfl⟩⟩
  have N0 := (F.pos i).le
  have e : F.N i • y • U⁺ ⊓ F.N i • y • V⁺ = F.N i • y • (U ⊓ V)⁺ := funext fun p => by
    simp [posPart_min, mul_min_of_nonneg _ _ y0.le, mul_min_of_nonneg _ _ N0]
  have div (g : Deg (F.H i)) := (Fibres.div_theory (F.H i) Y).ge g.2
  have kills {g : Deg (F.H i)} (p : 0 ≤ g.1) (k : KilledByEquation g E) : (Fibres.theory (F.H i) Y).Kills g (Cox.ob E) := (Cox.killed_ob_iff _).2 ⟨g, p, le_sup_left, k⟩
  obtain ⟨g, g0, le, dead⟩ := (Cox.killed_ob_iff _).1 ((Fibres.theory (F.H i) Y).kills_inf (D := F.N i • y • U⁺) (D' := F.N i • y • V⁺) ⟨div (j.deg i), smul_nonneg N0 (pos U)⟩
    ⟨div (k.deg i), smul_nonneg N0 (pos V)⟩ (e ▸ div ((Dom.smul both y0.le).deg i)) (kills (g := j.deg i) (smul_nonneg N0 (pos U)) (s.killedByEquation_of_isFine (pos U) j (f.fewer (subset_insert ..))))
    (kills (g := k.deg i) (smul_nonneg N0 (pos V)) ((s.add (pos U) j).killedByEquation_of_isFine (pos V) k f)))
  refine ((f.fewer (subset_insert ..)).fewer (subset_insert ..)).on g0 dead (le.trans (sup_le ?_ (smul_nonneg N0 (smul_nonneg x0.le (posPart_nonneg _)))))
  rw [e, smul_comm, smul_smul 2]; exact smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right l.le (posPart_nonneg _)) N0

theorem twisted (h : F.Deep t D a) (a0 : 0 ≤ a) (k : F.Dom 1 u) : F.Deep (fun i => Layers.twisted (t i) (k.deg i)) D (price d * cost d 1 * a) :=
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1
  bind h h (price d * cost d 1) (2 * price d * cost d 1) 2 (by positivity) (by positivity) two_pos fun i _ _ b θ w η η0 p _ Y E f =>
    (bounded_twisted (F.ample i) (F.big i) (s i) (k.dom i) w.mono (by positivity) p f).trans
      (by dsimp only; grw [← ((w.mul two_pos le_rfl).mul two_pos le_rfl).gauges_nonneg]; linarith)

end Small

theorem HasDeepNormOnLayer.mono (h : F.HasDeepNormOnLayer t D U a) (l : a ≤ a') (s : D ≤ D' := by exact le_rfl) : F.HasDeepNormOnLayer t D' U a' := h.imp fun _ => .imp_right (Family.mono · l fun i => insert_subset_insert (s i))

theorem HasDeepNormOnLayer.of (h : F.Deep t D a) : F.HasDeepNormOnLayer t D U a := ⟨1, one_pos, Family.mono h le_rfl fun _ => subset_insert ..⟩

theorem HasDeepNormOnLayer.add (p : F.HasDeepNormOnLayer t D U a) (q : F.HasDeepNormOnLayer t' D U a') (s : F.Small D) (m : U ∈ F.base) : F.HasDeepNormOnLayer (t + t') D U (a + a') :=
  have each {t a} (h : F.HasDeepNormOnLayer t D U a) := s.eventually h (F.posPart m) (posPart_nonneg U) (one_smul ..).ge
  (eventually_mem_nhdsWithin.and (((each p).and (each q)).mono fun _ h => sum h.1 h.2)).exists

end Family
end FormsAsCovers.Summit.Layers
