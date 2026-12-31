import Gln.GaussianModel.ArthurParameters.Degeneration.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CompletionIsomorphism
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.LeadingTerm

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet Filter
variable {k : Type} [Field k] {X : Variety k}

theorem eventually_near [IsNoetherianRing X.A] (J : Ideal X.A) [X.Homog J] {W : Set X.Point} (c : IsClosed W) (o : ∀ x ∈ X.zeros J, ∀ y ∈ W, x ≤ y → x ∈ W) (n : ℕ) :
    ∀ᶠ e : ℕ in atTop, ∀ x ∈ W, X.vanishing W ^ e ≤ x.near (J ^ n) := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_generic (isClosed_zeros J)
  let R := (t.filter (· ∉ W)).inf Point.ideal
  obtain ⟨e, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((zeros_subset_iff (I := J) (J := X.vanishing W * R)).1 fun x h => by
    obtain ⟨z, m, l⟩ := (ht x).1 h
    rw [zeros_mul, zeros_vanishing c]
    exact (em (z ∈ W)).imp (Point.mem_of_isClosed c · l) fun n => le_trans (α := Ideal X.A) (Finset.inf_le (Finset.mem_filter.2 ⟨m, n⟩)) l) (IsNoetherian.noetherian _)
  filter_upwards [eventually_ge_atTop (e * n)] with j le x hx a ha
  obtain ⟨s, m, hs⟩ := exists_form (I := X.core R * X.irr) (J := x.ideal) fun h => (x.isPrime.mul_le.1 h).elim (fun h => by
    have : X.Homog R := by simp only [R, Finset.inf_eq_iInf]; infer_instance
    obtain ⟨z, m, l⟩ := x.isPrime.inf_le'.1 (core_eq.ge.trans h)
    exact (Finset.mem_filter.1 m).2 (o z ((ht z).2 ⟨z, (Finset.mem_filter.1 m).1, le_rfl⟩) x hx l)) x.relevant
  refine ⟨s ^ (e * n), mt (x.isPrime.mem_of_pow_mem _) hs, Ideal.pow_right_mono l n ?_⟩
  rw [← pow_mul, mul_assoc, mul_pow]
  exact Ideal.mul_mem_mul_rev (Ideal.pow_le_pow_right le ha) (Ideal.pow_mem_pow (Ideal.mul_mono_left core_le m) _)

namespace Chart
variable {T : Cone k} (ψ : Chart X T) {n : ℕ}

theorem eq_of_local {u v : Jet T.core n} (h : ∀ x ∈ ψ.core, ∃ s : X.Form, s.val ∉ x.ideal ∧ tr T.core n (ψ.hom s.val) * u = tr T.core n (ψ.hom s.val) * v) : u = v :=
  Jet.eq_of_local fun y hy =>
    let ⟨b, nb, e⟩ := h _ ⟨y, hy, rfl⟩; let ⟨_, hs, m, hm, q, r⟩ := ψ.exists_frac b.mem n y
    ⟨⟨_, m, hm⟩, mt (r y hy hs).2 nb, by simp only [← q, mul_assoc, e]⟩

theorem jet_of_pow {J : Ideal X.A} (h : J ≤ RingHom.ker (ψ.jet n)) : ∀ j : ℕ, J ^ j ≤ RingHom.ker (ψ.jet (n * j))
  | 0 => fun a _ => by simpa using congrArg (ψ.jet 0 a * ·) (of_mem (I := T.core) (n := 0) (a := 1) (by simp))
  | j + 1 => Ideal.mul_le.2 fun a p b q => (congrArg (tr T.core _) (map_mul ψ.hom a b)).trans (tr_mul (jet_of_pow h j p) (h q))

theorem jet_of_near {J : Ideal X.A} (h : J ≤ RingHom.ker (ψ.jet n)) {j m : ℕ} {a : X.A} (p : ∀ x ∈ ψ.core, a ∈ x.near (J ^ j)) (l : m ≤ n * j) :
    tr T.core m (ψ.hom a) = 0 :=
  (tr_mono (G := 0) (ψ.eq_of_local fun x hx => (p x hx).imp fun s q => ⟨q.1, by simpa using ψ.jet_of_pow h j q.2⟩) l).trans (map_zero _)

end Chart

namespace Carrier
variable [X.Projective] {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} (𝒦 : Carrier C T) (i : Bool)

structure Base where
  b : ℕ
  n : ℕ
  pos : 0 < b
  le : 𝒦.s * b ≤ n
  forms : Finset X.A
  mem : ∀ f ∈ forms, f ∈ X.deg (b • 𝒦.L i)
  J : Ideal X.A
  [homog : X.Homog J]
  span : J = .span forms
  jet (c : 𝒦.Site i) : J ≤ RingHom.ker ((𝒦.chart c).jet n)
  near : ∀ x ∈ X.zeros J, ∀ y ∈ C.Z, x ≤ y → ∃ c : 𝒦.Site i, x ∈ (𝒦.chart c).core

attribute [instance] Base.homog

theorem nonempty_base : Nonempty (𝒦.Base i) := by
  let S (b : ℕ+) := {f | f ∈ X.deg (b.1 • 𝒦.L i) ∧ ∀ c : 𝒦.Site i, tr (T i).core ⌈𝒦.s * b.1⌉₊ ((𝒦.chart c).hom f) = 0}
  have pow (b j : ℕ+) {n : ℕ} {f} (l : 𝒦.s * b.1 ≤ n) (h : f ∈ X.deg (b.1 • 𝒦.L i)) (z : ∀ c : 𝒦.Site i, tr (T i).core n ((𝒦.chart c).hom f) = 0) :
      f ∈ (Ideal.span (S (b * j))).radical :=
    ⟨j.1, Ideal.subset_span ⟨mem_deg_of_eq (X.pow_mem h _) (mul_nsmul ..).symm, fun c => (tr_mono (G := 0) (n := n * j.1) (by rw [map_pow, tr_pow (z c), map_zero])
      (Nat.ceil_le.2 (by rw [show (b * j).1 = b.1 * j.1 from rfl, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]; gcongr))).trans (map_zero _)⟩⟩
  obtain ⟨_, ⟨b, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherianRing X.A) _ (Set.range_nonempty fun b => (Ideal.span (S b)).radical)
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := X.A) (S b)).1 (IsNoetherian.noetherian _)
  have : X.Homog (.span (S b)) := X.homog_span fun _ h => ⟨_, h.1⟩
  refine ⟨b.1, _, b.2, Nat.le_ceil _, t, fun f h => (l h).1, .span (S b), e, fun c => Ideal.span_le.2 fun f h => h.2 c, fun x hx y hy le => by_contra fun n => ?_⟩
  obtain ⟨j, m, pos, le, f, hf, nf, z⟩ := 𝒦.seshadri i x ⟨y, hy, le⟩ (not_exists.1 n)
  have := (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 fun f (h : f ∈ S b) => pow b ⟨j, pos⟩ (Nat.le_ceil _) h.1 h.2)).eq_of_not_lt (max _ ⟨_, rfl⟩)
  exact nf (x.isPrime.radical_le_iff.2 hx (this.ge (mul_comm b _ ▸ pow ⟨j, pos⟩ b le hf fun c => (Chart.vanishes_iff _).1 (z c))))

@[irreducible] def base : 𝒦.Base i := (𝒦.nonempty_base i).some

namespace Base
variable {𝒦 i} (B : 𝒦.Base i)

omit [X.Projective] in
theorem n_pos : 0 < B.n := Nat.cast_pos.1 ((mul_pos 𝒦.s_pos (Nat.cast_pos.2 B.pos)).trans_le B.le)

theorem mem_core {c : 𝒦.Site i} (x : X.Point) (hx : x ∈ X.zeros B.J) (y : X.Point) (hy : y ∈ (𝒦.chart c).core) (l : x ≤ y) : x ∈ (𝒦.chart c).core := by
  obtain ⟨d, h⟩ := B.near x hx y (𝒦.core_subset c hy) l
  rwa [(𝒦.disjoint i).eq (Set.not_disjoint_iff.2 ⟨y, hy, Chart.isUpperSet_core _ l h⟩)]

theorem exists_bump (x : X.Point) (n : ℕ) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ (c : 𝒦.Site i) z, ¬ (x ∈ (𝒦.chart c).core ↔ z ∈ (𝒦.chart c).core) → s.val ∈ z.near (B.J ^ n) := by
  let W := {z ∈ X.zeros B.J | ∃ c : 𝒦.Site i, ¬ (x ∈ (𝒦.chart c).core ↔ z ∈ (𝒦.chart c).core)}
  have iff {y z} (h : y ∈ X.zeros B.J) (l : y ≤ z) : y ∈ W ↔ z ∈ W := and_congr (iff_of_true h (mem_zeros_of_le h l))
    (exists_congr fun c => not_congr (iff_congr .rfl ⟨Chart.isUpperSet_core _ l, (B.mem_core y h z · l)⟩))
  have closed : IsClosed W := by
    obtain ⟨t, ht⟩ := exists_finset_generic (isClosed_zeros B.J)
    convert (t.finite_toSet.inter_of_left W).isClosed_biUnion fun y _ => isClosed_Ici (a := y)
    exact subset_antisymm (fun z h => let ⟨y, m, l⟩ := (ht z).1 h.1; Set.mem_biUnion ⟨m, (iff ((ht y).2 ⟨y, m, le_rfl⟩) l).2 h⟩ l)
      (Set.iUnion₂_subset fun y h z l => (iff h.2.1 l).1 h.2)
  obtain ⟨e, H⟩ := (eventually_near B.J closed (fun y h z m l => (iff h l).2 m) n).exists
  obtain ⟨s, m, hs⟩ := exists_form (I := X.vanishing W) (J := x.ideal) fun h => ((zeros_vanishing closed).le h).2.elim fun _ h => h .rfl
  refine ⟨s ^ e, mt (x.isPrime.mem_of_pow_mem _) hs, fun c z h => ?_⟩
  by_cases hz : z ∈ X.zeros B.J
  · exact H z ⟨hz, c, h⟩ (Ideal.pow_mem_pow m e)
  · obtain ⟨t, m, ht⟩ := exists_form hz
    exact ⟨t ^ n, mt (z.isPrime.mem_of_pow_mem _) ht, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m n)⟩

variable [IsAlgClosed k] [Fact (ringChar k).Prime] [X.Integral] [IsDomain X.A] [C.Smooth]

omit [X.Projective] [IsAlgClosed k] [Fact (ringChar k).Prime] [X.Integral] [C.Smooth] in
theorem fil (c : 𝒦.Site i) {a : X.A} (h : a ∈ B.forms) : toSec X a ∈ (𝒦.chart c).fil ((T i).unit * B.n) := by
  simpa [𝒦.near] using Chart.fil_of_jet (ψ := 𝒦.chart c) (j := B.n) (Sat.of_mem (B.mem a h)) (by rw [Chart.pull_toSec]; exact B.jet c (B.span.ge (Ideal.subset_span h)))

theorem near_of_jet (c : 𝒦.Site i) (n : ℕ) :
    ∀ᶠ e : ℕ in atTop, ∀ {g a}, a ∈ X.deg g → tr (T i).core e ((𝒦.chart c).hom a) = 0 → ∀ x ∈ (𝒦.chart c).core, a ∈ x.near (B.J ^ n) :=
  (eventually_near B.J (𝒦.chart c).isClosed_core B.mem_core n).mono fun _ H _ _ ha z x hx =>
    Point.near_le (H x hx) (Chart.near_of_jet (ringChar k) _ (fun x h => Covering.Smooth.out (C := C) x (𝒦.core_subset c h)) ha z hx)

theorem exists_local {g : X.G} {F : 𝒦.Site i → (T i).Formal} (hF : ∀ c, F c ∈ (T i).formalDegree ((𝒦.chart c).deg g)) (n : ℕ) :
    ∃ (s : X.Point → X.Form) (v : X.Point → X.A), (∀ x, (s x).val ∉ x.ideal) ∧ (∀ x, v x ∈ X.deg ((s x).deg + g)) ∧
      (∀ x y z : X.Point, (s x).val * v y - (s y).val * v x ∈ z.near (B.J ^ n)) ∧ (∀ x, (∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core) → v x = 0) ∧
      ∀ x c, tr (T i).core (B.n * n) ((𝒦.chart c).hom (s x).val * F c) = tr _ _ ((𝒦.chart c).hom (v x)) := by
  obtain ⟨e, H, le⟩ := ((eventually_all.2 fun c => B.near_of_jet c n).and (eventually_ge_atTop (B.n * n))).exists
  have (x : X.Point) : ∃ (s : X.Form) (v : X.A), s.val ∉ x.ideal ∧ v ∈ X.deg (s.deg + g) ∧ ((∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core) → v = 0) ∧
      (∀ z, (∀ c : 𝒦.Site i, z ∉ (𝒦.chart c).core) → v ∈ z.near (B.J ^ n)) ∧ ∀ c, tr (T i).core e ((𝒦.chart c).hom s.val * F c) = tr _ e ((𝒦.chart c).hom v) := by
    obtain ⟨t, ht, p⟩ := B.exists_bump x e
    have q (c : 𝒦.Site i) (h : x ∉ (𝒦.chart c).core) := (𝒦.chart c).jet_of_near (B.jet c) (fun z m => p c z (by tauto)) (Nat.le_mul_of_pos_left e B.n_pos)
    by_cases! h : ∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core
    · exact ⟨t, 0, ht, zero_mem _, fun _ => rfl, fun _ _ => zero_mem _, fun c => by simp [q c (h c)]⟩
    obtain ⟨c, h⟩ := h
    obtain ⟨y, hy, max, l⟩ := Chart.exists_isMax _ h
    obtain ⟨b, nb, a, ha, r⟩ := Chart.exists_lift _ hy max e (hF c)
    refine ⟨b * t, a * t.val, x.isPrime.mul_notMem (mt (@l _) nb) ht, X.mul_mem ha t.mem (add_right_comm ..), fun n => (n c h).elim, fun z m =>
      Submodule.smul_mem _ a (Point.near_mono (Ideal.pow_le_pow_right ((Nat.le_mul_of_pos_left n B.n_pos).trans le)) (p c z (by simp [h, m c]))), fun d => ?_⟩
    obtain rfl | ne := eq_or_ne c d
    · simp only [Form.val_mul, map_mul, ← r]; ring
    · simp [q d (Set.disjoint_left.1 (𝒦.disjoint i ne) h)]
  choose s v hs hv zero out eq using this
  refine ⟨s, v, hs, hv, fun x y z => ?_, zero, fun x c => tr_mono (eq x c) le⟩
  by_cases! h : ∀ c : 𝒦.Site i, z ∉ (𝒦.chart c).core
  · exact sub_mem (Submodule.smul_mem _ _ (out y z h)) (Submodule.smul_mem _ _ (out x z h))
  obtain ⟨c, h⟩ := h
  exact H c (sub_mem (X.mul_mem (s x).mem (hv y) rfl) (X.mul_mem (s y).mem (hv x) (add_left_comm ..))) (by simp only [map_sub, map_mul, ← eq]; ring) z h

theorem jets (g : X.G) : ∃ D : ℕ, ∀ n u v : ℕ, (n + D) * B.b ≤ u → ∀ F : 𝒦.Site i → (T i).Formal,
    (∀ c, F c ∈ (T i).formalDegree ((𝒦.chart c).deg (g + (u • 𝒦.L i + v • 𝒦.L !i)))) → ∃ f ∈ sec X (g + (u • 𝒦.L i + v • 𝒦.L !i)),
      (∀ c, tr (T i).core (B.n * n) ((𝒦.chart c).pull f) = tr _ _ (F c)) ∧ ∀ x ∈ X.zeros (B.J ^ n), (∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core) → f ∈ van x := by
  classical
  obtain ⟨h, hh⟩ := X.exists_ample
  have good := Power.good_pow (J := B.J) (s := fun f : B.forms => f.1) hh (𝒦.generated i) (𝒦.generated !i) (fun f => B.mem f f.2) (by simp [B.span]) g
  obtain ⟨m, gen, G, G'⟩ := (hh.generated.and (good.and ((tendsto_id.atTop_add_atTop tendsto_id).eventually good))).exists
  obtain ⟨r, w, hw, irr⟩ := gen.exists_forms
  replace irr := (irr_le_radical_span fun j => ⟨_, w j, hw j⟩).1 irr
  let δ : (Fin r → X.A) →ₗ[X.A] Fin r × Fin r → X.A := .pi fun p => w p.1 • .proj p.2 - w p.2 • .proj p.1
  obtain ⟨D, rees⟩ := B.J.exists_pow_inf_eq_pow_smul δ.range
  refine ⟨D, fun n u u' le F hF => ?_⟩
  specialize G _ u u' le
  specialize G' _ u u' le
  generalize u • 𝒦.L i + u' • 𝒦.L (!i) = d at *
  obtain ⟨s, v, hs, hv, compat, zero, eq⟩ := B.exists_local hF (n + D)
  choose a ha near using fun j => Power.glue G s (w j * v ·) (fun x => ⟨x, hs x⟩) (fun x => X.mul_mem (hw j) (hv x)) fun x y z => by
    convert Submodule.smul_mem _ (w j) (compat x y z) using 1; rw [smul_eq_mul]; ring
  have small (p) : δ a p ∈ B.J ^ (n + D) := Power.mem_of_near G'
    (sub_mem (X.mul_mem (hw _) (ha _) (by dsimp; module)) (X.mul_mem (hw _) (ha _) (by dsimp; module))) fun x => Point.near_of_smul (hs x) <| by
      convert sub_mem (Submodule.smul_mem _ (w p.1) (near p.2 x x)) (Submodule.smul_mem _ (w p.2) (near p.1 x x)) using 1; simp [δ]; ring
  obtain ⟨e, he, q⟩ : δ a ∈ (B.J ^ n • ⊤ : Submodule X.A _).map δ := by
    rw [Submodule.map_smul'', Submodule.map_top]
    refine Submodule.smul_mono (by simp) inf_le_right ((rees (n + D) le_add_self).le ⟨?_, a, rfl⟩)
    rw [SetLike.mem_coe, pi_eq_sum_univ (δ a)]
    exact sum_mem fun p _ => Submodule.smul_mem_smul (small p) trivial
  replace he (j) : e j ∈ B.J ^ n := by simpa using Submodule.smul_top_le_comap_smul_top _ (.proj j) he
  replace q (j l) : w j * (a l - e l) = w l * (a j - e j) := by have := congrFun q (j, l); simp [δ] at this; linear_combination -this
  let b j := a j - X.O.proj (g + m • h + d) (e j)
  replace q (j l) : w j * b l = w l * b j := by
    simpa only [← smul_eq_mul, X.O.proj_add_smul (hw _), map_sub, X.O.proj_of_mem (ha _)] using congrArg (X.O.proj (m • h + (g + m • h + d))) (q j l)
  replace near (j x) : (s x).val * b j - w j * v x ∈ x.near (B.J ^ n) := by
    convert sub_mem (Point.near_mono (Ideal.pow_le_pow_right le_self_add) (near j x x))
      (Point.le_near (Ideal.mul_mem_left _ (s x).val (X.O.proj_mem_of_mem (he j) (g + m • h + d)))) using 1; simp only [b]; ring
  obtain ⟨l, hl⟩ := irr X.generic
  replace hl : w l ≠ 0 := ne_zero_of_notMem hl
  obtain ⟨f, hf⟩ : toSec X (w l) ∣ toSec X (b l) := Sat.of_dvd (hw l) hl fun x _ => (irr x).elim fun j h => ⟨_, h, _, q j l⟩
  have frac (j) : toSec X (w j) * f = toSec X (b j) := mul_left_cancel₀ (Sat.of_ne hl) (by rw [mul_left_comm, ← hf, ← map_mul, q, map_mul])
  refine ⟨f, ⟨⟨_, _, hw l⟩, hl, _, mem_deg_of_eq (sub_mem (ha l) (X.O.proj_mem ..)) (by dsimp; abel), hf.symm⟩, fun c => (𝒦.chart c).eq_of_local fun x _ => ?_, fun x hx out => ?_⟩ <;>
    obtain ⟨j, hj⟩ := irr x <;> obtain ⟨t, ht, p⟩ := near j x
  · have z : tr (T i).core _ ((𝒦.chart c).hom _) = 0 := (𝒦.chart c).jet_of_pow (B.jet c) n p
    have := tr_mono (eq x c) (Nat.mul_le_mul_left _ (n.le_add_right D))
    refine ⟨t * s x * ⟨_, _, hw j⟩, x.isPrime.mul_notMem (x.isPrime.mul_notMem ht (hs x)) hj, ?_⟩
    simp only [smul_eq_mul, Form.val_mul, map_mul, map_sub, ← this] at z ⊢
    rw [← Chart.pull_toSec _ (b j), ← frac, map_mul, map_mul, Chart.pull_toSec] at z
    linear_combination z
  · exact (Sat.mem_ideal (Ideal.one_notMem _) hj (frac j)).2 (by simpa [zero x out, x.isPrime.mul_mem_iff_mem_or_mem, ht, hs] using hx p)

end Base

variable [IsAlgClosed k] [Fact (ringChar k).Prime] [X.Integral] [IsDomain X.A] [C.Smooth]

theorem jets (g : X.G) : ∃ D : ℝ, ∀ n u v : ℕ, n / 𝒦.s + D ≤ u → ∀ F : 𝒦.Site i → (T i).Formal,
    (∀ c, F c ∈ (T i).formalDegree ((𝒦.chart c).deg (g + v • 𝒦.L !i))) → ∃ f ∈ sec X (g + (u • 𝒦.L i + v • 𝒦.L !i)), ∀ c, tr (T i).core n ((𝒦.chart c).pull f) = tr _ _ (F c) := by
  have B := 𝒦.base i
  obtain ⟨D, H⟩ := B.jets g
  refine ⟨(1 + D) * B.b, fun n u v le F hF => ?_⟩
  refine (H (n / B.n + 1) u v (Nat.cast_le.1 (le_trans ?_ le)) F fun c => by simpa [𝒦.near] using hF c).imp fun f h =>
    ⟨h.1, fun c => tr_mono (h.2.1 c) (Nat.lt_mul_div_succ n B.n_pos).le⟩
  have : ((n / B.n : ℕ) : ℝ) * B.b ≤ n / 𝒦.s := by
    rw [le_div_iff₀ 𝒦.s_pos, mul_assoc, mul_comm _ 𝒦.s]
    exact (mul_le_mul_of_nonneg_left B.le (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self n B.n)
  push_cast; linarith

theorem eventually_jets (g : X.G) (n : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ F : 𝒦.Site i → (T i).Formal, (∀ c, F c ∈ (T i).formalDegree ((𝒦.chart c).deg g)) →
    ∃ f ∈ sec X (g + u • 𝒦.L i), ∀ c, tr (T i).core n ((𝒦.chart c).pull f) = tr _ _ (F c) :=
  let ⟨D, H⟩ := 𝒦.jets i g; (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n / 𝒦.s + D)).mono fun u l => by simpa using H n u 0 l

variable {i}

theorem eventually_jet (c : 𝒦.Site i) (g : X.G) (n : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ F ∈ (T i).formalDegree ((𝒦.chart c).deg g),
    ∃ f ∈ sec X (g + u • 𝒦.L i), tr (T i).core n ((𝒦.chart c).pull f) = tr _ _ F := by
  classical
  filter_upwards [𝒦.eventually_jets i g n] with u H F h
  exact (H (fun d => if d = c then F else 0) fun d => by split_ifs with e; exacts [e ▸ h, zero_mem _]).imp fun f h => ⟨h.1, by simpa using h.2 c⟩

theorem eventually_lead (c : 𝒦.Site i) (g : X.G) (n : ℤ) : ∀ᶠ j : ℕ in atTop, ∀ u ∈ (T i).sec ((𝒦.chart c).deg g, n),
    ∃ f ∈ sec X (g + j • 𝒦.L i), f ∈ (𝒦.chart c).fil n ∧ (𝒦.chart c).coeff n f = u := by
  filter_upwards [𝒦.eventually_jet c g (n + 1 - (T i).low ((𝒦.chart c).deg g)).toNat] with j H u hu
  obtain ⟨f, h, e⟩ := H _ (Cone.germ_mem hu)
  have d : (𝒦.chart c).deg (g + j • 𝒦.L i) = (𝒦.chart c).deg g := by simp [𝒦.near]
  refine ⟨f, h, Chart.lead_of_jet h (d ▸ hu) e ?_⟩
  rw [d, ← sub_lt_iff_lt_add']
  exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_left (by omega) (by exact_mod_cast (T i).unit_pos))

end Carrier
end ArthurParameters.Cut
