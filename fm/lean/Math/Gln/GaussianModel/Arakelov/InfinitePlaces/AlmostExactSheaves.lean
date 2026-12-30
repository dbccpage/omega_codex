import Gln.GaussianModel.Arakelov.Currents.CycleModels.Main
import Gln.GaussianModel.Arakelov.InfinitePlaces.ProjectionLength

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Locus
open Finset hiding slice
open Filter Function MulOpposite Arakelov.Graded Current
open QuaternionForms hiding mix
open GaussianVarieties (Qbar)
variable {σ ι A B R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Ring B] [Ring R] [Algebra Qbar R] [VField E] {Y : Locus σ ι A}
  {τ : Maass.Scale} {ℬ : Graded (MetrisedLineBundle σ ι) B} {r w : ℕ} {x : ℬ.Axes r} {t : ℝ} {φ : Y.ScalarPowerAction R E τ x}

theorem ScalarPowerAction.Round.exists_close (ρ : φ.Round w) (l : 0 ≤ t) : ∃ C, ∀ {T f δ} {P : _ → Prop}, φ.IsLattice T → Theta.TorsionFree x T (x.ball ρ.N) → Y.Below 0 (0, f) → Y.Below (0, f) (.const t) → 0 ≤ δ →
    (∀ {a b e} (one : 1 ∈ ℬ.deg e), Y.Below a b → a + e = b → P a → P b → (slice T one).koszulDefect Len x b ≤ .ofReal (t * (δ + δ))) → (∀ {a}, P a → T.koszulDefect Rk x a ≤ .ofReal δ) →
    (∀ e ∈ ({0, (0, f), .const t} : Set (MetrisedLineBundle σ ι)), ∀ k ∈ Icc (-(ρ.n + r) : ℤ) (ρ.n + r), P (e + k • x.unit)) → |ρ.mean T (0, f) - volume T (0, f)| ≤ C * δ := by
  refine ⟨(∑ i, |ρ.κ i| + 1) * (3 * ρ.C * t), fun {T f δ P} h free p q pos flaws ranks small => ?_⟩
  have up {a b} (p : Y.Below a b) (k : ℤ) : Y.Below (a + k • x.unit) (b + k • x.unit) := ⟨φ.shift_mem p.1 k, φ.shift_mem p.2 k, by simp [p.3], by simpa using p.4⟩
  have small {e} (m : e ∈ ({0, (0, f), .const t} : Set (MetrisedLineBundle σ ι))) (i : Fin (r + 1)) (k : ℤ) (l : |k| ≤ ρ.n) : P (e + (i : ℤ) • x.unit + k • x.unit) := by
    rw [add_assoc, ← add_smul]; exact small e m _ (by rw [abs_le] at l; simp only [mem_Icc]; omega)
  have layer {a b} (p : Y.Below a b) (q : Y.Below b (a + .const t)) (s : ∀ k : ℤ, |k| ≤ ρ.n → P (a + k • x.unit))
      (s' : ∀ k : ℤ, |k| ≤ ρ.n → P (b + k • x.unit)) : letI m := mix ρ.K x.unit (volume T)
      m b - m a ≤ volume (ρ.obj T) b - volume (ρ.obj T) a + ρ.C * (t * (δ + δ)) ∧
        |∑ i, ρ.κ i * (m (b + (i : ℤ) • x.unit) - m (a + (i : ℤ) • x.unit)) - (volume T b - volume T a)| ≤ ρ.C * (t * (δ + δ)) := by
    have H := ρ.bounds Len (slice T (φ.one_mem p)) b (t * (δ + δ)) (by positivity) fun k i => ⟨flaws _ (up p k) (by abel) (s k i) (s' k i),
      (length_slice _ (by abel)).trans_ne (h.gap_ne_top (up p k))⟩
    have len {c d} (k : Y.Below c d) (e : c + (b - a) = d) : (slice T (φ.one_mem p)).len Len d = volume T d - volume T c := by rw [h.volume_sub k, Mod.len, length_slice _ e]
    have eq {c d} (k : Y.Below c d) (e : c + (b - a) = d) : mix ρ.K x.unit ((slice T (φ.one_mem p)).len Len) d = mix ρ.K x.unit (volume T) d - mix ρ.K x.unit (volume T) c := by
      simp only [Current.mix, fun j => len (up k j) (by rw [← e]; abel), mul_sub, sum_sub_distrib]
    refine ⟨?_, by simpa only [← natCast_zsmul x.unit, fun j => eq (up p j) (by abel), len p (by abel)] using H.inverse⟩
    grw [← eq p (by abel), H.lower, (ρ.isLattice h).volume_sub p, add_le_add_iff_right]
    refine ENNReal.toReal_mono ((ρ.isLattice h).gap_ne_top p) (Len.le_of_onto (Submodule.subtype _ ∘ₗ ρ.map (Mod.mul T 1 (φ.one_mem p)).range.proj b) ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := Surjective.piMap (fun _ => Submodule.mkQ_surjective _) y
      exact ⟨⟨_, ρ.closure.cover_le T b ⟨y, rfl⟩⟩, trivial, funext fun _ => Theta.hom_mat (Mod.Sub.proj _) ..⟩
    · rintro _ ⟨y, rfl⟩
      refine funext fun i => (Submodule.Quotient.mk_eq_zero _).2 ⟨T.act _ _ 1 (y.1 i), (T.act_act_one (by simp only [Theta.term]; abel) _).trans ?_⟩
      change _ = (T.comap φ.room.map (Theta.term x ρ.K · 1 i)).act a b 1 (y.1 i); simp [φ.one_mem p]
  have p' : Y.Below (0, f) (0 + .const t) := by rwa [zero_add]
  have q' : Y.Below (.const t) ((0, f) + MetrisedLineBundle.const t) := ⟨const_mem, add_mem p.2 const_mem, by simp, by simpa using p.4⟩
  have zero {T} (h : φ.IsLattice T) (k : ℤ) : volume T (0 + k • x.unit) = 0 := by rw [zero_add, φ.units, h.volume_degree]
  have C0 := mul_nonneg ρ.nonneg (mul_nonneg l pos)
  have one (i : Fin (r + 1)) : |volume (ρ.obj T) ((0, f) + (i : ℤ) • x.unit) -
      (mix ρ.K x.unit (volume T) ((0, f) + (i : ℤ) • x.unit) - mix ρ.K x.unit (volume T) (0 + (i : ℤ) • x.unit))| ≤ 3 * ρ.C * t * δ := by
    have m := φ.shift_mem (zero_mem Y.bounded) i
    have a := (layer (up p i) (add_right_comm 0 _ ((i : ℤ) • x.unit) ▸ up p' i) (small (by simp) i) (small (by simp) i)).1
    have b := (layer (up q i) (add_right_comm (0, f) _ ((i : ℤ) • x.unit) ▸ up q' i) (small (by simp) i) (small (by simp) i)).1
    have c := ρ.rank_near h free (by rw [zero_add]; exact x.zsmul_mem_window _) (ρ.rank_bounds h m pos fun k l => ranks (small (by simp) i k l))
    have const {T a} (h : φ.IsLattice T) (m : a ∈ Y.bounded) : volume T (a + .const t) = volume T a + t * T.len Rk a := by rw [h.volume_const m, Mod.len, h.rk_eq m (degree_mem _) rfl]; rfl
    rw [show MetrisedLineBundle.const t + (i : ℤ) • x.unit = 0 + (i : ℤ) • x.unit + .const t by abel, const (ρ.isLattice h) m,
      show mix _ _ _ (_ + MetrisedLineBundle.const t) = mix ρ.K x.unit (volume T) (0 + (i : ℤ) • x.unit) + t * mix ρ.K x.unit (T.len Rk) (0 + (i : ℤ) • x.unit) by
        simp only [Current.mix, add_right_comm _ (MetrisedLineBundle.const t), const h (φ.shift_mem m _), mul_add, sum_add_distrib, mul_sum, mul_left_comm t]] at b
    rw [zero (ρ.isLattice h)] at a b
    exact abs_le.2 ⟨by linarith, by nlinarith [le_of_abs_le c]⟩
  have inv := (layer p p' (by simpa using small (e := 0) (by simp) 0) (by simpa using small (e := (0, f)) (by simp) 0)).2
  have sum := norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (le_refl ‖ρ.κ i‖) (one i)
  rw [show volume T 0 = 0 from h.volume_degree 0] at inv
  simp only [Real.norm_eq_abs, ← sum_mul, mul_sub (ρ.κ _) (volume ..), sum_sub_distrib, mean, abs_le] at sum inv ⊢
  constructor <;> linarith

end Arakelov.Locus

namespace Arakelov.Current.Infinite.Sheaf
open Filter Topology Function MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open Finset hiding slice
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
open Fintype (card)
variable {σ ι A F R E I : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E]
  [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} {H : 𝔓.Host Y} (S : Sheaf H) {D D' : MetrisedLineBundle σ ι} {δ ε : ℝ}

theorem cast {m} (h : m ∈ S.obj D) (e : D = D' := by ext <;> simp) : m ∈ S.obj D' := e ▸ h
theorem mono (h : 1 ∈ (Y.singles τ).deg (D' - D)) : S.obj D ≤ S.obj D' := fun m i => by simpa using S.stable.mem h D m i
theorem one_mem (e : D.1 = D'.1) (l : ∀ v : Y.sphere, D.2 v ≤ D'.2 v) : 1 ∈ (Y.singles τ).deg (D' - D) :=
  ⟨Subring.one_mem _, 1, fun ε p => .of_forall fun i => ⟨by simpa [e] using! (Sec.one (Y := Y)).mem, fun v => by have := sub_nonneg.2 (l v); simp [-smul_add]; positivity⟩, rfl⟩
theorem mono_const (l : δ ≤ ε) : S.obj (D + .const δ) ≤ S.obj (D + .const ε) := S.mono (one_mem rfl (by simp [l]))

def Almost (z : Fin (card σ + 1) → Module.End (𝒪 E)ᵐᵒᵖ H.M) (δ : ℝ) (D : MetrisedLineBundle σ ι) (u : MetrisedLineBundle σ ι := .unit) : Prop :=
  ∀ c ∈ chains _ S.obj u D, kos z c = 0 → ∃ b ∈ chains _ S.obj u (D + .const δ), kos z b = c

structure Rough (q : ℕ+) (n : ℕ) (y : Fin (card σ + 1) → Y.tame τ) : Prop where
  mem (j) : (y j).1 ∈ (Y.singles τ).deg ((q : ℚ)⁻¹ • .unit)
  gen (D : MetrisedLineBundle σ ι) : S.obj D ≤ .span _ {H.space.form f m | (f : Y.tame τ) (_ : f.1 ∈ (Y.singles τ).deg (D + n • .unit)) (m ∈ S.obj (-(n • .unit)))}

section
variable (l : Filter I) (S : I → Sheaf H)

def limit (D : MetrisedLineBundle σ ι) : Submodule ℤ (Germ l H.M) := AddSubgroup.toIntSubmodule <| .map (Germ.coeAddHom l)
  { carrier := {f | ∀ᶠ δ in 𝓝 0, ∀ᶠ i in l, f i ∈ (S i).obj (D + .const δ)}, zero_mem' := by simp, neg_mem' := by simp
    add_mem' h k := (h.and k).mono fun _ h => (h.1.and h.2).mono fun _ h => add_mem h.1 h.2 }

variable (H) in
def acts : Germ l (Y.tame τ) →+* Module.End ℤ (Germ l H.M) := let := Module.compHom H.M H.space.form; Module.toModuleEnd ℤ _

variable {l S}

theorem mem_limit {f : I → H.M} : ↑f ∈ limit l S D ↔ ∀ᶠ δ in 𝓝 0, ∀ᶠ i in l, f i ∈ (S i).obj (D + .const δ) :=
  ⟨fun ⟨_, h, e⟩ => Eventually.mono h fun _ h => h.mp ((Germ.coe_eq.1 e).mono fun _ e => e ▸ id), (⟨f, ·, rfl⟩)⟩
theorem mem_limit_iff {f : I → H.M} : ↑f ∈ limit l S D ↔ ∃ δ < 0, ∀ᶠ i in l, f i ∈ (S i).obj (D + .const δ) :=
  mem_limit.trans ⟨(·.exists_lt), fun ⟨_, p, h⟩ => (eventually_ge_nhds p).mono fun _ l => h.mono fun i m => (S i).mono_const l m⟩

theorem keeps_limit {f : I → Y.tame τ} (h : ∀ᶠ i in l, (f i).1 ∈ (Y.singles τ).deg D) : ↑f ∈ (keeps (limit l S) (acts H l)).deg D := fun a _ ⟨_, m, e⟩ =>
  e ▸ mem_limit.2 (Eventually.mono m fun _ m => (m.and h).mono fun i h => add_right_comm a _ D ▸ (S i).stable.mem h.2 _ _ h.1)

theorem exact_limit {u} {y : I → Fin (card σ + 1) → Y.tame τ} : IsExact (fun j => acts H l ↑(y · j)) (limit l S) u D ↔
    ∀ δ < 0, ∀ c : I → _, (∀ᶠ i in l, c i ∈ chains _ (S i).obj u (D + .const δ) ∧ kos (H.space.form <| y i ·) (c i) = 0) →
      ∃ ε < 0, ∀ᶠ i in l, ∃ b ∈ chains _ (S i).obj u (D + .const ε), kos (H.space.form <| y i ·) b = c i := by
  let π : (I → Finset (Fin (card σ + 1)) → H.M) →+ _ → Germ l H.M := .mk' (fun c V => ↑(c · V)) fun _ _ => rfl
  have onto : Surjective π := fun c => ⟨fun i V => (c V).out i, funext (c · |>.out_eq)⟩
  have eq {b c} : π b = π c ↔ ∀ᶠ i in l, b i = c i := by simp [π, funext_iff, EventuallyEq]
  have d (c) : kos (fun j => acts H l ↑(y · j)) (π c) = π fun i => kos (H.space.form <| y i ·) (c i) := funext fun V => by
    change _ = Germ.coeAddHom l fun i => kos _ (c i) V
    simp only [kos_apply, ← Finset.sum_fn, map_sum]; rfl
  have mem (c) : π c ∈ chains _ (limit l S) u D ↔ ∃ δ < 0, ∀ᶠ i in l, c i ∈ chains _ (S i).obj u (D + .const δ) := by
    simp only [Submodule.mem_pi, Set.mem_univ, forall_const, add_right_comm D (.const _), eventually_all]
    exact ⟨fun h => (eventually_all.2 (mem_limit.1 <| h ·)).exists_lt, fun ⟨δ, p, h⟩ V => mem_limit_iff.2 ⟨δ, p, h V⟩⟩
  rw [isExact_iff, onto.forall, ← π.map_zero]; simp only [onto.exists, d, eq, mem]
  refine ⟨fun h δ p c k => ?_, fun h c ⟨δ, p, m⟩ z => ?_⟩
  · obtain ⟨b, ⟨ε, q, m⟩, e⟩ := h c ⟨δ, p, k.mono fun _ => And.left⟩ (k.mono fun _ => And.right); exact ⟨ε, q, (m.and e).mono fun _ h => ⟨_, h⟩⟩
  · obtain ⟨ε, q, k⟩ := h δ p c (m.and z); exact (Filter.skolem.1 k).imp fun _ k => ⟨⟨ε, q, k.mono fun _ => And.left⟩, k.mono fun _ => And.right⟩

end

theorem form_varpi {s t : ℝ} {a b} (m) (e : s + t = 0) : H.space.form ⟨varpi A τ s, a⟩ (H.space.form ⟨varpi A τ t, b⟩ m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, show (_ * _ : Y.tame τ) = 1 from Subtype.ext (by simp [← Germ.coe_mul, ← varpi_add, e])]; simp

theorem smul_mem (p : 0 ≤ δ) {m} (h : m ∈ S.obj (D + .const δ)) : op (𝔓.π δ) • m ∈ S.obj D := by
  convert S.stable.mem ((small_varpi δ).mem const_mem) _ m h using 2; exacts [by ext <;> simp, (H.space.varpi _ m p).symm]

variable {S} in
theorem Almost.koszulHomologySize_eq_zero_of_almost {z} (h : S.Almost z δ (D + .const (-δ))) (p : 0 ≤ δ) : koszulHomologySize Rk z S.obj .unit D = 0 := bot_unique <| (Rk.mono_left (Arch.le_closure (t := δ) (Y := .map (kos z) (chains _ S.obj .unit D)) fun _ i => by
  obtain ⟨c, m, rfl⟩ := ((𝔓.tensorScalarPowerAction Y).within p).mem_mulϖ.1 i
  exact (h _ (fun V t => S.smul_mem p (S.cast (m.1 V t))) ((map_smul ..).trans (smul_eq_zero_of_right _ m.2))).imp fun _ =>
    And.imp_left fun m V t => S.cast (m V t))).trans (by simp)

set_option maxHeartbeats 600000 in
variable (𝔓 Y) in
theorem eventually_almost (Q : ℕ+) (w : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {H : 𝔓.Host Y} {I : Type} {l : Filter I} {S : I → Sheaf H} {y : I → Fin (card σ + 1) → Y.tame τ}, (∀ i, (S i).Rough Q N (y i)) →
    (∀ δ < 0, ∀ᶠ i in l, ∀ k : ℚ, (∃ z : ℤ, k = z / Q) → |k| ≤ N → (S i).Almost (H.space.form <| y i ·) (-δ / 2) (k • .unit + .const δ) ((Q : ℚ)⁻¹ • .unit)) →
      ∀ D ∈ Y.ball w, ∀ δ < 0, ∀ᶠ i in l, (S i).Almost H.space.axis (-δ) (D + .const δ) := by
  have ball : (Y.frame τ).ball w = Y.ball w := (𝔓.tensorScalarPowerAction Y).ball_eq w
  obtain ⟨n, lt, reg⟩ := ((eventually_gt_atTop w).and (eventually_regular (Λ := ℤ) (Y.regular_frame τ) (w := w) (c := (card σ + 1) * (2 * w + 1)) (by positivity) fun a m j =>
    let ⟨t, h, k⟩ := exists_divide (τ := τ) (ball.le m); let ⟨g, k, e⟩ := k j; e ▸ AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure (Set.mul_mem_mul (h i) (k i)))).exists
  have unit {k : ℤ} (p : 0 ≤ k) : Y.Positive (k • .unit) := (Y.frame τ).zsmul_mem_cone p
  filter_upwards [eventually_ge_atTop (n + card σ * (2 * n + card σ + 1)), eventually_ge_atTop (n + card σ + 1 + Graded.Axes.reach (card σ) (Q * (card σ + 2)))] with N big wide H I l S y rough exact D m δ neg
  obtain rfl | _ := l.eq_or_neBot; simp
  have cancel (k : ℕ) : (Q * k) • (Q : ℚ)⁻¹ • MetrisedLineBundle.unit = (k • .unit : MetrisedLineBundle σ ι) := by match_scalars; field_simp
  let ρ := (acts H l).comp ((Germ.coeRingHom l).comp (Pi.constRingHom I _))
  let o : MetrisedLineBundle σ ι := (-n : ℤ) • .unit
  let K (D) := Submodule.span ℤ {ρ f m | (f : Y.tame τ) (_ : f.1 ∈ (Y.singles τ).deg (D - o)) (m ∈ limit l S o)}
  have le (D) : K D ≤ limit l S D := Submodule.span_le.2 fun _ ⟨_, h, _, m, e⟩ => e ▸ add_sub_cancel o D ▸ keeps_limit (.of_forall fun _ => h) _ _ m
  have base : limit l S o ≤ K o := fun m i => Submodule.subset_span ⟨1, Graded.cast (Graded.one_mem _), m, i, by simp⟩
  have ge {D} (p : Y.Positive (D - o - .unit)) (q : Y.Positive ((n + card σ + 1) • .unit - D)) (b : D ∈ Y.bounded) : limit l S D ≤ K D := by
    rintro _ ⟨f, m, rfl⟩
    obtain ⟨δ, neg, m⟩ := Eventually.exists_lt m
    have c := sub_mem b (zsmul_mem unit_mem (-n))
    obtain ⟨t, s, k⟩ := exists_generators (Y := Y) (τ := τ) (L := D - o) (D := fun _ => D + .const δ + N • .unit) Divisible.out (p.add .unit).cast (fun i => by have := p.nonneg i; simp at this ⊢; linarith)
      fun _ => (((Positive.add (Y.cone.nsmul_mem q (card σ)) (unit (sub_nonneg.2 (Int.ofNat_le.2 big)))).add (.const δ))).cast (by simp only [o]; push_cast; module)
    obtain ⟨g, e⟩ := Eventually.choice (r := fun i (g : _ → H.M) => (∀ j, g j ∈ (S i).obj (o + .const δ)) ∧ ∑ j, H.space.form ⟨_, ((s j).mem c).1⟩ (g j) = f i) <| m.mono fun i m => by
      simpa using ((rough i).gen _).trans (c := (Submodule.pi .univ fun _ => (S i).obj (o + .const δ)).map (∑ j, H.space.form ⟨_, ((s j).mem c).1⟩ ∘ₗ .proj j)) (Submodule.span_le.2 <| by
        rintro _ ⟨f, ⟨-, _, small, e⟩, z, m, rfl⟩
        obtain ⟨g, h, sum⟩ := (k 0 _ small).mem (add_mem (add_mem b const_mem) (nsmul_mem unit_mem _)) fun _ => c
        exact ⟨fun j => H.space.form ⟨_, (h j).1⟩ z, fun j _ => (S i).cast ((S i).stable.mem (h j) _ _ m) (by simp only [o]; module), (LinearMap.sum_apply ..).trans
          (.trans (sum_congr rfl fun _ _ => LinearMap.congr_fun (H.space.commute ..) z) (H.space.form_sum (sum.trans e) (s · |>.mem c |>.1) (h · |>.1) z).symm)⟩) m
    rw [show Germ.coeAddHom l f = ∑ j, ρ ⟨_, ((s j).mem c).1⟩ ↑(g · j) from .trans (Germ.coe_eq.2 (e.mono fun _ e => by simpa using e.2.symm))
      (map_sum (Germ.coeAddHom l) (fun j i => H.space.form ⟨_, ((s j).mem c).1⟩ (g i j)) _)]
    exact sum_mem fun j _ => Submodule.subset_span ⟨_, (s j).mem c, _, mem_limit_iff.2 ⟨δ, neg, e.mono fun _ h => h.1 j⟩, rfl⟩
  let T : (Y.singles τ).Mod ℤ := .of (K ·) (fun a b f m => (ρ ⟨f, m.1⟩).restrict <| (Submodule.span_le (p := (K b).comap _)).2 fun _ ⟨g, h, z, i, e⟩ =>
      Submodule.subset_span ⟨⟨f, m.1⟩ * g, Graded.mul_mem m h, z, i, e ▸ congr($(ρ.map_mul ..) z)⟩) (fun _ _ m => Subtype.ext congr($ρ.map_one m))
    (fun _ _ _ _ p q m => Subtype.ext congr($(ρ.map_add ⟨_, p.1⟩ ⟨_, q.1⟩) m)) fun _ _ _ f g p q _ m => Subtype.ext (congr($(ρ.map_mul ⟨_, q.1⟩ ⟨_, p.1⟩) m).symm.trans (congrArg (ρ · m.1) (mul_comm ..)))
  have act {a b f} (h : f ∈ (Y.singles τ).deg (b - a)) (m) : (T.act a b f m).1 = ρ ⟨f, h.1⟩ m.1 := by simp [T, h]
  have iff (D) : T.KoszulExact (Y.frame τ).form ((Y.frame τ).from D) ↔ IsExact (fun j => ρ ⟨_, ((Y.frame τ).mem j).1⟩) K .unit D := (T.koszulExact_iff).trans <| Eq.congr_left <|
    homology_eq _ (K · |>.subtype) (fun _ => Subtype.val_injective) (K · |>.range_subtype) fun a b j m e => by simp [T, (Y.frame τ).maps j e]
  have same {D} (h : ∀ k ≤ card σ + 1, limit l S (D + k • .unit) ≤ K (D + k • .unit)) : chains (Fin (card σ + 1)) K .unit D = chains _ (limit l S) .unit D :=
    congrArg _ (funext fun V => (le _).antisymm (h _ (card_finset_fin_le V)))
  have key := (iff D).1 <| reg T (fun b ⟨z, m⟩ => by
    replace m := (Submodule.span_int_eq_addSubgroupClosure _).le m
    induction m using AddSubgroup.closure_induction'' with
    | zero => exact zero_mem _
    | add _ _ p q a b => exact add_mem (a ((Submodule.span_int_eq_addSubgroupClosure _).ge p)) (b ((Submodule.span_int_eq_addSubgroupClosure _).ge q))
    | mem _ h => obtain ⟨f, h, z, i, rfl⟩ := h; exact AddSubmonoid.subset_closure ⟨f, ⟨z, base i⟩, Subtype.ext (act h _)⟩
    | neg_mem _ h => obtain ⟨f, h, z, i, rfl⟩ := h; exact AddSubmonoid.subset_closure ⟨f, -⟨z, base i⟩, Subtype.ext ((act h _).trans (map_neg _ z))⟩)
    (fun k i => (iff _).2 <| by
      rw [abs_le] at i
      rw [IsExact, koszulHomologySize, same fun j p => by
        rw [← natCast_zsmul, ← add_smul]; obtain e | e := eq_or_ne (k + j) (-n); exact e ▸ base
        exact ge ((unit (k := k + j + n - 1) (by omega)).cast (by simp only [o]; module)) ((unit (k := n + card σ + 1 - k - j) (by omega)).cast (by module)) (zsmul_mem unit_mem _)]
      refine bot_unique ((koszulHomologySize_le _ (L := limit l S) (ρ := acts H l) (y := fun j => ↑(y · j)) (c := Q * (card σ + 2)) (by simp) (fun j => keeps_limit (.of_forall (rough · |>.mem j)))
        (fun j => keeps_limit (.of_forall fun _ => (Y.frame τ).mem j)) (fun j => ?_) fun a p b q => Eq.le (exact_limit.2 fun δ neg c h => ⟨δ + -δ / 2, by linarith, ?_⟩)).trans (mul_zero _).le)
      · choose g e using fun i => exists_sum (Y.regular_frame τ .unit ((unit le_rfl).cast (by simp))) rfl rfl (⟨_, Graded.cast (Graded.pow_mem ((rough i).mem j) (Q * (card σ + 2))) (by rw [cancel]; module)⟩ : (Y.singles τ).self _)
        refine ⟨fun k => ↑fun i => (⟨_, (g i k).2.1⟩ : Y.tame τ), fun k => keeps_limit (.of_forall fun i => Graded.cast (g i k).2 (by rw [cancel]; module)), (map_sum (Germ.coeRingHom l) ..).symm.trans (congrArg _ (funext fun i => Subtype.ext ?_))⟩
        refine .trans ?_ ((AddSubmonoidClass.coe_finsetSum ..).symm.trans congr(($(e i)).1))
        simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]; exact sum_congr rfl fun k _ => (mul_comm ..).trans (Graded.self_act ((Y.frame τ).maps k rfl) _).symm
      rw [show k • (Y.frame τ).unit + a • (Y.frame τ).unit + b • (Q : ℚ)⁻¹ • MetrisedLineBundle.unit = (k + a + b / Q : ℚ) • .unit by module] at h ⊢
      have x : (b / Q : ℚ) ∈ Set.Icc 0 (b : ℚ) := ⟨by positivity, div_le_self (by simp) (mod_cast Q.pos)⟩
      exact (h.and (exact δ neg)).mono fun _ h => by
        rw [show _ + MetrisedLineBundle.const (δ + -δ / 2) = ((k + a + b / Q : ℚ) • .unit + .const δ + .const (-δ / 2) : MetrisedLineBundle σ ι) by ext <;> simp]
        exact h.2 _ ⟨(k + a) * Q + b, by simp [add_div]⟩ (abs_le.2 (by rw [Fintype.card_fin] at p; qify at i p q wide; constructor <;> linarith [x.1, x.2, a.cast_nonneg (α := ℚ), b.cast_nonneg (α := ℚ)])) _ h.1.1 h.1.2) D (ball.ge m)
  rw [IsExact, koszulHomologySize, same fun k p => ge ((m.1.add (unit (k := k + n - 1 - w) (by omega))).cast (by simp only [o]; module))
    ((m.2.add (unit (k := n + card σ + 1 - k - w) (by omega))).cast (by module)) (add_mem ⟨_, m⟩ (nsmul_mem unit_mem _))] at key
  choose c good bad using fun i => show ∃ c, (c ∈ chains _ (S i).obj .unit (D + .const δ) ∧ kos H.space.axis c = 0) ∧
      ((∃ b ∈ chains _ (S i).obj .unit (D + .const δ + .const (-δ)), kos H.space.axis b = c) → (S i).Almost H.space.axis (-δ) (D + .const δ)) by
    by_contra! h; exact (h 0 (by simp)).2 fun c m z => (h c ⟨m, z⟩).1
  obtain ⟨ε, neg, h⟩ := exact_limit.1 key δ neg c (.of_forall good)
  exact h.mono fun i h => bad i (h.imp fun _ => .imp_left fun m V t => (S i).mono (one_mem (by simp) (by simp [neg.le])) (m V t))

theorem koszulHomologySize_slice_le {a b e} (one : 1 ∈ ((Y.singles τ).tensor R).deg e) (h : Y.Below a b) (k : a + e = b) (pos : 0 ≤ δ) (p : S.Almost H.space.axis δ (a + .const (-δ))) (q : S.Almost H.space.axis δ (b + .const (-δ))) :
    (slice S.mod one).koszulDefect Len ((Y.frame τ).tensor R) b ≤ .ofReal δ * (2 * ∑ V : Finset (Fin (card σ + 1)), S.mod.length Rk (b + #V • .unit)) := by
  set x := (Y.frame τ).tensor R
  have up (V) : Y.Below (x.from a V) (x.from b V) := ⟨(𝔓.tensorScalarPowerAction Y).from_mem h.1 V, (𝔓.tensorScalarPowerAction Y).from_mem h.2 V, by simp [h.3], by simpa using h.4⟩
  have kill {a} (p : S.Almost H.space.axis δ (a + .const (-δ))) (z) (e : S.mod.koszul x.form (x.from a) z = 0) : ∃ y, S.mod.koszul x.form (x.from a) y = op (𝔓.π δ) • z := by
    have d (z V) : (S.mod.koszul x.form (x.from a) z V).1 = kos H.space.axis (z · |>.1) V := by
      rw [kos_apply, Graded.Mod.koszul_apply]
      exact (Submodule.coe_sum ..).trans (sum_congr rfl fun j m => congrArg (_ • ·) ((S.stable.mod_act S.fixed ((Y.frame τ).maps j (Theta.from_erase x m)) 1 _).trans (by simp)))
    obtain ⟨y, m, k⟩ := p (op (𝔓.π δ) • (z · |>.1)) (fun V _ => S.smul_mem pos (S.cast (z V).2 (by ext <;> simp [x]))) (funext fun V => by simp [← d, e])
    exact ⟨fun V => ⟨y V, S.cast (m V trivial) (by ext <;> simp [x])⟩, funext fun V => Subtype.ext ((d ..).trans (congrFun k V))⟩
  replace p := kill p; replace q := kill q; clear kill
  have lat := S.isLattice
  let T := S.mod
  let I := LinearMap.piMap fun V => T.act (x.from a V) (x.from b V) 1
  let G := LinearMap.piMap fun V => (Graded.Mod.mul T 1 one).range.proj (x.from b V)
  have ker : G.ker = I.range := by
    have e {c V} (k : c = x.from a V) : (T.act c (x.from b V) 1).range = (T.act (x.from a V) _ 1).range := by rw [k]
    ext z
    exact funext_iff.trans ((forall_congr' fun V => (Submodule.Quotient.mk_eq_zero _).trans (SetLike.ext_iff.1 (e (by rw [← k]; degrees)) _)).trans
      (Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)))
  have c z : I (T.koszul x.form _ z) = T.koszul x.form _ (I z) := funext fun V => by
    simp only [I, LinearMap.coe_piMap, Pi.map_apply, Graded.Mod.koszul_apply, map_sum, map_zsmul]
    refine sum_congr rfl fun j m => ?_
    rw [T.act_act (x.maps j (Theta.from_erase x m)) ((𝔓.tensorScalarPowerAction Y).one_mem (up _)), T.act_act ((𝔓.tensorScalarPowerAction Y).one_mem (up _)) (x.maps j (Theta.from_erase x m)), mul_one, one_mul]
  have c' z : G (T.koszul x.form _ z) = (slice T one).koszul x.form _ (G z) := funext ((Graded.Mod.mul T 1 one).range.proj.koszul z)
  set d := T.koszul x.form (x.from b)
  refine (Len.le_of_onto G (X' := I.range.comap d) (Y' := I.range ⊔ d.range) (fun m z => ?_) ?_).trans ?_
  · obtain ⟨m, rfl : G m = _⟩ := Surjective.piMap (fun _ => Submodule.mkQ_surjective _) m
    exact ⟨m, ker.le ((c' m).trans z), rfl⟩
  · exact sup_le (b := d.range) (c := Submodule.comap G (LinearMap.range _)) (ker.ge.trans G.ker_le_comap) fun _ ⟨y, e⟩ => ⟨_, (c' y).symm.trans (congrArg G e)⟩
  have small {X Z : Submodule (𝒪 E)ᵐᵒᵖ (∀ V, T (x.from b V))} (k : ∀ z ∈ X, op (𝔓.π δ) • z ∈ Z) : Len X Z ≤ .ofReal δ * ∑ V, T.length Rk (x.from b V) := by
    grw [← show mulϖ δ X ≤ Z from fun _ m => (((𝔓.tensorScalarPowerAction Y).within pos).mem_mulϖ.1 m).elim fun z h => h.2 ▸ k z h.1, (Embeds.pi fun V => lat.embeds _ (up V).2).level, Rk.mono_left le_top,
      ← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, Rk.pi]
  rw [two_mul, mul_add]
  refine (Len.triangle _ (I.range ⊔ d.ker) _).trans (add_le_add (small fun z ⟨y, e⟩ => ?_) (small fun z m => ?_))
  · obtain ⟨u, k⟩ := p y (Injective.piMap (lat.injective <| up ·) (show I (T.koszul _ _ y) = I 0 by rw [c, e, map_zero]; exact T.koszul_sq _))
    exact Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, show d (_ - _) = 0 by rw [map_sub, ← c, k, map_smul, map_smul, e, sub_self], add_sub_cancel (I u) (op (𝔓.π δ) • z)⟩
  obtain ⟨y, i, z, e, rfl⟩ := Submodule.mem_sup.1 m
  rw [smul_add]; exact Submodule.add_mem_sup (Submodule.smul_mem _ _ i) (q z e)

variable (𝔓 Y) in
theorem eventually_mean [Y.Manifold] [Theta.Multipliers R] (Q : ℕ+) : ∀ᶠ N : ℕ in atTop, ∀ {H : 𝔓.Host Y} {I : Type} {l : Filter I} {S : I → Sheaf H} {y : I → Fin (card σ + 1) → Y.tame τ}, (∀ i, (S i).Rough Q N (y i)) →
    (∀ δ < 0, ∀ᶠ i in l, ∀ k : ℚ, (∃ z : ℤ, k = z / Q) → |k| ≤ N → (S i).Almost (H.space.form <| y i ·) (-δ / 2) (k • .unit + .const δ) ((Q : ℚ)⁻¹ • .unit)) → ∀ T : Sheaf H, (∀ i, (S i).obj ≤ T.obj) →
      ∀ p : Y.Probe, Tendsto (fun i => mean p (S i) 0 - p.sum (volume (S i).mod)) l (𝓝 0) := by
  let ρ := (𝔓.test Y).round
  filter_upwards [eventually_almost Y 𝔓 Q (1 + (ρ.n + card σ))] with N h H I l S y rough exact T le p
  specialize h rough exact
  have one {f} (m : (0, f) ∈ Y.ball 1) (pos : Y.Below 0 (0, f)) : Tendsto (fun i => ρ.mean (S i).mod (0, f) - volume (S i).mod (0, f)) l (𝓝 0) := Metric.tendsto_nhds.2 fun ε ε0 => by
    obtain ⟨t, ⟨up, -⟩, t0⟩ := ((eventually_below pos.2 pos.1 rfl).and (eventually_gt_atTop 0)).exists
    obtain ⟨C, close⟩ := ρ.exists_close t0.le
    obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 C
    let W : Set (MetrisedLineBundle σ ι) := Set.image2 (fun (e : MetrisedLineBundle σ ι) (k : ℤ) => e + k • .unit) {0, (0, f), MetrisedLineBundle.const t} (.Icc (-(ρ.n + card σ)) (ρ.n + card σ))
    have fin : W.Finite := .image2 _ (by simp) (Set.finite_Icc ..)
    have ball : W ⊆ Y.ball (1 + (ρ.n + card σ) : ℕ) := Set.image2_subset_iff.2 fun e i k l => by
      have : e ∈ Y.ball 1 := by obtain rfl | rfl | rfl := i; exacts [⟨Positive.unit.cast, Positive.unit.cast⟩, m, ⟨(Positive.unit.add (.const t)).cast, (Positive.unit.add (.const (-t))).cast⟩]
      exact ⟨(this.1.add ((Y.frame τ).zsmul_mem_cone (sub_nonneg.2 l.1))).cast (by push_cast; module), (this.2.add ((Y.frame τ).zsmul_mem_cone (sub_nonneg.2 l.2))).cast (by push_cast; module)⟩
    obtain ⟨η, η0, tiny⟩ := (fin.eventually_all.2 fun b m => (ENNReal.Tendsto.mul_const (b := 2 * ∑ V : Finset (Fin (card σ + 1)), Rk (T.obj (b + #V • .unit)) ⊥) (ENNReal.continuous_ofReal.tendsto 0)
      (.inr (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun _ _ => T.rk_ne_top le_rfl _ (add_mem ⟨_, ball m⟩ (nsmul_mem unit_mem _)))))).eventually_le_const
        (u := .ofReal (t * (δ + δ))) (by simp; positivity)).exists_gt
    filter_upwards [fin.eventually_all.2 fun D m => h D (ball m) (-η) (by simpa)] with i k
    rw [dist_zero_right]; simp only [neg_neg] at k
    refine (close (P := (· ∈ W)) (S i).isLattice ((S i).stable.torsionFree _ _) pos (by simpa using up) δ0.le (fun one l e a b =>
      ((S i).koszulHomologySize_slice_le one l e η0.le (k _ a) (k _ b)).trans ((tiny _ b).trans' ?_)) (fun m => ((S i).stable.koszulHomologySize_mod ..).trans_le (((k _ m).koszulHomologySize_eq_zero_of_almost η0.le).trans_le bot_le)) fun e m k l => ⟨e, m, k, mem_Icc.1 l, rfl⟩).trans_lt small
    gcongr; exact (Rk.top_bot_subtype _).trans_le (Rk.mono_left (le i _))
  have zero (i) : (S i).shift 0 = S i := by ext1; simp [← Prod.zero_eq_mk, funext_iff]
  simp only [mean, fun i => congrArg (fun S : Sheaf H => (𝔓.test Y).round.mean S.mod) (zero i), Probe.sum, ← sum_sub_distrib, ← mul_sub]
  refine (tendsto_finsetSum (a := fun _ => _) _ fun k _ => Tendsto.const_mul (a := 0) _ ?_).trans (by simp)
  obtain ⟨t, pos, t0⟩ := (eventually_below (zero_mem _) ⟨1, p.ball k⟩ rfl).exists
  refine sub_zero (0 : ℝ) ▸ ((one (f := (p.u k · + t)) ⟨((p.ball k).1.add (.const t)).cast, ((p.ball k).2.add (.const (-t))).cast⟩ (by convert pos using 1; ext <;> simp)).sub
    (one (f := fun _ => t) ⟨(Positive.unit.add (.const t)).cast, (Positive.unit.add (.const (-t))).cast⟩ (by simpa using! below_const (zero_mem Y.bounded) t0))).congr fun i => ?_
  have e {T} (h : (𝔓.tensorScalarPowerAction Y).IsLattice T) (j : ℤ) : letI u : MetrisedLineBundle σ ι := j • .unit
      volume T ((0, (p.u k · + t)) + u) = volume T ((0, p.u k) + u) + volume T ((0, fun _ => t) + u) := by
    rw [show (0, (p.u k · + t)) + j • MetrisedLineBundle.unit = (0, p.u k) + j • MetrisedLineBundle.unit + MetrisedLineBundle.const (ι := ι) t by ext <;> simp, show (0, fun _ => t) + j • MetrisedLineBundle.unit = ((j : ι → ℚ), 0) + MetrisedLineBundle.const (σ := σ) (ι := ι) t by ext <;> simp,
      h.volume_const (add_mem ⟨1, p.ball k⟩ (zsmul_mem unit_mem _)), h.volume_const (degree_mem _), h.volume_degree]; simp [← Pi.one_def]
  have z := e (S i).isLattice 0; simp only [zero_smul, add_zero] at z
  simp only [ScalarPowerAction.Round.mean, show ((Y.frame τ).tensor R).unit = .unit from rfl, e (ρ.isLattice (S i).isLattice), z, mul_add, sum_add_distrib]; unfold ρ; ring

end Arakelov.Current.Infinite.Sheaf
