import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Cocycles
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.CircleMaps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.RiemannSurface

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Rigidity RiemannSurface ComplexConjugate Filter Topology MeasureTheory
open AbcNumberFields.Torelli (dz dzBar Surf curveStages)
open scoped ContDiff Real

namespace IsTestUnit
variable {S : Surf} {T : Set S.C} {a η : S.C → ℂ}

theorem one : IsTestUnit S T fun _ => 1 := ⟨fun _ => .const 1, by simp, by simp⟩

theorem log_eq_zero {P : S.C} (h : ∀ᶠ Q in 𝓝 P, a Q = 1) : logDel S a P = 0 ∧ logDbar S a P = 0 := by
  rw [logDel, logDbar, Surf.del_congr (b := fun _ => 1) h, Surf.delBar_congr₂ (b := fun _ => 1) h]
  simp [Surf.del, Surf.delBar₂, Surf.chartCoeff_const, dz, dzBar]

theorem smoothAt_log (h : IsTestUnit S T a) (P : S.C) :
    S.SmoothAt 1 0 (logDel S a) P ∧ S.SmoothAt 0 1 (logDbar S a) P := by
  have h₁ : S.SmoothAt 0 0 (fun Q => (π * a Q)⁻¹) P := by
    simpa only [neg_zero] using ((h.smooth P).const_mul π).inv (by simp [h.ne_zero P])
  unfold logDel logDbar
  simpa only [add_zero, div_eq_mul_inv] using And.intro ((h.smooth P).del.mul h₁) ((h.smooth P).delBar_smoothAt.mul h₁)

theorem intble_logDbar_mul (h : IsTestUnit S T a) (hη : ∀ P ∉ T, S.HolAt 1 η P) :
    S.AreaIntegrable fun P => logDbar S a P * η P := by
  refine Surf.areaIntegrable_of_surfaceContDiffAt fun P => ?_
  by_cases hP : P ∈ T
  · exact Surf.SurfaceContDiffAt.zero.congr ((h.eq_one P hP).eventually_nhds.mono fun Q hQ => by simp [log_eq_zero hQ])
  · simpa only [add_zero, zero_add] using ((h.smoothAt_log P).2.mul (hη P hP).smoothAt).surfaceContDiffAt_of_smoothAt 0

end IsTestUnit

section field
variable {K : Type} [Field K] [Algebra ℂ K] [IsFunctionField ℂ K] {Δ : ℂ[X]} {x : K}

variable (Δ x) in
def etaleLocus : Set (Place ℂ K) := {v | x ∈ v.ring ∧ Δ.eval (v.eval x) ≠ 0}

theorem eventually_eval_ne (hx : Transcendental ℂ x) (c : ℂ) : ∀ᶠ v : Place ℂ K in cofinite, v.eval x ≠ c :=
  not_frequently.1 fun h => transcendental_iff_notMem_range.1 hx
    ⟨c, (eq_of_frequently_eval_eq (k := ℂ) (by simpa using h)).symm⟩

theorem etaleLocus_mem_cofinite (hΔ : Δ ≠ 0) (hx : Transcendental ℂ x) : etaleLocus Δ x ∈ cofinite := by
  filter_upwards [eventually_cofinite_mem ℂ x,
    (eventually_all_finset Δ.roots.toFinset).2 fun c _ => eventually_eval_ne hx c] with v h₁ h₂
  exact ⟨h₁, fun h => h₂ _ (by simpa [hΔ] using h) rfl⟩

theorem eventually_mem_etaleLocus {v : Place ℂ K} (hv : v ∈ etaleLocus Δ x) :
    ∀ᶠ w in 𝓝 v, w ∈ etaleLocus Δ x :=
  (eventually_mem_ring hv.1).and
    ((Δ.continuous.continuousAt.comp (continuousAt_eval hv.1)).eventually_ne hv.2)

theorem eventually_eval_notMem (hx : Transcendental ℂ x) {L : Set ℂ} (hL : IsCompact L)
    (hΔ : ∀ z ∈ L, Δ.eval z ≠ 0) {v : Place ℂ K} (hv : v ∉ etaleLocus Δ x) :
    ∀ᶠ w in 𝓝 v, w ∈ etaleLocus Δ x → w.eval x ∉ L := by
  by_cases h : x ∈ v.ring
  · exact ((continuousAt_eval h).eventually (hL.isClosed.isOpen_compl.eventually_mem
      fun h' => hv ⟨h, hΔ _ h'⟩)).mono fun _ h _ => h
  have h₁ : Tendsto (fun w : Place ℂ K => (w.eval x)⁻¹) (𝓝[≠] v) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [eval_inv, eval_of_notMem h] using
        (continuousAt_eval ((v.ring.mem_or_inv_mem x).resolve_left h)).tendsto.mono_left nhdsWithin_le_nhds
    · simpa using (eventually_eval_ne hx 0).filter_mono (nhdsNE_le_cofinite v)
  have h₂ : ∀ᶠ w in 𝓝[≠] v, ((w.eval x)⁻¹)⁻¹ ∉ L := tendsto_inv₀_nhdsNE_zero.comp h₁ hL.isBounded
  filter_upwards [eventually_nhdsWithin_iff.1 h₂] with w hw hw'
  simpa using hw fun e : w = v => hv (e ▸ hw')

theorem holAt_form_of_mem {v : Place ℂ K} {u : K} (hx : x ∈ v.ring) (hu : u ∈ v.ring) :
    (surface K).HolAt 1 (form x u) v := by
  refine ((holAt_eval hu).fun_mul (holAt_eval hx).del).congr ?_
  filter_upwards [eventually_mem_ring hx, eventually_mem_ring hu] with w h₁ h₂
  rw [del_eval h₁, form_eq_mul h₁ h₂]

end field

variable {G : Type} [Group G] {n : ℕ} (W : Cover G n ℂ) (Δ : ℂ[X]) {ι : Type} (F : ι → Type)
  [∀ i, Field (F i)] [∀ i, Algebra ℂ (F i)] [∀ i, IsFunctionField ℂ (F i)]

structure Atlas (x : ∀ i, F i) where
  restrict : ∀ i, etaleRing W Δ →ₐ[ℂ] F i
  ne_zero : Δ ≠ 0
  restrict_coord : ∀ i, restrict i ⟨coord, ring_le_etaleRing W Δ W.coord_mem⟩ = x i
  transcendental : ∀ i, Transcendental ℂ (x i)
  mem : ∀ {i v}, v ∈ etaleLocus Δ (x i) → ∀ f, restrict i f ∈ v.ring
  unramified : ∀ {i v}, v ∈ etaleLocus Δ (x i) → canonicalDivisor ℂ (x i) v = 0
  exists_place : ∀ φ : Point W Δ, ∃ i, ∃ v ∈ etaleLocus Δ (x i), ∀ f, φ f = v.eval (restrict i f)
  exists_fraction : ∀ {i v}, v ∈ etaleLocus Δ (x i) → ∀ f ∈ v.ring,
    ∃ a b, v.eval (restrict i b) ≠ 0 ∧ restrict i a = f * restrict i b
  exists_idempotent : ∀ i, ∃ e, restrict i e = 1 ∧ ∀ l ≠ i, restrict l e = 0

namespace Atlas
variable {W Δ F} {x : ∀ i, F i} (A : Atlas W Δ F x) {i : ι} {v : Place ℂ (F i)}
include A

theorem cofinite_mem (i : ι) : etaleLocus Δ (x i) ∈ cofinite :=
  etaleLocus_mem_cofinite A.ne_zero (A.transcendental i)

theorem form_coord_ne_zero_of_mem_etaleLocus (hv : v ∈ etaleLocus Δ (x i)) : form (x i) 1 v ≠ 0 := by
  rw [form, one_mul, eval_ne_zero_iff, ← canonicalDivisor_apply _ (ord_uniformizer v)]
  exact ⟨(derivative_ne_zero_iff (v.transcendental_of_ord_ne_zero (by simp [ord_uniformizer]))).2
    (A.transcendental i), A.unramified hv⟩

theorem exists_point (i : ι) (v : Place ℂ (F i)) :
    ∃ φ : Point W Δ, v ∈ etaleLocus Δ (x i) → ∀ f, φ f = v.eval (A.restrict i f) := by
  have key {v} (hv : v ∈ etaleLocus Δ (x i)) : ∃ φ : Point W Δ, ∀ f, φ f = v.eval (A.restrict i f) :=
    ⟨{ toFun f := v.eval (A.restrict i f)
       map_one' := by rw [map_one, ← map_one (algebraMap ℂ (F i)), eval_algebraMap]
       map_zero' := by rw [map_zero, ← map_zero (algebraMap ℂ (F i)), eval_algebraMap]
       map_mul' f h := by rw [map_mul, RiemannSurface.eval_mul (A.mem hv f) (A.mem hv h)]
       map_add' f h := by rw [map_add, RiemannSurface.eval_add (A.mem hv f) (A.mem hv h)]
       commutes' c := by simp }, fun _ => rfl⟩
  by_cases hv : v ∈ etaleLocus Δ (x i)
  · exact (key hv).imp fun _ h _ => h
  · exact (key (nonempty_of_mem (A.cofinite_mem i)).some_mem).imp fun _ _ h => (hv h).elim

def point (i : ι) (v : Place ℂ (F i)) : Point W Δ := (A.exists_point i v).choose

theorem point_apply (hv : v ∈ etaleLocus Δ (x i)) (f) : A.point i v f = v.eval (A.restrict i f) :=
  (A.exists_point i v).choose_spec hv f

theorem value_point (hv : v ∈ etaleLocus Δ (x i)) (f : etaleRing W Δ) :
    value (A.point i v) f = v.eval (A.restrict i f) := (value_eq _ f.2).trans (A.point_apply hv f)

theorem value_coord (hv : v ∈ etaleLocus Δ (x i)) : value (A.point i v) coord = v.eval (x i) := by
  rw [value_eq _ (ring_le_etaleRing W Δ W.coord_mem), A.point_apply hv, A.restrict_coord]

theorem point_surjective (φ : Point W Δ) : ∃ i, ∃ v ∈ etaleLocus Δ (x i), A.point i v = φ := by
  obtain ⟨i, v, hv, h⟩ := A.exists_place φ
  exact ⟨i, v, hv, AlgHom.ext fun f => by rw [h, A.point_apply hv]⟩

theorem exists_indicator (i : ι) : ∃ e, (∀ v ∈ etaleLocus Δ (x i), A.point i v e ≠ 0) ∧
    ∀ l, ∀ v ∈ etaleLocus Δ (x l), A.point l v e ≠ 0 → l = i := by
  obtain ⟨e, h₁, h₀⟩ := A.exists_idempotent i
  refine ⟨e, fun v hv => ?_, fun l v hv => not_imp_comm.1 fun hl => ?_⟩
  · rw [A.point_apply hv, h₁, ← map_one (algebraMap ℂ (F i)), eval_algebraMap]
    exact one_ne_zero
  · rw [A.point_apply hv, h₀ l hl, ← map_zero (algebraMap ℂ (F l)), eval_algebraMap]

theorem tendsto_place {T : Type} {l : Filter T} {q : T → Place ℂ (F i)} (hv : v ∈ etaleLocus Δ (x i))
    (hq : ∀ᶠ z in l, q z ∈ etaleLocus Δ (x i))
    (h : ∀ f, Tendsto (fun z => A.point i (q z) f) l (𝓝 (A.point i v f))) : Tendsto q l (𝓝 v) := by
  refine RiemannSurface.tendsto_nhds_iff.2 fun f hf => ?_
  obtain ⟨a, b, hb, hab⟩ := A.exists_fraction hv f hf
  have key {w} (hw : w ∈ etaleLocus Δ (x i)) (hb : A.point i w b ≠ 0) :
      A.point i w a / A.point i w b = w.eval f := by
    simp only [A.point_apply hw] at hb ⊢
    obtain ⟨h₀, h₁⟩ := eval_ne_zero_iff.1 hb
    rw [div_eq_mul_inv, ← eval_inv, ← RiemannSurface.eval_mul (A.mem hw a) (w.ord_nonneg_iff.1 (by simp [h₁])),
      hab, mul_inv_cancel_right₀ h₀]
  rw [← A.point_apply hv] at hb
  rw [← key hv hb]
  refine ((h a).div (h b) hb).congr' ?_
  filter_upwards [hq, (h b).eventually_ne hb] with z h₁ h₂ using key h₁ h₂

theorem point_injOn :
    Set.InjOn (fun P : Σ i, Place ℂ (F i) => A.point P.1 P.2) {P | P.2 ∈ etaleLocus Δ (x P.1)} := by
  rintro ⟨i, v⟩ hv ⟨l, w⟩ hw (h : A.point i v = A.point l w)
  obtain ⟨e, h₁, h₂⟩ := A.exists_indicator i
  obtain rfl := h₂ l w hw (h ▸ h₁ v hv)
  exact congrArg _ (tendsto_nhds_unique (A.tendsto_place (l := pure ()) (q := fun _ => w) hv
    (.of_forall fun _ => hw) fun f => h ▸ tendsto_const_nhds) tendsto_const_nhds)

theorem exists_glue {Y : Type} (b : ∀ i, Place ℂ (F i) → Y) :
    ∃ a : Point W Δ → Y, ∀ i, ∀ v ∈ etaleLocus Δ (x i), a (A.point i v) = b i v := by
  choose l w hw e using A.point_surjective
  exact ⟨fun φ => b (l φ) (w φ), fun i v hv => congrArg (fun P : Σ i, Place ℂ (F i) => b P.1 P.2)
    (A.point_injOn (x₁ := ⟨_, w (A.point i v)⟩) (x₂ := ⟨i, v⟩) (hw _) hv (e _))⟩

theorem exists_sheet (hv : v ∈ etaleLocus Δ (x i)) : ∃ ψ : ℂ → Place ℂ (F i), ψ (v.eval (x i)) = v ∧
    (∀ᶠ z in 𝓝 (v.eval (x i)), ψ z ∈ etaleLocus Δ (x i) ∧ IsSheet (fun z => A.point i (ψ z)) z) ∧
    (∀ s, IsSheet s (v.eval (x i)) → s (v.eval (x i)) = A.point i v →
      ∀ᶠ z in 𝓝 (v.eval (x i)), s z = A.point i (ψ z)) ∧
    ∀ (b : Place ℂ (F i) → ℂ) (f : ℂ → ℂ), (fun z => b (ψ z)) =ᶠ[𝓝 (v.eval (x i))] f →
      ((surface (F i)).SmoothAt 0 0 b v ↔ ∀ᶠ z in 𝓝 (v.eval (x i)), ContDiffAt ℝ ∞ f z) ∧
      (surface (F i)).del 0 b v = dz f (v.eval (x i)) * form (x i) 1 v ∧
      (surface (F i)).delBar₂ 0 b v = dzBar f (v.eval (x i)) * conj (form (x i) 1 v) := by
  obtain ⟨ψ, U, hψ, hc, hψc, hU⟩ :=
    Surf.exists_param (holAt_eval hv.1) (by rw [del_eval hv.1]; exact A.form_coord_ne_zero_of_mem_etaleLocus hv)
  have hmap : Filter.map ψ (𝓝 (v.eval (x i))) = 𝓝 v := by rw [hψ.map_nhds hc, hψc]
  have hev : ∀ᶠ z in 𝓝 (v.eval (x i)), z ∈ U ∧ ψ z ∈ etaleLocus Δ (x i) :=
    (hψ.isOpen.eventually_mem hc).and (hmap.le (eventually_mem_etaleLocus hv))
  refine ⟨ψ, hψc, hev.eventually_nhds.mono fun z hz => ⟨hz.self_of_nhds.2, ?_, fun f => ?_⟩,
    fun s hs hsv => ?_, fun b f hf => ?_⟩
  · exact hz.mono fun y hy => (A.value_coord hy.2).trans (hU y hy.1).1
  · by_cases hf : f ∈ etaleRing W Δ
    · exact ((continuousAt_eval (A.mem hz.self_of_nhds.2 ⟨f, hf⟩)).comp
        (hψ.map_nhds hz.self_of_nhds.1).le).congr (hz.mono fun y hy => (A.value_point hy.2 ⟨f, hf⟩).symm)
    · simpa [value, hf] using continuousAt_const
  · have hlim (f) : Tendsto (fun z => s z f) (𝓝 (v.eval (x i))) (𝓝 (A.point i v f)) := by
      simpa only [value_eq _ f.2, hsv] using (hs.continuousAt f).tendsto
    obtain ⟨e, h₁, h₂⟩ := A.exists_indicator i
    have : ∀ᶠ z in 𝓝 (v.eval (x i)), ∃ w ∈ etaleLocus Δ (x i), A.point i w = s z := by
      filter_upwards [(hlim e).eventually_ne (h₁ v hv)] with z hz
      obtain ⟨l, w, hw, h⟩ := A.point_surjective (s z)
      obtain rfl := h₂ l w hw (h ▸ hz)
      exact ⟨w, hw, h⟩
    obtain ⟨q, hq⟩ := this.choice
    have hqv := A.tendsto_place hv (hq.mono fun _ h => h.1)
      fun f => (hlim f).congr' (hq.mono fun z h => by simp only [h.2])
    filter_upwards [hq, hs.coord, hqv.eventually_mem (hψ.isOpen_image.mem_nhds ⟨_, hc, hψc⟩)]
      with z h hz ⟨y, hy, hyz⟩
    rw [← h.2, A.value_coord h.1, ← hyz, (hU y hy).1] at hz
    rw [← h.2, ← hyz, hz]
  · have h₀ := hψ.smoothAt_iff (p := 0) (q := 0) (a := b) hc
    have h₁ := hψ.pull_del (q := 0) (a := b) hc
    have h₂ := hψ.pull_delBar (p := 0) (a := b) hc
    have h₃ := (hU _ hc).2
    rw [hψc, del_eval hv.1, mul_comm] at h₃
    rw [Surf.pull_zero] at h₀ h₁ h₂
    rw [hψc] at h₀
    rw [dz, hf.fderiv_eq, ← dz] at h₁
    rw [dzBar, hf.fderiv_eq, ← dzBar] at h₂
    refine ⟨h₀.trans (eventually_congr (hf.eventuallyEq_nhds.mono fun z hz =>
      ⟨(·.congr_of_eventuallyEq hz.symm), (·.congr_of_eventuallyEq hz)⟩)), ?_, ?_⟩
    · simp [← h₁, Surf.pull, hψc, mul_assoc, h₃]
    · simp [← h₂, Surf.pull, hψc, mul_assoc, ← map_mul, h₃]

structure Matches (α : Point W Δ → ℂ × ℂ) (b : ∀ i, Place ℂ (F i) → ℂ) : Prop where
  unit : ∀ i, IsTestUnit (surface (F i)) (etaleLocus Δ (x i))ᶜ (b i)
  eq : ∀ i, ∀ v ∈ etaleLocus Δ (x i), logDel (surface (F i)) (b i) v = (α (A.point i v)).1 * form (x i) 1 v ∧
    logDbar (surface (F i)) (b i) v = (α (A.point i v)).2 * conj (form (x i) 1 v)

theorem exists_units {α : Point W Δ → ℂ × ℂ} (hα : α ∈ cocycles W Δ) : ∃ b, A.Matches α b := by
  classical
  obtain ⟨a, ha⟩ := hα
  obtain ⟨L, hL, hΔ, hone⟩ := ha.support
  let b (i) (v : Place ℂ (F i)) := if v ∈ etaleLocus Δ (x i) then a (A.point i v) else 1
  have hb {i v} (hv : v ∈ etaleLocus Δ (x i)) : b i v = a (A.point i v) := by simp [b, hv]
  have bad {i v} (hv : v ∉ etaleLocus Δ (x i)) : ∀ᶠ w in 𝓝 v, b i w = 1 :=
    (eventually_eval_notMem (A.transcendental i) hL hΔ hv).mono fun w hw =>
      ite_eq_right_iff.2 fun h => (hone _ (by rw [A.value_coord h]; exact hw h)).1
  have good {i v} (hv : v ∈ etaleLocus Δ (x i)) : (surface (F i)).SmoothAt 0 0 (b i) v ∧
      logDel (surface (F i)) (b i) v = (α (A.point i v)).1 * form (x i) 1 v ∧
      logDbar (surface (F i)) (b i) v = (α (A.point i v)).2 * conj (form (x i) 1 v) := by
    obtain ⟨ψ, hψ, hs, -, h⟩ := A.exists_sheet hv
    obtain ⟨h₀, h₁, h₂⟩ := h (b i) (fun z => a (A.point i (ψ z))) (hs.mono fun z hz => hb hz.1)
    obtain ⟨-, e₁, e₂⟩ := ha.sheet _ _ hs.self_of_nhds.2
    refine ⟨h₀.2 (hs.mono fun z hz => (ha.sheet _ _ hz.2).1), ?_⟩
    have := ha.ne_zero (A.point i v)
    rw [logDel, logDbar, h₁, h₂, e₁, e₂, hψ, hb hv]
    constructor <;> field_simp
  refine ⟨b, fun i => ⟨fun v => ?_, fun v => ?_, fun v hv => bad hv⟩, fun i v hv => (good hv).2⟩ <;>
    by_cases hv : v ∈ etaleLocus Δ (x i)
  · exact (good hv).1
  · exact (Surf.SmoothAt.const 1).congr ((bad hv).mono fun _ h => h.symm)
  · exact hb hv ▸ ha.ne_zero _
  · simp [(bad hv).self_of_nhds]

variable [Fintype ι]

theorem exists_cocycle {b : ∀ i, Place ℂ (F i) → ℂ}
    (hb : ∀ i, IsTestUnit (surface (F i)) (etaleLocus Δ (x i))ᶜ (b i)) : ∃ α ∈ cocycles W Δ, A.Matches α b := by
  obtain ⟨a, ha⟩ := A.exists_glue b
  obtain ⟨α, hα⟩ := A.exists_glue fun i v => (logDel (surface (F i)) (b i) v / form (x i) 1 v,
    logDbar (surface (F i)) (b i) v / conj (form (x i) 1 v))
  refine ⟨α, ⟨a, fun φ => ?_, ?_, fun s c hs => ?_⟩, hb, fun i v hv => by simp [hα i v hv, A.form_coord_ne_zero_of_mem_etaleLocus hv]⟩
  · obtain ⟨i, v, hv, rfl⟩ := A.point_surjective φ
    exact ha i v hv ▸ (hb i).ne_zero v
  · have sub {i v} (h : v ∈ mulTSupport (b i)) : v ∈ etaleLocus Δ (x i) :=
      by_contra fun hv => notMem_mulTSupport_iff_eventuallyEq.2 ((hb i).eq_one v hv) h
    refine ⟨⋃ i, (fun v : Place ℂ (F i) => v.eval (x i)) '' mulTSupport (b i), isCompact_iUnion fun i =>
      (isClosed_mulTSupport _).isCompact.image_of_continuousOn
        fun v hv => (continuousAt_eval (sub hv).1).continuousWithinAt, fun z hz => ?_, fun φ hφ => ?_⟩
    · obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.1 hz
      exact (sub hv).2
    · obtain ⟨i, v, hv, rfl⟩ := A.point_surjective φ
      have h : ∀ᶠ w in 𝓝 v, b i w = 1 := notMem_mulTSupport_iff_eventuallyEq.1
        fun h => hφ (Set.mem_iUnion.2 ⟨i, v, h, (A.value_coord hv).symm⟩)
      simp [ha i v hv, hα i v hv, h.self_of_nhds, IsTestUnit.log_eq_zero (S := surface (F i)) h]
  · obtain ⟨i, v, hv, e⟩ := A.point_surjective (s c)
    obtain rfl : v.eval (x i) = c := by rw [← A.value_coord hv, e, hs.coord.self_of_nhds]
    obtain ⟨ψ, -, hψ, huniq, h⟩ := A.exists_sheet hv
    obtain ⟨h₀, h₁, h₂⟩ := h (b i) (fun z => a (s z)) (by
      filter_upwards [hψ, huniq s hs e.symm] with z h₁ h₂
      rw [h₂, ha _ _ h₁.1])
    refine ⟨(h₀.1 ((hb i).smooth v)).self_of_nhds, ?_⟩
    have n₁ := (hb i).ne_zero v
    have n₂ := A.form_coord_ne_zero_of_mem_etaleLocus hv
    have n₃ : conj (form (x i) 1 v) ≠ 0 := by simpa using n₂
    rw [← e, ha i v hv, hα i v hv, logDel, logDbar, h₁, h₂]
    constructor <;> field_simp

theorem finsum_fibre (f : Point W Δ → ℂ) {z : ℂ}
    (hz : ∀ i (v : Place ℂ (F i)), v.eval (x i) = z → v ∈ etaleLocus Δ (x i)) :
    ∑ᶠ (φ : Point W Δ) (_ : value φ coord = z), f φ =
      ∑ i, ∑ᶠ v ∈ {v : Place ℂ (F i) | v.eval (x i) = z}, f (A.point i v) := by
  have fin (i) : {v : Place ℂ (F i) | v.eval (x i) = z}.Finite := by
    simpa using eventually_eval_ne (A.transcendental i) z
  simp only [finsum_mem_eq_finite_toFinset_sum _ (fin _)]
  rw [Finset.sum_sigma', ← finsum_mem_coe_finset]
  symm
  refine finsum_mem_eq_of_bijOn (t := {φ | value φ coord = z}) (fun P : Σ i, Place ℂ (F i) => A.point P.1 P.2)
    ⟨fun P hP => ?_, A.point_injOn.mono fun P hP => ?_, fun φ hφ => ?_⟩ fun _ _ => rfl
  · have : P.2.eval (x P.1) = z := by simpa using hP
    exact (A.value_coord (hz _ _ this)).trans this
  · exact hz P.1 P.2 (by simpa using hP)
  · obtain ⟨i, v, hv, rfl⟩ := A.point_surjective φ
    exact ⟨⟨i, v⟩, by simpa [A.value_coord hv] using hφ, rfl⟩

theorem integral_eq {f : Point W Δ → ℂ} {h : ∀ i, Place ℂ (F i) → ℂ} (hi : ∀ i, (surface (F i)).AreaIntegrable (h i))
    (e : ∀ i, ∀ v ∈ etaleLocus Δ (x i), h i v = f (A.point i v) * (form (x i) 1 v * conj (form (x i) 1 v))) :
    Families.integral f = ∑ i, (surface (F i)).int (h i) := by
  have := curveStages.all
  have push (i) := Surf.push_int (meromorphic_eval₂ (x i)) (fun h₀ => by
    obtain ⟨v, h₁, hv⟩ := (h₀.and (A.cofinite_mem i)).exists
    exact A.form_coord_ne_zero_of_mem_etaleLocus hv ((del_eval hv.1).symm.trans h₁)) (hi i)
  simp only [fun i => (push i).2]
  rw [← integral_finsetSum _ fun i _ => (push i).1]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => ((mem_cofinite.1 (A.cofinite_mem i)).image
    fun v => v.eval (x i)).countable.ae_notMem volume] with z hz
  have good (i) (v : Place ℂ (F i)) (h : v.eval (x i) = z) : v ∈ etaleLocus Δ (x i) :=
    by_contra fun hv => hz i ⟨v, hv, h⟩
  rw [A.finsum_fibre f good]
  refine Finset.sum_congr rfl fun i _ => finsum_mem_congr rfl fun v hv => ?_
  have hv := good i v hv
  rw [e i v hv, del_eval hv.1]
  simp [Complex.mul_conj', A.form_coord_ne_zero_of_mem_etaleLocus hv]

omit [Fintype ι] in
theorem form_restrict (hv : v ∈ etaleLocus Δ (x i)) (u : etaleRing W Δ) :
    form (x i) (A.restrict i u) v = value (A.point i v) u * form (x i) 1 v := by
  rw [A.value_point hv, form_eq_mul hv.1 (A.mem hv u)]

theorem hodge_eq {u u' : etaleRing W Δ} (hu : ∀ i, A.restrict i u ∈ sections (canonicalDivisor ℂ (x i)))
    (hu' : ∀ i, A.restrict i u' ∈ sections (canonicalDivisor ℂ (x i))) : hodge W Δ u u' =
      ∑ i, (surface (F i)).int fun v => conj (form (x i) (A.restrict i u) v) * form (x i) (A.restrict i u') v :=
  A.integral_eq (fun i => Surf.areaIntegrable_of_surfaceContDiffAt fun v => by
      simpa only [add_zero, zero_add] using
        ((holAt_form (hu i) v).smoothAt.conj.mul (holAt_form (hu' i) v).smoothAt).surfaceContDiffAt_of_smoothAt 0)
    fun i v hv => by simp only [A.form_restrict hv, map_mul]; ring

variable {A} {α β : Point W Δ → ℂ × ℂ} {a b : ∀ i, Place ℂ (F i) → ℂ}

omit [Fintype ι] in
theorem Matches.intble (h : A.Matches α a) (u : etaleRing W Δ) (i : ι) :
    (surface (F i)).AreaIntegrable fun v => logDbar (surface (F i)) (a i) v * form (x i) (A.restrict i u) v :=
  (h.unit i).intble_logDbar_mul fun _ hv => holAt_form_of_mem (not_not.1 hv).1 (A.mem (not_not.1 hv) u)

theorem Matches.period_eq (h : A.Matches α a) (u : etaleRing W Δ) :
    period α u = ∑ i, unitPeriod (surface (F i)) (a i) (form (x i) (A.restrict i u)) := by
  rw [period, A.integral_eq (h.intble u) fun i v hv => by rw [(h.eq i v hv).2, A.form_restrict hv]; ring]
  simp [unitPeriod]

theorem Matches.period_add (h : A.Matches α a) (h' : A.Matches β b) (u : etaleRing W Δ) :
    period (α + β) u = period α u + period β u := by
  rw [h.period_eq, h'.period_eq, period, A.integral_eq (fun i => (h.intble u i).add (h'.intble u i))
    fun i v hv => by rw [(h.eq i v hv).2, (h'.eq i v hv).2, A.form_restrict hv, Pi.add_apply, Prod.snd_add]; ring]
  simp only [unitPeriod, fun i => Surf.int_add (h.intble u i) (h'.intble u i), Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_add]

theorem Matches.period_sub (h : A.Matches α a) (u u' : etaleRing W Δ) :
    period α ↑(u - u') = period α u - period α u' := by
  rw [h.period_eq u, h.period_eq u', period, A.integral_eq (fun i => (h.intble u i).sub (h.intble u' i))
    fun i v hv => by
      simp only [(h.eq i v hv).2, A.form_restrict hv, value_eq _ (SetLike.coe_mem _), Subtype.coe_eta, map_sub]
      ring]
  simp only [unitPeriod, fun i => Surf.int_sub (h.intble u i) (h.intble u' i), Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, neg_sub']

theorem Matches.cup_eq (h : A.Matches α a) (h' : A.Matches β b) : cup α β = (∑ i, (surface (F i)).int fun v =>
    logDel _ (a i) v * logDbar _ (b i) v - logDbar _ (a i) v * logDel _ (b i) v) / (2 * Complex.I) := by
  refine congrArg (· / _) (A.integral_eq (fun i => Surf.areaIntegrable_of_surfaceContDiffAt fun v => ?_) fun i v hv => ?_)
  · obtain ⟨h₁, h₂⟩ := (h.unit i).smoothAt_log v
    obtain ⟨h₁', h₂'⟩ := (h'.unit i).smoothAt_log v
    have s₁ := h₁.mul h₂'
    have s₂ := h₂.mul h₁'
    simp only [add_zero, zero_add] at s₁ s₂
    exact (s₁.sub s₂).surfaceContDiffAt_of_smoothAt 0
  · simp only [h.eq i v hv, h'.eq i v hv]
    ring

end Atlas
end MainClauses.AnabelianReciprocity.Forms.Prym.Families
