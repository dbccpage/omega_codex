import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.BoundedLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Lines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Transport.Frame (KilledByEquation)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Near.Copy (whole)
open Fibres (translate derive polars)
open FormsAsCovers.Summit.Near (hilbertOf lifted)

variable {P : Type} [Divisors P] {H : (convex P).Convex} {T : Sheaves P} {M : T.Ob} {a b x y : ℝ}

variable (H) in
abbrev DegreeFunctionEnd := Module.End ℝ (Deg H → ℝ)

variable (H) in
def steady : Subalgebra ℝ (DegreeFunctionEnd H) := .centralizer ℝ (.range (translate H))

variable {Φ Ψ : DegreeFunctionEnd H} {C : ℕ}

theorem translate_single (u : Deg H) (f) : translate H (.single u a) f = a • fun g => f (u + g) := by simp [Fibres.translate]; rfl

theorem lifted_mem (ν) : lifted ν ∈ steady H := by
  rintro _ ⟨x, rfl⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, add_mul, mul_add, a, b]
  | single u c =>
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, translate_single, map_smul]
    exact congrArg _ (funext fun g => congrArg ν (funext fun _ => congrArg f (add_left_comm ..)))

theorem derive_mem (θ) : derive H C θ ∈ steady H := by rintro _ ⟨x, rfl⟩; exact (Commute.all x _).map (translate H)

theorem steady_eq (m : Φ ∈ steady H) (div : T.Div = Deg H) (χ) : Φ (hilbertOf H χ M) = hilbertOf H (fun M => Φ (hilbertOf H χ M) 0) M := by
  refine .trans (funext fun g => ?_) (Near.lifted_eq div (.proj 0 ∘ₗ Φ))
  have := congr($(m _ ⟨.single g 1, rfl⟩) (hilbertOf H χ M) 0)
  simp only [Module.End.mul_apply, translate_single, one_smul, add_comm g, zero_add] at this
  exact this

def Within (Φ : DegreeFunctionEnd H) (M : T.Ob) (x : ℝ) : Prop := ∀ ⦃c χ⦄, 0 < c → T.IsTest (fun _ => True) c χ → |Φ (hilbertOf H χ M) 0| ≤ c * x

variable (T) in
structure Mild (Φ : DegreeFunctionEnd H) (a : ℝ) : Prop where
  mem : Φ ∈ steady H
  pos : 0 < a
  left ⦃Ψ : DegreeFunctionEnd H⦄ ⦃M : T.Ob⦄ ⦃x : ℝ⦄ : Ψ ∈ steady H → Within Ψ M x → Within (Φ * Ψ) M (a * x)

namespace Within

theorem nonneg (h : Within Φ M x) : 0 ≤ x := (abs_nonneg _).trans ((h (χ := 0) one_pos ⟨fun _ _ _ _ _ _ _ => (add_zero 0).symm, zero_le_one,
  fun _ => by simpa using T.mass_nonneg _⟩).trans_eq (one_mul x))

theorem mono (h : Within Φ M x) (l : x ≤ y) : Within Φ M y := fun _ _ p t => (h p t).trans (by gcongr)

theorem of_one (h : ∀ χ, T.IsTest (fun _ => True) 1 χ → |Φ (hilbertOf H χ M) 0| ≤ x) : Within Φ M x := fun c χ p t => by
  have : |Φ (c⁻¹ • hilbertOf H χ M) 0| ≤ x := h (c⁻¹ • χ) (by simpa [abs_of_pos p, p.ne'] using t.smul c⁻¹)
  simpa [abs_of_pos p, inv_mul_le_iff₀ p] using this

theorem one : Within (1 : DegreeFunctionEnd H) M (T.mass M) := fun _ _ _ t => by simpa [hilbertOf, T.twist_zero] using t.le trivial

theorem add (h : Within Φ M x) (k : Within Ψ M y) : Within (Φ + Ψ) M (x + y) := fun _ _ p t => (abs_add_le ..).trans ((add_le_add (h p t) (k p t)).trans (mul_add ..).ge)

theorem smul (h : Within Φ M x) (l : 0 ≤ a) : Within (a • Φ) M (a * x) := fun _ _ p t => (abs_mul a _).trans_le (by grw [abs_of_nonneg l, h p t, mul_left_comm])

theorem right (div : T.Div = Deg H) (h : Within Ψ M x) (m : Φ ∈ steady H) (a0 : 0 < a) (k : ∀ M : T.Ob, Within Φ M (a * T.mass M)) : Within (Ψ * Φ) M (a * x) := fun c χ p t => by
  rw [Module.End.mul_apply, steady_eq m div, ← mul_assoc]
  exact h (mul_pos p a0) ⟨fun A B C e _ _ _ => (congrArg (Φ · 0) (funext fun g : Deg H => t.1 (T.ext_twist g e) trivial trivial trivial)).trans (congrFun (map_add Φ ..) 0),
    by positivity, fun _ => (k _ p t).trans (mul_assoc ..).ge⟩

end Within

variable (H C) in
def limit (θ : ℕ → Tests.Poly P) : DegreeFunctionEnd H := lifted (Fibres.exists_linearLimit.choose ∘ₗ .pi fun j => .proj 0 ∘ₗ derive H C (θ j))

theorem limit_apply (θ f) : limit H C θ f 0 = Fibres.exists_linearLimit.choose fun j => derive H C (θ j) f 0 :=
  congrArg (fun f => Fibres.exists_linearLimit.choose fun j => derive H C (θ j) f 0) (funext fun g => congrArg f (add_zero g))

theorem abs_limit_le {u : ℕ → ℝ} (h : ∀ᶠ j in atTop, |u j| ≤ x) : |Fibres.exists_linearLimit.choose u| ≤ x :=
  let ⟨_, m, l⟩ := (isCompact_closedBall (0 : ℝ) x).ultrafilter_le_nhds' ((hyperfilter ℕ).map u) (Nat.hyperfilter_le_atTop (h.mono fun j => (mem_closedBall_zero_iff (a := u j)).2))
  Fibres.exists_linearLimit.choose_spec l ▸ mem_closedBall_zero_iff.1 m

theorem derive_apply (div : T.Div = Deg H) (θ χ) : derive H T.C θ (hilbertOf H χ M) 0 = T.op θ χ M := (congrFun (Fibres.derive_eq div θ χ M) 0).trans (congrArg _ (T.twist_zero M))

namespace Mild

theorem mono (h : Mild T Φ a) (l : a ≤ b) : Mild T Φ b := ⟨h.1, h.2.trans_le l, fun _ _ _ m k => (h.3 m k).mono (mul_le_mul_of_nonneg_right l k.nonneg)⟩

theorem smul (h : Mild T Φ a) (p : 0 < b) : Mild T (b • Φ) (b * a) :=
  ⟨Subalgebra.smul_mem _ h.1 b, mul_pos p h.2, fun _ _ _ m k => by rw [smul_mul_assoc, mul_assoc]; exact (h.3 m k).smul p.le⟩

theorem within (h : Mild T Φ a) (M : T.Ob) : Within Φ M (a * T.mass M) := h.3 (one_mem _) .one

theorem prod {ι : Type} {f : ι → DegreeFunctionEnd H} : ∀ {l : List ι}, (∀ i ∈ l, Mild T (f i) a) → Mild T (l.map f).prod (a ^ l.length)
  | [], _ => ⟨one_mem _, by simp, by simp⟩
  | _ :: _, h => have h := List.forall_mem_cons.1 h; have k := prod h.2
    ⟨mul_mem h.1.1 k.1, pow_pos h.1.2 _, fun _ _ _ m w => by simpa [pow_succ', mul_assoc] using h.1.3 (mul_mem k.1 m) (k.3 m w)⟩

variable (div : T.Div = Deg H)
include div

theorem of_norm {θ} (h : FormsAsCovers.Near.NormOn T (fun _ => True) θ a) (a0 : 0 < a) : Mild T (derive H T.C θ) a := ⟨derive_mem θ, a0, fun Ψ _ _ m k =>
  (show derive H T.C θ * Ψ = Ψ * derive H T.C θ from m _ ⟨_, rfl⟩) ▸ k.right div (derive_mem θ) a0 fun M _ _ _ t => by grw [derive_apply div, h t trivial]; linarith⟩

theorem of_limit {θ : ℕ → _} (h : ∀ᶠ j in atTop, FormsAsCovers.Near.NormOn T (fun _ => True) (θ j) a) (a0 : 0 < a) : Mild T (limit H T.C θ) a :=
  ⟨lifted_mem _, a0, fun _ _ _ m k _ _ p t => (congrArg abs (limit_apply ..)).trans_le (abs_limit_le (h.mono fun _ h => (of_norm div h a0).3 m k p t))⟩

theorem right (h : Mild T Φ a) (k : Within Ψ M x) : Within (Ψ * Φ) M (a * x) := k.right div h.1 h.2 h.within

variable {ι : Type} {f g : ι → DegreeFunctionEnd H} {l : List ι} (one : 1 ≤ a) (h : ∀ i ∈ l, Mild T (f i) a)
include one h

theorem factor {i} (m : i ∈ l) (k : Within (f i) M x) : Within (l.map f).prod M (a ^ l.length * x) := by
  have := k.nonneg
  induction m with obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
  | head l => exact ((prod rest).right div k).mono (by gcongr; simp)
  | tail _ _ ih => exact (first.3 (prod rest).1 (ih rest)).mono (by simp [pow_succ', mul_assoc])

theorem change (h' : ∀ i ∈ l, Mild T (g i) a) {x : ι → ℝ} (k : ∀ i ∈ l, Within (f i - g i) M (x i)) :
    Within ((l.map f).prod - (l.map g).prod) M (a ^ l.length * (l.map x).sum) := by
  induction l with
  | nil => simp [Within]
  | cons i l ih =>
  rw [List.forall_mem_cons] at h h' k
  have := (((prod h'.2).right div k.1).mono (y := a ^ (l.length + 1) * x i) (by have := k.1.nonneg; gcongr; simp)).add (h.1.3 (sub_mem (prod h.2).1 (prod h'.2).1) (ih h.2 h'.2 k.2))
  simpa [mul_sub, sub_mul, pow_succ', mul_assoc, mul_add] using this

end Mild

variable {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {h : Deg H} {U : P → ℝ}

def Lies (U : P → ℝ) (E : Y.Cx H) : Prop := ∃ (G : Deg H) (c : ℝ), 0 ≤ G.1 ∧ G.1 ≤ c • U⁺ ∧ KilledByEquation G E

variable (Y h) in
structure Stage where
  T : Sheaves P
  fit : Exact.Fit (Exact.modelConstantsCost d) T
  nef {u} : u ∈ T.Nef ↔ IsConvex u ∧ u ∈ Deg H
  div : T.Div = Deg H
  polar : T.H = h
  const : T.C = Cox.const d 0
  χ : T.Ob → ℝ
  test : T.IsTest (fun _ => True) 1 χ
  ob {E : Y.Cx H} : IsThick E → T.Ob
  chi {E} (k : IsThick E) : hilbertOf H χ (ob k) = E.obj.chi
  mass {E} (k : IsThick E) : T.mass (ob k) = size h E
  lies {E} {U : P → ℝ} (k : IsThick E) : Lies U E → T.LiesOn U (ob k)
  cone {E} (k : IsThick E) {G : Deg H} : 0 ≤ G.1 → Dom (Y.all.rich H) ((1 : ℝ) • h) G → T.mass (T.cone G (ob k)) ≤ cost d 1 * along h G E

omit [NeZero d] in
theorem tendsto_along (am : IsAmple (Y.all.rich H) h) {E : Y.Cx H} (k : IsThick E) {G : Deg H} (pos : 0 ≤ G.1) : Tendsto (fun δ : ℝ => along h (δ • G) E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, dom, c0⟩ := ((am.eventually G).and (eventually_gt_atTop 0)).exists
  refine squeeze_zero' (.of_forall fun _ => loss_nonneg ..) ?_ (tendsto_stretch (k.tendsto (h := h) am.nef) (1 + cost d 1) c0)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul c one_half_pos)] with δ (p : 0 < δ) (l : c * δ < _)
  have := dom.smul p.le
  rw [smul_smul, mul_comm] at this
  exact along_le_thinAt am.nef (show 0 ≤ δ • G.1 from smul_nonneg p.le pos) this l.le

set_option maxHeartbeats 400000 in
theorem nonempty_stage (am : IsAmple (Y.all.rich H) h) (big : majorant ∈ Deg H) : Nonempty (Stage Y h) := by
  let K : Cox am.axes P := { Y.all.cox H with
    toAmple := am.rich.toAmple
    apart e i := Hall.Angles.Ordinary.pow_mem_of_noZero (am.axes.central i) (Same.right (𝔸 := Y.all.axes H) i) ((Y.all.cox H).apart e) }
  have reg : Tests.RegularFrom am.axes 0 := fun n _ => am.rich.good (nsmul_mem am.nef n)
  have pos : 0 ≤ majorant (P := P) := fun p => (Grand.Limit.majorant_pos p).le
  have res (E : Y.Cx H) {G : Deg H} (p : 0 ≤ G.1) : size h (Tests.Mods.res (K.form G) ((switch am.axes).obj E)) = along h G E := by
    rw [size_res, loss_switch, Cox.form_g]; exact congrArg (loss h G · E) (ite_eq_left p)
  have norm (M : am.axes.Mod Y.Cᵐᵒᵖ) : ‖M‖ = size h M := (size_polar M).symm
  have thick {E : Y.Cx H} (k : IsThick E) : FormsAsCovers.Near.ThickOn K ⟨_, big⟩ ((switch am.axes).obj E) := by
    exact (tendsto_along am k (G := ⟨_, big⟩) pos).congr' (eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) =>
      ((norm _).trans (res E (G := δ • ⟨_, big⟩) (smul_nonneg p.le pos))).symm)
  have test := K.isTest_chi (R := Y.Cᵐᵒᵖ) reg fun _ => True
  refine ⟨FormsAsCovers.Near.thickSheaves Y.Cᵐᵒᵖ K reg ⟨_, big⟩, (Exact.exists_fit_thickSheaves d 0).choose_spec _ _ _ _ pos fun g => ?_, Y.all.mem_nef H, Fibres.div_theory H Y, rfl, rfl,
    fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0, ⟨fun _ _ _ e => test.1 e, zero_le_one, fun {M} => test.le (M := M.1)⟩, fun k => FormsAsCovers.Near.thickObject reg (thick k),
    fun {E} k => funext fun g => ?_, fun k => (FormsAsCovers.Near.mass_thickObject _).trans ((norm _).trans (size_switch _)), fun {E U} k ⟨G, c, p, l, dead⟩ => ?_, fun {E} k G p dom => ?_⟩
  · obtain ⟨U, c, le⟩ := Model.exists_convex_ge g
    exact (Divisors.exists_le c).imp fun M h p => (le p).trans (le_of_abs_le (h p))
  · change ((Cox.ob ((switch am.axes).obj E)).twist (K.deg (K.ord g))).out.obj.chi 0 = _
    rw [K.deg_ord, Cox.twist_isoClass, (GenericFibreTheory.Test.additive_chi 0).iso (Cox.outIso _), Frame.chi_shift, zero_add]
    change ((Same.large _ _ am.axes).obj E.obj).chi g = _
    have := funext (Same.homologyLength_large_obj (𝔸' := am.axes) E.obj g)
    unfold Large.chi; rw [this]
  · obtain ⟨n, le⟩ := exists_nat_ge c
    exact ⟨n, K.killed_ob_iff.2 ⟨G, p, l.trans ((smul_le_smul_of_nonneg_right le (posPart_nonneg U)).trans fun x => by simp [posPart_def, mul_max_of_nonneg]), Hecke.kills_switch dead⟩⟩
  change ((Cox.ob ((switch am.axes).obj E)).cone (K.form (K.deg (K.ord G)))).mass ≤ _
  rw [K.deg_ord, Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, norm, ← res E p, Cox.form_g]
  exact size_tw (A := am.rich) am.nef dom.neg _

theorem eventually_stage {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) :
    ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃h : Deg H⦄ (S : Stage Y h), G.1 ∈ Deg H → Φ S.T := by
  obtain ⟨s, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich k
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) (sub m))] with G all X Y H h S m
  exact k _ fun u i => S.nef.2 ⟨sub i, Fibres.deg_le m (all u i)⟩

theorem Stage.sub_mem (S : Stage Y h) {u} {R : ℝ} (c : IsConvex u) (k : IsConvex (R • h.1 - u)) : R • S.T.H - u ∈ S.T.Nef := by
  obtain ⟨x, a, b⟩ := (R • h).2
  refine S.polar ▸ S.nef.2 ⟨k, x, ?_, by convert add_mem b c using 1; push_cast; abel⟩
  convert add_mem ((convex P).Convex.smul_mem one_half_pos.le (add_mem a b)) k using 1; module

end FormsAsCovers.Summit.Layers
