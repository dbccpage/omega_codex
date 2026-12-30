import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ProductNorms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars)
open FormsAsCovers.Summit.Near (hilbertOf)
open Layers (DegreeFunctionEnd steady limit)
open Period.Local (euler)

variable {P A : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (H : (convex P).Convex)

abbrev plain : Sheaves P := (F.cox H).sheaves (F.regular H) R

variable {H} {h : Deg H} {U : P → ℝ}

section
variable {F R}

def IsThickOnMajorant (E : (F.axes H).Mod R) : Prop := FormsAsCovers.Near.ThickOn (F.cox H) (Exact.direction H) E

abbrev Lies (U : P → ℝ) (E : (F.axes H).Mod R) : Prop := (plain F R H).LiesOn U (ob E)

def Off (U : P → ℝ) (E : (F.axes H).Mod R) : Prop := Tests.Mods.Avoids ((F.cox H).form ((F.cox H).deg U)) E.obj

@[simp] theorem off_zero {E : (F.axes H).Mod R} : Off 0 E := by rw [Off, map_zero, Cox.form_zero]; exact Tests.Mods.avoids_one _

theorem thick_on_majorant_iff (am : IsAmple (F.rich H) h) {E : (F.axes H).Mod R} :
    IsThickOnMajorant E ↔ Tendsto (fun δ : ℝ => size h (Tests.Mods.res ((F.cox H).form (δ • Exact.direction H)) E)) (𝓝[>] 0) (𝓝 0) := by
  have key {a b : Deg H} (x : IsAmple (F.rich H) a) {f : ℝ → (F.axes H).Mod R} (l : Tendsto (size a <| f ·) (𝓝[>] 0) (𝓝 0)) : Tendsto (size b <| f ·) (𝓝[>] 0) (𝓝 0) :=
    let ⟨c, k⟩ := (x.eventually b).exists
    squeeze_zero (fun _ => size_nonneg ..) (fun _ => size_le x.nef k _) (by simpa using l.const_mul (cost d c))
  have polar : IsAmple (F.rich H) (F.axes H).h := ⟨1, one_pos, by simp⟩
  exact ⟨fun l => key polar (l.congr fun _ => (size_polar _).symm), fun l => (key am l).congr fun _ => size_polar _⟩

end

variable (h) in
structure Stage where
  T : Sheaves P
  fit : Exact.Fit (Exact.modelConstantsCost d) T
  nef {u} : u ∈ T.Nef ↔ IsConvex u ∧ u ∈ Deg H
  div : T.Div = Deg H
  polar : T.H = h
  const : T.C = Cox.const d 0
  out : T.Ob → (plain F R H).Ob
  range (M) : M ∈ Set.range out ↔ IsThickOnMajorant (Cox.IsomorphismClass.out M)
  injective : out.Injective
  ext {A B C} : T.Ext A B C → (plain F R H).Ext (out A) (out B) (out C)
  of_ext {A B C} : (plain F R H).Ext (out A) (out B) (out C) → T.Ext A B C
  mass (M) : T.mass M = size h (Cox.IsomorphismClass.out (out M))
  lies {U M} : T.LiesOn U M ↔ (plain F R H).LiesOn U (out M)
  twist (u M) : out (T.twist u M) = (plain F R H).twist u (out M)
  off {U M} : T.mass (T.cone U M) = 0 ↔ Off U (Cox.IsomorphismClass.out (out M))
  cone {g : Deg H} (M) : Dom (F.rich H) ((1 : ℝ) • h) g → T.mass (T.cone g M) ≤ cost d 1 * loss h g ((F.cox H).form g).x (Cox.IsomorphismClass.out (out M))

variable {F}

set_option maxHeartbeats 400000 in
theorem nonempty_stage (am : IsAmple (F.rich H) h) (big : majorant ∈ Deg H) : Nonempty (Stage F R h) := by
  let K : Cox am.axes P := { F.cox H with
    toAmple := am.rich.toAmple
    apart e i := Hall.Angles.Ordinary.pow_mem_of_noZero (am.axes.central i) (Same.right (𝔸 := F.axes H) i) ((F.cox H).apart e) }
  have reg : Tests.RegularFrom am.axes 0 := fun n _ => am.rich.good (nsmul_mem am.nef n)
  have dir : (Exact.direction H).1 = majorant := by simp [Exact.direction, big]
  have : Same am.axes (F.axes H) := ⟨Same.right (𝔸 := F.axes H), Same.left (𝔸 := F.axes H)⟩
  have thick (M : Cox.IsomorphismClass am.axes R) : FormsAsCovers.Near.ThickOn K (Exact.direction H) M.out ↔ IsThickOnMajorant (Hecke.other (F.axes H) M).out := by
    refine .trans ?_ ⟨Infinity.Thickness.isTriClass_thick.iso (Cox.outIso _).symm, Infinity.Thickness.isTriClass_thick.iso (Cox.outIso _)⟩
    refine .trans (tendsto_congr fun δ => ?_) (thick_on_majorant_iff am).symm
    rw [← size_polar, size_res, size_res, loss_switch]; rfl
  have off g (M : Cox.IsomorphismClass am.axes R) : (M.cone (K.form g)).mass = 0 ↔ Tests.Mods.Avoids ((F.cox H).form g) (Hecke.other (F.axes H) M).out.obj := by
    have c := (Tests.Mods.avoidsClass (𝔸 := F.axes H) (R := R) ((F.cox H).form g)).fin
    have zero {𝔸 : Axes (F.deg H) d} {A} (a : IsAmple (𝔸 := 𝔸) A h) (E : 𝔸.Mod R) : Limits.IsZero E ↔ size h E = 0 :=
      ⟨fun z => ((isSize_size h).iso z.isoZero).trans (isSize_size h).zero, fun z => FinPart.isNorm.eq_zero.1 <| le_antisymm
        (by simpa [z, size_polar] using size_le a.nef (a.eventually 𝔸.h).exists.choose_spec E) (FinPart.norm_nonneg E)⟩
    refine .trans (b := Limits.IsZero (Tests.Mods.res (K.form g) M.out)) ?_ (.trans ?_ ⟨c.iso (Cox.outIso _).symm, c.iso (Cox.outIso _)⟩)
    · conv_lhs => rw [← Cox.isoClass_out M, Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, FinPart.isNorm.eq_zero, Cox.form_g]
      exact ⟨fun z => ((Tests.Mods.tw g).map_isZero z).of_iso (Tests.Mods.twAdd _ rfl ≪≫ Tests.Mods.twZero _ (neg_add_cancel g)).symm, (Tests.Mods.tw _).map_isZero⟩
    refine .trans ?_ ((FinPart.isZero_iff (A := Tests.Mods.res ((F.cox H).form g) ((switch (F.axes H)).obj M.out))).trans Tests.Mods.avoids_iff.symm)
    rw [zero am, zero (A := am.rich) ⟨1, one_pos, by rw [one_smul]; exact (sub_self h).symm ▸ zero_mem _⟩, size_res, size_res, loss_switch]; rfl
  have cone (g) (M : Cox.IsomorphismClass am.axes R) (dom : Dom (F.rich H) ((1 : ℝ) • h) g) :
      (M.cone (K.form (K.deg (K.ord g)))).mass ≤ cost d 1 * loss h g ((F.cox H).form g).x (Hecke.other (F.axes H) M).out := by
    conv_lhs => rw [← Cox.isoClass_out M, K.deg_ord, Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, ← size_polar, am.axes_h]
    rw [Hecke.other, (isSize_loss ..).iso (Cox.outIso _), loss_switch]
    exact (size_tw (A := am.rich) am.nef dom.neg _).trans_eq (congrArg _ (size_res ..))
  refine ⟨FormsAsCovers.Near.thickSheaves R K reg (Exact.direction H), (Exact.exists_fit_thickSheaves d 0).choose_spec _ _ _ _ Exact.direction_nonneg fun g => ?_, F.mem_nef H, ?_, rfl, rfl,
    fun M => Hecke.other (F.axes H) M.1, fun M => ⟨?_, fun k => ?_⟩, fun _ _ e => Subtype.ext (Function.LeftInverse.injective (Hecke.other_other (𝔸 := am.axes) (𝔸' := F.axes H)) e),
    fun e => Cox.ext_ob_iff_isExt.2 (IsExt.map e _), fun {A B C} e => ?_, fun M => ((Hecke.size_other _).trans (size_polar _)).symm, ?_,
    fun u M => (Hecke.twist_other _).symm, fun {U M} => off _ M.1, fun {g} M => cone g M.1⟩
  · obtain ⟨U, c, le⟩ := Model.exists_convex_ge g
    exact (Divisors.exists_le c).imp fun M h p => (le p).trans ((le_of_abs_le (h p)).trans (congrArg (M * · p) dir).ge)
  · ext u; exact (K.mem_div (R := R) (C := Cox.const d 0)).trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨u, m⟩, rfl⟩⟩
  · rintro ⟨M, rfl⟩; exact (thick _).1 M.2
  · exact ⟨⟨Hecke.other am.axes M, (thick _).2 (by rwa [Hecke.other_other])⟩, Hecke.other_other _⟩
  · have : (K.sheaves reg R).Ext (Hecke.other am.axes _) (Hecke.other am.axes _) (Hecke.other am.axes _) := Cox.ext_ob_iff_isExt.2 (IsExt.map e (switch am.axes))
    simp only [Hecke.other_other] at this; exact this
  refine fun {U M} => exists_congr fun n => ⟨fun ⟨g, a, b, k⟩ => (F.cox H).killed_ob_iff.2 ⟨g, a, b, Hecke.kills_switch k⟩, fun ⟨g, a, b, k⟩ => ?_⟩
  change K.Killed _ M.1
  rw [← Hecke.other_other (𝔸' := F.axes H) M.1]
  exact K.killed_ob_iff.2 ⟨g, a, b, Hecke.kills_switch k⟩

variable {R}

theorem eventually_stage {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) : ∀ᶠ H in polars P, ∀ {A : Type} [Ring A] {F : Filtration (convex P) d A}
    (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {h : Deg H}, IsAmple (F.rich H) h → ∃ S : Stage F R h, Φ S.T := by
  obtain ⟨s, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich k
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) (sub m)),
    Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) Divisors.majorant_mem)] with H all big A _ F R _ _ _ h am
  obtain ⟨S⟩ := nonempty_stage R am big
  exact ⟨S, k _ fun u i => S.nef.2 ⟨sub i, all u i⟩⟩

namespace Stage
variable (S : Stage F R h)

theorem sub_mem {u} {r : ℝ} (c : IsConvex u) (k : IsConvex (r • h.1 - u)) : r • S.T.H - u ∈ S.T.Nef := by
  obtain ⟨x, a, b⟩ := (r • h).2
  refine S.polar ▸ S.nef.2 ⟨k, x, ?_, by convert add_mem b c using 1; push_cast; abel⟩
  convert add_mem ((convex P).Convex.smul_mem one_half_pos.le (add_mem a b)) k using 1; module

theorem test (Q) : S.T.IsTest Q 1 fun M => euler (S.out M) :=
  ⟨fun _ _ _ e _ _ _ => ((F.cox H).isTest_chi (F.regular H) fun _ => True).1 (S.ext e) trivial trivial trivial, zero_le_one, fun {M} _ => by
    rw [S.mass, one_mul]; exact (Frame.abs_chi_le_row _ _).trans (row_le_size h _)⟩

theorem chi (M) : hilbertOf H (fun M => euler (S.out M)) M = (Cox.IsomorphismClass.out (S.out M)).obj.chi := funext fun g => by
  change euler (S.out _) = _
  rw [S.twist]
  change (Cox.IsomorphismClass.out (ob ((Tests.Mods.tw ((F.cox H).deg ((F.cox H).ord g))).obj _))).obj.chi 0 = _
  rw [(F.cox H).deg_ord, (GenericFibreTheory.Test.additive_chi 0).iso (Cox.outIso _), Frame.chi_shift, zero_add]

theorem exists_out {E : (F.axes H).Mod R} (m : IsThickOnMajorant E) : ∃ M, S.out M = ob E ∧ S.T.mass M = size h E ∧ (Cox.IsomorphismClass.out (S.out M)).obj.chi = E.obj.chi :=
  ((S.range (ob E)).2 (Infinity.Thickness.isTriClass_thick.iso (Cox.outIso E).symm m)).imp fun M e =>
    ⟨e, by rw [S.mass, e, Hecke.size_out], funext fun g => by rw [e, (GenericFibreTheory.Test.additive_chi g).iso (Cox.outIso _)]⟩

end Stage

variable {T : Sheaves P} {Q : T.Ob → Prop} {Φ Ψ : DegreeFunctionEnd H} {M : T.Ob} {a b x : ℝ}

variable (Q Φ M x) in
def Within : Prop := 0 ≤ x ∧ ∀ ⦃c c' χ⦄, T.IsTest (fun _ => True) c' χ → T.IsTest Q c χ → |Φ (hilbertOf H χ M) 0| ≤ c * x

variable (Q Φ a) in
structure Mild : Prop where
  mem : Φ ∈ steady H
  nonneg : 0 ≤ a
  left ⦃Ψ : DegreeFunctionEnd H⦄ ⦃M : T.Ob⦄ ⦃x : ℝ⦄ : Ψ ∈ steady H → Within Q Ψ M x → Within Q (Φ * Ψ) M (a * x)

variable (Q a) in
def Acts (θ : Tests.Poly P) : Prop := ∀ ⦃c c' χ⦄, T.IsTest (fun _ => True) c' χ → T.IsTest Q c χ → T.IsTest Q (a * c) (T.op θ χ)

namespace Mild

theorem mono (h : Mild Q Φ a) (l : a ≤ b) : Mild Q Φ b := ⟨h.1, h.2.trans l, fun _ _ _ m k =>
  ⟨mul_nonneg (h.2.trans l) k.1, fun _ _ _ s t => ((h.3 m k).2 s t).trans (by have := t.2; have := k.1; gcongr)⟩⟩

theorem one : Mild Q (1 : DegreeFunctionEnd H) 1 := ⟨one_mem _, zero_le_one, by simp⟩

theorem mul (h : Mild Q Φ a) (k : Mild Q Ψ b) : Mild Q (Φ * Ψ) (a * b) :=
  ⟨mul_mem h.1 k.1, mul_nonneg h.2 k.2, fun _ _ _ m w => by simpa only [mul_assoc] using h.3 (mul_mem k.1 m) (k.3 m w)⟩

theorem add (h : Mild Q Φ a) (k : Mild Q Ψ b) : Mild Q (Φ + Ψ) (a + b) := ⟨add_mem h.1 k.1, add_nonneg h.2 k.2, fun _ _ _ m w =>
  ⟨mul_nonneg (add_nonneg h.2 k.2) w.1, fun _ _ _ s t => (abs_add_le ..).trans ((add_le_add ((h.3 m w).2 s t) ((k.3 m w).2 s t)).trans_eq (by ring))⟩⟩

theorem smul (h : Mild Q Φ a) (b : ℝ) : Mild Q (b • Φ) (|b| * a) := have p := mul_nonneg (abs_nonneg b) h.2
  ⟨Subalgebra.smul_mem _ h.1 b, p, fun _ _ _ m w => ⟨mul_nonneg p w.1, fun _ _ _ s t =>
    (abs_mul b _).trans_le ((mul_le_mul_of_nonneg_left ((h.3 m w).2 s t) (abs_nonneg b)).trans_eq (by ring))⟩⟩

theorem sub (h : Mild Q Φ a) (k : Mild Q Ψ b) : Mild Q (Φ - Ψ) (a + b) := by convert h.add (k.smul (-1)) using 1; exacts [by module, by simp]

variable {ι : Type} {f g : ι → DegreeFunctionEnd H}

theorem prod : ∀ {l : List ι}, (∀ i ∈ l, Mild Q (f i) a) → Mild Q (l.map f).prod (a ^ l.length)
  | [], _ => by simpa using one
  | _ :: _, h => have h := List.forall_mem_cons.1 h; by simpa [pow_succ'] using h.1.mul (prod h.2)

theorem factor {l : List ι} {i} (h : ∀ i ∈ l, Mild Q (f i) a) (m : i ∈ l) (k : Mild Q (f i) (b * a)) : Mild Q (l.map f).prod (b * a ^ l.length) := by
  induction m with obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
  | head l => exact (k.mul (prod rest)).mono (by simp [pow_succ', mul_assoc])
  | tail _ _ ih => exact (first.mul (ih rest)).mono (by simp [pow_succ', mul_left_comm])

theorem change : ∀ {l : List ι}, (∀ i ∈ l, Mild Q (f i) a ∧ Mild Q (g i) a ∧ Mild Q (f i - g i) (a * b)) →
    Mild Q ((l.map f).prod - (l.map g).prod) (l.length * a ^ l.length * b)
  | [], _ => by simpa using (one (Q := Q) (H := H)).smul 0
  | _ :: l, h => by
    obtain ⟨⟨-, x, y⟩, rest⟩ := List.forall_mem_cons.1 h
    convert (y.mul (prod fun i m => (rest i m).1)).add (x.mul (change rest)) using 1
    · simp [mul_sub, sub_mul]
    · simp; ring

theorem le (h : Mild Q Φ a) {c χ} (t : T.IsTest (fun _ => True) c χ) (q : Q M) : |Φ (hilbertOf H χ M) 0| ≤ c * (a * T.mass M) :=
  (h.3 (one_mem _) ⟨T.mass_nonneg M, fun _ _ _ _ t => by simpa [hilbertOf, T.twist_zero] using t.le q⟩).2 t (t.mono fun _ _ => trivial)

variable (div : T.Div = Deg H)
include div

theorem of_acts {θ} (h : Acts Q a θ) (a0 : 0 ≤ a) : Mild Q (derive H T.C θ) a := ⟨Layers.derive_mem θ, a0, fun Ψ M _ m k => ⟨mul_nonneg a0 k.1, fun _ _ χ s t => by
  rw [show derive H T.C θ * Ψ = Ψ * derive H T.C θ from m _ ⟨_, rfl⟩, Module.End.mul_apply, show derive H T.C θ (hilbertOf H χ M) = _ from Fibres.derive_eq div θ χ M]
  exact (k.2 (T.thick_top.exists_op s θ).choose_spec (h s t)).trans_eq (by ring)⟩⟩

theorem of_limit {θ : ℕ → _} (h : ∀ ε > 0, ∀ᶠ j in atTop, Acts Q (a + ε) (θ j)) (a0 : 0 ≤ a) : Mild Q (limit H T.C θ) a :=
  ⟨Layers.lifted_mem _, a0, fun _ _ x m k => ⟨mul_nonneg a0 k.1, fun c _ _ s t => (congrArg abs (Layers.limit_apply ..)).trans_le <|
    ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => c * ((a + ε) * x)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) <|
      eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => Layers.abs_limit_le ((h ε p).mono fun _ h => ((of_acts div h (by positivity)).3 m k).2 s t)⟩⟩

end Mild

theorem Stage.le (S : Stage F R h) {Q : S.T.Ob → Prop} {M} (m : Mild Q Φ a) (q : Q M) : |Φ (Cox.IsomorphismClass.out (S.out M)).obj.chi 0| ≤ a * S.T.mass M := by
  simpa [S.chi] using m.le (S.test _) q

end FormsAsCovers.Summit.Far.Scales
