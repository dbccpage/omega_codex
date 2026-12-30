import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.EulerCharacteristicNorm

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Space (mem_div eventually_nef eventually_eff)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {A : Type} [Ring A] {F : Filtration (convex P) d A} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
  {H : (convex P).Convex} {o C : P → ℝ}

structure Sits (o C : P → ℝ) (E : (F.axes H).Mod R) : Prop where
  thick_on_majorant : IsThickOnMajorant E
  off : Off o E
  lies : Lies C E

def AddsOn (o C : P → ℝ) (t : (F.axes H).Mod R → ℝ) : Prop := ∀ ⦃X Y Z⦄, IsExt X Y Z → Sits o C X → Sits o C Y → Sits o C Z → t Y = t X + t Z

theorem Sits.iso {X Y : (F.axes H).Mod R} (s : Sits o C X) (e : X ≅ Y) : Sits o C Y :=
  ⟨Infinity.Thickness.isTriClass_thick.iso e s.1, (Tests.Mods.avoidsClass _).fin.iso e s.2, by rw [Lies, ← Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨e⟩]; exact s.3⟩

theorem test_ext {X Y Z : (F.axes H).Mod R} (τ : Test H) (e : IsExt X Y Z) : τ Y.obj.chi = τ X.obj.chi + τ Z.obj.chi := by
  rw [show Y.obj.chi = X.obj.chi + Z.obj.chi from funext fun g => GenericFibreTheory.Test.additive_chi g e, map_add]

namespace AddsOn
variable {t : (F.axes H).Mod R → ℝ} (add : AddsOn o C t)
include add

theorem iso {X Y} (s : Sits o C X) (e : X ≅ Y) : t Y = t X := by
  obtain ⟨O, zero⟩ := Limits.HasZeroObject.zero (C := (F.axes H).Mod R)
  have null : Sits o C O := ⟨Infinity.Thickness.isTriClass_thick.zero zero, (Tests.Mods.avoidsClass _).fin.zero zero,
    (Sheaves.thick_liesOn C).zero (Cox.mass_isoClass.trans (FinPart.isNorm.zero zero))⟩
  have same {X Y} (i : X ≅ Y) (x y) := add (Cox.ext_zero_iff zero |>.2 ⟨i⟩) x y null
  linarith [same e s (s.iso e), same (.refl _) null null]

theorem sub (τ : Test H) : AddsOn o C fun E => t E - τ E.obj.chi := fun _ _ _ e x y z => by linarith [add e x y z, test_ext τ e]

theorem mul (a : ℝ) : AddsOn o C (a * t ·) := fun _ _ _ e x y z => by simp only [add e x y z, mul_add]

theorem mono {C'} (l : ∀ p, 0 < C' p → C' p ≤ C p) : AddsOn o C' t := fun _ _ _ e x y z => add e ⟨x.1, x.2, x.3.mono l⟩ ⟨y.1, y.2, y.3.mono l⟩ ⟨z.1, z.2, z.3.mono l⟩

end AddsOn

variable (F) in
theorem exists_above {U} (c : IsConvex U) (m : U ∈ Deg H) : ∃ h : Deg H, IsAmple (F.rich H) h ∧ IsConvex (h.1 - U) :=
  ⟨Tests.Space.polar H + ⟨U, m⟩, ⟨1, one_pos, c.congr fun p => show U p = H.1 p + U p - 1 * H.1 p by ring⟩, IsConvex.congr H.2 fun p => (add_sub_cancel_right _ (U p)).symm⟩

variable (F R o C) in
structure Part (h : Deg H) where
  T : Sheaves P
  const : T.C = Cox.const d 0
  out : T.Ob → Cox.IsomorphismClass (F.axes H) R
  injective : out.Injective
  sits (M) : Sits o C (out M).out
  onto {E} : Sits o C E → ∃ M, out M = Cox.ob E
  ext {X Y Z} : T.Ext X Y Z ↔ (plain F R H).Ext (out X) (out Y) (out Z)
  mass (M) : T.mass M = size h (out M).out
  lies {U M} : T.LiesOn U M ↔ (plain F R H).LiesOn U (out M)

theorem Part.lies_out {h} (S : Part F R o C (H := H) h) {U M} : S.T.LiesOn U M ↔ Lies U (S.out M).out := by rw [Lies, Cox.isoClass_out]; exact S.lies

variable (d) (co : IsConvex o) (o0 : 0 ≤ o) (concavity : IsConvex (-C))
include co o0 concavity

theorem eventually_part {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) : ∀ᶠ H in polars P, ∀ {A : Type} [Ring A] {F : Filtration (convex P) d A}
    (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {h : Deg H}, IsAmple (F.rich H) h → IsConvex (h.1 - o) → ∃ S : Part F R o C h, Φ S.T := by
  obtain ⟨s, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich k
  filter_upwards [eventually_stage (d := d) ((((eventually_countable_ball count).2 fun _ m => eventually_nef (sub m)).and (eventually_nef (Y := whole P) co)).and
    ((eventually_nef (Y := whole P) concavity).and (eventually_nef (Y := whole P) (u := -C ⊔ 0) (concavity.max .zero))))] with H all A _ F R _ _ _ h am small
  obtain ⟨S, ⟨all, nef⟩, concavity⟩ := all R am
  refine ⟨⟨(S.fit.sub concavity o0 nef (by simpa using S.sub_mem (r := 1) co (by simpa))).sheaves, S.const, (S.out ·.1), S.injective.comp Subtype.val_injective,
    fun M => ⟨(S.range _).1 ⟨_, rfl⟩, S.off.1 M.2.2, by rw [Lies, Cox.isoClass_out]; exact S.lies.1 M.2.1⟩, fun {E} s => ?_, ⟨S.ext, S.of_ext⟩, (S.mass ·.1), S.lies⟩, k _ all⟩
  obtain ⟨M, e, -⟩ := S.exists_out s.1
  exact ⟨⟨M, S.lies.2 (e ▸ s.3), S.off.2 (e ▸ (s.iso (Cox.outIso E).symm).2)⟩, e⟩

variable {J : Type} [Finite J] {G : J → P → ℝ} (div : ∀ j, G j ∈ (whole P).Div)
include div

theorem eventually_pieces (le : ∀ p, 0 < C p → ∃ j, C p ≤ 2 * G j p) :
    ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄ ⦃t : (F.axes H).Mod R → ℝ⦄,
      IsAmple (F.rich H) h → IsConvex (h.1 - o) → AddsOn o C t → ∀ a ≥ 0, (∀ j E, Sits o C E → Lies (C ⊓ G j) E → |t E| ≤ a * size h E) →
        ∀ E, Sits o C E → |t E| ≤ 4 ^ Cox.const d 0 * a * size h E := by
  have := Fintype.ofFinite J
  filter_upwards [eventually_part d co o0 concavity (Tests.Space.eventually_isTest (Y := whole P) (Z := C ⊔ 0) G div (Tests.Space.sup_div (Exact.div_of_concave concavity) (zero_mem _))
    le_sup_right ⟨-C, concavity, fun p => by dsimp; clear * - p; grind⟩ 2 (fun p q => (le p (by simpa using q)).imp fun _ l => by dsimp at q ⊢; clear * - q l; grind) one_le_two)]
    with H all A _ F R _ _ _ h t am small add a a0 each E sits
  obtain ⟨S, all⟩ := all R am small
  rw [Sheaves.liesOn_sup_zero] at all
  obtain ⟨M, e⟩ := S.onto sits
  have := (all (fun M => t (S.out M).out) a a0 (fun _ _ _ e _ _ _ => add (S.ext.1 e) (S.sits _) (S.sits _) (S.sits _)) fun j M k =>
    S.mass M ▸ each j _ (S.sits M) (S.lies_out.1 (k.mono fun p => by dsimp; clear * - p; grind))).le (S.lies_out.2 (S.sits M).3)
  rw [S.mass, e, Hecke.size_out, add.iso sits (Cox.outIso E).symm] at this
  exact this.trans_eq (by rw [Tests.Objects.cost, S.const, pow_right_comm]; norm_num [mul_comm])

theorem exists_glue {I O} (dI : I ∈ (whole P).Div) (dO : O ∈ (whole P).Div) (both : ∀ p, 0 < C p → C p ≤ I⁺ p + O⁺ p) (le : ∀ p, 0 < O p → ∃ j, O p ≤ 2 * G j p) :
    ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (τ : Test H),
      (∀ j (E : (F.axes H).Mod R), Sits o C E → Lies I E → Lies (G j) E → τ E.obj.chi = 0) →
        ∃ t : (F.axes H).Mod R → ℝ, AddsOn o C t ∧ ∀ E, Sits o C E → (Lies I E → t E = τ E.obj.chi) ∧ (Lies O E → t E = 0) := by
  have := Fintype.ofFinite J
  filter_upwards [Fibres.polars_mem (mem_div (Y := whole P) co), eventually_part d co o0 concavity (((eventually_eff dI).and (eventually_eff dO)).and
    ((Tests.Space.eventually_inf dI dO).and (Tests.Space.eventually_cover G (Tests.Space.inf_div dI dO) div 2 fun p q =>
      (le p (lt_min_iff.1 q).2).imp fun _ => (min_le_right ..).trans)))] with H mem all A _ F R _ _ _ τ zero
  obtain ⟨h, am, small⟩ := exists_above F co mem
  obtain ⟨S, ⟨e₁, e₂⟩, meet, cover⟩ := all R am small
  have add Q : S.T.Additive Q fun M => τ (S.out M).out.obj.chi := fun _ _ _ e _ _ _ => test_ext τ (S.ext.1 e)
  obtain ⟨t, sum, first, second⟩ := S.T.glue (t' := 0) e₁ e₂ (add _) (fun _ => by simp) fun M x y => cover _ (add _) (fun j M on =>
    zero j _ (S.sits M) (S.lies_out.1 (on.mono fun _ _ => (min_le_left ..).trans (min_le_left ..))) (S.lies_out.1 (on.mono fun _ _ => min_le_right ..))) M
    (meet M (Sheaves.liesOn_sup_zero ▸ x) (Sheaves.liesOn_sup_zero ▸ y))
  rw [Sheaves.liesOn_sup_zero] at first second
  obtain ⟨t, rfl⟩ := S.injective.surjective_comp_right t
  have on M : S.T.LiesOn (I ⊔ 0 + O ⊔ 0) M := (S.lies_out.2 (S.sits M).3).mono both
  refine ⟨(t <| Cox.ob ·), fun X Y Z e x y z => ?_, fun E sits => ?_⟩
  · obtain ⟨⟨M₁, e₁⟩, ⟨M₂, e₂⟩, M₃, e₃⟩ := And.intro (S.onto x) (And.intro (S.onto y) (S.onto z))
    simpa only [Function.comp, e₁, e₂, e₃] using sum (S.ext.2 (by rw [e₁, e₂, e₃]; exact Cox.ext_ob_iff_isExt.2 e)) (on M₁) (on M₂) (on M₃)
  obtain ⟨M, e⟩ := S.onto sits
  dsimp only; rw [← e]
  exact ⟨fun on => (first M (S.lies.2 (e ▸ on))).trans (congrArg τ (funext fun g => by rw [e, (GenericFibreTheory.Test.additive_chi g).iso (Cox.outIso _)])),
    fun on => second M (S.lies.2 (e ▸ on))⟩

end FormsAsCovers.Summit.Far.Scales
