import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.CommonRegularSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ProductAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Flow

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Far
open Grand.Variety hiding Term
open FormsAsCovers.Cover.Model (Special)

variable {L : Lin} [World L] [Arith L] {n d d₀ o : ℕ} [HasField n] [NeZero n] {P P₀ α ι : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype α] [Fintype ι]
  {𝓖 : Grand.Setting L n} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {t : ℚ} {D : P → ℝ}

namespace Diagonal.True.Fibred.Flows
variable {B : Fibred 𝓖 X α} (Φ : B.Flows) (p : 0 < t)

theorem exists_small : 0 < t → ∃ φ : B.Ω →ₒ B.Ω, ∀ a, emb B.Ω X.F (φ a) = Φ.hom t (emb B.Ω X.F a) := fun p =>
  Variety.exists_lift (emb B.Ω X.F) ((Φ.hom t).comp (emb B.Ω _)) (Φ.small p)

def onSmall : B.Ω →ₒ B.Ω := (Φ.exists_small p).choose

theorem emb_onSmall (a) : emb B.Ω X.F (Φ.onSmall p a) = Φ.hom t (emb B.Ω X.F a) := (Φ.exists_small p).choose_spec a

theorem onSmall_inv (a) : Φ.onSmall (inv_pos.2 p) (Φ.onSmall p a) = a := (emb B.Ω X.F).injective (by rw [emb_onSmall, emb_onSmall, Φ.inv p])

inductive Reaches : ℕ → UltraPower B.Ω tripleUltrafilter → Prop
  | base {c x} : x ∈ (Far.degrees B.toFibration).sec c → Reaches c x
  | flow {c x} {t : ℚ} (p : 0 < t) : Reaches c x → Reaches ⌈t * c⌉₊ (UltraPower.map tripleUltrafilter (Φ.onSmall p) x)
  | mul {a b x y} : Reaches a x → Reaches b y → Reaches (a + b) (x * y)

def degrees : Degrees (UltraPower X.k tripleUltrafilter) (UltraPower B.Ω tripleUltrafilter) where
  sec c := {x | Φ.Reaches c x}
  const _ _ := .base (Degrees.const ..)
  mul := .mul
  copy g _ _ h := by
    induction h with
    | base m => exact .base (Degrees.copy _ g m)
    | flow p _ k => rw [← map_smul]; exact k.flow p
    | mul _ _ a b => rw [smul_mul']; exact a.mul b

theorem le_degrees (c) : ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ (Far.degrees B.toFibration).sec c, s.1 * x ∈ Φ.degrees.sec d :=
  ⟨c, 1, fun x m => (one_mul x).symm ▸ .base m⟩

theorem Reaches.exists_terms {Φ : B.Flows} (j : B.Ω →ₒ X₀.F) {u} (convex : IsConvex u) (z : 0 ≤ u)
    (chart : ∀ b : ℕ, Tendsto (j '' ·) (B.chart.variety.sections ((b : ℝ) • B.cube)) (X₀.systems ((b : ℝ) • u)))
    (flow : ∀ {t : ℚ} (p : 0 < t), ∃ φ, X₀.Scales X₀ φ id t ∧ ∀ a, j (Φ.onSmall p a) = φ (j a)) {c x} (h : Φ.Reaches c x) :
    ∃ a : ℕ × ℕ × ℕ → B.Ω, .mk tripleUltrafilter a = x ∧ Tendsto (fun q => {j (a q)}) tripleUltrafilter (X₀.systems ((c : ℝ) • u)) := by
  have cv (c : ℕ) := Divisors.smul_mem c.cast_nonneg convex
  induction h with
  | base m => exact m.imp fun a k => ⟨k.2, ((chart _).comp k.1).congr fun _ => image_singleton⟩
  | @flow c _ t p _ old =>
    obtain ⟨⟨a, rfl, k⟩, φ, scales, e⟩ := And.intro old (flow p)
    refine ⟨_, (UltraPower.map_mk ..).symm, ((scales.systems (cv c) (cv _) fun q => ?_).comp k).congr fun _ => by simp [e]⟩
    exact (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (mod_cast Nat.le_ceil (t * c)) (z q))
  | mul _ _ one two =>
    obtain ⟨⟨a, rfl, x⟩, b, rfl, y⟩ := And.intro one two
    refine ⟨a * b, map_mul .., ?_⟩
    have near {a : ℕ × ℕ × ℕ → X₀.F} {D} (h : Tendsto (fun q => {a q}) tripleUltrafilter (X₀.systems D)) : Tendsto (X₀.self.embed <| a ·) tripleUltrafilter (X₀.self.nearby D) :=
      (Model.Over.hasBasis_nearby D).tendsto_right_iff.2 fun ε z => (Model.tendsto_systems.1 h ε z).mono fun _ k => k.isNearly rfl
    refine (Seeds.tendsto_singleton (cv _)).comp (tendsto_comap_iff.2 ?_)
    simpa only [Nat.cast_add, add_smul, Pi.mul_apply, map_mul, Function.comp_def, Pi.mul_def] using Model.Over.nearby_mul (cv _) (cv _) (near x) (near y)

include p in
theorem exists_chart (const : ∀ a, Φ.hom t (emb X.k _ a) = emb X.k _ a) (c : IsConvex D) : ∃ x, X.self.all.IsChart ((t : ℝ) • D) x ∧
    ∀ i, ∃ y : Subring.center X.self.Ring, y.1 ∈ X.self.all.sec D ∧ twice (Φ.hom t) (X.self.fn y) = X.self.fn (x i) := by
  classical
  have z : (0 : ℝ) < t := mod_cast p
  obtain ⟨Q, near⟩ := X.exists_near c
  obtain ⟨s, a, le, all⟩ := Transport.exists_toric (X := X) (g := (t : ℝ) • D) (Q := (t : ℝ) • Q) ⟨Divisors.smul_mem z.le c, fun n => (near.2 n).ratCast_smul p.le,
    fun ε e => (near.3 _ (div_pos e z)).mono fun _ l q => by simpa [← mul_sub, abs_of_pos z, div_mul_eq_mul_div, le_div_iff₀' z] using l q⟩
  refine (all X.self).imp fun x => .imp_right fun e i => ?_
  let y := Transport.toric X.self (fun n => (s n).image (t⁻¹ • ·)) fun n φ => a i n (t • φ)
  have eq (n) : UltraPower.map late (Φ.hom t) (y n) = (x i).1 n := by
    simp only [y, e, Transport.toric_eq]
    refine (UltraPower.map_mk ..).trans (congrArg _ (funext fun k => ?_))
    rw [Finset.sum_image (smul_right_injective _ (inv_ne_zero p.ne')).injOn]
    exact (map_sum ..).trans (Finset.sum_congr rfl fun φ _ => (map_mul ..).trans (congrArg₂ _ ((Φ.x p ..).trans (by rw [smul_inv_smul₀ p.ne']; rfl))
      ((const _).trans (by rw [smul_inv_smul₀ p.ne']))))
  refine ⟨⟨y, Subring.mem_center_iff.2 fun b => funext fun n => (UltraPower.map late (Φ.hom t)).injective ?_⟩,
    Transport.toric_mem near (fun n => Finset.forall_mem_image.2 fun φ m G => ?_) .., ?_⟩
  · erw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, eq]
    exact congrFun (Subring.mem_center_iff.1 (x i).2 fun n => UltraPower.map late (Φ.hom t) (b n)) n
  · rw [map_rat_smul, Rat.smul_def, Rat.cast_inv]; exact (inv_mul_le_iff₀ z).2 (le n φ m G)
  exact (UltraPower.map_mk (UltraPower.map late (Φ.hom t)) y).trans (congrArg X.self.fn (funext eq))

end Diagonal.True.Fibred.Flows

namespace Far.Seeded
variable {turn : (α → Special n) → P → P} {c : P → Grand.Chain (Graph.base n)} (R : Seeded o ι 𝓖 X X₀ turn c) (p : 0 < t)

abbrev back := UltraPower.map tripleUltrafilter (R.Φ₀.onSmall (inv_pos.2 p))

theorem back_surjective : Function.Surjective (R.back p) := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a =>
  ⟨.mk tripleUltrafilter (R.Φ₀.onSmall p <| a ·), by simp only [UltraPower.map_mk, R.Φ₀.onSmall_inv]⟩

theorem back_const : ∀ a : UltraPower X₀.k tripleUltrafilter, R.back p (emb _ _ a) = emb _ _ a := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => by
  rw [emb_mk, UltraPower.map_mk]
  exact congrArg _ (funext fun _ => (emb R.B₀.Ω X₀.F).injective (by rw [R.Φ₀.emb_onSmall, R.B₀.tower, R.const (inv_pos.2 p)]))

abbrev flow : Subquotient₃.Flow X₀ R.Φ₀.degrees t where
  φ := twice (R.Φ₀.hom t)
  back := R.back p
  pos := mod_cast p
  onto := ⟨(R.Φ₀.dilates p).onto, R.back_surjective p⟩
  mem := (R.Φ₀.dilates p).secs
  scalar := R.Φ₀.exists_chart p (R.const p)
  const := R.back_const p
  deg _ := ⟨_, fun _ => .flow _⟩

theorem exists_flowed (x) : ∃ y, twice (R.Φ₀.hom t) (twice (emb R.B₀.Ω X₀.F) x) = twice (emb R.B₀.Ω X₀.F) y ∧ R.back p (raise y) = raise x := by
  obtain ⟨x, rfl⟩ := mk₂_surjective x
  exact ⟨mk₂ (R.Φ₀.onSmall p <| x ·), by simp only [twice_mk, R.Φ₀.emb_onSmall], by simp only [raise_mk, UltraPower.map_mk, R.Φ₀.onSmall_inv]⟩

variable {R} {U : Set (GL (Fin n) 𝔸)} (T : R.Thin U)

example [NeZero d] : IsCell R.ready.B.core (R.cell U) := R.ready.isCell U
example (H) := R.along.exists_words_seq (S := T.kernel.S) (C := T.kernel.C) (E := R.map.base) (H := H) (R.along.agree R.seed₀ _) (R.along.lowering R.seed₀ _)
  (R.seed.contactTransfer _ T.same) T.kernel.free

abbrev Thin.flowed : Subquotient₃.ScaledKernel T.kernel t where
  φ := twice (R.ready.Φ.hom t)
  ψ := (UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹)).toRingHom
  flows := R.flow_over_base.isBase.flows R.seed _ p (forall_mem_image.2 fun g m => (R.ready.isLabel g (m · |>.1)).flow p) fun _ => R.ready.Φ.core_mem p

theorem Thin.flowed_fn : ∀ s, (T.flowed p).φ (R.along.link.fn s) = R.along.link.fn (twice (R.Φ₀.hom t) s) :=
  mk₂_surjective.forall.2 fun s => by simp only [twice_mk, R.flow_incl p]

theorem Thin.flowed_j : ∀ x, letI δ := R.along.lowering R.seed₀ (Diagonal.True.Fibred.square R.amalgam); (T.flowed p).ψ (δ.j x) = δ.j (R.back p x) :=
  (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a =>
    show UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹) (UltraPower.map tripleUltrafilter R.along.baseLink.low _) = UltraPower.map tripleUltrafilter R.along.baseLink.low _ by
      simp only [UltraPower.map_mk, OpHom.comp_apply, R.Φ₀.emb_onSmall, R.flow_incl (inv_pos.2 p)]

end Far.Seeded

end FormsAsCovers.Summit
