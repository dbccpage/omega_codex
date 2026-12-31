import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LargeField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BundleVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Seeded.Stands

open Filter GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Main Diagonal Subquotient₃
open Grand.Variety hiding Term
open Diagonal.Seeds (twice raise raise_mk twice_mk)
open Wild.Base (Pencils)

variable {G : Given} {C : Choices G} {P P' α β ι : Type} [Divisors P] [Divisors P'] [Fintype α] [Fintype ι] {d d' m : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P' → P'} {c : P' → Chain (Graph.base G.n)} {A : C.chained.counted.Atlas} {small : C.target.square.full.source.Small}
  {R : Seeded C.o ι C.𝓖 X' X turn c} (S : R.Stands A small) {t : ℚ} (p : 0 < t) {V : Set (GL (Fin G.n) 𝔸)} (T : R.Thin V)

theorem localise (π : Pencils S.upon.base) {cone f} (Z : Boxes.Cross (Wild.Base.surface S.upon.base cone) f) (poles : ∃ a : ℕ, π.deg 1 1 ≤ a • Z.A) (c) :
    ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ Z.degrees.sec d := by
  obtain ⟨⟨D, mem, h⟩, a, le⟩ := And.intro (S.upon.receives c) poles
  obtain ⟨-, n, σ, k⟩ := (AddSubmonoid.closure_le (S := π.cleared)).2 (by rintro _ ⟨u, ⟨x, h⟩, rfl⟩; exact ⟨Fibres.Finer.convex_pos h.1, π.clears h⟩) mem
  refine ⟨n * a, σ, Set.forall_mem_image.2 fun x i => Wild.Base.sec_mono (Y := S.upon.base) ?_ (k convex_zero (Wild.Base.sec_mono (zero_add _).ge (h x i)))⟩
  exact le_of_eq_of_le (by unfold Pencils.deg; module) ((nsmul_le_nsmul_right le n).trans (mul_smul ..).ge)

include S in
theorem isWide [NeZero d'] : IsWide (π := R.along.toLined) R.lowering (T.flowed p) := fun b => by
  obtain ⟨D, mem, le⟩ := S.cube
  have t0 : 0 ≤ ((t⁻¹ : ℚ) : ℝ) := mod_cast (inv_pos.2 p).le
  have q : IsPolytope ((b : ℝ) • R.B₀.cube) := by simpa only [Rat.cast_natCast] using! (Lower.isPolytope_cube R.B₀.box).ratCast_smul b.cast_nonneg
  have low := X.isConvex (n := R.B₀.stage) (q.comp R.B₀.exp)
  refine ⟨⟨(((t⁻¹ : ℚ) : ℝ) * b) • D, R.map.base.cone.smul_mem (mul_nonneg t0 b.cast_nonneg) mem⟩, ?_⟩
  rintro _ ⟨_, ⟨a, lim, rfl⟩, rfl⟩
  replace lim := (R.ready.Φ.systems (inv_pos.2 p) (R.along.link.convex low)).comp <|
    (R.along.link.systems low).comp ((Halves.sections_systems (fun a => ⟨a, (R.B₀.tower a).symm⟩) R.B₀.maps q).comp lim)
  have cube (x) : R.B₀.cube ((X.val R.B₀.stage x).comp R.B₀.exp) = R.B₀.Z x := Finset.sum_apply _ Finset.univ fun i => Toric.seg (R.B₀.box i)
  replace le : (((t⁻¹ : ℚ) : ℝ) • fun x => ((b : ℝ) • R.B₀.cube) ((X.val R.B₀.stage (R.along.fst x)).comp R.B₀.exp)) ≤ (((t⁻¹ : ℚ) : ℝ) * b) • D := fun x =>
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((cube _).trans_le (le x)) b.cast_nonneg) t0).trans (mul_assoc ..).ge
  refine Model.Over.wideSec_mono le ?_
  change wild X' (UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹) (UltraPower.map tripleUltrafilter R.along.link.old _)) ∈ _
  simp only [UltraPower.map_mk, wild_mk]
  exact (Model.Over.mem_wideSec (Divisors.smul_mem t0 (R.along.link.convex low))).2 ⟨_, rfl, (Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε z =>
    (Model.tendsto_systems.1 lim ε z).mono fun _ k => k.isNearly (by simp)⟩

variable [DecidableEq ι] [Nonempty P]

theorem link_mk (cone a) : (S.link cone).j (.mk tripleUltrafilter a) = wild X' (.mk tripleUltrafilter (R.along.link.old <| a ·)) := by
  rw [link_j, Wild.Base.low_mk X.self a, wild_mk]
  have up (z) : R.along.onFlat (mk₃ z) = mk₃ (R.along.link.fn <| z ·) := by simp only [Lined.onFlat, mk₃_apply, mk₂_apply, UltraPower.map_mk]
  exact (up _).trans (congrArg mk₃ (funext fun q => twice_mk R.along.link.old fun _ => a q))

theorem agrees [NeZero d'] (cone) : Agrees (π := R.along.toLined) (T.flowed p) (R.largeFlow p) R.lowering (S.link cone) :=
  ⟨T.flowed_fn p, (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a =>
    show (S.link cone).j (UltraPower.map tripleUltrafilter (R.Φ₀.hom t⁻¹) _) = wild X' (UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹) (UltraPower.map tripleUltrafilter R.along.link.old _)) by
      simp only [UltraPower.map_mk, R.flow_incl (inv_pos.2 p)]; exact S.link_mk .., S.isWide p T⟩

variable [Fintype β] [DecidableEq β] {list : Option β → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} (s : Script list R.lowering m ((t : ℝ) • g) U)
  {Λ : Degrees (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter)} (k : ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ Λ.sec d)

abbrev scripted : Line.Scalars R.along.toProduct (reached A) (s.frame R.le_enlargedDegrees (R.largeFlow p) k).act :=
  S.upon.scalarsOf _ fun φ mem => R.frame_scalar_of_fixed p s k (S.upon.small φ mem) (((torusOf A).map S.upon.toHom).fixed φ)

abbrev blank : Line.Scalars (V := Unit) (Φ := Wild.Base.Fn S.upon.base) R.along.toProduct (reached A) 0 := S.upon.scalarsOf _ fun _ _ _ _ _ => (zero_mul _).symm

example {H'} : (S.scripted p s k).value (H' := H') Λ = S.blank.value Λ := rfl

theorem blank_orders (φ) : IsConvex (-(torusOf A).ord φ) ∧ (S.blank.χ φ).1 ∈ Wild.Base.sec S.upon.base (-(torusOf A).ord φ) :=
  ⟨((torusOf A).isMonomial S.upon.base φ).convex, ((torusOf A).isMonomial S.upon.base φ).mem⟩

theorem blank_ord (cone φ) : S.blank.ord φ = (S.link cone).pull ((torusOf A).ord φ) := rfl

theorem pulled [NeZero d'] (cone) {H'} (fits : R.along.lines.Fits H H') {q : Lift.Frac (X'.self.all.rich H')} {φ : S.blank.Ω} (h : q.IsPencil (S.blank.ord φ) (S.blank.x φ)) :
    letI a := R.along.toProduct.low H' (q.1.s q.2).x; letI b := R.along.link.fn a
    R.along.toProduct.low H' q.1.u.x = 1 ∧ (a ∈ Subring.center _ ∧ b ∈ Subring.center _ ∧ b ∈ secs X' q.1.u.g ∧ (S.link cone).j (S.blank.χ φ) = termwise X' b ∧
      T.kernel.S.x ((T.flowed p).φ b) = T.kernel.S.y ((T.flowed p).φ b)) ∧ (fits.mid q.1.u.g).1 ∘ R.along.fst = q.1.u.g := by
  rw [show (S.link cone).j (S.blank.χ φ) = _ from S.link_mk cone fun _ => S.upon.change.hom ((torusOf A).x φ)]
  exact T.pulled p (S.upon.small φ φ.2) (((torusOf A).map S.upon.toHom).fixed φ) fits (u := ((torusOf A).map S.upon.toHom).ord φ) h

end FormsAsCovers.Summit.Far.Seeded.Stands
