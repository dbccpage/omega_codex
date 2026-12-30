import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.PairedTopParts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Filter Topology Main Joint Fibres
open Grand.Limit (Divisors IsConvex)
open _root_.FormsAsCovers.Summit.Far.Short hiding PointGeometry HasWays HasWaysAtPoints baseExponents countable_stock baseExponents_early ways
open Real (exp exp_pos)
open Boxes (isConvex_add₂ isConvex_congr)

variable {G : Given} {C : Choices G} {P P₀ α : Type} {ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ : Rig w s}
  {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)}

theorem exists_classes {E V Φ Q : Type} [AddCommGroup E] [Module ℚ E] [GaussianFoundations.Laurent.OpField Φ] [Graph.Meets 1 Q] {M : Summit.Model Q 2} {Y : M.Over} {f : Line.Product ι X₀ X}
    {act : V → V → X₀.self.Fn →+ Φ} (σ : Line.Scalars f E act) {b : Scales.Band P} {val H h κ} {N : ℕ} {p : Bool → Scales.Point b} {r : Line.PrimeToPointPath Y σ.Ω σ.ord val p} {k : List (Scales.LinePolynomialData d b)}
    (fine : r.Fine k κ H) (ample : Transport.IsAmple (X.self.all.rich H) h) (pos : 0 < N) :
    ∃ c : ∀ e, Lift.PointClass X.self.all (r.wide e) h (σ.ord <| r.φ e ·) (fun i k => σ.x ((k : ℚ)⁻¹ • r.φ e i)) (r.s e) (N : ℝ)⁻¹,
      ∀ i, Transport.Dom (X.self.all.rich H) ((N : ℝ)⁻¹ • (2⁻¹ : ℝ) • h) ((c false).frac i).1.u.g := by
  obtain ⟨c⟩ := Classical.nonempty_pi.2 fun e => fine.classes e (F := X.self.all) (y := fun i k => σ.x ((k : ℚ)⁻¹ • r.φ e i)) (δ := (N : ℝ)⁻¹ * 2⁻¹)
    (Transport.Frame.moves X.self H) (fun i k _ => by
      simpa only [Submodule.coe_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast] using σ.monomial ((k : ℚ)⁻¹ • r.φ e i)) ample (by positivity)
  exact ⟨fun e => { c e with small := fun j => ((c e).small j).of_le ample.nef (mul_le_of_le_one_right (by simp) (by norm_num)) }, fun i => by rw [smul_smul]; exact (c false).small i⟩

namespace FlatGeometry
variable (x : FlatGeometry ι X₀ turn mid ρ φ guides) (pick : Pick w) {H₀ : (convex P₀).Convex} {H : (convex P).Convex} (L : Line.Levels x.R.along.lines H₀ H) (U : Line.Widths ι d₀ d)

set_option maxHeartbeats 800000 in
theorem chart {f} {π : Wild.Base.Pencils x.S.upon.base} {Z : Boxes.Cross (Wild.Base.surface x.S.upon.base ⊤) f} (h : π.Holds Z) (c) : ∃ (d : ℕ) (s : _ˣ), ∀ y ∈ x.R.enlargedDegrees.sec c, s.1 * y ∈ Z.degrees.sec d :=
  let ⟨⟨a, u⟩, b, v⟩ := And.intro π.poles h.chart
  x.S.localise π Z ⟨a * b, by rw [Wild.Base.Pencils.deg, one_smul, one_smul, mul_smul]; exact u.trans (nsmul_le_nsmul_right v a)⟩ c

theorem legs (π : Wild.Base.Pencils x.S.upon.base) (c) : ∃ (d : ℕ) (s : _ˣ), ∀ y ∈ x.R.enlargedDegrees.sec c, s.1 * y ∈ π.degrees.sec d := by
  obtain ⟨D, mem, sec⟩ := x.S.upon.receives c
  obtain ⟨-, n, σ, k⟩ := (AddSubmonoid.closure_le (S := π.cleared)).2 (by rintro _ ⟨u, ⟨x, h⟩, rfl⟩; exact ⟨Fibres.Finer.convex_pos h.1, π.clears h⟩) mem
  exact (π.exists_le n n).imp fun _ le => ⟨σ, Set.forall_mem_image.2 fun y i => Wild.Base.sec_mono (Y := x.S.upon.base) ((zero_add _).trans_le le)
    (k Wild.Base.convex_zero (Wild.Base.sec_mono (zero_add _).ge (sec y i)))⟩

abbrev Classes := ∀ e, Lift.PointClass X.self.all (x.r.wide e) L.h (x.S.blank.ord <| x.r.φ e ·) (fun i k => x.S.blank.x ((k : ℚ)⁻¹ • x.r.φ e i)) (x.r.s e) (U.N : ℝ)⁻¹

set_option maxHeartbeats 1600000 in
def Sets (c : x.Classes L U) (a tilt : ℝ) : Prop := ∀ [Algebra ℚ (Wild.Base.Fn x.S.upon.base)] {β : Type} [Fintype β] [DecidableEq β] {list : Option β → Subquotient₃.Terms X₀ X} {t : ℚ}
  (pos : 0 < t) {V γ dim} (σ : Subquotient₃.Script list x.R.lowering U.N ((t : ℝ) • L.fits.mid L.h) V) {Λ : Degrees (Wild.Base.ConstantUltraPower x.S.upon.base) (Wild.Base.Fn x.S.upon.base)}
  (k : ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ y ∈ x.R.enlargedDegrees.sec c, s.1 * y ∈ Λ.sec d), letI F := σ.frame x.R.le_enlargedDegrees (x.R.largeFlow pos) k
    ∀ ray : Line.Ray U.N (Line.centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) F, (∀ j : ℤ, |j| ≤ U.N → (ray.row j).1 = j + U.N) → F.act (ray.row 1) (ray.row 1) 1 ≠ 0 → σ.IsTrue γ →
      ∀ st : End.Stairs x.T (torusOf x.A) x.S.upon.base dim, st.foot = x.foot → End.Setting (Y := x.S.upon.base) (f := x.R.along.toProduct) (π := x.R.along.toLined) (L := L) (U := U)
        (σ := x.S.scripted pos σ k) (r := x.r) (lineTestList := ρ.lineTestList pick) c ray x.node st ((torusOf x.A).map x.S.upon.toHom) γ (exp s)⁻¹.toNNReal a tilt

end FlatGeometry

set_option maxHeartbeats 2400000 in
theorem exists_sets {pick : Pick w} {V a} (a0 : 0 ≤ a) (cheap : ρ.HasLocalTestBound (goodPrime C.classes) pick V ∅ a ((16 : ℝ) • ·)) :
    ∃ guides, ∀ x : FlatGeometry ι X₀ turn mid ρ φ guides, ∀ᶠ H in polars P, ∀ {H₀} (L : Line.Levels x.R.along.lines H₀ H) (U : Line.Widths ι d₀ d), U.IsWide → L.kill = ∅ →
      IsConvex ((16 : ℝ) • L.h.1 - H.1) → IsConvex (H.1 - V) → IsConvex (L.h.1 - ρ.b.U) → ∃ c, ∀ᶠ tilt in 𝓝 0, x.Sets pick L U c (exp s ^ (ρ.lineTestList pick).length * a) tilt := by
  obtain ⟨guides, cheap⟩ := Eventually.exists cheap
  refine ⟨guides, fun x => ?_⟩
  obtain ⟨z, concavity, on, point⟩ : ∃ z concavity on, Boxes.reference (goodPrime C.classes) w.factors.family.dets ρ.eq.1 = .finite z concavity on := ⟨_, _, _, rfl⟩
  filter_upwards [cheap z concavity on, x.r.eventually_fine (ρ.areFat pick) x.S.blank.unit (exp s)⁻¹.toNNReal,
    polars_mem (Tests.Space.mem_div (Y := convex P) (x.R.along.hom.isPull.convex X₀.isConvex_first))] with H cheap fine first H₀ L U wide none polar large above
  have lines y (m : y ∈ ρ.lineTestList pick) := (ρ.mem_lineTestList x.serves pick).1 (List.mem_map_of_mem m)
  have broad := L.isBroad (exp_pos s) lines above ρ.above.1
  have N0 : 0 < U.N := by have := U.far; omega
  obtain ⟨c, halved⟩ : ∃ c : x.Classes L U, ∀ i, Transport.Dom (X.self.all.rich H) ((U.N : ℝ)⁻¹ • (2⁻¹ : ℝ) • L.h) ((c false).frac i).1.u.g :=
    exists_classes x.S.blank fine L.ample N0
  have more (n) : IsConvex ((L.pol n).1 - L.h.1) := isConvex_congr (Divisors.smul_mem (pow_nonneg zero_le_four n) L.fits.convex_ends) (add_sub_cancel_left ..).symm
  have up (n) : L.pol n - (c false).D.h ∈ (X.self.all.rich H).nef := by rw [(c false).eq]; exact more n
  replace cheap := cheap large (fun V => point ▸ fine.works false _ V) (E := fun n => (c false).D.raise (L.pol n) (up n)) (𝒦 := ∅)
    (fun n => ⟨isConvex_congr (isConvex_add₂ (Boxes.isConvex_smul (more n) 16) polar) (by module), fun y m =>
      isConvex_congr (isConvex_add₂ ((broad n).long y m) (Divisors.sup_mem (Divisors.unit_mem y.unit) IsConvex.zero)) (by rw [Real.coe_toNNReal _ (by positivity)]; module)⟩)
    fun n V Q has => ⟨(((c false).cuts.raise (up n)).has.1 has).mono fun p _ => by
      rw [x.wide, ← Wild.inf_legs (G := goodPrime C.classes)]; exact min_le_min (le_max_left ..) (le_max_left ..), fun _ _ => False.elim⟩
  have scale := Line.PrimeToPointPath.eventually_scale (L := L) (lineTestList := ρ.lineTestList pick) (y := .finite z concavity on) (D := fun n => (c false).D.raise (L.pol n) (up n)) (fun _ => rfl)
    (Real.toNNReal_pos.2 (inv_pos.2 (exp_pos s))) (mul_nonneg (pow_nonneg (exp_pos s).le _) a0) cheap
  rw [← point] at scale
  have big : 0 < X₀.vol (L.fits.mid L.h) := by
    obtain ⟨k, le⟩ := L.large ⟨_, first⟩
    have cv : IsConvex (L.fits.mid L.h).1 := x.R.along.lines.convex_zero (show IsConvex L.h.1 from L.ample.nef)
    refine pos_of_mul_pos_right (X₀.vol_first.trans_le ((Free.vol_mono (X := X₀) X₀.isConvex_first (Divisors.smul_mem (abs_nonneg k) cv) fun p => ?_).trans_eq (X₀.vol_smul cv (abs_nonneg k))))
      (by positivity)
    exact (congrArg X₀.first (x.R.along.lines.fst_zero p)).ge.trans ((le _).trans (mul_le_mul_of_nonneg_right (le_abs_self k) (L.nonneg _)))
  refine ⟨c, scale.mono fun tilt scale => ?_⟩
  intro _ β _ _ list t pos V γ dim σ Λ k ray row ne real st foot
  have leads : Leads x.node st.foot := foot ▸ x.leads
  have chart (n) := x.chart (leads.holds 0 (st.allows n).le (st.allows n).pos)
  refine ⟨wide, ⟨fine, x.S.blank_orders, L.eventually_bound_of_no_annihilator U.z none, broad, ⟨_, L.top_le (exp_pos s) lines⟩, ne, fun j =>
      ⟨(σ.frame x.R.le_enlargedDegrees (x.R.largeFlow pos) (x.legs _)).isRing.tame, (σ.frame x.R.le_enlargedDegrees (x.R.largeFlow pos) (x.chart (leads.last j))).isRing.tame⟩⟩, scale, leads, halved,
    ⟨fun _ => rfl, fun φ mem => x.R.frame_scalar_of_fixed pos σ k (x.S.upon.small φ mem) (((torusOf x.A).map x.S.upon.toHom).fixed φ), row, big⟩, fun _ => rfl, real, chart, fun n => ?_⟩
  have keeps := Wide.keepRows (π := x.R.along.toLined) (s := σ) (u := x.R.le_enlargedDegrees) (fl := x.R.largeFlow pos) (u' := chart n) (fits := L.fits) (h := L.pol n) (L.mid_pol _)
    { ray.cast (L.mid_pol n).symm with } real (U.z.period n) (x.S.blank.value _) U.le.1 x.S.blank.value_mem
  exact ⟨_, ⟨keeps.1, keeps.2, keeps.3, keeps.4⟩, rfl, fun _ => rfl⟩

end FormsAsCovers.Summit.Far.Steady
