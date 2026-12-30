import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.MixedModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.ApproximateRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Product (piece partDeg partDeg_eq coe_partDeg back piece_deg piece_set)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η ε : ℝ} {θ : ι → ℚ}

open Summit.Model.Over GaussianFoundations.Laurent QuaternionForms in
theorem wide_mem {pull} (g : X.Hom X' pull) {A s} (m : s ∈ (g.under Y).wideSec A) : s ∈ Y.wideSec (pull A) := by
  obtain rfl | ⟨D, cv, le, a, rfl, t⟩ := m
  · exact zero_mem _
  have c := g.isPull.convex cv; have first := g.isPull.convex X.isConvex_first
  have mem {D s V} (m : s ∈ (g.under Y).all.sec D) (v : V ∈ Y.nearby (g.isPull.linear D)) : Y.fn s ∈ V := by
    have e : (g.same Y).ring s = s := by
      obtain ⟨s, rfl⟩ := (GaussianFoundations.Laurent.UltraPower.mk_surjective Grand.Variety.late).comp_left s; exact funext fun _ => GaussianFoundations.Laurent.UltraPower.map_mk ..
    exact mem_pure.1 (nearby_sec (Y := Y) (s := fun _ : Unit => s) (l := pure ()) (.of_forall fun _ => e ▸ (g.same Y).mem_sec m) v)
  refine .inr ⟨_, c, g.isPull.monotone le, a, rfl, nearby_of_fractions c fun U u V v ε p => ?_⟩
  obtain ⟨δ, u, v, z, l⟩ := ((eventually_mem_nearby convex_zero first u).and ((eventually_mem_nearby c first v).and (Ioc_mem_nhdsGT (half_pos p)))).exists
  filter_upwards [t ((hasBasis_nearby D).mem_of_mem z)] with q ⟨τ, x, β, y, unit, small⟩
  obtain ⟨r, e⟩ : ∃ r, Y.fn τ * r * Y.fn τ = Y.fn τ := let ⟨r, e, _⟩ := Mx.regular (.of fun _ _ : Unit => Y.fn τ)
    ⟨r () (), by simpa [Matrix.mul_apply] using congrFun₂ e () ()⟩
  have k : ‖Y.fn τ * r - 1‖ ≤ δ := (le_sub_iff_add_le.2 (by simpa [sub_mul, e] using frobenius (Y.fn τ * r - 1) 1 (Y.fn τ))).trans (sub_le_comm.1 unit)
  refine ⟨_, mem x (by rwa [map_smul, ← zero_add (_ • _)]), _, mem y (by rwa [map_add, map_smul]), r, by linarith, .inl ?_⟩
  rw [show a q - Y.fn β * r = (a q * Y.fn τ - Y.fn β) * r - a q * (Y.fn τ * r - 1) by noncomm_ring]
  grw [norm_sub_le, GaussianFoundations.Laurent.rank_mul_le_left, GaussianFoundations.Laurent.rank_mul_le_right (a q)]; linarith!

theorem Corner.exists_iso {M N : GrMod (X'.self.all.deg H') (Spaces R)} (E : Corner M) (E' : Corner N) (φ : M ⟶ N) (iso : ∀ a, IsIso (φ.app a))
    (h : ∀ a, E.e a ≫ φ.app a = φ.app a ≫ E'.e a) : ∃ ψ : E.mod ⟶ E'.mod, ∀ a, IsIso (ψ.app a) :=
  ⟨E'.lift (E.incl ≫ φ) (by simp [← h]), fun a => ⟨E'.incl.app a ≫ inv (φ.app a) ≫ E.proj a, by simp, by rw [← cancel_mono (E'.incl.app a)]; simp [h]⟩⟩

variable (fit : f.lines.Fits H H')

abbrev rowsAt (W : WideMod Y H' R) (g : Deg H') : WideMod (f.hom.under Y) H R := Map.res ⟨fit.up.toAddMonoidHom, .id _, wide_mem f.hom⟩ (W.twist g)

theorem exists_free {V : WideMod (f.hom.under Y) H R} (e : V ≅ rowsAt fit W (back fit θ)) (T x) :
    ∃ ψ : ((f.shift Y).cornerAt fit T (fun e => bif e.2 then 0 else -θ e.1) V).mod ⟶ (piece Y fit T ∅ θ x).mod W, ∀ a, IsIso (ψ.app a) := by
  let S := f.shift Y
  let q := piece Y fit T ∅ θ x
  let row a := fit.up (fit.mid a) + back fit θ
  have deg a : q.deg a = row a := by simp only [q, row, piece_deg, partDeg_eq, sum_empty, add_zero]
  have wide {a b s} (m : s ∈ (f.hom.under Y).wideSec ↑(fit.mid b - fit.mid a)) : s ∈ Y.wideSec ↑(row b - row a) := by
    rw [add_sub_add_right_eq_sub]; exact wide_mem f.hom m
  have key {a b s} (m : s ∈ (f.hom.under Y).wideSec ↑(fit.mid b - fit.mid a)) :
      V.act _ _ ((f.hom.under Y).wide.of (fit.mid b - fit.mid a) s) ≫ e.hom.app (fit.mid b) = e.hom.app (fit.mid a) ≫ by' W (row a) (row b) s := by
    rw [e.hom.comm, Map.res_act _ _ m, by', add_sub_add_right_eq_sub]; rfl
  have unit w {a b : Deg H'} (e : a = b) : S.ring (f.unit w) ∈ Y.wideSec ↑(b - a) := by rw [e, sub_self]; exact wide_mem f.hom (S.ring_unit_mem w)
  refine Corner.exists_iso _ (q.corner W) (GrMod.homMk (fun a => e.hom.app (fit.mid a) ≫ by' W (row a) (q.deg a) (S.ring (f.unit x))) fun a b _ m => ?_) (fun a => ?_) fun a => ?_
  · obtain ⟨s, n, rfl⟩ := exists_of m
    rw [GrMod.mk'_act (obj := (W.obj <| q.deg ·)) m, value_of n, Map.res_act _ _ n, Category.assoc, by_by W (unit _ (deg a).symm) (q.mem n)]
    refine ((reassoc_of% key (a := a) (b := b) (S.mem n)) _).trans (_ ≫= (by_by W (wide (S.mem n)) (unit _ (deg b).symm)).trans (congrArg _ ?_))
    exact Commute.map (Subring.mem_center_iff.1 (f.lines.central x) s).symm S.ring
  · refine IsIso.comp_isIso' inferInstance ⟨by' W _ (row a) (S.ring (f.unit (-x))), (by_by W (unit _ (deg a).symm) (unit _ (deg a))).trans ?_,
      (by_by W (unit _ (deg a)) (unit _ (deg a).symm)).trans ?_⟩ <;>
        simp only [← map_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, add_neg_cancel, AddChar.map_zero_eq_one, map_one] <;> exact by_one W
  have k E := key (a := a) (b := a) (indicator_mem (Y := f.hom.under Y) (f.steps Y) E _)
  have diag E : S.only H E = (f.hom.under Y).wide.of (fit.mid a - fit.mid a) (weights (Y := f.hom.under Y) (f.steps Y) (Set.indicator E 1)) := by
    rw [sub_self, ← compLeft_indicator_one]; rfl
  change V.act _ _ (S.only H _) ≫ _ ≫ _ = (_ ≫ _) ≫ by' W _ _ _
  rw [diag, Category.assoc, by_by W (unit _ (deg a).symm) (indicator_mem ..)]
  refine ((reassoc_of% k _) _).trans (_ ≫= (by_by W (indicator_mem (f.steps Y) ..) (unit _ (deg a).symm)).trans (congrArg _ (.trans ?_ ((f.moving Y ∅).shift ..).symm)))
  refine congrArg (fun E => _ * weights (f.steps Y) (Set.indicator E 1)) (show _ = (x + ·) ⁻¹' q.set a from ?_)
  rw [piece_set, compl_empty, cellOn_univ]
  exact Set.ext fun v => forall_congr' fun i => exists_congr fun m => by simp; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

end FormsAsCovers.Summit.Far.Line
