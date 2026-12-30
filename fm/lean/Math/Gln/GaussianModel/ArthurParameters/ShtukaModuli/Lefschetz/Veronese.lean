import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

noncomputable section
namespace ArthurParameters.Carrier.Flags
open Filter Function RamanujanBound Variety
variable {k : Type} [Field k] {X Y : Variety k}

structure IsVeronese (f : Map X Y) (h : Y.G) : Prop where
  injective : Injective f.ring
  onto {g a} : a ∈ X.deg (f.deg g) → ∃ b ∈ Y.deg g, f.ring b = a
  ample : X.Ample (f.deg h)

theorem exists_veronese [X.Projective] [X.Integral] [IsDomain X.A] {H : X.G} (ample : X.Ample H) (dim : X.dim ≠ 0) :
    ∃ (Y : Variety k) (f : Map X Y) (w : Y.G ≃+ ℤ), Y.Projective ∧ f.Linear ∧ Y.Polarises (w.symm 1) ∧ f.deg (w.symm 1) = H ∧ IsVeronese f (w.symm 1) := by
  have ne : H ≠ 0 := fun e => (X.generic.exists_zero 1 (by simpa [e] using ample) (by simpa)).elim fun y h => y.ideal.one_notMem h.2.1
  have pol := ample.polarises (by simp [← generic_ideal, generic_eq_bot])
  obtain ⟨Y, f, w, l, _, rfl, bij⟩ : ∃ (Y : Variety k) (f : Map X Y) (w : Y.G ≃+ ℤ), f.Linear ∧ Algebra.FiniteType k Y.A ∧ f.deg (w.symm 1) = H ∧
      ∀ g, Set.BijOn f.ring (Y.deg g) (X.deg (f.deg g)) :=
    ⟨_, X.toRestrict (zmultiplesHom _ H), .refl ℤ, inferInstance, inferInstance, one_zsmul H, X.bijOn_toRestrict _⟩
  have deg (g) : f.deg g = w g • f.deg (w.symm 1) := by rw [← map_zsmul, ← map_zsmul]; simp
  have inj : Injective f.ring := (injective_iff_map_eq_zero _).2 fun a z => Y.O.mem_of_proj_mem (S := ⊥) fun g =>
    (bij g).2.1 (Y.O.proj_mem g a) (zero_mem _) <| by
      rw [← Y.O.proj_comm X.O f.ring (e := f.deg) (fun a b e => w.injective (smul_left_injective ℤ ne (by simpa only [← deg]))) fun _ _ => f.map_mem]
      simp [z]
  have := Algebra.FiniteType.isNoetherianRing k Y.A
  let J := Y.core (X.irr.comap f.ring)
  have rad {n : ℕ} {a} (pos : 0 < n) (m : a ∈ Y.deg (n • w.symm 1)) : a ∈ J.radical :=
    (pol.irrelevant pos (map_nsmul f.deg .. ▸ f.map_mem m)).imp fun j z => (mem_core (Y.pow_mem m j)).2 (by simpa)
  have le : X.irr ≤ (J.map f.ring).radical := zeros_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun x z => by
    obtain ⟨n, pos, gen⟩ := ((eventually_gt_atTop 0).and ample.generated).exists
    obtain ⟨a, m, ha⟩ := gen x
    obtain ⟨a, m', rfl⟩ := (bij (n • w.symm 1)).2.2 (by simpa using m)
    exact ha ((x.isPrime.comap f.ring).radical_le_iff.2 (Ideal.map_le_iff_le_comap.1 z) (rad pos m'))
  have pol : (Y.withIrr J J.fg_of_isNoetherianRing).Polarises (w.symm 1) := by
    refine ⟨fun y (g : Y.G) => (ample.eventually_generated (f.deg g)).mono fun n gen => ?_, rad⟩
    obtain ⟨s, irr, hs⟩ := y.exists_form
    obtain ⟨r, v, m, le⟩ := gen.exists_forms
    obtain ⟨j, z⟩ := le (core_le (X := Y) irr)
    choose u hu e using fun i => (bij (g + n • w.symm 1)).2.2 (show v i ∈ _ by simpa using m i)
    by_contra cone
    obtain ⟨a, ha, e⟩ := X.O.mem_span_deg m (X.pow_mem (f.map_mem s.mem) j) z
      (V := (Submodule.restrictScalars k (R := Y.A) y.ideal).map f.alg.toLinearMap) fun i a ha => by
        obtain ⟨a, -, rfl⟩ := (bij (j • (show Y.G from s.deg) - (g + n • w.symm 1))).2.2 (by simpa using ha)
        exact ⟨a * u i, y.ideal.mul_mem_left a (by_contra fun h => cone ⟨_, hu i, h⟩), e i ▸ map_mul f.ring ..⟩
    exact hs (y.isPrime.mem_of_pow_mem j (Set.mem_of_eq_of_mem (inj (e.trans (map_pow f.ring ..).symm)).symm ha))
  refine ⟨_, f.toWithIrr J _ le, w, ⟨inferInstance, ‹Algebra.FiniteType k Y.A›, ?_, AddGroup.fg_of_surjective (f := w.symm.toAddMonoidHom) w.symm.surjective, _, pol⟩,
    inferInstance, pol, rfl, inj, fun h => (bij _).2.2 h, ample⟩
  exact Submodule.fg_of_fg_map_injective (N := Y.deg 0) f.alg.toLinearMap inj ((X.fg_deg _).of_le (Submodule.map_le_iff_le_comap.2 (bij 0).1))

namespace IsVeronese
variable {f : Map X Y} {h : Y.G} (V : IsVeronese f h) {x y : X.Point}
include V

theorem exists_mul (x : X.Point) (s : X.Form) : ∃ (u : X.Form) (t : Y.Form), u.val ∉ x.ideal ∧ f.form t = u * s := by
  obtain ⟨n, u, m, hu⟩ := (V.ample x (-s.deg)).exists
  obtain ⟨t, ht, e⟩ := V.onto (g := n • h) (X.mul_mem m s.mem (by simp))
  exact ⟨⟨_, u, m⟩, ⟨_, t, ht⟩, hu, Form.ext (by simp) e⟩

omit V in
theorem mem_pt {s u : X.Form} {t : Y.Form} (e : f.form t = u * s) : t.val ∈ (f.pt x).ideal ↔ u.val ∈ x.ideal ∨ s.val ∈ x.ideal := by
  rw [f.mem_pt t.mem, ← f.form_val, e]; exact x.isPrime.mul_mem_iff_mem_or_mem

theorem le_iff : f.pt x ≤ f.pt y ↔ x ≤ y := ⟨fun l => le_of_forms fun s m =>
  let ⟨_, _, hu, e⟩ := V.exists_mul y s; ((mem_pt e).1 (l ((mem_pt e).2 (.inr m)))).resolve_left hu, f.pt_mono⟩

variable [f.Linear]

theorem mem_of_map {J : Ideal Y.A} [Y.Homog J] {g a} (ha : a ∈ Y.deg g) (m : f.ring a ∈ J.map f.ring) : a ∈ J := by
  obtain ⟨b, m, e⟩ := X.O.mem_span_deg (fun s : {s : Y.Form // s.val ∈ J} => f.map_mem s.1.mem) (f.map_mem ha)
    ((Ideal.map_le_iff_le_comap (K := Ideal.span (.range fun s : {s : Y.Form // s.val ∈ J} => f.ring s.1.val))).2
      (le_of_forms fun s m => Ideal.subset_span ⟨⟨s, m⟩, rfl⟩) m) (V := (J.restrictScalars k).map f.alg.toLinearMap) fun s b m => by
      obtain ⟨b, -, rfl⟩ := V.onto (map_sub f.deg .. ▸ m)
      exact ⟨_, J.mul_mem_left b s.2, map_mul f.ring ..⟩
  exact V.injective e ▸ m

variable [X.Projective] [Y.Projective]

theorem smooth (hx : Algebra.IsSmoothAt k x.ideal) : Algebra.IsSmoothAt k (f.pt x).ideal := by
  obtain ⟨s, -, hs, l⟩ := exists_chart ((Algebra.isOpen_smoothLocus (R := k) (A := X.A)).preimage continuous_toSpec) (x := x) hx
  obtain ⟨⟨a, ha, ca⟩, b, hb, cb⟩ := And.intro x.exists_chart (f.pt x).exists_chart
  obtain ⟨u, t, hu, e⟩ := V.exists_mul x (a * s)
  have eq : f.form (b * t) = a * (s * (f.form b * u)) := (Form.ext (map_add ..) (map_mul ..) : _ = f.form b * f.form t).trans (by rw [e]; ac_rfl)
  have : Algebra.Smooth k (f.form (b * t)).Chart := eq ▸ (ca.mul _).smooth_iff.2 fun y n =>
    l fun m => n (y.ideal.mul_mem_left _ (y.ideal.mul_mem_right _ m))
  refine (cb.mul t).smooth_iff.1 (.of_equiv (AlgEquiv.ofBijective (f.chartAlg (b * t) (t := f.form (b * t)) ⟨1, by simp⟩) ?_).symm) _
    ((f.pt x).isPrime.mul_notMem hb (by simp [mem_pt e, hu, x.isPrime.mul_notMem ha hs]))
  change Bijective (f.onChart (b * t))
  generalize b * t = t
  refine ⟨(injective_iff_map_eq_zero _).2 fun z e => ?_, fun z => ?_⟩
  · obtain ⟨n, a, m, rfl⟩ := t.exists_frac z
    rw [f.onChart_frac t m, Form.frac_eq_zero _ (by simpa using f.map_mem m)] at e
    exact (t.frac_eq_zero m).2 (e.imp fun _ e => V.injective (by simpa using e))
  · obtain ⟨n, a, m, rfl⟩ := (f.form t).exists_frac z
    obtain ⟨a, m', rfl⟩ := V.onto (g := n • t.deg) (by simpa using m)
    exact ⟨_, f.onChart_frac t m'⟩

variable [X.Integral] [IsDomain X.A]

theorem surjective : Surjective f.pt := f.surjective_of_le fun y => ⟨X.generic, le_of_forms fun s m => by
  rw [f.mem_pt s.mem, generic_eq_bot, Ideal.mem_bot, map_eq_zero_iff _ V.injective] at m; simp [m]⟩

def points : X.Point ≃o Y.Point := .ofSurjective (.ofMapLEIff f.pt fun _ _ => V.le_iff) V.surjective

theorem dim_pt (x : X.Point) : (f.pt x).dim = x.dim := congrArg ENat.toNat (Order.coheight_orderIso V.points x)

theorem dim_eq : Y.dim = X.dim := (V.surjective.iSup_congr _ V.dim_pt).symm

theorem weakLefschetz_of_map {J : Ideal Y.A} [Y.Homog J] (lef : X.WeakLefschetz₃ (J.map f.ring)) : Y.WeakLefschetz₃ J := by
  refine ⟨lef.nonempty.elim fun x z => ⟨_, f.le_pt.2 z⟩, fun g => V.surjective.forall.2 fun x z => ?_⟩
  obtain ⟨s, hs, alg⟩ := lef.out (f.deg g) x (f.le_pt.1 z)
  obtain ⟨u, t, hu, e⟩ := V.exists_mul x s
  refine ⟨t, by simp [mem_pt e, hu, hs], fun F hF => ?_⟩
  let pull := f.formal (I := J) (J := J.map f.ring) f.ring.toSemilinearMap subset_rfl
  have mem : pull F ∈ _ := f.formal_mem subset_rfl (M := Y.O) (N := X.O) _ (fun _ _ => f.map_mem) hF
  obtain ⟨a, m, e⟩ := Mod.exists_numerator mem (f.map_mem t.mem) <| (alg _ mem).elim fun a z =>
    ⟨u.val • a, by rw [← f.form_val, e, map_smul, ← z]; exact mul_smul ..⟩
  obtain ⟨a, ha, rfl⟩ := V.onto (map_add f.deg .. ▸ m)
  have zero : pull (t.val • F - Y.toFormal _ J a) = 0 := by rw [map_sub, map_smulₛₗ, e, f.formal_toFormal]; exact sub_self _
  refine ⟨a, sub_eq_zero.1 (formal_eq_zero_of_near fun n => V.surjective.forall.2 fun x _ => ?_)⟩
  obtain ⟨j, l, app⟩ := ((eventually_ge_atTop n).and (f.formal_approx f.ring.toSemilinearMap subset_rfl (t.val • F - Y.toFormal _ J a) n)).exists
  obtain ⟨s, hs, b, hb, c⟩ := Mod.exists_approx (sub_mem (Mod.smul_mem_formalDeg t.mem hF) (Mod.toFormal_mem (M := Y.O) ha)) j (f.pt x)
  obtain ⟨v, hv, z⟩ := (app _ _ c).near (congrArg (·.1 n) zero) x
  obtain ⟨u, r, hu, e⟩ := V.exists_mul x v
  refine ⟨s, hs, b, ⟨r, by simp [mem_pt e, hu, hv], (Ideal.mul_top _).ge (V.mem_of_map (Y.mul_mem r.mem hb rfl) ?_)⟩, c.mono l⟩
  rw [smul_eq_mul, map_mul, ← f.form_val, e, Ideal.map_pow, Form.val_mul, mul_assoc]
  exact Ideal.mul_mem_left _ _ ((Ideal.mul_top _).le z)

end IsVeronese
end ArthurParameters.Carrier.Flags
