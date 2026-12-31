import Gln.GaussianModel.Cohomology.Variety.Cycles
import Gln.GaussianModel.Cohomology.Variety.Immersion
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Main
import Gln.GaussianModel.Ramanujan.Variety.Dimension.SerreLemma

noncomputable section
namespace RamanujanBound.Variety
open Filter CategoryTheory Excess Function

variable {k : Type} {B : Type*} [Field k] [AddCommGroup B] {X Y : Variety k} [X.Projective] [Y.Projective] {l : X.Mod → B} {E : X.Mod} {d : ℕ} {h : X.G}

theorem Ample.eventually_surjOn_span (hh : X.Ample h) (M : X.Mod) [Module.Finite X.A M] :
    ∀ᶠ n : ℕ in atTop, X.SurjOn .univ (Submodule.span X.A (M.deg (n • h) : Set M)).subtype := by
  obtain ⟨r, g, v, m, sp⟩ := M.exists_generators (S := ⊤) Module.Finite.fg_top
  filter_upwards [eventually_all.2 fun i => hh.eventually_generated (-g i)] with n H
  refine surjOn_iff.2 fun x _ w => ?_
  choose a ha z using fun i => H i x
  refine ⟨∏ i, a i, x.ideal.primeCompl.prod_mem fun i _ => z i, ⟨_, ?_⟩, rfl⟩
  refine (Submodule.span_le (p := .comap (LinearMap.lsmul X.A M (∏ i, a i)) (.span X.A _))).2 (Set.range_subset_iff.2 fun i => ?_) (sp.ge (x := w) trivial)
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, e, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (M.smul_mem' (ha i) (m i)))

theorem BundleOfRank.eventually_section [Infinite k] (b : X.BundleOfRank E d) (le : X.dim ≤ d) (hh : X.Ample h) :
    ∀ᶠ n : ℕ in atTop, ∃ v : E.twist (n • -h) ⟶ X.O, ∀ x : X.Point, x.dim ≠ 0 → ∃ m, v m ∉ x.ideal := by
  have := b.finite
  filter_upwards [hh.eventually_surjOn_span ((E.ihom X.O).prod X.O), eventually_ne_atTop 0] with n gen pos
  have c := b.dual.prod bundleOfRank_ring
  obtain ⟨⟨v, f⟩, ⟨hv, hf⟩, H⟩ := ((E.ihom X.O).prod X.O).exists_unimodular le_rfl isClosed_univ c.flat gen fun x _ =>
    (Nat.lt_succ_of_le (x.dim_le.trans le)).trans_eq (c.rank x).symm
  refine ⟨⟨v, fun m => by simpa using hv _ _ m⟩, fun x dim => ?_⟩
  obtain ⟨y, le, fy, -⟩ := x.exists_zero ⟨_, f, hf⟩ (hh.nsmul pos) dim
  obtain ⟨φ, r⟩ := H y trivial
  obtain ⟨a, z, m, e⟩ := Point.surjective_iff.1 (b.flat.isoOn_eval y trivial).2 (φ ∘ₗ LinearMap.inl X.A (E →ₗ[X.A] X.A) X.A)
  refine ⟨m, fun h => y.isPrime.mul_notMem z r ?_⟩
  rw [show (v, f) = (v, 0) + f • (0, 1) by simp, map_add, map_smul, mul_add]
  exact add_mem (Set.mem_of_eq_of_mem congr($e v).symm (le h)) (y.ideal.mul_mem_left _ (y.ideal.mul_mem_right _ fy))

theorem eq_zero_of_fwdDiff {f : ℕ → B} {r : ℕ} (h : (fwdDiff 1)^[r] f = 0) (e : ∀ᶠ n in atTop, f n = 0) (n : ℕ) : f n = 0 := by
  induction r generalizing f n with
  | zero => exact congrFun h n
  | succ r ih =>
    have z := ih h (by filter_upwards [e, (tendsto_add_atTop_nat 1).eventually e] with n a b; simp [fwdDiff, a, b])
    have (n : ℕ) : f n = f 0 := n.rec rfl fun n => (sub_eq_zero.1 (z n)).trans
    obtain ⟨m, e⟩ := e.exists
    rw [this, ← this m, e]

theorem BundleOfRank.eulerClass_eq_zero [Infinite k] (b : X.BundleOfRank E d) (le : X.dim ≤ d) (hl : IsAdditive .univ l)
    (z : ∀ V : X.Mod, V.IsCoherentSupportedIn (X.pointsOfDimLT 1) → l V = 0) : E.eulerClass l = 0 := by
  have := b.finite
  obtain ⟨h, hh⟩ := X.exists_ample
  have key := eq_zero_of_fwdDiff (r := X.dim) (f := ∑ i ∈ .range (d + 1), (-1 : ℤ) ^ i • fun n : ℕ => l ((E.wedge i).twist (n • i • -h))) ?_ ?_ 0
  · rw [hl.eulerClass_eq_sum b d.lt_succ_self, ← key, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, zero_smul, hl.twist_zero (onAll _)]
  · rw [fwdDiff_iter_finsetSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fwdDiff_iter_const_smul, hl.fwdDiff_twist z (.of_finite fun x _ => Nat.lt_one_add_iff.2 x.dim_le), smul_zero]
  filter_upwards [b.eventually_section le hh] with n ⟨v, H⟩
  have b' : X.BundleOfRank (E.twist (n • -h)) d := b
  have fin : FinOn .univ (Mod.wedgeChain v).obj := ⟨fun _ => onAll _, (eventually_gt_atTop d).mono fun _ => b'.null_wedge⟩
  refine Eq.trans ?_ (((hl.eulerClass_eq_sum b' d.lt_succ_self).symm.trans (Chain.altSum_H hl fin).symm).trans
    (altSum_eq_zero fun i => z _ ⟨((Chain.finOn_H fin).each i).coherent, fun x s => Nat.lt_one_iff.2 (by_contra fun c => ?_)⟩))
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ i • ·) (hl.of_bijective (V := (E.twist (n • -h)).wedge i) (W := (E.wedge i).twist (n • i • -h)) (onAll _)
      ⟨.id, Mod.wedge_map_mem (E := E.twist (n • -h)) ((E.wedge i).twist (n • i • -h)) .id (fun g w m => ?_) _ _⟩ bijective_id).symm
    simpa [Finset.sum_add_distrib, smul_comm n i] using Mod.ιMulti_mem (E := E) m
  · obtain ⟨m, r⟩ := H x c
    refine r (Module.annihilator_le_of_mem_support s (Module.mem_annihilator.2 (((Mod.wedgeChain v).toH_surjective i).forall.2 fun w => ?_)))
    rw [← map_smul]
    exact (Chain.toH_eq_zero _).2 ⟨_, down_up ((Mod.mem_cycles_wedge (v := v)).1 w.2) m⟩

theorem Map.altSum_tor_self (f : Map X Y) (r : Y.IsLocalCompleteIntersectionOf f.imageIdeal d) (hl : IsAdditive .univ l) :
    altSum l (f.tor (Y.O.quot f.imageIdeal)) = (f.pull (Y.O.sub f.imageIdeal)).eulerClass l := altSum_congr fun n => by
  have z : f.imageIdeal.map f.ring = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).2 core_le
  rw [← (f.like_tor_wedge (c := 0) r (fun x _ => ⟨[], ⟨by simp, .nil .., fun a m => ⟨1, x.ideal.one_notMem, by simpa [z] using m⟩⟩, rfl⟩) n).apply_eq hl (onAll _)]
  refine (hl.of_bijective (onAll _) (Mod.toQuot ..) ⟨LinearMap.ker_eq_bot.1 (by simp [z]), Submodule.mkQ_surjective _⟩).symm.trans
    (hl.of_isoOn (onAll _) _ (IsoOn.wedge (u := Mod.incl _ (f.fromIdeal f.imageIdeal).hom.ker) (.of_bijective ⟨Subtype.val_injective, fun v => ?_⟩) n))
  exact ⟨⟨v, ((f.range_fromIdeal _).trans z).le ⟨v, rfl⟩⟩, rfl⟩

variable (X) in
abbrev diagConormal : X.Mod := ((Map.id X).pair (.id X)).pull ((X.prod X).O.sub ((Map.id X).pair (.id X)).imageIdeal)

variable [X.IsSmooth]

theorem PureDim.isLocalCompleteIntersectionOf_diagonal (p : X.PureDim d) : (X.prod X).IsLocalCompleteIntersectionOf ((Map.id X).pair (.id X)).imageIdeal d := Map.isLocalCompleteIntersectionOf_imageIdeal _ (p.prod p) p

theorem PureDim.bundle_diagConormal (p : X.PureDim d) : X.BundleOfRank X.diagConormal d :=
  bundle_ideal _ p.isLocalCompleteIntersectionOf_diagonal fun _ => Map.imageIdeal_eq_zero _

end RamanujanBound.Variety
