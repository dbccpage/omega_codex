import Gln.GaussianModel.Cohomology.Classes.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

namespace GaussianCohomology.Direct
open RamanujanBound Variety Rep Function Filter CategoryTheory

variable {k : Type} [Field k] {X Y : Variety k} {R : Type} [Ring R] [Algebra k R] (f : Map Y X) {E F G : Y.Rep R} {M N : Y.Mod} {g h : X.G}

theorem koszulExact {σ : Type} [LinearOrder σ] {s : σ → X.Form} {p : ℕ} (e : N.KoszulExact (fun j => f.form (s j)) p (f.deg g)) :
    (f.push N).KoszulExact s p g := by
  have comm (c : Finset σ → f.push N) : Koszul.d (fun j => (f.form (s j)).val) (f.fromPush N ∘ c) = f.fromPush N ∘ Koszul.d (fun j => (s j).val) c := by
    ext T; simp [Koszul.d_apply]
  have deg (T : Finset σ) : f.deg (g + ∑ j ∈ T, (s j).deg) = f.deg g + ∑ j ∈ T, (f.form (s j)).deg := by simp
  intro c hc z
  have hc' : N.Cochain (fun j => f.form (s j)) p (f.deg g) (f.fromPush N ∘ c) :=
    ⟨fun T => N.mem_of_eq (f.fromPush_mem (hc.mem T)) (deg T), fun T n => by simp [hc.zero T n]⟩
  obtain ⟨b, e⟩ := e _ hc' (by rw [comm, z]; ext; simp)
  refine ⟨fun T => f.toPush N (g + ∑ j ∈ T, (s j).deg) ⟨_, N.proj_mem _ (b T)⟩, funext fun T => ?_⟩
  have sum {j} (m : j ∈ T) : (s j).deg + (g + ∑ j ∈ T.erase j, (s j).deg) = g + ∑ j ∈ T, (s j).deg := by
    rw [← Finset.add_sum_erase T _ m, add_left_comm]
  refine f.push_eq (sum_mem fun j m => zsmul_mem ((f.push N).smul_mem' (s j).mem (f.toPush_mem N _) (sum m)) _) (hc.mem T) ?_
  rw [← N.proj_of_mem (f.fromPush_mem (hc.mem T)), ← show _ = f.fromPush N (c T) from congrFun e T, Koszul.d_apply, Koszul.d_apply,
    map_sum (f.fromPush N), map_sum (N.proj _)]
  refine Finset.sum_congr rfl fun j m => ?_
  rw [map_zsmul, map_zsmul, ← sum m, f.deg.map_add (s j).deg, map_smulₛₗ, f.fromPush_toPush]
  exact congrArg _ (N.proj_add_smul (f.map_mem (s j).mem) ..).symm

theorem regular (hh : X.Polarises h) (hg : X.Generated h) (r : N.Regular (f.deg h) (f.deg g)) : (f.push N).Regular h g := by
  obtain ⟨w, S, rfl⟩ := hg.exists_fin
  refine (Mod.regular_iff S hh).2 fun n p => koszulExact f (Mod.koszulExact_of_good ?_ fun T _ => by simpa [add_smul, add_assoc] using r (n + T.card))
  refine f.irr_le.trans (Ideal.radical_le_radical_iff.2 ((Ideal.map_mono S.irr_le).trans ((Ideal.map_radical_le _).trans ?_)))
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem disjoint (l : X.irr.map f.ring ≤ Y.irr.radical) (z : Y.Null N) : Disjoint .univ (X.supp (f.push N)) :=
  Set.disjoint_left.2 fun x _ => f.notMem_supp_push fun _ m _ => by
    obtain ⟨s, mem, n⟩ := exists_form x.relevant
    obtain ⟨i, mem⟩ := l (Ideal.mem_map_of_mem _ mem)
    obtain ⟨j, e⟩ := z m _ mem
    exact ⟨s ^ (i * j), mt (x.isPrime.mem_of_pow_mem _) n, by simpa [pow_mul] using e⟩

theorem isoOn (l : X.irr.map f.ring ≤ Y.irr.radical) (u : M ⟶ N) (i : Y.IsoOn .univ u.hom) : X.IsoOn .univ (f.pushMap u).hom :=
  .mk ((ExactOn.of_exact (f.pushMap_exact (u := M.incl u.hom.ker) (v := u) (LinearMap.exact_subtype_ker_map _))).inj
      (disjoint (N := Mod.ker u) f l ((Mod.isoOn_univ u).1 i).1))
    ((ExactOn.of_exact (f.pushMap_exact (u := u) (v := N.toQuot u.hom.range) (LinearMap.exact_map_mkQ_range _))).surj
      (disjoint (N := Mod.coker u) f l ((Mod.isoOn_univ u).1 i).2))

variable [f.Linear]

theorem regularFrom (hh : X.Polarises h) (hg : X.Generated h) (r : E.RegularFrom (f.deg h) (f.deg g)) :
    ((E.H 0).push f).Regular h g ∧ ((E.H 0).push f).RegularFrom h g := by
  have reg := regular (N := (E.H 0).toMod) f hh hg fun n => (r n).good
  refine ⟨reg, fun n => ?_⟩
  have := (((r n).cast (h := f.deg (g + n • h)) (by simp)).space 0).congr ((E.H 0).pushPart f _).symm
  exact .of_good (reg n) this.1 this.2

theorem like (e : E.Like F) : ((E.H 0).push f).Like ((F.H 0).push f) := by
  suffices ∀ {E F : Y.Rep R}, (E ≅ F) → (E.push f).Like (F.push f) from this e.some
  exact fun e => like_of_bijective (Rep.pushMap e.hom f) ⟨f.pushMap_injective (bijective_iso e).1, f.pushMap_surjective (bijective_iso e).2⟩

theorem like_push (D : X.Rep R) (E : Y.Rep R) (u : D →ₛₗ[f.ring] E) (comm : ∀ r m, u (D.act r m) = E.act r (u m))
    (b : ∀ g, Set.BijOn u (D.deg g) (E.deg (f.deg g))) : D.Like (E.push f) :=
  like_of_mod (F := E.push f) (f.isoPushOf E.toMod D.toMod u b) fun r => f.push_ext fun m =>
    (f.fromPush_isoPushOf _ _ u b _).trans ((comm r m).trans ((E.fromPush_act f r _).trans (congrArg _ (f.fromPush_isoPushOf _ _ u b m))).symm)

theorem like_ray (u : E ⟶ F) (hh : X.Ample h) (b : ∀ n : ℕ, Bijective (u.part (f.deg (g + n • h)))) : (E.push f).Like (F.push f) := by
  refine like_of_ray (g := g) (Rep.pushMap u f) hh fun n => (Bijective.of_comp_iff' (F.pushPart f _).bijective _).1 ?_
  convert (b n).comp (E.pushPart f _).bijective using 1
  exact funext fun m => Rep.Part.ext (f.fromPush_pushMap u.mod m.1)

theorem short_of (u : E ⟶ F) (v : F ⟶ G) (i : Injective u.hom) (e : Exact u.hom v.hom) (hh : X.Ample h)
    (s : ∀ n : ℕ, Surjective (v.part (f.deg (g + n • h)))) : (E.push f).Short (F.push f) (G.push f) :=
  .of_on (Rep.pushMap u f) (Rep.pushMap v f) (.of_injective (f.pushMap_injective i)) (.of_exact (f.pushMap_exact e)) <| .of_null <|
    null_coker_of_ray (g := g) (Rep.pushMap v f) hh fun n m => mem_range_part.2 (f.exists_pushMap v.mod m.2 (mem_range_part.1 (s n (G.pushPart f _ m))))

theorem short (s : E.Short F G) (hh : X.Ample h) (r : E.RegularFrom (f.deg h) (f.deg g)) :
    ((E.H 0).push f).Short ((F.H 0).push f) ((G.H 0).push f) := by
  obtain ⟨E', F', G', u, v, s, a, b, c⟩ := s
  have t := ShortExact.of_exact (X := Y) s.inj s.exact s.surj
  exact (short_of (g := g) f (Rep.mapH u 0) (Rep.mapH v 0) t.injective (t.exact₂ 0) hh fun n x => ((Rep.long t _).bδ 0 x).1
    ((degreeCohomology_eq_bot_iff.1 (((a.fine (r n)).cast (h := f.deg (g + n • h)) (by simp)).higher 0)).elim ..)).congr (like f a.symm) (like f b.symm) (like f c.symm)

variable [X.Projective] [Y.Projective] [RegularRing R]

theorem eventually_bot (l : X.irr.map f.ring ≤ Y.irr.radical) (c : Y.Coherent N) : ∀ᶠ n : ℕ in atTop, ∀ i, N.cohomologyDegreePart (i + 1) (f.deg (0 + n • X.pol)) = ⊥ := by
  filter_upwards [eventually_all.2 fun i : Fin Y.width => c.eventually_good_push f X.polarises_pol X.generated_pol (i + 1) 0] with n good i
  obtain lt | le := lt_or_ge i Y.width
  · have null : X.Null (f.push (N.H (i + 1))) := fun m => null_submodule.1 ((Mod.injOn_univ (0 : f.push (N.H (i + 1)) ⟶ X.O)).1
      ((ExactOn.of_exact (f := .id) (by simp [Exact])).inj (disjoint (N := N.H (i + 1)) f l (Y.null_H N i)))) (show _ = 0 from rfl)
    exact (Map.eq_bot_of_bijOn (f.bijOn_fromPush (N.H (i + 1)) _)).2 ((Mod.good_of_null null).1 (good ⟨i, lt⟩))
  · exact N.degreeCohomology_eq_bot_of_width_le (by omega) _

theorem exists_regularFrom (l : X.irr.map f.ring ≤ Y.irr.radical) (s : E.IsSheaf) : ∃ g, E.RegularFrom (f.deg X.pol) (f.deg g) := by
  obtain ⟨m, r⟩ := (s.eventually Y.ample_pol 0).exists
  obtain ⟨d, res⟩ := exists_syzygies Y.coordinates Y.ample_pol (0 + m • Y.pol)
  obtain ⟨K, rfl, t, -⟩ := res R E r
  obtain ⟨n, z⟩ := eventually_atTop.1 (eventually_all.2 fun j : Fin Y.width => eventually_bot (N := Y.O.twist (-d j)) f l .of_finite)
  refine ⟨n • X.pol, fun p => s.fine (degreeCohomology_eq_bot_of_resolution t fun j hj i => degreeCohomology_freeOn_eq_bot _ ?_)⟩
  have := z (n + p) (by omega) ⟨j, hj⟩ i
  rwa [Mod.cohomologyDegreePart_twist, zero_add, add_smul, map_add, map_nsmul f.deg p] at this

theorem eventually_cone {a b : Y.G} (s : E.IsSheaf) (ha : Y.Generated a) (hb : Y.Generated b) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (E.twist (n • Y.pol)).RegularFrom a (m • b) := by
  obtain ⟨w, S, rfl⟩ := ha.exists_fin
  filter_upwards [eventually_all.2 fun j : Fin w => s.eventually_ray Y.ample_pol (.inl hb) (j.1 • S.deg)] with n r m
  exact regularFrom_twist.2 fun p => s.fine (Mod.H_eq_bot_of_box (M := E.toMod) S
    (fun j l => ((r ⟨j, by simpa using l⟩ m).cast (h := m • b + n • Y.pol + j • S.deg) (by module)).higher) p)

end GaussianCohomology.Direct
