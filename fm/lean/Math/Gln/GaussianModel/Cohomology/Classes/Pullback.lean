import Gln.GaussianModel.Cohomology.Classes.Basic
import Gln.GaussianModel.Cohomology.Classes.TorDimension
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Filter CategoryTheory

variable {k : Type} [Field k] {W X Y : Variety k} [W.Projective] [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R]
  (f : Map Y X) [f.Linear] {E F G : X.Rep R} {g h : X.G}

variable {f} in
theorem _root_.RamanujanBound.Variety.Rep.Short.torLE₁ {n : ℕ} (s : E.Short F G) (a : f.TorDimensionLE n F.toMod) (b : f.TorDimensionLE (n + 1) G.toMod) : f.TorDimensionLE n E.toMod :=
  let ⟨_, _, _, _, _, s, x, y, z⟩ := s; ((a.like y.mod).kernel (b.like z.mod) s).like x.symm.mod

variable {f} in
theorem _root_.RamanujanBound.Variety.Rep.Short.torLE₂ {n : ℕ} (s : E.Short F G) (a : f.TorDimensionLE n E.toMod) (b : f.TorDimensionLE n G.toMod) : f.TorDimensionLE n F.toMod :=
  let ⟨_, _, _, _, _, s, x, y, z⟩ := s; ((a.like x.mod).extension (b.like z.mod) s).like y.symm.mod

theorem _root_.RamanujanBound.Variety.Rep.Short.pull (s : E.Short F G) (a : f.Acyclic .univ G.toMod) : (E.pull f).Short (F.pull f) (G.pull f) := by
  obtain ⟨E', F', G', u, v, s, x, y, z⟩ := s
  exact (Short.of_on (pullMap u f) (pullMap v f) ((a.of_like z.mod (Set.mapsTo_univ ..)).injOn s) (.of_exact (f.rightExact.exact s.exact s.surj))
    (.of_surjective (f.rightExact.surj s.surj))).congr (x.symm.pull f) (y.symm.pull f) (z.symm.pull f)

theorem like_pull_freeOn (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] (g : X.G) :
    ((X.freeOn R V g).pull f).Like (Y.freeOn R V (f.deg g)) := by
  refine (like_of_mod (E := (X.freeOn R V g).pull f) (F := ((X.O.times R V).pull f).twist (f.deg g)) (f.pullTwist (X.O.copies V) g) fun _ => rfl).trans
    (Like.twist ((Line.like_pull_times X.O R V f).trans ?_) _)
  exact like_of_bijective (Mod.timesMap f.pullStructureSheafIso.hom .id) (TensorProduct.AlgebraTensorModule.congr (Mod.equiv f.pullStructureSheafIso) (.refl k V)).bijective

theorem _root_.RamanujanBound.Variety.Rep.IsFree.pull (s : E.IsFree) : (E.pull f).IsFree := by
  obtain ⟨V, _, _, _, _, a, b, g, e⟩ := s
  exact ⟨V, _, _, _, ‹_›, a, b, _, (e.pull f).trans (like_pull_freeOn f V g)⟩

theorem _root_.RamanujanBound.Variety.Rep.IsFree.acyclic (s : E.IsFree) : f.Acyclic .univ E.toMod := by
  obtain ⟨V, _, _, _, _, -, -, g, e⟩ := s
  exact (RightExact.acyclic_of_flat (V := (X.freeOn R V g).toMod) (inferInstanceAs (Module.Flat X.A (TensorProduct k X.A V)))).of_like e.symm.mod
    (Set.mapsTo_univ ..)

theorem _root_.RamanujanBound.Variety.Rep.IsSheaf.pull [RegularRing R] (s : E.IsSheaf) (a : f.Acyclic .univ E.toMod) : (E.pull f).IsSheaf := by
  obtain ⟨m, r⟩ := (s.eventually X.ample_pol 0).exists
  obtain ⟨d, res⟩ := exists_syzygies X.coordinates X.ample_pol (0 + m • X.pol)
  obtain ⟨K, rfl, t, r⟩ := res R E r
  have free (j : ℕ) : ((K j).cover (d j)).IsFree := isFree_free _ ((r j).fine.space 0) _
  have ac (j : ℕ) : f.Acyclic .univ (K j).toMod := by
    induction j with
    | zero => exact a
    | succ j ih => exact Map.torDimensionLE_zero_iff_acyclic.1 ((t j).torLE₁ (.of_acyclic ((free j).acyclic f)) (.of_acyclic ih))
  exact isSheaf_of_resolution (K := fun j => (K j).pull f) (fun j => (t j).pull f (ac j)) (fun j => ((free j).pull f).isSheaf) 0

variable [Norm R] [Neumann R]

theorem size_le_of_resolution {K L : ℕ → X.Rep R} (s : ∀ j, (K (j + 1)).Short (L j) (K j)) (l : ∀ j, (L j).IsSheaf) :
    (K 0).size ≤ X.width * (X.width * ∑ j ∈ .range X.width, (L j).size) := by
  have sh := isSheaf_of_resolution s l
  have (n) (m : n < X.width) (i t) : (K 0).dimH i (n • X.pol) ≤ (K t).dimH (i + t) (n • X.pol) + ∑ j ∈ .range t, (L j).size := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ← add_assoc i]
      linarith [((s t).dimH (sh _) (sh _) (i + t) (n • X.pol)).2.2.2, (L t).dimH_le_total (i + t) (n • X.pol), (L t).total_le_size m]
  refine (Finset.sum_le_sum fun n m => Finset.sum_le_sum fun i _ => this n (Finset.mem_range.1 m) i X.width).trans ?_
  simp [dimH_of_width]

theorem exists_pull_le (hh : X.Ample h) (g : X.G) : ∃ a : Y.G, ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.RegularFrom h g → f.Acyclic .univ E.toMod → (E.pull f).RegularFrom Y.pol a ∧ (E.pull f).size ≤ C * E.size := by
  obtain ⟨d, C, C0, res⟩ := exists_resolution hh g
  choose D D0 size using fun j => exists_size_free (f.deg (-d j))
  obtain ⟨n, z⟩ := ((eventually_all_finset (.range Y.width)).2 fun j _ =>
    Y.ample_pol.eventually_ray (M := Y.O) (.inr Y.ample_pol) .of_finite (f.deg (-d j))).exists
  have p : 0 ≤ ∑ j ∈ .range Y.width, D j * C j := Finset.sum_nonneg fun j _ => mul_nonneg (D0 j) (C0 j)
  refine ⟨n • Y.pol, Y.width * (Y.width * ∑ j ∈ .range Y.width, D j * C j), by positivity, fun R _ _ _ _ E r a => ?_⟩
  obtain ⟨K, rfl, H⟩ := res R E r
  have sp (j) := (H j).2.1.fine.space 0
  have ac (j) : f.Acyclic .univ (K j).toMod := by
    induction j with
    | zero => exact a
    | succ j ih => exact Map.torDimensionLE_zero_iff_acyclic.1 ((H j).1.torLE₁ (.of_acyclic ((isFree_free _ (sp j) _).acyclic f)) (.of_acyclic ih))
  have s (j) := ((H j).1.pull f (ac j)).congr (.refl _) (like_pull_freeOn f _ _) (.refl _)
  have l (j) := (isFree_free (X := Y) _ (sp j) (f.deg (-d j))).isSheaf
  refine ⟨fun m => fine_of_resolution (K := fun j => (K j).pull f) s l fun j c => fine_free _ (sp j) fun i => ?_,
    (size_le_of_resolution (K := fun j => (K j).pull f) s l).trans ?_⟩
  · rw [add_comm _ (f.deg _), ← add_assoc]; exact z j (Finset.mem_range.2 c) m i
  · simp only [mul_assoc, Finset.sum_mul]
    gcongr with j
    exact (size j R _ (sp j).finite).trans_le (mul_le_mul_of_nonneg_left (H j).2.2.1 (D0 j))

instance : (Map.id X).FiniteTor := Map.finiteTor_iff_torDimensionLE.2 ⟨0, fun V => .of_acyclic (Map.TorDimensionLE.acyclic_id V)⟩

variable [f.FiniteTor]

instance (f' : Map W Y) [f'.FiniteTor] : (f.comp f').FiniteTor :=
  let ⟨_, a⟩ := Map.finiteTor_iff_torDimensionLE.1 ‹f.FiniteTor›
  let ⟨_, b⟩ := Map.finiteTor_iff_torDimensionLE.1 ‹f'.FiniteTor›
  Map.finiteTor_iff_torDimensionLE.2 ⟨_, fun V => (a V).comp b⟩

theorem eventually_syzygy' (n : ℕ) : ∀ᶠ d in atTop, ∀ (R : Type) [Ring R] [Algebra k R] [RegularRing R] (E : X.Rep R),
    E.Syzygy d → f.Acyclic .univ E.toMod ∧ (E.pull f).Syzygy n := by
  obtain ⟨d, all⟩ := Map.finiteTor_iff_torDimensionLE.1 ‹f.FiniteTor›
  refine (eventually_ge_atTop (d + n)).mono fun m l R _ _ _ E s => ?_
  have low (j) : ∀ E : X.Rep R, E.Syzygy j → f.TorDimensionLE (d - j) E.toMod := by
    induction j with
    | zero => exact fun _ _ => all _
    | succ j ih => exact fun E ⟨L, Q, s, l, q⟩ => s.torLE₁ (.of_acyclic (l.acyclic f)) ((ih Q q).mono (by omega))
  have ac {j} {E : X.Rep R} (s : E.Syzygy (d + j)) := Map.torDimensionLE_zero_iff_acyclic.1 ((low _ E s).mono (by omega))
  replace s := s.mono l
  refine ⟨ac s, ?_⟩
  clear l
  induction n generalizing E with
  | zero => exact s.isSheaf.pull f (ac s)
  | succ n ih => obtain ⟨L, Q, s, l, q⟩ := s; exact ⟨_, _, s.pull f (ac q), l.pull f, ih Q q⟩

theorem eventually_syzygy (n : ℕ) : ∀ᶠ d in atTop, ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.Syzygy d → f.Acyclic .univ E.toMod ∧ (E.pull f).Syzygy n := (eventually_syzygy' f n).mono fun _ h R _ _ _ _ => h R

private theorem exists_pull : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], ∃ T : ClassSpace X R →L[ℝ] ClassSpace Y R,
    (∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ ∀ E : X.Rep R, E.IsSheaf ∧ f.Acyclic .univ E.toMod → T E.cl = (E.pull f).cl := by
  obtain ⟨n, all⟩ := Map.finiteTor_iff_torDimensionLE.1 ‹f.FiniteTor›
  obtain ⟨d, syz⟩ := (eventually_syzygy f 0).exists
  obtain ⟨a, A, A0, size⟩ := exists_pull_le f X.ample_pol 0
  obtain ⟨B, B0, norm⟩ := exists_norm_cl_le Y.ample_pol a
  obtain ⟨C, C0, built⟩ := exists_built X.ample_pol (.inr X.ample_pol) 0 0 d
  refine ⟨B * A * C, by positivity, fun R _ _ _ _ => ?_⟩
  obtain ⟨ν, add, e⟩ := exactness.extend (fun n (E : X.Rep R) => E.IsSheaf ∧ f.TorDimensionLE n E.toMod) (fun n _ p => ⟨p.1, p.2.mono n.zero_le⟩)
    (fun s x y => ⟨s.isSheaf₂ x.1 y.1, s.torLE₂ x.2 y.2⟩) (fun _ E ⟨⟨h, g, hh, r⟩, _⟩ => by
      obtain ⟨d, _, -, res⟩ := exists_resolution hh g
      obtain ⟨K, rfl, H⟩ := res R E r
      have l := isFree_free (X := X) _ ((H 0).2.1.fine.space 0) (-d 0)
      exact ⟨_, _, (H 0).1, l.isSheaf, .of_acyclic (l.acyclic f)⟩)
    (fun s x y => ⟨s.isSheaf₁ x.1 y.1, s.torLE₁ x.2 y.2⟩) (μ := fun E => (E.pull f).cl)
    (fun _ _ _ s x _ z => (s.pull f (Map.torDimensionLE_zero_iff_acyclic.1 z.2)).cl (x.1.pull f (Map.torDimensionLE_zero_iff_acyclic.1 x.2)) (z.1.pull f (Map.torDimensionLE_zero_iff_acyclic.1 z.2))) n
  replace add : Rep.Additive ν := fun _ _ _ s x y z => add s ⟨x, all _⟩ ⟨y, all _⟩ ⟨z, all _⟩
  obtain ⟨T, b, t⟩ := exists_lift add (C := B * A * C) (by positivity) fun E r => by
    refine ((built R E r).norm_le add (c := B * A) (by positivity) fun F p => ?_).trans_eq (mul_assoc ..).symm
    obtain ⟨r, l⟩ := size R F p.2 (syz R F p.1).1
    rw [e F ⟨p.1.isSheaf, .of_acyclic (syz R F p.1).1⟩, mul_assoc]
    exact (norm R _ r).trans (by gcongr)
  exact ⟨T, b, fun E p => (t E p.1).trans (e E ⟨p.1, .of_acyclic p.2⟩)⟩

theorem pull_cl (s : E.IsSheaf) (a : f.Acyclic .univ E.toMod) : pull f E.cl = (E.pull f).cl := by
  obtain ⟨_, -, H⟩ := exists_pull f
  rw [ClassSpace.pull, dite_eq_left ‹_›]
  exact lift_cl ((H R).imp fun _ => And.right) ⟨s, a⟩

theorem exists_norm_pull_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (x : ClassSpace X R), ‖pull f x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, C0, H⟩ := exists_pull f
  obtain ⟨d, syz⟩ := (eventually_syzygy f 0).exists
  refine ⟨C, C0, fun R _ _ _ _ => ?_⟩
  obtain ⟨T, b, e⟩ := H R
  rwa [ext_syzygy (S := pull f) (T := T) d fun E s => (pull_cl f s.isSheaf (syz R E s).1).trans (e E ⟨s.isSheaf, (syz R E s).1⟩).symm]

@[simp] theorem pull_id (x : ClassSpace X R) : pull (.id X) x = x :=
  congr($(ext_sheaf (S := pull (.id X)) (T := .id ℝ (ClassSpace X R)) fun E s => (pull_cl _ s (Map.TorDimensionLE.acyclic_id _)).trans
    (like_of_mod (E := E.pull (.id X)) (Map.pullId E.toMod) fun r => Map.pull_ext _ fun m =>
      (Map.pullId_toPull E.toMod (E.act r m)).trans (congrArg (E.act r) (Map.pullId_toPull E.toMod m).symm)).cl) x)

@[simp] theorem pull_pull (f' : Map W Y) [f'.Linear] [f'.FiniteTor] (x : ClassSpace X R) : pull f' (pull f x) = pull (f.comp f') x := by
  obtain ⟨n, syz'⟩ := (eventually_syzygy f' 0).exists
  obtain ⟨d, syz⟩ := (eventually_syzygy f n).exists
  refine congr($(ext_syzygy (R := R) (S := pull f' ∘L pull f) (T := pull (f.comp f')) d fun E s => ?_) x)
  obtain ⟨a, t⟩ := syz R E s
  have b := (syz' R _ t).1
  rw [ContinuousLinearMap.comp_apply, pull_cl f s.isSheaf a, pull_cl f' t.isSheaf b, pull_cl _ s.isSheaf (Map.TorDimensionLE.acyclic_comp a b)]
  exact (like_of_mod (E := E.pull (f.comp f')) (F := (E.pull f).pull f') (f.pullComp E.toMod f') fun r => Map.pull_ext _ fun m =>
    (f.pullComp_toPull E.toMod f' rfl (E.act r m)).trans (congrArg (((E.pull f).pull f').act r) (f.pullComp_toPull E.toMod f' rfl m).symm)).cl.symm

@[simp] theorem pull_twist (g : X.G) (x : ClassSpace X R) : pull f (twist g x) = twist (f.deg g) (pull f x) := by
  obtain ⟨d, syz⟩ := (eventually_syzygy f 0).exists
  refine congr($(ext_syzygy (R := R) (S := pull f ∘L twist g) (T := twist (f.deg g) ∘L pull f) d fun E s => ?_) x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, twist_cl, pull_cl f s.isSheaf (syz R E s).1, twist_cl,
    pull_cl f (s.twist g).isSheaf (syz R _ (s.twist g)).1]
  exact (like_of_mod (E := (E.twist g).pull f) (F := (E.pull f).twist (f.deg g)) (f.pullTwist E.toMod g) fun _ => rfl).cl

@[simp] theorem pull_one : pull f (1 : ClassSpace X R) = 1 := by
  have l := isFree_free (X := X) (R := R) R ⟨inferInstance, inferInstance⟩ 0
  exact (congrArg (pull f) (like_twist_zero (X.O.times R R) rfl).cl.symm).trans ((pull_cl f l.isSheaf (l.acyclic f)).trans
    ((like_pull_freeOn f R 0).trans (like_twist_zero _ (map_zero _))).cl)

theorem pull_cl_eq_zero (n : ∀ y, f.pt y ∉ X.supp E) : pull f E.cl = 0 := by
  have z (i) : Disjoint .univ (Y.supp (f.tor E.toMod i)) := Set.disjoint_left.2 fun y _ m => n y (f.rightExact.supp_tor E.toMod i m)
  by_cases s : E.IsSheaf
  · exact (pull_cl f s fun _ => z _).trans (cl_of_null (Tor.null_of_disjoint (V := f.pull E.toMod) (z 0)))
  · rw [cl_of_not s, map_zero]

end GaussianCohomology.ClassSpace
