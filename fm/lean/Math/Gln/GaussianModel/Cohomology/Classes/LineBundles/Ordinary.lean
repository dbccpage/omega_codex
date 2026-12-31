import Gln.GaussianModel.Cohomology.Classes.Pushforward
import Gln.GaussianModel.Cohomology.Classes.Pullback
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace
import Gln.GaussianModel.Ramanujan.Cycles.Tor.AcyclicResolutionKey
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Finset Line CategoryTheory

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {M N : X.Mod}

variable (R) in
theorem isAdditive_ord : Variety.IsAdditive .univ (ord R : X.Mod → ClassSpace X R) where
  null h := cl_of_null (null_copies R h)
  exact u v o i e s := (Rep.Short.of_exact (Mod.timesMap u (.id (R := R) (M := R))) (Mod.timesMap v .id)
    (Module.Flat.rTensor_preserves_injective_linearMap (M := R) (u.hom.restrictScalars k) i) (exact_copies R e)
    (LinearMap.rTensor_surjective R (g := v.hom.restrictScalars k) s)).cl (isSheaf_times R (o.of_injective u i).1) (isSheaf_times R (o.of_surjective v s).1)

theorem ord_of_isoOn (u : M ⟶ N) (h : X.IsoOn .univ u.hom) : ord R M = ord R N :=
  (like_of_isoOn (Mod.timesMap u (.id (R := R) (M := R))) (isoOn_copies R h)).cl

theorem ord_congr (e : M ≅ N) : ord R M = ord R N := ord_of_isoOn e.hom (.of_bijective (Mod.equiv e).bijective)
@[simp] theorem ord_O : ord R X.O = 1 := rfl
theorem twist_ord (g : X.G) (M : X.Mod) : twist g (ord R M) = ord R (M.twist g) := twist_cl ..

theorem chi_ord (c : X.Coherent M) : chi (ord R M) = M.euler 0 := by
  rw [ord, chi_cl (isSheaf_times R c), Mod.euler, finsum_eq_sum_of_support_subset (s := range X.width)]
  · simp [Rep.chi, dimH_times R c]
  · refine fun i m => mem_range.2 (not_le.1 fun l => m ?_)
    have : Subsingleton (X.H i M) := subsingleton_of_forall_eq 0 <| Variety.H_eq_zero_of_cover X.coordinates.val
      (fun j => X.ample_pol.affine (X.coordinates.mem j))
      (fun P _ h => X.coordinates.irr_le.trans (P.2.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 h)))) (by simpa)
    simp [Mod.h, Module.finrank_zero_of_subsingleton]

theorem chi_twist_one (g : X.G) : chi (twist g (1 : ClassSpace X R)) = X.O.euler g := by
  rw [← ord_O, twist_ord, chi_ord .of_finite, Mod.euler_twist, zero_add]

theorem cl_times (c : X.Coherent M) (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Finite R V]
    [Module.Projective R V] : (M.times R V).cl = rdim R V • ord R M := by
  obtain ⟨n, hn⟩ := (X.ample_pol.eventually_H_eq_bot c 0).exists_forall_of_atTop
  obtain ⟨C, c0, hC⟩ := exists_norm_cl_le X.ample_pol (n • X.pol)
  let P (a : ℝ) (x : ClassSpace X R) := ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module R V) (_ : IsScalarTower k R V) (_ : Module.Finite R V)
    (_ : Module.Projective R V), rdim R V = a ∧ (M.times R V).cl = a • ord R M + x
  have add {U V W : Type} [AddCommGroup U] [Module k U] [Module R U] [IsScalarTower k R U] [Module.Finite R U] [Module.Projective R U]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
      [Module.Finite R W] [Module.Projective R W] {u : U →ₗ[R] V} {v : V →ₗ[R] W} (e : Exact u v) (i : Injective u) (s : Surjective v) :
      (M.times R V).cl = (M.times R U).cl + (M.times R W).cl :=
    (Rep.Short.of_exact (Mod.timesMap (𝟙 M) u) (Mod.timesMap (𝟙 M) v) (Module.Flat.lTensor_preserves_injective_linearMap (M := M) (u.restrictScalars k) i)
      (Module.Flat.lTensor_exact M (f := u.restrictScalars k) (g := v.restrictScalars k) e)
      (LinearMap.lTensor_surjective M (g := v.restrictScalars k) s)).cl (isSheaf_times U c) (isSheaf_times W c)
  have bound (m : ℕ) : ∀ a x, P a x → a < m → ‖x‖ ≤ C * (M.times R R).size + ‖ord R M‖ := by
    induction m with rintro _ x ⟨V, _, _, _, _, _, _, rfl, e⟩ l
    | zero => exact absurd l (by simp)
    | succ m ih =>
      obtain h | h := le_total (rdim R V) 1
      · have s : (M.times R V).size = rdim R V * (M.times R R).size := by simp [Rep.size, total, dimH_times _ c, mul_sum, mul_comm]
        rw [eq_sub_of_add_eq' e.symm]
        grw [norm_sub_le, hC R _ fun j => fine_times V c (by simpa [add_smul] using hn (n + j) le_self_add), s, norm_smul_of_nonneg realModuleDim_nonneg]
        gcongr <;> apply mul_le_of_le_one_left _ h
        exacts [size_nonneg _, norm_nonneg _]
      · obtain ⟨u, i⟩ := exists_injective_of_realDim_le (R := R) (M := R) (N := V) (by simpa)
        have d := realDim_add_of_exact u.exact_map_mkQ_range i u.range.mkQ_surjective
        have a : _ = ord R M + _ := add u.exact_map_mkQ_range i u.range.mkQ_surjective
        rw [realDim_self] at d
        exact ih _ x ⟨V ⧸ u.range, _, _, _, inferInstance, inferInstance, inferInstance, rfl, by rw [d] at e; linear_combination (norm := module) e - a⟩
          (by push_cast at l; linarith)
  have many (m : ℕ) : ∃ a, P a ((m + 1 : ℝ) • ((M.times R V).cl - rdim R V • ord R M)) := by
    induction m with
    | zero => exact ⟨_, V, _, _, _, ‹_›, ‹_›, ‹_›, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨_, W, _, _, _, _, _, _, rfl, e⟩ := ih
      refine ⟨_, V × W, _, _, _, inferInstance, inferInstance, inferInstance, realModuleDim_prod, ?_⟩
      rw [add (.inl_snd (R := R) (M := V) (N := W)) LinearMap.inl_injective LinearMap.snd_surjective, e]; push_cast; module
  by_contra z
  obtain ⟨m, l⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 z) (C * (M.times R R).size + ‖ord R M‖)
  obtain ⟨a, p⟩ := many m
  have := bound _ a _ p (exists_nat_gt a).choose_spec
  rw [norm_smul_of_nonneg (by positivity)] at this
  rw [nsmul_eq_mul] at l
  linarith [norm_sub_pos_iff.2 z]

theorem exists_norm_ord_le (c : X.Coherent M) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], ‖ord R M‖ ≤ C := by
  obtain ⟨n, hn⟩ := (X.ample_pol.eventually_H_eq_bot c 0).exists_forall_of_atTop
  obtain ⟨C, c0, hC⟩ := exists_norm_cl_le X.ample_pol (n • X.pol)
  refine ⟨C * ∑ a ∈ range X.width, ∑ i ∈ range X.width, (M.h i (a • X.pol) : ℝ), by positivity, fun R _ _ _ _ => ?_⟩
  refine (hC R _ fun j => fine_times R c (by simpa [add_smul] using hn (n + j) le_self_add)).trans_eq ?_
  simp [Rep.size, total, dimH_times _ c]

variable (f : Map Y X) [f.Linear] {N : Y.Mod}

theorem Line.push_good {E : Y.Rep R} (s : E.IsSheaf) (h : E.Regular (f.deg X.pol) 0) : (E.push f).IsSheaf ∧ push f E.cl = (E.push f).cl :=
  have r : E.RegularFrom (f.deg X.pol) (f.deg 0) := f.deg.map_zero ▸ fun n => s.fine (h n).higher
  ⟨(like_push_H f h).symm.isSheaf (isSheaf_push f X.polarises_pol r), (push_cl f s X.polarises_pol r).trans (like_push_H f h).symm.cl⟩

theorem push_ord_of_le (l : X.irr.map f.ring ≤ Y.irr.radical) (c : Y.Coherent N) : push f (ord R N) = ord R (f.push N) :=
  (push_cl_of_le f l (isSheaf_times R c)).trans (like_push_times R R f N).symm.cl

theorem Line.isAdditive_direct {B : Type*} [AddCommGroup B] {l : X.Mod → B} (h : Variety.IsAdditive .univ l) :
    Variety.IsAdditive .univ fun N : Y.Mod => Variety.altSum l fun i => f.push (N.H i) := by
  have zero {N : Y.Mod} (h : ∀ n : N, n = 0) : X.Null (f.push N) := Mod.null_of_ray (g := 0) X.ample_pol fun _ =>
    eq_bot_iff.2 fun m hm => f.push_eq hm (zero_mem _) ((h _).trans (h _).symm)
  refine ⟨fun n => altSum_eq_zero fun i => h.null (zero n.H_eq_zero), fun {U V W} u v o i e s => ?_⟩
  have E : Y.ShortExact u.hom v.hom := .of_exact i e s
  have co {N : Y.Mod} (o : N.IsCoherentSupportedIn .univ) (i) : (f.push (N.H i)).IsCoherentSupportedIn .univ := ⟨o.1.push_H f i, Set.subset_univ _⟩
  have a (j) := h.image_add_image (co (o.of_injective u i) (j + 1)) _ _ (.of_exact (f.pushMap_exact (u := E.delta j) (v := Mod.mapH u _) (E.exact₁ j)))
  have b (j) := h.image_add_image (co o j) _ _ (.of_exact (f.pushMap_exact (u := Mod.mapH u j) (v := Mod.mapH v j) (E.exact₂ j)))
  have c (j) := h.image_add_image (co (o.of_surjective v s) j) _ _ (.of_exact (f.pushMap_exact (u := Mod.mapH v j) (v := E.delta j) (E.exact₃ j)))
  have z := h.image_of_injOn (co (o.of_injective u i) 0) _ (.of_injective (f.pushMap_injective (u := Mod.mapH u 0) E.injective))
  let S (N : Y.Mod) (r) := ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j • l (f.push (N.H j))
  have key (r) : S V r = S U r + S W r - (-1 : ℤ) ^ r • l (Mod.image (f.pushMap (E.delta r))) := by
    induction r with
    | zero => simp only [S, zero_add, sum_range_one]; linear_combination (norm := module) z + c 0 - b 0
    | succ r ih =>
      simp only [S, sum_range_succ _ (r + 1)] at ih ⊢
      linear_combination (norm := module) ih + (-1 : ℤ) ^ (r + 1) • (a r + c (r + 1) - b (r + 1))
  obtain ⟨r, hr⟩ := Y.exists_H_eq_zero
  have eq (N : Y.Mod) : Variety.altSum l (fun i => f.push (N.H i)) = S N r := altSum_eq_sum fun n l => h.null (zero (hr N n (by omega)))
  rw [eq, eq, eq, key, h.null (V := Mod.image _) ((zero (N := U.H (r + 1)) (hr U _ r.le_succ)).sub _), smul_zero, sub_zero]

theorem push_ord (c : Y.Coherent N) : push f (ord R N) = Variety.altSum (ord R) fun i => f.push (N.H i) := by
  have add := ((isAdditive_ord R).map (push f)).sub (isAdditive_direct f (isAdditive_ord R))
  obtain ⟨r, hr⟩ := Y.exists_H_eq_zero
  replace hr : ∀ i ≥ r, ∀ n : ℕ, (N.H (i + 1)).deg (n • f.deg X.pol) = ⊥ := fun i l _ => eq_bot_iff.2 fun c _ => hr N _ (by omega) c
  induction r generalizing N with
  | zero =>
    have z (i) (n : ℕ) := hr i i.zero_le n
    rw [altSum_eq_first fun i => (isAdditive_ord R).null <| Mod.null_of_ray (g := 0) X.ample_pol fun n =>
      (Map.eq_bot_of_bijOn (f.bijOn_fromPush _ _)).1 (by simpa using z i n), ord_of_isoOn N.toH (Y.isoOn_toH N _)]
    exact (push_good f (isSheaf_times (M := N.H 0) R (c.H 0)) fun n => good_copies R (Mod.good_H.2 fun i => by simpa using z i n)).2.trans
      (like_push_times R R f _).symm.cl
  | succ r ih =>
    obtain ⟨m, gen, hm⟩ := (Y.ample_pol.generated.and
      (Y.ample_pol.eventually_H_eq_bot_uniform c 0 {f.deg X.pol} (by simpa using X.generated_pol.comap f))).exists
    obtain ⟨n, Q, u, v, E⟩ := gen.exists_embedding N
    have z (i) (a : ℕ) : ((Mod.pi fun _ : Fin n => N.twist (m • Y.pol)).H (i + 1)).deg (a • f.deg X.pol) = ⊥ := Mod.H_pi_eq_bot.2 fun _ => by
      simpa [add_comm] using hm _ (nsmul_mem (AddSubmonoid.subset_closure (mem_singleton_self _)) a) i
    have cL : Y.Coherent (Mod.pi fun _ : Fin n => N.twist (m • Y.pol)) := .pi fun _ => c
    have := add.of_exactOn ⟨cL, Set.subset_univ _⟩ u v (E.injOn _) (E.exactOn _) (E.surjOn _)
    rwa [ih cL fun i _ => z i, ih (E.coherent₃ cL) fun i l a => E.bot₃ (z i a) (hr _ (by omega) a), sub_self, sub_self, add_zero, eq_comm, sub_eq_zero] at this

theorem pull_ord_of_acyclic [f.FiniteTor] (c : X.Coherent M) (a : f.Acyclic .univ M) : pull f (ord R M) = ord R (f.pull M) :=
  (pull_cl f (isSheaf_times R c) (acyclic_copies R a)).trans (like_pull_times M R R f).cl

theorem Line.eq_altSum {B : Type*} [AddCommGroup B] {l : X.Mod → B} {l' : Y.Mod → B} (h : Variety.IsAdditive .univ l) (h' : Variety.IsAdditive .univ l')
    (T : X.RightExact Y) (fin : ∀ M : X.Mod, X.Coherent M → FinOn .univ (T.tor M)) (P : ℕ → X.Mod → Prop)
    (free : ∀ {n} (e : Fin n → X.G), P 0 (X.free e)) (zero : ∀ (M : X.Mod) [Module.Finite X.A M], P 0 M → (∀ i, Y.Null (T.tor M (i + 1))) ∧ l M = l' (T.obj M))
    (step : ∀ {d n} {e : Fin n → X.G} {M} (u : X.free e ⟶ M), Surjective u.hom → P (d + 1) M → P d (Mod.ker u)) {d : ℕ} (all : ∀ M, P d M)
    (c : X.Coherent M) : l M = Variety.altSum l' (T.tor M) := by
  have add := h.sub (l' := fun M => Variety.altSum l' (T.tor M)) ⟨fun n => altSum_eq_zero fun i => h'.null (RightExact.null_of_null n i),
    fun u v o i e s => RightExact.altSum_tor_add ⟨i, e, s⟩ h' (fin _ (o.of_injective u i).1) (fin _ (o.of_surjective v s).1)⟩
  obtain ⟨N, _, u, i⟩ := c.exists_finite
  refine sub_eq_zero.1 ((add.of_isoOn (.of_finite (Set.subset_univ _)) u i).symm.trans ?_)
  have base (N : X.Mod) [Module.Finite X.A N] (p : P 0 N) : l N - Variety.altSum l' (T.tor N) = 0 := by
    rw [altSum_eq_first fun i => h'.null ((zero N p).1 i), (zero N p).2]; exact sub_self _
  replace all := all N
  clear i u
  induction d generalizing N with
  | zero => exact base N all
  | succ d ih =>
    obtain ⟨n, e, u, s⟩ := N.exists_finite_free
    have := add.ext (.of_finite (Set.subset_univ _)) (Tor.short_ker s).isExt
    rwa [base _ (free e), ih (Mod.ker u) inferInstance (step u s all), zero_add, eq_comm] at this

theorem pull_ord [h : f.FiniteTor] (c : X.Coherent M) : pull f (ord R M) = Variety.altSum (ord R) (f.tor M) := by
  obtain ⟨d, hd⟩ := h.out
  have free {n} (e : Fin n → X.G) : f.Acyclic .univ (X.free e) := RightExact.acyclic_of_flat inferInstance
  exact eq_altSum ((isAdditive_ord R).map (pull f)) (isAdditive_ord R) f.rightExact
    (fun M c => ⟨fun i => ⟨f.coherent_tor c i, Set.subset_univ _⟩, (Filter.eventually_gt_atTop d).mono (hd M)⟩)
    (fun d M => ∀ i ≥ d, Y.Null (f.tor M (i + 1))) (fun e i _ => (free e).null i)
    (fun M _ p => ⟨fun i => p i i.zero_le, pull_ord_of_acyclic f .of_finite fun i => Set.univ_disjoint.2 ((Mod.null_iff _).1 (p i i.zero_le))⟩)
    (fun u s p i l => ((free _).like_shift (Tor.short_ker s) i).null (p _ (by omega))) (d := d) (fun M i l => hd M _ (by omega)) c

end GaussianCohomology.ClassSpace
