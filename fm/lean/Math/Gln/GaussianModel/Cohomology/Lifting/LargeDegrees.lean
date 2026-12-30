import Gln.GaussianModel.Cohomology.Lifting.Product
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R σ ι : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] [Fintype σ] [Fintype ι] {E : X.Rep R}

theorem eventually_sum (e : E.IsSheaf) (s : X.System σ) (h : X.Ample s.deg) (g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ (E.H 0).deg (g + (n + 1) • s.deg),
    ∃ v : σ → X.H 0 E, (∀ i, v i ∈ (E.H 0).deg (g + n • s.deg)) ∧ ∑ i, s.val i • v i = c := by
  obtain ⟨a, r⟩ := (e.eventually h g).exists
  filter_upwards [eventually_ge_atTop (a + Fintype.card σ)] with n l c m
  suffices good : ∀ T : Finset σ, (E.H 0).Good (g + (n + 1) • s.deg - ∑ i ∈ T, (s.form i).deg) by
    obtain ⟨v, d, q⟩ := Mod.exists_sum_smul (s := s.form) s.irr_le good m
    exact ⟨v, fun i => (by module : g + (n + 1) • s.deg - s.deg = g + n • s.deg) ▸ d i, q⟩
  intro T
  obtain ⟨b, q⟩ := Nat.exists_eq_add_of_le (show a + T.card ≤ n + 1 by linarith [T.card_le_univ])
  rw [q, s.sum_deg', (by module : g + (a + T.card + b) • s.deg - T.card • s.deg = g + a • s.deg + b • s.deg)]
  exact (r b).good

theorem eventually_of_charts (e : E.IsSheaf) (s : X.System σ) (h : X.Ample s.deg) (g : X.G) (A : ℕ → AddSubmonoid (X.H 0 E))
    (act : ∀ n r, ∀ c ∈ A n, (E.H 0).act r c ∈ A n) (mul : ∀ n i, ∀ c ∈ A n, s.val i • c ∈ A (n + 1))
    (chart : ∀ n : ℕ, ∀ c ∈ (E.H 0).deg (g + n • s.deg), ∀ i, ∃ l, s.val i ^ l • c ∈ A (n + l)) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ (E.H 0).deg (g + n • s.deg), c ∈ A n := by
  classical
  obtain ⟨a, sum⟩ := eventually_atTop.1 (eventually_sum e s h g)
  have prod (w : Multiset σ) {n c} (m : c ∈ A n) : (w.map s.val).prod • c ∈ A (n + w.card) :=
    w.induction_on (by simpa) fun i w h => by simpa [mul_smul, add_assoc] using mul _ i _ h
  have far (c : (E.H 0).Part (g + a • s.deg)) : ∀ᶠ l in atTop, ∀ w : Multiset σ, l ≤ w.card → (w.map s.val).prod • c.1 ∈ A (a + w.card) := by
    choose l m using chart a _ c.2
    filter_upwards [eventually_gt_atTop (∑ i, l i)] with n lt w le
    obtain ⟨i, -, b⟩ := Finset.exists_lt_of_sum_lt (g := w.count) (lt.trans_le (le.trans (Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _).ge))
    obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 b.le)
    simpa [smul_smul, mul_comm, add_assoc] using prod w (m i)
  obtain ⟨T, top⟩ := (e.finite 0 (g + a • s.deg)).fg_top
  obtain ⟨l, gen⟩ := ((eventually_all_finset T).2 fun c _ => far c).exists
  suffices H : ∀ d : ℕ, ∀ c ∈ (E.H 0).deg (g + (a + d) • s.deg), ∀ w : Multiset σ, l ≤ d + w.card → (w.map s.val).prod • c ∈ A (a + d + w.card) by
    filter_upwards [eventually_ge_atTop (a + l)] with n le c m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
    simpa using H d c m 0 (by omega)
  intro d c m w le
  induction d generalizing c w with
  | zero =>
    refine Submodule.span_induction (p := fun (c : (E.H 0).Part (g + a • s.deg)) _ => (w.map s.val).prod • c.1 ∈ A (a + w.card)) (fun c m => gen c m w (by omega))
      (by simp) (fun _ _ _ _ p q => by simpa using add_mem p q) (fun r c _ p => ?_) (top.ge (Submodule.mem_top (x := ⟨c, m⟩)))
    have := act _ r _ p; rwa [map_smul] at this
  | succ d ih =>
    obtain ⟨v, hv, rfl⟩ := sum (a + d) (by omega) c m
    rw [Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    simpa [smul_smul, mul_comm, add_assoc, add_comm 1] using ih _ (hv i) (i ::ₘ w) (by simp; omega)

omit [Fintype σ] in
theorem pol_mem {s : X.System σ} (h : X.Polarises s.deg) (i) : s.val i ∈ X.irr.radical := h.irrelevant one_pos (by simpa using s.mem i)

theorem eventually_surjective (e : E.IsSheaf) (s : X.System σ) (h : X.Polarises s.deg) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ (E.H 0).deg (g + n • s.deg), c ∈ Set.range (X.toH E) :=
  eventually_of_charts e s h.ample g (fun _ => (X.toH E).range.toAddSubmonoid) (fun _ => Rep.act_range E.toH)
    (fun _ _ _ => (X.toH E).range.smul_mem _) fun _ c _ i => X.exists_toH_eq_pow_smul (pol_mem h i) c

variable (X R ι) in
theorem isSheaf_frees (a : X.G) : (frees X R ι a).IsSheaf := .pi fun _ => (Rep.isSheaf_times R (M := X.O) .of_finite).twist a

variable (X R ι) in
theorem isFree_frees (a : X.G) : (frees X R ι a).IsFree := by
  classical
  refine ⟨ι → R, _, _, _, inferInstance, inferInstance, inferInstance, a, (Rep.like_of_bijective (Rep.piLift fun i => Rep.twistMap (Mod.timesMap (𝟙 X.O) (.proj i)) a) ?_).symm⟩
  convert (piRight k k X.A fun _ : ι => R).bijective using 1
  exact funext fun (z : X.A ⊗[k] (ι → R)) => z.inductionOn (fun _ _ => rfl) fun _ _ p q => by rw [map_add, map_add, p, q]

theorem cl_frees (a : X.G) : (frees X R ι a).cl = (Fintype.card ι : ℝ) • ClassSpace.twist a 1 := by
  rw [ClassSpace.cl_pi fun _ => (Rep.isSheaf_times R (M := X.O) .of_finite).twist a, Finset.sum_const, Nat.cast_smul_eq_nsmul, ← ClassSpace.twist_cl]; rfl

theorem eventually_frees {h : X.G} (pol : X.Polarises h) (a g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ r ∈ (frees X R ι a).deg (g + n • h), r ∈ X.torsion (ι → X.A ⊗[k] R) → r = 0 := by
  filter_upwards [pol.eventually_good X.O (g + a)] with n good r m z
  refine funext fun i => ?_
  classical
  let b := Module.Free.chooseBasis k R
  refine (equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun j => ?_)
  let f : X.A ⊗[k] R →ₗ[X.A] X.A := (Algebra.linearMap k X.A ∘ₗ b.coord j).liftBaseChange X.A
  rw [show equivFinsuppOfBasisRight b (r i) j = f (r i) from (r i).inductionOn (by simp [f, Algebra.smul_def, mul_comm]) (by simp +contextual)]
  refine good.eq_zero (Mod.times_induction (M := X.O) (mem_frees.1 m i) (fun x m v => X.mul_mem m (SetLike.algebraMap_mem_graded ..)) fun _ _ p q => f.map_add .. ▸ add_mem p q)
    fun x m => (z x m).imp fun l e => ?_
  rw [← map_smul, show x ^ l • r i = 0 from congrFun e i, map_zero]

theorem Presents.eventually_injective {x : ι → E} {p} (h : Presents E x p) (e : E.IsSheaf) (s : X.System σ) (pol : X.Polarises s.deg) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, Injective (E.toH.part (g + n • s.deg)) := by
  let u := evHom h.mem
  have ex := u.mod.hom.exact_subtype_ker_map
  filter_upwards [eventually_surjective ((Rep.Short.of_exact (Rep.fromKer u) u Subtype.val_injective ex h.onto).isSheaf₁ (isSheaf_frees ..) e) s pol g,
    eventually_frees (R := R) (ι := ι) pol p.deg g] with n s f
  refine (injective_iff_map_eq_zero _).2 fun m z => Rep.Part.ext ?_
  obtain ⟨r, d, q⟩ := Mod.exists_preimage u.mod m.2 (h.onto m.1)
  obtain ⟨c, dc, hc⟩ := Mod.exists_preimage (Rep.mapH (Rep.fromKer u) 0).mod ((frees X R ι p.deg).toH.mod.map_mem d)
    (((ShortExact.of_exact (X := X) Subtype.val_injective ex h.onto).exact₂ (i := 0) _).1 (show X.toH E (u r) = 0 from q ▸ congr(($z).1)))
  obtain ⟨v, dv, rfl⟩ := Mod.exists_preimage (Rep.ker u).toH.mod dc (s c dc)
  obtain rfl := sub_eq_zero.1 (f (v.1 - r) (sub_mem dv d) (toH_eq_zero.1 (by rw [map_sub]; exact sub_eq_zero.2 hc)))
  exact q.symm.trans v.2

theorem exists_pres (e : E.IsSheaf) : ∃ (n : ℕ) (p : Pres X R (Fin n)), p.rep.Like E ∧ Module.annihilator X.A E ≤ Module.annihilator X.A p.rep := by
  classical
  obtain ⟨a, sum⟩ := eventually_atTop.1 (eventually_sum e X.coordinates X.ample_pol 0)
  have := e.finite 0 (0 + a • X.pol)
  obtain ⟨n, y, top⟩ := Module.Finite.exists_fin (R := R) (M := (E.H 0).Part (0 + a • X.pol))
  have m (i) : (y i).1 ∈ (E.H 0).deg (- -(0 + a • X.pol)) := (neg_neg (0 + a • X.pol)).symm ▸ (y i).2
  let p : Pres X R (Fin n) := ⟨-(0 + a • X.pol), {r | (∃ g, ∀ i, r i ∈ X.O.timesDeg R g) ∧ ev (E.H 0) (y · |>.1) r = 0}, fun _ h => h.1⟩
  obtain ⟨u, eq⟩ := p.presents.exists_hom m fun _ h => h.2
  have inj : Injective u.hom := (injective_iff_map_eq_zero _).2 fun v z => (p.rep.sum_proj v).symm.trans <| Finset.sum_eq_zero fun g _ => by
    obtain ⟨r, d, q⟩ := Mod.exists_preimage (evHom p.presents.mem).mod (p.rep.proj_mem g v) (p.presents.onto _)
    exact q.symm.trans (p.presents.holds r ⟨⟨_, mem_frees.1 d⟩, (eq r).symm.trans ((congrArg u q).trans (p.rep.proj_mem_of_mem (S := u.mod.hom.ker) z g))⟩)
  refine ⟨n, p, (Rep.like_of_ray (g := 0 + a • X.pol) u X.ample_pol fun d => ⟨Rep.part_injective inj _, fun c => Rep.mem_range_part.2 ?_⟩).trans E.like_H.symm,
    .trans (fun f z => Module.mem_annihilator.2 fun c => ?_) (u.hom.annihilator_le_of_injective inj)⟩
  · obtain ⟨c, hc⟩ := c
    change c ∈ u.mod.hom.range
    rw [add_assoc, ← add_smul] at hc
    induction d generalizing c with
    | zero =>
      exact Rep.mem_range_part.1 (top.ge.trans (Submodule.span_le (p := (u.part _).range).2 (Set.range_subset_iff.2 fun i =>
        Rep.mem_range_part.2 ⟨_, (eq (Pi.single i 1)).trans (by rw [ev_single, map_one]; rfl)⟩)) (Submodule.mem_top (x := ⟨c, hc⟩)))
    | succ d ih =>
      obtain ⟨v, hv, rfl⟩ := sum (a + d) (by omega) c hc
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (ih _ (hv i))
  · have : f • LinearMap.id (R := X.A) (M := E) = (0 : X.A) • .id := LinearMap.ext (by simpa using Module.mem_annihilator.1 z)
    have := congr(X.mapH 0 $this c)
    rw [mapH_smul, mapH_smul] at this; simpa using this

end GaussianCohomology.Lift
