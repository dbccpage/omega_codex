import Gln.GaussianModel.Cohomology.GenericFibre.ExtendedResolution
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Main

noncomputable section
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Topology GaussianCohomology Cut

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' : Type} [OpField R] [OpField R'] [Algebra k R] [Algebra k R']
  [Algebra K R'] [IsScalarTower k K R'] [X.Projective] [Y.Projective]

namespace GaussianCohomology.Extend

variable (X R) in
theorem exists_upper (w : ℕ) : ∃ m : ℕ, ∀ L : ℕ → Cx X R, (∀ s, isFin _ (L s)) → (∀ s, ∀ j > 0, (L s).ExactAt j) → ∃ c : ℕ → ClassSpace X R,
    ∀ E D : ℕ → Cx X R, (∀ s, isFin _ (E s)) → (∀ s, IsExt (L s) (E s) (D s)) → (∀ s (j : ℤ), j < -w ∨ 0 < j → (E s).ExactAt j) →
      (∀ j ≥ (-m : ℤ), TendsToZeroENNReal fun s => (polar X).row (D s) j) → Tendsto (fun s => (E s).cl - c s) atTop (𝓝 0) := by
  obtain ⟨ρ, reg⟩ := eventually_atTop.1 ((polar X).polarises.eventually_good X.O 0)
  obtain ⟨N, cut⟩ := exists_cut (r := X.width + 1) ρ
  refine ⟨w + 4 * N + X.width + 4, fun L fin top => ?_⟩
  choose A B t _ finB low high le using fun s => cut (polar X) (fun n l => by simpa using (reg n l).higher) (fin s) (-w - 2 * N - 2)
  refine ⟨fun s => (B s).cl, fun E D finE t' exact fades => ?_⟩
  have (s : ℕ) : ∃ F, IsExt (B s) (E s) F ∧ IsExt ((A s)⟦(1 : ℤ)⟧) (D s) F := by
    obtain ⟨_, p, t⟩ := t s
    obtain ⟨f, _, t'⟩ := t' s
    obtain ⟨g, rfl⟩ := t.desc f (Derived.perp _ (fun j l => (low s j l).1) (fun j _ => exact s j (by omega)) _)
    obtain ⟨F, _, c⟩ := IsTri.cone g
    obtain ⟨_, _, o, -⟩ := t.rot.choose_spec.exists_octahedron c t'
    exact ⟨F, c.isExt, o.isExt⟩
  choose F c o using this
  have zero s {j : ℤ} (l : j < -w) a : (E s).hl a j = 0 := (polar X).cohomologyLength_eq_zero_of_exactAt (fun i _ _ => exact s i (by omega)) a
  have far s (j : ℤ) (l : (w + 3 * N + X.width + 4 : ℕ) < |j|) : (polar X).row (F s) j = 0 := Finset.sum_eq_zero fun a _ => (polar X).cohomologyLength_eq_zero_of_exactAt (fun i _ _ =>
    have l := lt_abs.1 l
    .ext (c s).rot (exact s i (by omega)) (Derived.exactAt_shift.2 <| (lt_or_ge j 0).elim (fun _ => (high s _ (by omega)).1) fun _ =>
      .ext (t s).rot (top s _ (by omega)) (Derived.exactAt_shift.2 (low s _ (by omega)).1))) _
  have row (j : ℤ) : TendsToZeroENNReal fun s => (polar X).row (F s) j := by
    by_cases near : (w + 3 * N + X.width + 4 : ℕ) < |j|; · exact .zero (far · j near)
    obtain l | l := le_or_gt (-w - N - 2 : ℤ) j
    · exact (fades j (by omega)).le fun s => Finset.sum_le_sum fun a _ => by grw [Cx.cohomologyLength_right_le_add (o s), Cx.cohomologyLength_shift, (low s _ (by omega)).2, add_zero]
    refine ((TendsToZeroENNReal.sum (T := .Icc (-N : ℤ) N) fun i m => fades (j + 1 + i - 1) (by grind)).mul N).le fun s => ?_
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) ((le_add_self.trans (le s (j + 1))).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i m => Finset.sum_le_sum fun a _ => ?_)))
    · grw [Cx.cohomologyLength_right_le_add (c s), zero s (by omega), zero_add]
    · grw [Cx.cohomologyLength_left_le_add (t' s), zero s (by grind), add_zero]
  have size : TendsToZeroENNReal fun s => esize (F s) := (TendsToZeroENNReal.sum (T := .Icc (-(w + 3 * N + X.width + 4 : ℕ) : ℤ) (w + 3 * N + X.width + 4 : ℕ)) fun j _ => row j).le fun s => by
    rw [show esize (F s) = _ from (polar X).esize_toLarge (F s), Axes.finiteSupportSum, ite_eq_left ⟨_, far s⟩]
    exact (tsum_eq_sum fun j n => far s j (by grind)).le
  obtain ⟨C, -, norm⟩ := Cx.exists_norm_cl_le X
  refine squeeze_zero_norm (fun s => ?_) (by simpa only [ENNReal.toReal_zero, mul_zero] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp size).const_mul C)
  rw [(c s).cl (finB s) ((c s).fin₃ (finB s) (finE s)), add_sub_cancel_left]
  exact norm R _

namespace Setting
variable (S : Setting X Y R R')

theorem generic_cl {E : Cx X R} (fin : isFin _ E) : isFin _ (S.cx.obj E) ∧ ClassSpace.generic S.j S.i.alg E.cl = (S.cx.obj E).cl := by
  let P (E : Cx X R) := isFin _ (S.cx.obj E) ∧ ClassSpace.generic S.j S.i.alg E.cl = (S.cx.obj E).cl
  have ext E F G (t : IsExt E F G) (e : isFin _ E) (g : isFin _ G) : P F → (P E ↔ P G) := fun ⟨f, q⟩ => by
    have t' := t.map S.cx
    rw [t.cl e g, map_add] at q
    exact ⟨fun ⟨e, p⟩ => ⟨t'.fin₃ e f, by rwa [t'.cl e (t'.fin₃ e f), p, add_right_inj] at q⟩,
      fun ⟨g, p⟩ => ⟨t'.fin₁ f g, by rwa [t'.cl (t'.fin₁ f g) g, p, add_left_inj] at q⟩⟩
  have := S.fibre.finiteTor
  obtain ⟨d, h⟩ : ∃ d, ∀ M : X.Rep R, M.Syzygy d → P ((Cx.of X R).obj M) := (ClassSpace.eventually_syzygy S.j.toExtend 0).exists.imp fun d h M s => by
    obtain ⟨E, u, c⟩ := Variety.Rep.exists_change S.changes M
    obtain ⟨a, s'⟩ := h R' E (c.syzygy s)
    have e : S.cx.obj ((Cx.of X R).obj M) ≅ _ := (Derived.deriveOf _ _ S.gen).app M ≪≫ (Cx.of Y R').mapIso ((S.isGen M).exists_iso (S.isGen_pull c).choose_spec).choose
    exact ⟨(Cx.isFin_of s').of_iso e.symm, by rw [Cx.cl_congr e, Cx.cl_of s', Cx.cl_of s.isSheaf, ClassSpace.generic_apply, c.cl s.isSheaf, ClassSpace.pull_cl _ (c.isSheaf s.isSheaf) a]⟩
  refine Cx.fin_induction (P := P) ?_ ext fin
  induction d with
  | zero => exact h
  | succ d ih =>
    refine ih fun M s => ?_
    obtain ⟨Z, L, short, free⟩ : ∃ Z L : X.Rep R, Z.Short L M ∧ L.IsFree := by
      obtain ⟨_, r⟩ := (s.isSheaf.eventually X.ample_pol 0).exists
      obtain ⟨Z, h, -⟩ := (Variety.Rep.exists_cover X.coordinates X.ample_pol).choose_spec R M _ r
      exact ⟨Z, _, h, _, _, _, _, _, s.isSheaf.finite .., s.isSheaf.projective .., _, .refl _⟩
    have z : Z.Syzygy (d + 1) := ⟨L, M, short, free, s⟩
    exact (ext _ _ _ (Cx.isExt_of_short short) (Cx.isFin_of z.isSheaf) (Cx.isFin_of s.isSheaf) (h L (free.syzygy _))).1 (h Z z)

theorem mem_closure (free : X.torsion X.A = ⊥) {M : Y.Rep R'} (sheaf : M.IsSheaf) : M.cl ∈ closure (.range (ClassSpace.generic S.j S.i.alg)) := by
  obtain ⟨r, T, C, deg, C', bound⟩ := S.exists_polars free
  obtain ⟨ρ, reg⟩ := eventually_atTop.1 (S.eventually_good free 0)
  obtain ⟨N, cut⟩ := exists_cut (r := r + 1) ρ
  obtain ⟨m, upper⟩ := exists_upper Y R' (3 * N + 1)
  obtain ⟨b, ⟨Z⟩⟩ := S.exists_approach free sheaf (m + C + N) deg
  obtain ⟨c, lim⟩ := upper Z.C (fun s => (Z.fin s).2) fun s _ l => (Z.exactAt s l).2
  choose A E t _ fin low high le using fun s => cut (T (Z.n s + 1))
    (fun a l => by simpa [deg, mul_smul] using (reg a l (a * (Z.n s + 1))).higher) (Z.fin s).1 (-2 * N - 1)
  have small {j : ℤ} (l : -m - C < j) : TendsToZeroENNReal fun s => (T (Z.n s + 1)).row (A s) j / (Z.n s + 1) ^ Fintype.card S.σ := by
    obtain l | l := lt_or_ge (-N - 1 : ℤ) j
    · exact .zero fun s => by simp [Polar.row, (low s j (by omega)).2]
    refine ((TendsToZeroENNReal.sum (T := .Icc (-N : ℤ) N) fun i m => Z.small (j := j + i) (by grind) (by grind)).mul N).le fun s => ?_
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul' (le_self_add.trans (le s j)) le_rfl
  have (s : ℕ) : ∃ D, IsExt (Z.C s) (S.cx.obj (E s)) D ∧ IsExt (Z.D' s) D ((S.cx.obj (A s))⟦(1 : ℤ)⟧) := (Z.right s).assoc ((t s).map S.cx).rot
  choose D tD o using this
  have left := lim _ Z.D (fun _ => KeepsFin.fin (Cx.isFin_of sheaf)) Z.left (fun _ j _ => exactAt_twist (Derived.exactAt_of M (by omega)) _) fun j _ => Z.fades (by omega)
  have right := lim _ D (fun s => (S.generic_cl (fin s)).1) tD
    (fun s j h => S.exactAt (h.elim (fun _ => (high s j (by omega)).1) fun l => .ext (t s).rot (Z.exactAt s l).1 (Derived.exactAt_shift.2 (low s _ (by omega)).1)))
    fun j _ => ((Z.fades' j).add ((TendsToZeroENNReal.sum (T := .Icc (j + 1 - C) (j + 1 + C)) fun i m => small (j := i) (by grind)).mul C')).le fun s => by
      refine (Finset.sum_le_sum fun a _ => Cx.cohomologyLength_middle_le_add (o s) _ j).trans (Finset.sum_add_distrib.trans_le (add_le_add le_rfl ?_))
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc, Cx.cohomologyLength_shift]
      exact (ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 ((mul_comm ..).trans_le (bound ..))
  have := S.fibre.finiteTor
  obtain ⟨g, e⟩ := S.fibre.deg_surjective (-b)
  have near := right.sub left
  simp only [sub_sub_sub_cancel_right, sub_zero, tendsto_sub_nhds_zero_iff, Cx.cl_twist (Cx.isFin_of sheaf), Cx.cl_of sheaf] at near
  have near := ((ClassSpace.twist (-b)).continuous.tendsto _).comp near
  rw [ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero] at near
  exact mem_closure_of_tendsto near (.of_forall fun s => ⟨ClassSpace.twist g (E s).cl, by rw [ClassSpace.generic_twist, e, (S.generic_cl (fin s)).2]; rfl⟩)

end Setting
end GaussianCohomology.Extend

theorem RamanujanBound.Variety.Map.GenericFibre.denseRange {σ : Type} [_root_.Finite σ] {j : Map Y X} [j.Linear] {x : X.System (Option σ)} {t : σ → K} (h : j.GenericFibre x t)
    {i : R →ₒ[k] R'} (r : IsRational K i) : DenseRange (ClassSpace.generic j i.alg) := by
  let I : Ideal X.A := X.torsion X.A
  let J := I.map j.ring
  let j' := (j.comp (Y.cutMap J)).toCut I fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)
  have : j'.Linear := ⟨Linear.commutes (f := j.comp (Y.cutMap J))⟩
  have h' : j'.GenericFibre (x.pullback (X.cutMap I)) t := h.cut (cuts_cutMap I) (cuts_cutMap J) rfl rfl fun _ => rfl
  have := Fintype.ofFinite σ
  have free : (X.cut I).torsion (X.cut I).A = ⊥ := eq_bot_iff.2 <| Ideal.Quotient.mk_surjective.forall.2 fun a m => Ideal.Quotient.eq_zero_iff_mem.2 fun b hb => by
    obtain ⟨n, e⟩ := m _ (Ideal.mem_map_of_mem _ hb)
    obtain ⟨l, e⟩ := (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := b ^ n * a)).1 e b hb
    exact ⟨l + n, by rwa [pow_add, mul_smul]⟩
  have le : J ≤ Y.torsion Y.A := Ideal.map_le_iff_le_comap.2 fun a m => Extend.map_torsion (f := j) j.ring.toSemilinearMap m
  have same : (Y.cutMap J).Identifies := .of_ray Y.polarises_pol (Y.polarises_pol.cut J) <| (Y.polarises_pol.eventually_torsion Y.O 0).mono fun n z =>
    ⟨fun a m => ⟨a, m, rfl⟩, fun a p b q e => sub_eq_zero.1 (z _ (by simpa using sub_mem p q) (le (Ideal.Quotient.eq.1 e))), fun _ m => m⟩
  refine .of_comp (g := ClassSpace.push (X.cutMap I)) ?_
  rw [show _ ∘ _ = ClassSpace.push (Y.cutMap J) ∘ ClassSpace.generic j' i.alg from funext (h.generic_push i.alg h' rfl rfl fun _ => rfl)]
  refine (Surjective.denseRange fun a => ⟨_, same.push_pull a⟩).comp (fun a => ?_) (ClassSpace.push _).continuous
  exact ClassSpace.mem_of_twist (A := (ClassSpace.generic j' i.alg).range.topologicalClosure) isClosed_closure (Y.cut J).ample_pol 0
    (fun M s => .of_forall fun _ => (Extend.Setting.mk h' r).mem_closure free (s.isSheaf.twist _)) a
