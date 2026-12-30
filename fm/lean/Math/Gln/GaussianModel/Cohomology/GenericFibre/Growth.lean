import Gln.GaussianModel.Cohomology.GenericFibre.Module
import Gln.GaussianModel.Cohomology.GenericFibre.Cech
import Gln.GaussianModel.Cohomology.Complexes.Basic
import Gln.GaussianModel.Cohomology.Rank.Tensor

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Topology Cut Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' : Type} [OpField R] [OpField R']

section
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

theorem null_iff_wt : moduleLength R M = 0 ↔ ∀ m : M, wt R m ≤ 0 := by
  refine ⟨fun h m => by simp [wt, rdim, nonpos_iff_eq_zero.1 ((moduleLength_submodule_le (R ∙ m)).trans h.le)], fun h => ?_⟩
  have := moduleLength_iSup_le fun m : M => R ∙ m
  rw [show ⨆ m : M, R ∙ m = ⊤ from eq_top_iff'.2 fun m => mem_iSup_of_mem m (mem_span_singleton_self m), moduleLength_top] at this
  exact nonpos_iff_eq_zero.1 (this.trans_eq (ENNReal.tsum_eq_zero.2 fun m => (moduleDim_eq_realDim ..).trans (ENNReal.ofReal_of_nonpos (h m))))

theorem wt_semi_le {φ : R →+* R'} (f : M →ₛₗ[φ] M') (m : M) : wt R' (f m) ≤ wt R m := by
  have := wt_map_le (Induced.lift (f.domRestrict (R ∙ m))) (Induced.of φ ⟨m, mem_span_singleton_self m⟩)
  rw [Induced.lift_of] at this
  exact this.trans ((realDim_le_of_injective _ (injective_subtype _)).trans Induced.realModuleDim_induced.le)

end

omit [Algebra k K] in
theorem map_torsion {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module Y.A N] {f : Variety.Map Y X} (φ : M →ₛₗ[f.ring] N) {m : M}
    (t : m ∈ X.torsion M) : φ m ∈ Y.torsion N := mem_torsion_iff_radical.2 <| f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <|
  Ideal.map_le_iff_le_comap.2 fun a h => (t a h).imp fun _ e => by simpa using congrArg φ e

variable [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R']

@[simps] def toPart (M : X.Rep R) (g : X.G) : M →ₗ[R] M.Part g :=
  ⟨⟨fun m => ⟨M.proj g m, M.proj_mem ..⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r m => Rep.Part.ext (Mod.proj_hom (M.op r) g m)⟩

@[simp] theorem toPart_val {M : X.Rep R} {g : X.G} (m : M.Part g) : toPart M g m.1 = m := Rep.Part.ext (M.proj_of_mem m.2)

namespace Setting
variable {S : Setting X Y R R'} {M N : X.Rep R} {M' N' : Y.Rep R'} {g : X.G} {c : ℝ}

def Over.Dense (φ : S.Over M M') : Prop := ∀ v : M', ∀ ε > 0, ∃ (y : R') (m : M), wt R' (v - y • φ.lin m) < ε

def Over.part (φ : S.Over M M') (g : X.G) {b : Y.G} (e : S.j.deg g = b) : M.Part g →ₛₗ[S.i.alg.toRingHom] M'.Part b :=
  ⟨⟨fun m => ⟨φ.lin m.1, e ▸ φ.mem m.2⟩, fun m n => Rep.Part.ext (map_add _ m.1 n.1)⟩, fun r m => Rep.Part.ext (φ.act r m.1)⟩

omit [IsScalarTower k K R'] in
theorem Over.exists_desc (φ : S.Over M M') (p : M ⟶ N) (s : Surjective p.hom) (z : ∀ m, p m = 0 → φ.lin m = 0) :
    ∃ ψ : S.Over N M', ∀ m, ψ.lin (p m) = φ.lin m := by
  obtain ⟨f, e⟩ : ∃ f : N →ₛₗ[S.j.ring] M', ∀ m, f (p m) = φ.lin m :=
    ⟨(p.hom.ker.liftQ φ.lin z).comp (p.hom.quotKerEquivOfSurjective s).symm.toLinearMap, fun m =>
      congrArg (p.hom.ker.liftQ φ.lin z) (p.hom.quotKerEquivOfSurjective_symm_apply s m)⟩
  refine ⟨⟨f, fun r => s.forall.2 fun m => by rw [← p.comm, e, e, φ.act], fun h => ?_⟩, e⟩
  obtain ⟨m, hm, rfl⟩ := Mod.exists_preimage p.mod h (s _)
  exact e m ▸ φ.mem hm

namespace Over.Dense
variable {φ : S.Over M M'} (h : φ.Dense)
include h

omit [IsScalarTower k K R'] in
theorem of_surjective {ψ : S.Over N N'} (p : M → N) (q : M' ⟶ N') (s : Surjective q.hom) (e : ∀ m, ψ.lin (p m) = q (φ.lin m)) : ψ.Dense :=
  s.forall.2 fun v ε pos => let ⟨y, m, l⟩ := h v ε pos
    ⟨y, p m, lt_of_le_of_lt (by simpa only [map_sub, map_smul, Rep.Hom.lin_apply, e] using wt_map_le q.lin (v - y • φ.lin m)) l⟩

omit [IsScalarTower k K R'] in
theorem null_quot (A : Submodule R' (M'.Part (S.j.deg g)))
    (z : ∀ (u : ℕ) m, wt R' (A.mkQ (φ.part (g + u • S.x.deg) (by simp) m)) ≤ 0) : moduleLength R' (M'.Part (S.j.deg g) ⧸ A) = 0 := by
  refine null_iff_wt.2 (A.mkQ_surjective.forall.2 fun v => le_of_forall_pos_lt_add fun ε pos => ?_)
  obtain ⟨y, m, l⟩ := h v.1 ε pos
  obtain ⟨u, w, mem, e⟩ := (S.fibre.eventually_homog φ.lin φ.mem g m).exists
  have l := (wt_map_le (A.mkQ ∘ₗ toPart M' _) _).trans_lt l
  have z := (wt_smul_le y _).trans (z u ⟨w, mem⟩)
  rw [show φ.part _ _ ⟨w, mem⟩ = toPart M' (S.j.deg g) (φ.lin m) from Rep.Part.ext e] at z
  simp only [LinearMap.comp_apply, map_sub, map_smul, toPart_val] at l
  simpa only [add_sub_cancel] using (wt_add_le ..).trans_lt (add_lt_add_of_le_of_lt z l)

omit [IsScalarTower k K R'] in
theorem negligible (n : negligible X R M) : negligible Y R' M' := S.fibre.deg_surjective.forall.2 fun g => h.null_quot _ fun u m => by
  exact (wt_semi_le ((torsionPart M _).mapQ (torsionPart M' _) (φ.part (g + u • S.x.deg) (by simp)) fun _ => map_torsion φ.lin) (mkQ _ m)).trans (null_iff_wt.1 (n _) _)

theorem eventually_le (l : .ofReal c < moduleLength R' (M'.Part (S.j.deg g))) :
    ∀ᶠ u : ℕ in atTop, .ofReal (c * vol (Fintype.card S.σ) u) ≤ moduleLength R (M.Part (g + u • S.x.deg)) := by
  classical
  let f (u : ℕ) := φ.part (g + u • S.x.deg) (b := S.j.deg g) (by simp)
  let mono {n} (s : _root_.Sym (Option S.σ) n) : K := (s.1.map fun a => a.elim 1 S.t).prod
  have mul {n} (s : _root_.Sym (Option S.σ) n) {u v} (m : v ∈ Set.range (f u)) : algebraMap K R' (mono s) • v ∈ Set.range (f (n + u)) := by
    obtain ⟨s, rfl⟩ := s
    change algebraMap K R' (s.map fun a => a.elim 1 S.t).prod • v ∈ _
    induction s using Multiset.induction with
    | empty => rw [show Multiset.card 0 + u = u by simp]; simpa using m
    | cons a s ih =>
      obtain ⟨w, e⟩ := ih
      refine ⟨⟨S.x.val a • w.1, M.smul_mem' (S.x.mem a) w.2 (by rw [Multiset.card_cons]; module)⟩, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_smul, ← e, algebraMap_smul]
      exact Rep.Part.ext (show φ.lin (_ • w.1) = _ • φ.lin w.1 by simp [S.fibre.ring_val])
  have dir : Monotone fun u => Set.range (f u) := monotone_nat_of_le_succ fun u v m => by
    rw [add_comm u]; simpa [mono, Sym.coe_replicate] using mul (.replicate 1 none) m
  obtain ⟨c', -, lt, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  rw [moduleLength_eq_add_quotient (span R' (⋃ u, Set.range (f u))), h.null_quot _ fun u m => by
    rw [mkQ_apply, (Quotient.mk_eq_zero _).2 (subset_span (Set.mem_iUnion_of_mem u (Set.mem_range_self m))), wt_zero], add_zero] at l
  obtain ⟨B, le, ⟨b, rfl⟩, l⟩ : ∃ B ≤ span R' (⋃ u, Set.range (f u)), B.FG ∧ .ofReal c' < moduleLength R' B := by by_contra! c; exact l.not_ge (moduleLength_le_of_fg c)
  obtain ⟨s, sub, le⟩ := subset_span_finite_of_subset_span (span_le.1 le)
  obtain ⟨v, sub⟩ := dir.directed_le.exists_mem_subset_of_finset_subset_biUnion sub
  have l := (ENNReal.ofReal_lt_ofReal_iff'.1 ((l.trans_le (moduleLength_mono (span_le.2 le))).trans_eq (moduleDim_eq_realDim ..))).1
  rw [← map_add_atTop_eq_nat v, eventually_map]
  filter_upwards [eventually_vol_le (Fintype.card S.σ) v (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1] with n le
  by_cases fin : moduleLength R (M.Part (g + (n + v) • S.x.deg)) = ⊤; · simp [fin]
  have : FinDim R _ := ⟨fin⟩
  have : Module.Finite k (span k (.range (@mono n))) := .span_of_finite k (Set.finite_range _)
  have key := finrank_mul_realDim_span_le S.rational.indep (span k (.range (@mono n))) (f (n + v)) s fun m hm _ hc => by
    refine closure_induction (p := fun c _ => algebraMap K R' c • m ∈ Set.range (f (n + v))) ⟨0, (LinearMap.map_zero _).trans (by simp)⟩
      (fun _ _ _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by simp only [map_add, p, q, add_smul]⟩) ?_ hc
    rintro c _ ⟨s, rfl⟩
    obtain ⟨w, e⟩ := mul s (sub hm)
    exact ⟨algebraMap k R c • w, by rw [map_smulₛₗ, e, smul_smul]; simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]⟩
  rw [finrank_span_eq_card (S.fibre.vars.linearIndependent n), Sym.card_sym_eq_choose, Fintype.card_option, Nat.succ_add_sub_one, ← Nat.choose_symm_add] at key
  refine ENNReal.ofReal_le_of_le_toReal (le.trans (le_trans ?_ key))
  rw [mul_comm _ (rdim ..)]
  refine mul_le_mul l.le (le_trans ?_ (Nat.pow_le_choose ..)) (vol_nonneg ..) realModuleDim_nonneg
  unfold vol; gcongr; omega

end Over.Dense

theorem dense_toGen (M : X.Rep R) : (S.toGen M).Dense := fun v _ pos => let ⟨y, m, _, l⟩ := S.exists_near v pos; ⟨y, m, l⟩

theorem wt_of_injective {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (i : Function.Injective f) (m : M) :
    wt R (f m) = wt R m := by rw [wt, wt, realModuleDim_congr (equivMapOfInjective f i _), map_span, Set.image_singleton]

variable (S)

set_option backward.isDefEq.respectTransparency false in
theorem exists_dense (T : ShortComplex (X.Rep R)) : ∃ φ : S.Over T.homology (T.map S.gen).homology, φ.Dense := by
  obtain ⟨φ, e⟩ : ∃ φ : S.Over T.cycles (T.map S.gen).cycles, ∀ m, (T.map S.gen).iCycles (φ.lin m) = (S.toGen _).lin (T.iCycles m) :=
    have z : S.gen.map T.iCycles ≫ S.gen.map T.g = 0 := by rw [← S.gen.map_comp]; simp
    ⟨(S.toGen _).comp ((T.map S.gen).liftCycles _ z), fun m => congr($((T.map S.gen).liftCycles_i _ z) _).trans (S.map_toGen _ m)⟩
  have inj := (mono_rep (T.map S.gen).iCycles).1 inferInstance
  have d : φ.Dense := fun v ε pos => by
    obtain ⟨y, m, -, z, l⟩ := S.exists_cycle T.g (v := (T.map S.gen).iCycles v) (ε := ε) (by
      rwa [show S.gen.map T.g ((T.map S.gen).iCycles v) = 0 from congr($((T.map S.gen).iCycles_g) v), wt_zero])
    obtain ⟨m, rfl⟩ := ((exact_rep ⟨_, _, T.iCycles_g⟩).1 (ShortComplex.exact_of_f_is_kernel _ T.cyclesIsKernel) m).1 z
    exact ⟨y, m, by rwa [← wt_of_injective (T.map S.gen).iCycles.lin inj, map_sub, map_smul, Rep.Hom.lin_apply, Rep.Hom.lin_apply, e]⟩
  obtain ⟨ψ, q⟩ := (φ.comp (T.map S.gen).homologyπ).exists_desc T.homologyπ ((epi_rep _).1 inferInstance) fun m z => by
    obtain ⟨m, rfl⟩ := ((exact_rep ⟨_, _, T.toCycles_comp_homologyπ⟩).1 (ShortComplex.exact_of_g_is_cokernel _ T.homologyIsCokernel) m).1 z
    have : φ.lin (T.toCycles m) = (T.map S.gen).toCycles ((S.toGen _).lin m) :=
      inj ((e _).trans (congr((S.toGen _).lin ($(T.toCycles_i) m)).trans (congr($((T.map S.gen).toCycles_i) _).trans (S.map_toGen _ m)).symm))
    exact congr((T.map S.gen).homologyπ $this).trans congr($((T.map S.gen).toCycles_comp_homologyπ) _)
  exact ⟨ψ, d.of_surjective (T.homologyπ ·) (T.map S.gen).homologyπ ((epi_rep _).1 inferInstance) q⟩

theorem exists_dense_image (u : M ⟶ N) : ∃ φ : S.Over (.image u) (.image (S.gen.map u)), φ.Dense :=
  (((S.toGen M).comp (Variety.Rep.toImage (S.gen.map u))).exists_desc (Variety.Rep.toImage u) u.hom.surjective_rangeRestrict fun m z =>
    Subtype.ext ((S.map_toGen u m).trans (congr((S.toGen N).lin $z.1).trans (map_zero _)))).imp
      fun _ => (dense_toGen M).of_surjective (Variety.Rep.toImage u ·) (Variety.Rep.toImage (S.gen.map u)) (S.gen.map u).hom.surjective_rangeRestrict

theorem exists_twist (M : X.Rep R) (g : X.G) : ∃ e : S.gen.obj (M.twist g) ≅ (S.gen.obj M).twist (S.j.deg g), ∀ m, e.hom ((S.toGen _).lin m) = (S.toGen M).lin m :=
  (S.isGen (M.twist g)).exists_iso (N' := (S.gen.obj M).twist (S.j.deg g))
    (ψ := ⟨(S.toGen M).lin, (S.toGen M).act, fun h => by simpa using (S.toGen M).mem h⟩) ⟨(S.isGen M).span, (S.isGen M).lift⟩

theorem bijective_smul (s : X.Form) (b : Bijective fun m : M => s.val • m) : Bijective fun v : S.gen.obj M => S.j.ring s.val • v := by
  obtain ⟨e, h⟩ := S.exists_twist M s.deg
  have := Variety.Rep.bijective_iso (S.gen.mapIso (Variety.Rep.isoOfBijective (M.mul s) b) ≪≫ e)
  rwa [(S.isGen M).hom_ext (u := Iso.hom _) (v := (S.gen.obj M).mul ⟨_, _, S.j.map_mem s.mem⟩) fun m =>
    congr(e.hom $(S.map_toGen (M.mul s) m)).trans ((h _).trans ((S.toGen M).lin.map_smulₛₗ ..))] at this

variable [X.Projective] [Y.Projective]

instance : Derived.Derives (negligible X R) (negligible Y R') S.gen := ⟨fun K h j => (S.exists_dense (K.sc j)).choose_spec.negligible (h j)⟩

abbrev cx : Cx X R ⥤ Cx Y R' := Derived.derive _ _ S.gen

variable {E : Cx X R} {j : ℤ}

theorem exactAt (h : E.ExactAt j) : (S.cx.obj E).ExactAt j := (S.exists_dense (E.cx.sc j)).choose_spec.negligible h

theorem nonempty_twist (E : Cx X R) (g : X.G) : Nonempty (S.cx.obj ((Cx.twist X R g).obj E) ≅ (Cx.twist Y R' (S.j.deg g)).obj (S.cx.obj E)) := by
  choose e h using (S.exists_twist · g)
  exact ⟨(Cx.Q Y R').mapIso ((NatIso.mapHomologicalComplex (F := twistF R g ⋙ S.gen) (G := S.gen ⋙ twistF R' (S.j.deg g))
    (NatIso.ofComponents e fun {M N} u => (S.isGen _).hom_ext fun m =>
      congr((e N).hom $(S.map_toGen (Variety.Rep.twistMap u g) m)).trans ((h N _).trans (congr(S.gen.map u $(h M m)).trans (S.map_toGen u m)).symm)) _).app E.cx)⟩

theorem eventually_le_cohomologyLength (l : .ofReal c < (S.cx.obj E).hl (S.j.deg g) j) :
    ∀ᶠ u : ℕ in atTop, .ofReal (c * vol (Fintype.card S.σ) u) ≤ E.hl (g + u • S.x.deg) j := by
  obtain ⟨L, p, ⟨e⟩⟩ := exists_cech (fun M => (∀ a, M.Good a) ∧ ∀ b, (S.gen.obj M).Good b)
    (fun a m g h M b => ⟨fun _ => Mod.good_of_chart (Ideal.le_radical m) b,
      fun _ => Mod.good_of_chart (S.fibre.irr_le (Ideal.mem_map_of_mem _ m)) (S.bijective_smul ⟨g, a, h⟩ b)⟩)
    (fun _ _ _ _ e a b => ⟨fun g => good_of_split e (a.1 g) (b.1 g), fun g => by
      have e := congrArg S.gen.map e
      rw [S.gen.map_add, S.gen.map_comp, S.gen.map_comp, S.gen.map_id] at e
      exact good_of_split e (a.2 g) (b.2 g)⟩) E
  rw [Cx.cohomologyLength_congr (S.cx.mapIso e), Derived.derive_obj, Cx.cohomologyLength_eq_length_homology fun n => (p n).2 _] at l
  simp only [Cx.cohomologyLength_congr e, Cx.cohomologyLength_eq_length_homology fun n => (p n).1 _]
  exact (S.exists_dense (L.sc j)).choose_spec.eventually_le l

end Setting
end GaussianCohomology.Extend
