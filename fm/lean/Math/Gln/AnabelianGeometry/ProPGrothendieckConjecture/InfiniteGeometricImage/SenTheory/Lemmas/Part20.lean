import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Filter
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} {I : Type} [LinearOrder I] [OrderBot I]
theorem embedding_condition_iSup {M : I → IntermediateField (Qb p) F} {X : I → ResidueDisc₂ F} (h : ∀ n, IsDiscParameter₂ v D (M n) (X n) s) (s0 : s ≠ 0) (e : ∀ n, HasIsometricExpansion v (M n) (X n).A s) (mo : Monotone fun n => (X n).A) (u : ∀ a, a ∈ L ↔ ∃ n, a ∈ M n) :
    HasIsometricExpansion v L (⨆ n, (X n).A) s := by
  have i := @Subring.mem_iSup_of_directed _ _ _ _ _ mo.directed_le
  choose m φ x y using fun n => (e n).2.2.2
  have k : ∀ n n' (l : n ≤ n') a o, φ n ⟨a, o⟩ = φ n' ⟨a, mo l o⟩ := fun n n' l a o => ringHom_powerSeries_ext (h n) s0 (m n) _ ((φ n').comp (Subring.inclusion (mo l))) (x n) (x n') (fun a c z => ((y n a).1 c z).trans ((y n' _).1 c z).symm) _
  choose N hN using fun a : (⨆ n, (X n).A : Subring F) => i.1 a.2
  have q : ∀ a n o, φ (N a) ⟨a, hN a⟩ = φ n ⟨a, o⟩ := fun a n o => (k _ _ (le_max_left _ n) _ _).trans (k _ _ (le_max_right _ n) _ _).symm
  have l := fun a b => mo (le_max_left (N a) (N b)) (hN a)
  have r := fun a b => mo (le_max_right (N a) (N b)) (hN b)
  refine ⟨fun a o => (u a).2 ((i.1 o).imp fun n => (e n).1 a), fun c o => i.2 ⟨⊥, (e ⊥).2.1 c o⟩, fun a o => ?_, i.2 ⟨⊥, m ⊥⟩,
    { toFun := fun a => φ (N a) ⟨a, hN a⟩
      map_one' := map_one (φ _)
      map_zero' := map_zero (φ _)
      map_mul' := fun a b => by rw [q a _ (l a b), q b _ (r a b), ← map_mul]; exact q _ _ _
      map_add' := fun a b => by rw [q a _ (l a b), q b _ (r a b), ← map_add]; exact q _ _ _ }, x _, fun a => y _ ⟨a, hN a⟩⟩
  obtain ⟨n, o⟩ := (u a).1 o
  obtain ⟨b, b1, b2, b3⟩ := (e n).2.2.1 a o
  exact ⟨b, i.2 ⟨n, b1⟩, b2, i.2 ⟨n, b3⟩⟩
theorem smooth_field_of_monotone_union (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hv : IsNonarchimedean v) {M : I → IntermediateField (Qb p) F} (h : ∀ n, IsSmoothWithCoordinate v D (M n) s) (mo : Monotone M) (u : ∀ a, a ∈ L ↔ ∃ n, a ∈ M n) : IsSmoothWithCoordinate v D L s := by
  classical
  have p1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  have le : ∀ n, M n ≤ L := fun n a o => (u a).2 ⟨n, o⟩
  have r1 : ∀ {b : F} {n}, n ≠ 0 → v (b ^ n) ≤ 1 → v b ≤ 1 := fun n o => (pow_le_one_iff_of_nonneg (v.nonneg _) n).1 (v.map_pow _ _ ▸ o)
  refine ⟨⟨le ⊥ (h ⊥).1.1, (h ⊥).1.2.1, fun b o => ((u b).1 o).elim fun n => (h n).1.2.2 b⟩, fun A => ?_, fun a a1 x => ?_, (h ⊥).2.2.2.1, fun a o => ((u a).1 o).elim fun n o => ((h n).2.2.2.2 a o).imp_left (le n ·)⟩
  · choose N hN using fun a : L => (u a).1 a.2
    obtain ⟨E, ϖ, e1, e2, e3⟩ := (h (A.sup N)).2.1 (A.attach.image fun a : A => (⟨a.1.1, mo (Finset.le_sup (f := N) a.2) (hN a.1)⟩ : M (A.sup N)))
    exact ⟨E, ϖ, e1.trans (le _), fun a m => e2 _ (Finset.mem_image_of_mem _ (A.mem_attach ⟨a, m⟩)), e3⟩
  have k : ∀ j n, ∀ a ∈ M n, v a ≤ 1 → ∀ b ∈ L, v (a - b ^ p ^ j) < 1 → ∃ b ∈ M n, v (a - b ^ p ^ j) < 1 := fun j n => by
    induction j with
    | zero => exact fun a m _ _ _ _ => ⟨a, m, by simp⟩
    | succ j ih =>
      intro a m a1 b o x
      obtain ⟨n', o'⟩ := (u b).1 o
      rw [pow_succ, pow_mul] at x
      obtain ⟨c, c1, c2⟩ : ∃ c ∈ M n, v (a - c ^ p) < 1 := by
        by_contra! y
        exact (((s0_der hv hc (h (max n n')) a (mo (le_max_left _ _) m) a1).2 ((s0_der hv hc (h n) a m a1).1 ⟨m, a1, y⟩)).2.2 _ (pow_mem (mo (le_max_right _ _) o') _)).not_gt x
      have c3 := r1 hp.out.ne_zero (st_of_sub hv c2 a1)
      have b3 := r1 hp.out.ne_zero (st_of_sub hv x a1)
      have y := (st_bin hv (p := p) ((s0_sub hv c _).trans (max_le c3 b3)) b3).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) p1 b3)
      have z : v ((c - b ^ p ^ j) ^ p) < 1 := by
        refine (congrArg v ?_).trans_lt ((s0_sub hv _ _).trans_lt (max_lt ((s0_sub hv _ _).trans_lt (max_lt x c2)) y))
        rw [sub_add_cancel]; ring
      obtain ⟨d, d1, d2⟩ := ih c c1 c3 b o ((pow_lt_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (v.map_pow _ _ ▸ z))
      exact ⟨d, d1, by rw [pow_succ, pow_mul]; exact st_tr hv c2 ((st_pow hv c3 (st_of_sub hv d2 c3) p).trans_lt d2)⟩
  obtain ⟨b, o, y⟩ := x 0
  rw [pow_zero, pow_one] at y
  obtain ⟨n, o'⟩ := (u b).1 o
  refine (h n).2.2.1 a a1 fun j => ?_
  obtain ⟨c, c1, c2⟩ := x j
  obtain ⟨d, d1, d2⟩ := k j n b o' (st_of_sub hv y a1) c c1 (st_tr hv (v.map_sub a b ▸ y) c2)
  exact ⟨d, d1, st_tr hv y d2⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p}
def zi (L : IntermediateField (Qb p) X.Ω) : (X.Ω ≃ₐ[L] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup _).subtype.comp (galEquivFixingSubgroup (L.restrictScalars ℚ_[p])).toMonoidHom
theorem z_gal {L : IntermediateField (Qb p) X.Ω} {t} (tr : Transcendental (Qb p) t) (m : t ∈ L) : IsGalois L X.Ω := by
  have := MarkedLine.isAlgebraic_over_simple_adjoin X.dim tr
  have : Algebra.IsAlgebraic L X.Ω := ⟨fun a => (this.1 a).ringHom_of_comp_eq (inclusion (adjoin_simple_le_iff.2 m)).toRingHom (RingHom.id _) (RingHom.injective _) rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  exact isGalois_of_isAlgClosed_charZero L X.Ω
theorem exists_kummer_step_of_degree_prime {L : IntermediateField (Qb p) X.Ω} [IsGalois L X.Ω] (C : Subgroup (X.Ω ≃ₐ[L] X.Ω)) (o : IsOpen (C : Set (X.Ω ≃ₐ[L] X.Ω))) (n : C ≠ ⊤) {e : ℕ} (h : ∀ g, g ^ p ^ e ∈ C) :
    ∃ (ζ : Qb p) (y : X.Ω) (σ : X.Ω ≃ₐ[L] X.Ω), IsPrimitiveRoot ζ p ∧ y ≠ 0 ∧ y ^ p ∈ L ∧ σ y = ζ • y ∧ ∀ g ∈ C, g y = y := by
  have : Finite (_ ⧸ C) := Subgroup.quotient_finite_of_isOpen _ o
  have : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let π := QuotientGroup.mk' C.normalCore
  have P : IsPGroup p (_ ⧸ C.normalCore) := fun q => q.inductionOn' fun g => ⟨e, (QuotientGroup.eq_one_iff _).2 fun b => by rw [← conj_pow]; exact h _⟩
  have := P.isNilpotent
  obtain ⟨M, cM, le⟩ := (eq_top_or_exists_le_coatom (C.map π)).resolve_left fun e => n (by
    have := congrArg (Subgroup.comap π) e
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 C.normalCore_le, Subgroup.comap_top] at this)
  have nM := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent cM
  obtain ⟨d, d1, d2⟩ : ∃ d, π d ∉ M ∧ π d ^ p ∈ M := by
    by_contra! k
    refine cM.1 (eq_top_iff.2 fun q _ => q.inductionOn' fun g => by_contra fun a => ?_)
    have : ∀ i, π (g ^ p ^ i) ∉ M := fun i => i.rec (by rw [pow_zero, pow_one]; exact a) fun i b => by rw [pow_succ, pow_mul, map_pow]; exact k _ b
    obtain ⟨i, b⟩ := P (π g)
    exact this i (by rw [map_pow, b]; exact one_mem M)
  let K := M.comap π
  have CK : C ≤ K := Subgroup.map_le_iff_le_comap.1 le
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let σ : Module.End (Qb p) X.Ω := (d.restrictScalars (Qb p)).toLinearMap
  have s1 : ∀ n b, (σ ^ n) b = (d ^ n) b := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i => exact fun b => by rw [pow_succ, pow_succ]; exact i _
  let S := ((fixedField K).restrictScalars (Qb p)).toSubmodule
  have mS : ∀ b, b ∈ S ↔ ∀ g ∈ K, g b = b := fun b => mem_fixedField_iff _ _
  have hS : ∀ b ∈ S, σ b ∈ S := fun b m => (mS _).2 fun g k => show g (d b) = d b by
    simpa using congrArg d ((mS b).1 m _ ((inferInstance : K.Normal).conj_mem' g k d))
  obtain ⟨ζ, h1, y, h2, h3, h4⟩ : ∃ ζ : Qb p, IsPrimitiveRoot ζ p ∧ ∃ y ∈ S, y ≠ 0 ∧ d y = ζ • y := by
    by_contra! H
    refine d1 ((InfiniteGalois.fixingSubgroup_fixedField ⟨K, K.isClosed_of_isOpen (Subgroup.isOpen_mono CK o)⟩).le fun a => sub_eq_zero.1
      (eq_zero_of_aeval_prod_X_sub_C_eq_zero₂ σ _ hS (primitiveRoots p _) (fun c hc y hy e => by_contra fun y0 => H c ((mem_primitiveRoots hp.out.pos).1 hc) y hy y0 e) (σ a - a) (sub_mem (hS a a.2) a.2) ?_))
    have e1 : σ a - a = Polynomial.aeval σ (Polynomial.X - 1 : Polynomial (Qb p)) a.1 := by simp
    rw [← Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz, e1, ← Module.End.mul_apply, ← map_mul, Polynomial.cyclotomic_prime_mul_X_sub_one,
      map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply, s1, (mS a).1 a.2 _ (show π (d ^ p) ∈ M from map_pow π d p ▸ d2)]
    exact sub_self _
  refine ⟨ζ, y, d, h1, h3, ?_, h4, fun g k => (mS y).1 h2 g (CK k)⟩
  have KS : K ≤ MulAction.stabilizer _ (y ^ p) := fun g k => show g _ = _ by rw [map_pow, (mS y).1 h2 g k]
  have := (Subgroup.isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective _) cM).2 _ (KS.lt_of_ne fun e => d1 (e.ge (show d _ = _ by rw [map_pow, h4, _root_.smul_pow, h1.pow_eq_one, one_smul])))
  obtain ⟨x, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (y ^ p)).2 fun g => this.ge trivial
  exact e ▸ x.2
end ProPGrothendieck.SO.G
