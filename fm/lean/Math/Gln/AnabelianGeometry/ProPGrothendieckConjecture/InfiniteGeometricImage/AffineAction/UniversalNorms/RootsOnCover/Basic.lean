import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.UnipotentLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RankOneNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F Polynomial Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
theorem rk_det {F V : Type} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {A : End F V} {r : ℕ} {c : Fin r → F} (h : ∀ a : F, LinearMap.det (a • 1 - A) = ∏ i, (a - c i)) (P : F[X]) :
    LinearMap.det (aeval A P) = ∏ i, P.eval (c i) := by
  obtain rfl : finrank F V = r := by
    rw [← A.charpoly_natDegree, show A.charpoly = ∏ i, (X - C (c i)) from Polynomial.funext fun a => by rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, h]; simp [eval_prod]]
    simp
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | mem _ m =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := m
    · simp [Algebra.algebraMap_eq_smul_one]
    · rw [show aeval A (X + C a) = (-1 : F) • ((-a) • 1 - A) by simp [Algebra.algebraMap_eq_smul_one], LinearMap.det_smul, h, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      simp [add_comm]
  | one => simp
  | mul _ _ _ _ a b => simp [a, b, Finset.prod_mul_distrib]
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {U O B : Subgroup Y.Q} {t u : MulAut Y.Q} {l : Y.Q → ℂ_[p]} {k : ℕ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem liesOverRationalPointOutside_pow_mul_conj (o : IsOpen (U : Set Y.Q)) (kb : Kb U u B) {r} {c : Fin r → U} (h : SO.U.HasRootsOnCharacters U u B c) (M : ℕ) (q : U) : SO.U.HasRootsOnCharacters U (u ^ M * conj q.1) B fun i => c i ^ M * q := fun k' ψ A a e cψ n z on => by
  obtain ⟨κ, A₀, e₀, on₀⟩ := t1_ex kb z
  have := (t1_fd o cψ n).1
  have i (M : ℕ) (y) : (κ^[M] y).1 = (u ^ M) y := M.rec rfl fun M i => by rw [Function.iterate_succ_apply', e₀, i, pow_succ']; rfl
  obtain rfl : k' = κ^[M] ∘ fun y => q * y * q⁻¹ := funext fun y => Subtype.ext ((e y).trans (i M (q * y * q⁻¹)).symm)
  have := rk_det (fun a => h κ ψ A₀ a e₀ cψ n z on₀) (C a - C (ψ q) * X ^ M)
  rw [gi_uniq on (gi_mul (t1_op on₀ M) (twistedLift_conj q))]
  rw [map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at this
  exact this.trans (Finset.prod_congr rfl fun i _ => by rw [eval_sub, eval_mul, eval_pow, eval_C, eval_C, eval_X, map_mul, map_pow, mul_comm])
theorem rk_cl {S : Set (Y.Q → ℂ_[p])} (h : ∀ f ∈ S, IsZeroExtendedHom U f) {y} : y ∈ Subgroup.closure {y ∈ U | ∀ f ∈ S, f y = 0} ↔ y ∈ U ∧ ∀ f ∈ S, f y = 0 := ⟨fun m => by
  induction m using Subgroup.closure_induction with
  | mem _ m => exact m
  | one => exact ⟨one_mem _, fun f a => form_apply_one_eq_zero (h f a)⟩
  | mul _ _ _ _ a b => exact ⟨mul_mem a.1 b.1, fun f c => by rw [(h f c).2.2 _ a.1 _ b.1, a.2 f c, b.2 f c, add_zero]⟩
  | inv _ _ a => exact ⟨inv_mem a.1, fun f c => by rw [form_apply_inv (h f c) a.1, a.2 f c, neg_zero]⟩, fun m => Subgroup.subset_closure m⟩
theorem mem_saturatedLogarithmImage_iff {y} : y ∈ SaturatedLogarithmImage D U ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ t ∈ D, lg t l = 0) → l y = 0 := by
  simpa only [SaturatedLogarithmImage, Set.mem_ofPred_eq, and_imp] using rk_cl (U := U) (S := {l | IsZeroExtendedHom U l ∧ ∀ t ∈ D, lg t l = 0}) (y := y) fun _ => And.left
theorem rk_st : IsSaturatedLatticePreimage U (SaturatedLogarithmImage D U) := fun _ => ⟨fun a => ⟨(mem_saturatedLogarithmImage_iff.1 a).1, fun _ _ z => z _ a⟩, fun a => mem_saturatedLogarithmImage_iff.2 ⟨a.1, fun l h w => a.2 l h fun _ m => (mem_saturatedLogarithmImage_iff.1 m).2 l h w⟩⟩
theorem form_apply_eq_of_log_eq_zero (g : ∃ N, IsUnipotentLogarithm U t N) (h : IsZeroExtendedHom U l) (z : lg t l = 0) (y) : l (t y) = l y := by
  obtain ⟨_, m, g, -⟩ := g
  have e : ((pb t - 1) ^ (m + 1)) l = 0 := by rw [pow_succ', End.mul_apply, g l h]; exact map_zero _
  let w : ℂ_[p][X] := ∑ i ∈ Finset.range (m + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • X ^ i
  obtain ⟨a, b, c⟩ := (irreducible_X.coprime_iff_not_dvd.2 (show ¬ X ∣ w by simp [w, X_dvd_iff, Finset.sum_range_succ'])).pow_left (m := m)
  have := congrArg (fun P => aeval (pb t - 1) (P * X) l y) c
  rw [fd_log e, show ∑ i ∈ Finset.range (m + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb t - 1) ^ (i + 1) = aeval (pb t - 1) (w * X) by simp [w, Finset.sum_mul, pow_succ]] at z
  simp only [add_mul, mul_assoc, ← pow_succ, map_add, map_mul _ a, map_mul _ b, map_pow, aeval_X, LinearMap.add_apply, End.mul_apply, e, z, map_zero, one_mul, add_zero] at this
  exact sub_eq_zero.1 this.symm
theorem trivialMod_saturatedLogarithmImage (m : t ∈ D) (c : Continuous t) (e : IsOpenInvariant t U) (g : ∃ N, IsUnipotentLogarithm U t N) : Kb U t (SaturatedLogarithmImage D U) := ⟨c, fun y => ⟨e.2 y, fun a => mem_saturatedLogarithmImage_iff.2 ⟨mul_mem ((e.2 y).2 a) (inv_mem a), fun l h z => by
  rw [h.2.2 _ ((e.2 y).2 a) _ (inv_mem a), form_apply_inv h a, form_apply_eq_of_log_eq_zero g h (z t m), add_neg_cancel]⟩⟩⟩
theorem eventually_prime_pow_stabilizes (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (U : Set Y.Q)) : ∀ᶠ i in atTop, IsOpenInvariant (t ^ p ^ i) U := let ⟨_, b, c⟩ := exists_cr_le_of_isOpen o
  (eventually_pow_prime_pow_apply_mul_inv_mem s c).mono fun i a => ⟨o, fun y => by rw [← inv_mul_cancel_right ((t ^ p ^ i) y) y, U.mul_mem_cancel_left (b (a y))]⟩
theorem rk_lp (g : ∃ N, IsUnipotentLogarithm U t N) (n : ℕ) : ∃ N, IsUnipotentLogarithm U (t ^ n) N := isUnipotentOnForms_iff_exists_log.1 (isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 g) n)
theorem rk_up (le : O ≤ U) (c : Continuous t) (e : IsOpenInvariant t U) (e' : IsOpenInvariant t O) (g : ∃ N, IsUnipotentLogarithm O t N) : ∃ N, IsUnipotentLogarithm U t N := isUnipotentOnForms_iff_exists_log.1 (t1_up c e e' le (isUnipotentOnForms_iff_exists_log.2 g))
theorem virtuallyUnipotent_of_forall_characteristic (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (h : ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (t ^ n) N) : PrimePowerUnipotentOnLayers t := fun O c => by
  obtain ⟨n, n0, g⟩ := h O c
  obtain ⟨M, cM, le⟩ := exists_Cr_subset_of_isOpen Y (c.1.inter (isOpen_frattini_of_isOpen (p := p) c.1)) ⟨O.one_mem, fun _ => form_map_one_eq_zero⟩
  obtain ⟨i, a⟩ := (eventually_pow_prime_pow_apply_mul_inv_mem s cM).exists
  obtain ⟨_, m, g, -⟩ := rk_lp g (p ^ i)
  rw [← pow_mul, mul_comm, pow_mul] at g
  refine ⟨i, isUnipotentOnForms_iff_exists_log.1 (eqOnHomology_unipotent_of_pow (continuous_coe_pow s.1 _) c n0 g fun f o => funext fun y => (em (y ∈ O)).elim (fun b => ?_) fun b => ((isForm_comp_of_isOpenInvariant o (continuous_coe_pow s.1 _) (Ke_of_Cr c (continuous_coe_pow s.1 _))).2.1 y b).trans (o.2.1 y b).symm)⟩
  rw [Function.comp_apply, ← inv_mul_cancel_right ((t ^ p ^ i) y) y, o.2.2 _ (le (a y)).1 _ b, (le (a y)).2 f o, zero_add]
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (U : Set Y.Q))
include hD o
theorem saturatedLogarithmImage_mono (le : U ≤ O) : SaturatedLogarithmImage D U ≤ SaturatedLogarithmImage D O := fun y m => mem_saturatedLogarithmImage_iff.2 ⟨le (mem_saturatedLogarithmImage_iff.1 m).1, fun l h z => (Set.indicator_of_mem (mem_saturatedLogarithmImage_iff.1 m).1 l).symm.trans
  ((mem_saturatedLogarithmImage_iff.1 m).2 _ (Ho_indicator_and_eq_zero_of_restrict h o le).1 fun t a => by rw [lg_indicator₂ (hD t a).1 o, z t a, Set.indicator_zero'])⟩
theorem logWord_indicator_comm (w : List D) (l : Y.Q → ℂ_[p]) : w.foldr (lg ·.1) (Set.indicator U l) = Set.indicator U (w.foldr (lg ·.1) l) := w.rec rfl fun t _ i => (congrArg _ i).trans (lg_indicator₂ (hD _ t.2).1 o _)
theorem rk_w (w : List D) : ∃ S : End ℂ_[p] (formSubmodule (p := p) U), ∀ l, (S l).1 = w.foldr (lg ·.1) l := w.rec ⟨1, fun _ => rfl⟩ fun t _ ⟨S, a⟩ => let ⟨T, b, _⟩ := exists_log_end_formSubmodule (hD _ t.2).1 o; ⟨T * S, fun l => (b _).trans (congrArg _ (a l))⟩
theorem rk_ho (h : IsZeroExtendedHom U l) (w : List D) : IsZeroExtendedHom U (w.foldr (lg ·.1) l) := let ⟨S, a⟩ := rk_w hD o w; a ⟨l, h⟩ ▸ (S _).2
theorem logWord_eq_zero_of_lt_length (mx : Mx D k) (h : IsZeroExtendedHom U l) {w : List D} (n : k < w.length) : w.foldr (lg ·.1) l = 0 := let ⟨O, b, c⟩ := exists_cr_le_of_isOpen o
  (Ho_indicator_and_eq_zero_of_restrict (rk_ho hD o h w) c.1 b).2 fun y m => (Set.indicator_of_mem m _).symm.trans (congrFun ((logWord_indicator_comm hD c.1 w l).symm.trans (by_contra fun z => n.not_ge ((mx _).2 ⟨O, c, w, _, rfl, (Ho_indicator_and_eq_zero_of_restrict h c.1 b).1, z⟩))) y)
theorem rk_sk (hI : IsIntersectionPairingFamily I) {y} (a : y ∈ U) (w : List D) : ∀ z ∈ U, w.foldr (lg ·.1) (zC p ∘ I U y) z = -(w.map (·⁻¹)).reverse.foldr (lg ·.1) (zC p ∘ I U z) y := by
  induction w with
  | nil => exact fun z _ => (congrArg (zC p) ((hI U o).2.1 y z)).trans (map_neg _ _)
  | cons t w ih =>
    intro z b
    obtain ⟨S, e⟩ := rk_w hD o (w.map (·⁻¹)).reverse
    obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y o
    have s := (hD _ t.2).1
    have s' := (hD _ t⁻¹.2).1
    have f (m) (h : IsZeroExtendedHom U m) : (w.map (·⁻¹)).reverse.foldr (lg ·.1) m y = ∑ i, m (x i) * (S ⟨_, isForm_padicComplex_comp (B.1 i).1⟩).1 y := by
      rw [← e ⟨m, h⟩, show (⟨m, h⟩ : formSubmodule U) = ∑ i, m (x i) • ⟨_, isForm_padicComplex_comp (B.1 i).1⟩ from Subtype.ext (funext fun v => (B.2 m h v).trans (by simp [mul_comm]))]
      simp
    have hz := isForm_padicComplex_comp (u_ho hI o b)
    rw [List.map_cons, List.reverse_cons, List.foldr_append, List.foldr_cons (l := []), List.foldr_nil, f _ (log_form_isForm s' o hz)]
    refine tendsto_nhds_unique_of_eventuallyEq ((continuous_log_and_tendsto_difference_quotient s o (rk_ho hD o (isForm_padicComplex_comp (u_ho hI o a)) w)).2 z) (tendsto_finsetSum _ fun i _ => ((continuous_log_and_tendsto_difference_quotient s' o hz).2 (x i)).mul_const _).neg ((eventually_prime_pow_stabilizes s o).mono fun n c => ?_)
    have d (v) := (hI U o).2.2.1 _ _ (hasMultiplier_pow (hD _ t.2).2 (p ^ n)) c z ((t.1 ^ p ^ n)⁻¹ v)
    simp only [ih _ b, ih _ ((c.2 z).2 b), f _ hz, f _ (isForm_padicComplex_comp (u_ho hI o ((c.2 z).2 b))), Function.comp_apply, MulAut.apply_inv_self, one_pow, Units.val_one, one_mul, InvMemClass.coe_inv, inv_pow] at d ⊢
    simp only [d, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
theorem form_and_eq_zero_of_mem_longestWordImages (mx : Mx D k) {f} (m : f ∈ LongestWordImages D k U) : IsZeroExtendedHom U f ∧ ∀ b ∈ SaturatedLogarithmImage D U, f b = 0 := ⟨Ho_of_mem_span (Submodule.span_mono (by rintro _ ⟨w, l, -, h, rfl⟩; exact rk_ho hD o h w) m), fun b a =>
  (Submodule.span_le (p := LinearMap.ker (LinearMap.proj b))).2 (by rintro _ ⟨w, l, rfl, h, rfl⟩; exact (mem_saturatedLogarithmImage_iff.1 a).2 _ (rk_ho hD o h w) fun t c => logWord_eq_zero_of_lt_length hD o mx h (w := ⟨t, c⟩ :: w) (by simp)) m⟩
theorem rk_b0 (hI : IsIntersectionPairingFamily I) (mx : Mx D k) {b} (a : b ∈ SaturatedLogarithmImage D U) {w : List D} (n : w.length = k) : w.foldr (lg ·.1) (zC p ∘ I U b) = 0 := (Ho_indicator_and_eq_zero_of_restrict (rk_ho hD o (isForm_padicComplex_comp (u_ho hI o (mem_saturatedLogarithmImage_iff.1 a).1)) w) o le_rfl).2 fun z m => by
  rw [rk_sk hD o hI (mem_saturatedLogarithmImage_iff.1 a).1 w z m, (form_and_eq_zero_of_mem_longestWordImages hD o mx (Submodule.subset_span ⟨_, _, by simpa, isForm_padicComplex_comp (u_ho hI o m), rfl⟩)).2 b a, neg_zero]
theorem rk_ne (mx : Mx D k) {f} (m : f ∈ LongestWordImages D k U) (n : f ≠ 0) : SaturatedLogarithmImage D U ≠ U := fun e => n ((Ho_indicator_and_eq_zero_of_restrict (form_and_eq_zero_of_mem_longestWordImages hD o mx m).1 o le_rfl).2 fun y a => (form_and_eq_zero_of_mem_longestWordImages hD o mx m).2 y (e.ge a))
variable (vu : IsVirtuallyUnipotentOnLayers D)
include vu
theorem eventually_prime_pow_stabilizes_and_unipotent (m : t ∈ D) : ∀ᶠ i in atTop, IsOpenInvariant (t ^ p ^ i) U ∧ ∃ N, IsUnipotentLogarithm U (t ^ p ^ i) N := by
  obtain ⟨O, b, c⟩ := exists_cr_le_of_isOpen o
  obtain ⟨j, g⟩ := virtuallyUnipotent_of_forall_characteristic (hD t m).1 (vu t m) O c
  filter_upwards [eventually_prime_pow_stabilizes (hD t m).1 o, eventually_ge_atTop j] with i e a
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a
  exact ⟨e, rk_up b (continuous_coe_pow (hD t m).2.1 _) e (Ke_of_Cr c (continuous_coe_pow (hD t m).2.1 _)) (by rw [pow_add, pow_mul]; exact rk_lp g _)⟩
theorem rk_tr (rt : UnipotentRoots) (ro : RootsMapOntoRoots) (le : U ≤ O) (m : t ∈ D) (e : IsOpenInvariant t U) (e' : IsOpenInvariant t O) (g : ∃ N, IsUnipotentLogarithm U t N) : (∃ (r : ℕ) (c : Fin r → U), SO.U.HasRootsOnCharacters U t (SaturatedLogarithmImage D U) c) ∧ (∃ (r : ℕ) (c : Fin r → O), SO.U.HasRootsOnCharacters O t (SaturatedLogarithmImage D O) c) ∧
    ∀ r r' (c : Fin r → O) (c' : Fin r' → U), SO.U.HasRootsOnCharacters O t (SaturatedLogarithmImage D O) c → SO.U.HasRootsOnCharacters U t (SaturatedLogarithmImage D U) c' → SaturatedLogarithmImage D O ≠ O → (∀ i, ∃ j, (c i : Y.Q)⁻¹ * c' j ∈ SaturatedLogarithmImage D O) ∧ ∀ j, ∃ i, (c i : Y.Q)⁻¹ * c' j ∈ SaturatedLogarithmImage D O :=
  have c := (hD t m).2.1
  have v := virtuallyUnipotent_of_forall_characteristic (hD t m).1 (vu t m)
  have g' := rk_up le c e' e g
  ⟨rt p Y U _ t _ o rk_st (trivialMod_saturatedLogarithmImage m c e g) g.choose_spec v, rt p Y O _ t _ e'.1 rk_st (trivialMod_saturatedLogarithmImage m c e' g') g'.choose_spec v,
    fun r r' a b => ro p Y t O U _ _ le (saturatedLogarithmImage_mono hD o le) o rk_st rk_st v _ r r' a b g.choose_spec (trivialMod_saturatedLogarithmImage m c e' g') (trivialMod_saturatedLogarithmImage m c e g)⟩
end ProPGrothendieck.SO.A
