import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.EquivariantSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WordsKillLoops

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem wd_eq_zero_on_range_u_of_Ig (M : FramedMarkedGroup X) (c) {w : FreeMagma X.E} (h : HasGeometricLetter₂ w) (f : X.F) : ∀ q ∈ Set.range (M.u c), wd w f q = 0 := by
  have s : ∀ e, ∀ q ∈ Set.range (M.u c), X.κ e q ∈ Set.range (M.u c) := by
    rintro e _ ⟨s, rfl⟩; exact ⟨_, ((M.lop e c).1 s.toAdd).symm⟩
  induction w using FreeMagma.rec generalizing f with
  | of e =>
    rintro _ ⟨t, rfl⟩
    exact Lg_eq_zero_of_invariant_pow fun n => congrArg f (by simpa [-map_pow, show X.χ (e ^ n) = 1 from X.geo.2.2.1 (pow_mem h n)] using (M.lop (e ^ n) c).1 t.toAdd)
  | mul u v i j => exact fun q a => sub_eq_zero.2 (h.elim (fun h => (word_apply_eq_zero_on_stable_set s v (i h f) q a).trans (i h _ q a).symm) fun h => (j h _ q a).trans (word_apply_eq_zero_on_stable_set s u (j h f) q a).symm)
theorem exists_functional_eq_sum_pairing_homogeneous (L : X.F →ₗ[ℂ_[p]] ℂ_[p]) (r : ∀ f ∈ evS X, (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → L f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) (N : ℕ) :
    ∃ v : ℕ → GeneratorFreeAlgebra₂ X, (∀ k, v k ∈ freeAlgebraHomogeneousPart X k) ∧ ∀ f, IsKilledByIteratedDifferences ⊤ N f → L f = rightDifferenceAction X (∑ k ∈ Finset.range N, v k) f 1 := by
  induction N with
  | zero => exact ⟨0, fun _ => zero_mem _, fun f h => by simp [Pl_top_zero_iff_eq_zero.1 h]⟩
  | succ N i =>
    obtain ⟨v, a, b⟩ := i
    obtain ⟨u, c, d⟩ := exists_tensor_pairing_eq_functional unipotent_an_holds N (L - (LinearMap.proj 1).comp (rightDifferenceAction X (∑ k ∈ Finset.range N, v k))) (fun f h => sub_eq_zero.2 (b f h)) fun f h k =>
      (LinearMap.range (Algebra.linearMap ℚ_[p] ℂ_[p])).sub_mem (r f h k) (by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, pairing_rightDifferenceAction_eq_sum_coeff]
        exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (k _))
    refine ⟨Function.update v N u, fun k => ?_, fun f h => ?_⟩
    · rcases eq_or_ne k N with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]; exact a k
    · rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun k b => Function.update_of_ne (Finset.mem_range.1 b).ne u v, map_add]
      exact eq_add_of_sub_eq' ((d f h).trans (gcP_eq_rightDifferenceAction_apply_one ..))
theorem homogeneous_eq_zero_of_rightDifferenceAction_sum (t : ℕ → GeneratorFreeAlgebra₂ X) (a : ∀ k, t k ∈ freeAlgebraHomogeneousPart X (k + 1)) (N : ℕ) (h : ∀ f, IsKilledByIteratedDifferences ⊤ (N + 1) f → rightDifferenceAction X (∑ k ∈ Finset.range N, t k) f 1 = 0) : ∀ k < N, t k = 0 := by
  induction N with
  | zero => simp
  | succ N i =>
    simp only [Finset.sum_range_succ, map_add, LinearMap.add_apply, Pi.add_apply] at h
    replace i := i fun f b => by simpa [-map_sum, levelLoweringOperators_kill (levelLoweringOperators_A (a N)) b] using h f (unipotent_mono b le_rfl (Nat.le_succ _))
    refine fun k b => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (i k) fun e => e ▸ ?_
    rw [Finset.sum_eq_zero fun k b => i k (Finset.mem_range.1 b)] at h
    exact congrFun (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds p X N (fun _ => t N) (fun _ => a N) (Sy_iff_ev_eq_rightDifferenceAction.2 fun f b j => by simpa [ev] using (h f b).symm)) (Classical.arbitrary _)
variable (M : FramedMarkedGroup X)
abbrev handleIndexEmbedding (j : HandleIndex M.N.g) : X.I := M.e (.inl (M.N.e (.inl j)))
theorem handleIndexEmbedding_injective : Function.Injective (handleIndexEmbedding M) := fun _ _ h => by simpa using h
abbrev handleAlgebraInclusion : HandleFreeAlgebra p M.N.g →ₐ[ℚ_[p]] GeneratorFreeAlgebra₂ X := FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ handleIndexEmbedding M)
def handleAlgebraProjection : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] HandleFreeAlgebra p M.N.g := FreeAlgebra.lift ℚ_[p] (Function.extend (handleIndexEmbedding M) ia 0)
theorem handleAlgebraProjection_inclusion (t) : handleAlgebraProjection M (handleAlgebraInclusion M t) = t := AlgHom.congr_fun (show (handleAlgebraProjection M).comp (handleAlgebraInclusion M) = .id _ _ from FreeAlgebra.hom_ext (funext fun j => by
  simp [handleAlgebraProjection, (handleIndexEmbedding_injective M).extend_apply])) t
theorem handleAlgebraProjection_mem_generatorSpanPower {k t} (h : t ∈ freeAlgebraHomogeneousPart X k) : handleAlgebraProjection M t ∈ GeneratorSpanPower k := freeAlgebraHomogeneousPart_induction (handleAlgebraProjection M).toLinearMap GeneratorSpanPower (by simp [GeneratorSpanPower]) (fun k t i _ a => by
  rw [AlgHom.toLinearMap_apply, map_mul, GeneratorSpanPower, pow_succ]
  refine Submodule.mul_mem_mul a ?_
  rw [handleAlgebraProjection, FreeAlgebra.lift_ι_apply, Function.extend_def]
  split_ifs
  exacts [Submodule.subset_span ⟨_, rfl⟩, zero_mem _]) h
theorem rightDifferenceAction_comp_projection (t : GeneratorFreeAlgebra₂ X) (F : X.F) : rightDifferenceAction X t (F ∘ M.q) = rightDifferenceAction X (handleAlgebraInclusion M (handleAlgebraProjection M t)) F ∘ M.q := by
  induction t using FreeAlgebra.induction generalizing F with
  | grade0 r => simp only [AlgHom.commutes]; rfl
  | grade1 i =>
    funext y
    have := M.gen.2.2.2 i
    rw [handleAlgebraProjection, FreeAlgebra.lift_ι_apply, rightDifferenceAction_i]
    split_ifs at this with h
    · obtain ⟨j, rfl⟩ := h
      rw [(handleIndexEmbedding_injective M).extend_apply, FreeAlgebra.lift_ι_apply, Function.comp_apply (f := FreeAlgebra.ι _), rightDifferenceAction_i]
      simp [this]
    · rw [Function.extend_apply' _ _ _ fun ⟨j, e⟩ => h ⟨j, e.symm⟩]
      simp [this]
  | mul a b i j => simp only [map_mul, Module.End.mul_apply, i, j]
  | add a b i j => simp only [map_add, LinearMap.add_apply, i, j]; rfl
theorem q_zeta_eq_one (c) : M.q (M.ζ c) = 1 := by
  rw [M.gen.2.1]
  exact Fin.cases M.q.map_one (fun c => (M.gen.2.2.2 _).trans (if_neg (by simp))) c
theorem q_handle_eq_self (j) : M.q (M.a j) = M.a j := (M.gen.2.2.2 _).trans (if_pos ⟨j, rfl⟩)
theorem apply_comp_conj_of_mem_ker {T : X.F → X.F} (o : EvOp T) {q : X.Q →* X.Q} (cq : Continuous q) {z a : X.Q} (hz : q z = 1) (ha : q a = a) {N} {F : X.F} (h : IsKilledByIteratedDifferences ⊤ N F) :
    T (F ∘ q) (z⁻¹ * a * z) = T (F ∘ q) a + T (leftTranslationEnd₂ a F ∘ q) z - T (rightTranslationHom₂ a F ∘ q) z := by
  have r : ∀ y (G : X.F), rightTranslationHom₂ y (G ∘ q) = rightTranslationHom₂ (q y) G ∘ q := fun y G => funext fun x => by simp
  have l : ∀ y (G : X.F), leftTranslationEnd₂ y (G ∘ q) = leftTranslationEnd₂ (q y) G ∘ q := fun y G => funext fun x => by simp
  have l1 : ∀ G : X.F, leftTranslationEnd₂ 1 G = G := fun G => funext fun y => congrArg G (one_mul y)
  have e := evOp_apply_mul_eq_translations unipotent_an_holds o (Pl_top_comp cq (levelLoweringOperators_R0 a _ _ h)) z⁻¹ z
  rw [inv_mul_cancel, evOp_apply_one_eq_zero unipotent_an_holds o (Pl_top_comp cq (levelLoweringOperators_R0 a _ _ h))] at e
  rw [mul_assoc, evOp_apply_mul_eq_translations unipotent_an_holds o (Pl_top_comp cq h), l, map_inv, hz, inv_one, l1, evOp_apply_mul_eq_translations unipotent_an_holds o (Pl_top_comp cq h)]
  simp only [r, l, map_mul q, map_inv, hz, ha, inv_one, l1, mul_one, map_one, Module.End.one_apply] at e ⊢
  linear_combination -e
theorem kernelConjugation_holds : SymbolsDifferByInnerDerivations := fun p _ X M => by
  refine ⟨fun w c f _ => ?_, ?_⟩
  · simp only [ev, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [wd_eq_zero_on_range_u_of_Ig M c (hasGeometricLetter_of_hasTwoGeometricLetters u.2) f _ ⟨_, rfl⟩, smul_zero]
  rintro m s ⟨w, hs⟩ c
  have o := ev_ev unipotent_an_holds w
  obtain ⟨L, hL⟩ := o.lin
  have cq := M.con.2.2.2
  obtain ⟨v, a, b⟩ := exists_functional_eq_sum_pairing_homogeneous ((LinearMap.proj (M.ζ c)).comp L) (fun f h k => by
    rw [LinearMap.comp_apply, ← hL f h]; exact (((unipotent_k0_holds p X).2.2.1 w).2.2.1 _ h).2.2.2 k _) (m + 1)
  refine ⟨-handleAlgebraProjection M (v m), neg_mem (handleAlgebraProjection_mem_generatorSpanPower M (a m)), fun i => ?_⟩
  have S : ∀ c F, IsKilledByIteratedDifferences ⊤ (m + 2) F → ev w (F ∘ M.q) ((M.ζ c)⁻¹ * M.a i * M.ζ c) = rightDifferenceAction X (handleAlgebraInclusion M (s c i)) F 1 := fun c F h => by
    rw [(hs c i).2 F h, pairing_rightDifferenceAction_eq_sum_coeff, ← AlgHom.comp_apply, show AlgHom.comp _ (handleAlgebraInclusion M) = FreeAlgebra.lift ℚ_[p] (fun j => MonoidAlgebra.of ℚ_[p] X.Q (M.a j) - 1) from
      FreeAlgebra.hom_ext (funext fun j => by simp)]
    simp only [one_mul]
  have k := homogeneous_eq_zero_of_rightDifferenceAction_sum (fun k => handleAlgebraInclusion M (⁅handleAlgebraProjection M (v k), ia i⁆ + if k = m then s c i - s 0 i else 0)) (fun k => freeAlgebra_lift_mem_span_pow _ (add_mem (sub_mem
      (by rw [pow_succ]; exact Submodule.mul_mem_mul (handleAlgebraProjection_mem_generatorSpanPower M (a k)) (Submodule.subset_span ⟨i, rfl⟩))
      (by rw [pow_succ']; exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) (handleAlgebraProjection_mem_generatorSpanPower M (a k)))) (by
        split_ifs with e
        exacts [e ▸ sub_mem (hs c i).1 (hs 0 i).1, zero_mem _]))) (m + 1) (fun F h => by
      have g : IsKilledByIteratedDifferences ⊤ (m + 1) (rightTranslationHom₂ (M.a i) F - leftTranslationEnd₂ (M.a i) F) := by
        convert show IsKilledByIteratedDifferences ⊤ (m + 1) _ from (evP ⊤ (m + 1)).sub_mem (Pl_rightTranslation_sub_one h (M.a i)) (Pl_leftTranslation_sub_one h (M.a i)) using 1
        simp
      have e1 := b _ (Pl_top_comp cq g)
      have e2 := apply_comp_conj_of_mem_ker o cq (q_zeta_eq_one M c) (q_handle_eq_self M i) h
      have e3 := S 0 F h
      rw [show M.ζ 0 = 1 from congrFun M.gen.2.1 0, inv_one, one_mul, mul_one] at e3
      rw [S c F h, e3, hL _ (mem_evS_of_unipotent unipotent_an_holds isOpen_univ (Pl_top_comp cq (levelLoweringOperators_L0 _ _ _ h))), hL _ (mem_evS_of_unipotent unipotent_an_holds isOpen_univ (Pl_top_comp cq (levelLoweringOperators_R0 _ _ _ h)))] at e2
      rw [rightDifferenceAction_comp_projection, Function.comp_apply, map_one, ← gcP_eq_rightDifferenceAction_apply_one] at e1
      replace e1 := e1.trans (pairing_lie_generator F (handleIndexEmbedding M i) _).symm
      rw [show (rightTranslationHom₂ (M.a i) F - leftTranslationEnd₂ (M.a i) F) ∘ M.q = rightTranslationHom₂ (M.a i) F ∘ M.q - leftTranslationEnd₂ (M.a i) F ∘ M.q from rfl, map_sub, gcP_eq_rightDifferenceAction_apply_one] at e1
      rw [← map_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by simp), ← sum_lie, ← map_sum, map_add, map_sub (handleAlgebraInclusion M) (s c i), Ring.lie_def, map_sub (handleAlgebraInclusion M), map_mul, map_mul,
        FreeAlgebra.lift_ι_apply, ← Ring.lie_def, map_add, map_sub]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Function.comp_apply (f := FreeAlgebra.ι _)] at e1 ⊢
      linear_combination e2 - e1) m m.lt_succ_self
  replace k := congrArg (handleAlgebraProjection M) k
  rw [handleAlgebraProjection_inclusion, if_pos rfl, map_zero] at k
  rw [neg_lie]
  linear_combination (norm := abel) k
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
