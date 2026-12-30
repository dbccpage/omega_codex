import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.DerivationPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def wordAddInnerOperator (w : WordCombination X) (L : X.F →ₗ[ℂ_[p]] ℂ_[p]) (f : X.F) : X.F := fun y => ev w f y + L ((fun v => f (v * y)) - fun v => f (y * v))
theorem wordAddInnerOperator_eq_of_decomposition (w : WordCombination X) (L : X.F →ₗ[ℂ_[p]] ℂ_[p]) {κ : Type} [Fintype κ] {u v : κ → X.F} {f : X.F} (h : ∀ x y, f (x * y) = ∑ k, u k x * v k y) :
    wordAddInnerOperator w L f = ev w f + ∑ k, (L (u k) • v k - L (v k) • u k) := funext fun y => by
  rw [wordAddInnerOperator, show ((fun v => f (v * y)) - fun v => f (y * v)) = ∑ k, (v k y • u k - u k y • v k) from funext fun x => by simp [h, mul_comm]]
  simp [mul_comm]
theorem exists_mul_decomposition_of_Pl (an : LogarithmConvergenceBounds₂) {c} {f : X.F} (h : IsKilledByIteratedDifferences ⊤ c f) : ∃ (d : ℕ) (u v : Fin d → X.F), (∀ k, IsKilledByIteratedDifferences ⊤ c (u k) ∧ IsKilledByIteratedDifferences ⊤ c (v k)) ∧ ∀ x y, f (x * y) = ∑ k, u k x * v k y := by
  obtain ⟨N, -, -, -, -, a, b⟩ := dc_of_an an p X ⊤ isOpen_univ
  obtain rfl := a rfl
  exact (b c f h).2.2
theorem wordAddInnerOperator_homogeneous (an : LogarithmConvergenceBounds₂) (w : WordCombination X) (L : X.F →ₗ[ℂ_[p]] ℂ_[p]) {m} (W : Submodule ℂ_[p] X.F) (a : ∀ f ∈ W, IsKilledByIteratedDifferences ⊤ (m + 2) f ∧ ∀ x, (fun y => f (x * y)) ∈ W ∧ (fun y => f (y * x)) ∈ W)
    (b : ∀ f ∈ W, IsKilledByIteratedDifferences ⊤ (m + 1) f → ∀ i, wordAddInnerOperator w L f (X.z i) = 0) : ∃ D : X.F →ₗ[ℂ_[p]] X.F, ∀ f ∈ W, wordAddInnerOperator w L f = D f ∧ D f 1 = 0 ∧ IsKilledByIteratedDifferences ⊤ 2 (D f) ∧ (IsKilledByIteratedDifferences ⊤ (m + 1) f → D f = 0) := by
  obtain ⟨T, hT⟩ := (ev_ev an w).lin
  let D : X.F →ₗ[ℂ_[p]] X.F := T + LinearMap.pi fun y => L ∘ₗ (rightTranslationHom₂ y - leftTranslationEnd₂ y)
  have e : ∀ f ∈ W, wordAddInnerOperator w L f = D f := fun f h => funext fun y => by rw [wordAddInnerOperator, hT _ (mem_evS_of_unipotent an isOpen_univ (a f h).1)]; rfl
  have c : ∀ f ∈ W, Continuous (D f) := fun f h => by
    obtain ⟨d, u, v, s, t⟩ := exists_mul_decomposition_of_Pl an (a f h).1
    rw [← e f h, wordAddInnerOperator_eq_of_decomposition w L t]
    exact ((evP ⊤ (m + 2)).add_mem ((ev_ev an w).pl ⊤ _ _ isOpen_univ (a f h).1) (Submodule.sum_mem _ fun k _ => sub_mem (Submodule.smul_mem _ _ (s k).2) (Submodule.smul_mem _ _ (s k).1))).1
  have o : ∀ f ∈ W, ∀ x y, D f (x * y) = D (fun v => f (v * y)) x + D (fun v => f (x * v)) y := fun f h x y => by
    rw [← e f h, ← e _ ((a f h).2 x).1, ← e _ ((a f h).2 y).2]
    simp only [wordAddInnerOperator, evOp_apply_mul an (ev_ev an w) (a f h).1, map_sub, mul_assoc]
    ring
  have o1 : ∀ f ∈ W, D f 1 = 0 := fun f h => by simpa using o f h 1 1
  have k := mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{x | ∀ f ∈ W, IsKilledByIteratedDifferences ⊤ (m + 1) f → D f x = 0}, fun {x y} s t f h g => by
    rw [o f h, s _ ((a f h).2 y).2 (unipotent_top_mul_right g y), t _ ((a f h).2 x).1 (unipotent_top_mul_left g x), add_zero]⟩, fun f h _ => o1 f h⟩
    (by
      convert isClosed_iInter fun f => isClosed_iInter fun h : f ∈ W => isClosed_iInter fun _ : IsKilledByIteratedDifferences ⊤ (m + 1) f => isClosed_eq (c f h) (continuous_const (y := 0))
      ext x; simp only [Set.mem_iInter]; rfl) fun i f h g => e f h ▸ b f h g i
  refine ⟨D, fun f h => ⟨e f h, o1 f h, unipotent_top_succ_iff.2 ⟨c f h, fun x => ?_⟩, fun g => funext fun x => k x f h g⟩⟩
  convert unipotent_const (D f x) using 2 with y
  have s := k x _ (sub_mem ((a f h).2 y).2 h) (unipotent_top_mul_right_sub (a f h).1 y)
  have t := k y _ (sub_mem ((a f h).2 x).1 h) ((unipotent_top_succ_iff.1 (a f h).1).2 x)
  rw [map_sub, Pi.sub_apply] at s t
  rw [Pi.sub_apply, o f h]
  linear_combination s + t
theorem innerOperator_induction (an : LogarithmConvergenceBounds₂) (k0 : K0) (e : X.E →₀ ℚ_[p]) (he : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) {m} (W : Submodule ℂ_[p] X.F) (a : ∀ f ∈ W, IsKilledByIteratedDifferences ⊤ (m + 2) f ∧ eu e f ∈ W)
    (D : X.F →ₗ[ℂ_[p]] X.F) (b : ∀ f ∈ W, D f 1 = 0 ∧ IsKilledByIteratedDifferences ⊤ 2 (D f) ∧ (IsKilledByIteratedDifferences ⊤ (m + 1) f → D f = 0)) (S : ℕ → Prop)
    (hS : ∀ k, S k ↔ ∃ (w : WordCombination X) (L : X.F →ₗ[ℂ_[p]] ℂ_[p]), (∀ j f, IsKilledByIteratedDifferences ⊤ (k + j) f → IsKilledByIteratedDifferences ⊤ j (ev w f)) ∧ (∀ f, IsKilledByIteratedDifferences ⊤ k f → L f = 0) ∧
      (∀ f ∈ evS X, (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → L f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧
      (∀ f h, IsKilledByIteratedDifferences ⊤ (m + 2) f → IsKilledByIteratedDifferences ⊤ (m + 2) h → L (f * h) = L f * h 1 + f 1 * L h) ∧ ∀ f ∈ W, wordAddInnerOperator w L f = D f) (s : S 0) : ∀ k ≤ m, S k := by
  have ms : ∀ {c} {g : X.F}, IsKilledByIteratedDifferences ⊤ c g → g ∈ evS X := mem_evS_of_unipotent an isOpen_univ
  have t : EvOp (eu e) := ev_sum (evOp_log_action an) e
  have go := (k0 p X).2.2.2.1 e
  obtain ⟨U, hU⟩ := t.lin
  obtain ⟨E, hE⟩ := exists_linearMap_ev_word (X := X)
  have eu1 : ∀ {k f}, IsKilledByIteratedDifferences ⊤ (k + 1) f → IsKilledByIteratedDifferences ⊤ k (eu e f - (k : ℂ_[p]) • f) := unipotent_euler_sub_smul an t (fun a => (go.2.2.1 _ (ms (unipotent_const a))).2.2.1 (.const a)) he
  intro k
  induction k with
  | zero => exact fun _ => s
  | succ k i =>
    intro o
    obtain ⟨w, L, h1, h2, h3, h4, h5⟩ := (hS k).1 (i (by omega))
    obtain ⟨x, hx⟩ := (k0 p X).2.2.2.2.2.1 w e
    obtain ⟨T, hT⟩ := (ev_ev an w).lin
    obtain ⟨r, hr⟩ : ∃ r : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] r * (m - k) = 1 := ⟨((m : ℚ_[p]) - k)⁻¹, by
      simpa using inv_mul_cancel₀ (sub_ne_zero.2 (Nat.cast_injective.ne (by omega : m ≠ k)))⟩
    have e1 : ∀ {j f}, IsKilledByIteratedDifferences ⊤ j f → ev (r • (x - (k : ℚ_[p]) • w)) f = algebraMap ℚ_[p] ℂ_[p] r • (ev w (eu e f) - eu e (ev w f) - (k : ℂ_[p]) • ev w f) := fun {j f} b => by
      rw [← hx f (ms b)]; simp [hE, Nat.cast_smul_eq_nsmul]
    let L' := algebraMap ℚ_[p] ℂ_[p] r • (L ∘ₗ U - (k : ℂ_[p]) • L)
    have e2 : ∀ f ∈ evS X, L' f = algebraMap ℚ_[p] ℂ_[p] r * (L (eu e f) - k * L f) := fun f b => by rw [hU f b]; rfl
    refine (hS _).2 ⟨r • (x - (k : ℚ_[p]) • w), L', fun j f b => ?_, fun f b => ?_, fun f b c => ?_, fun f h b c => ?_, fun f h => ?_⟩
    · have b' : IsKilledByIteratedDifferences ⊤ (k + j + 1) f := by rwa [add_right_comm]
      rw [e1 b]
      refine (evP ⊤ j).smul_mem _ ?_
      convert (evP ⊤ j).sub_mem (h1 j _ (eu1 b')) (eu1 (h1 (j + 1) f b')) using 1
      rw [hT _ (ms (eu1 b')), map_sub, map_smul, ← hT _ (ms b), ← hT _ (t.mem (ms b))]
      push_cast; module
    · rw [e2 _ (ms b), ← smul_eq_mul (k : ℂ_[p]), ← map_smul, ← map_sub, h2 _ (eu1 b), mul_zero]
    · obtain ⟨u, hu⟩ := h3 _ b c
      obtain ⟨v, hv⟩ := h3 _ (t.mem b) ((go.2.2.1 _ b).2.2.2 c)
      exact ⟨r * (v - k * u), by rw [e2 _ b, ← hu, ← hv]; simp⟩
    · rw [e2 _ (ms b), e2 _ (ms c), e2 _ ((k0 p X).1 f h 0 (ms b) (ms c)).2.2.1, (go.2.1 f h (ms b) (ms c)).2, map_add, h4 _ _ b c, h4 _ _ (t.pl _ _ _ isOpen_univ b) c,
        h4 _ _ b (t.pl _ _ _ isOpen_univ c), (go.2.2.1 _ (ms b)).2.1, (go.2.2.1 _ (ms c)).2.1]
      ring
    obtain ⟨d, u, v, s1, s2⟩ := exists_mul_decomposition_of_Pl an (a f h).1
    have q1 := (wordAddInnerOperator_eq_of_decomposition w L s2).symm.trans (h5 f h)
    have q2 := (wordAddInnerOperator_eq_of_decomposition w L (u := Sum.elim (eu e ∘ u) u) (v := Sum.elim v (eu e ∘ v)) fun x y => by
      rw [t.co (fun k => ⟨ms (s1 k).1, ms (s1 k).2⟩) (ms (a f h).1) s2, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl).symm.trans (h5 _ (a f h).2)
    have q3 := congrArg U q1
    have q4 := (b _ (sub_mem (a f h).2 (W.smul_mem _ h))).2.2 (eu1 (a f h).1)
    rw [← hU _ (ms (b f h).2.1), he _ (b f h).2.1 (b f h).1, map_add, ← hU _ ((ev_ev an w).mem (ms (a f h).1))] at q3
    rw [wordAddInnerOperator_eq_of_decomposition _ _ s2, e1 (a f h).1]
    simp only [map_sum, map_sub, map_smul, ← hU _ (ms (s1 _).1), ← hU _ (ms (s1 _).2), e2 _ (ms (s1 _).1), e2 _ (ms (s1 _).2), Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp, Finset.sum_sub_distrib, mul_smul, sub_smul, ← Finset.smul_sum] at q1 q2 q3 q4 ⊢
    push_cast at q4
    linear_combination (norm := module) algebraMap ℚ_[p] ℂ_[p] r • (q2 - q3 - (k : ℂ_[p]) • q1 + q4) + hr • D f
theorem freeAlgebra_lift_mem_span_pow {F I J : Type} [Field F] (e : I → J) {k} {t : FreeAlgebra F I} (h : t ∈ Submodule.span F (Set.range (FreeAlgebra.ι F : I → _)) ^ k) :
    FreeAlgebra.lift F (FreeAlgebra.ι F ∘ e) t ∈ Submodule.span F (Set.range (FreeAlgebra.ι F : J → _)) ^ k := by
  refine pow_le_pow_left' (M := Submodule F _) ?_ k ((Submodule.map_pow _ (FreeAlgebra.lift F (FreeAlgebra.ι F ∘ e)) k).le ⟨t, h, rfl⟩)
  rw [Submodule.map_span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨e i, by simp⟩
theorem evalPairing_comp_lift (M : OnePunctureFrame X) (f : M.C.F) (t : SurfaceGroupOuterActions.GeneratorFreeAlgebra M.C) : gcP (f ∘ M.q) (FreeAlgebra.lift ℚ_[p] M.ι t) = A.gcP f t := by
  rw [gcP, A.gcP, ← AlgHom.comp_apply, show (FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] M.C.Q (M.C.z k) - 1) =
    (MonoidAlgebra.lift ℚ_[p] _ X.Q ((MonoidAlgebra.of ℚ_[p] M.C.Q).comp M.q)).comp ((FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1).comp
      (FreeAlgebra.lift ℚ_[p] M.ι)) from FreeAlgebra.hom_ext (funext fun k => by simp [← M.cap.1]), AlgHom.comp_apply (MonoidAlgebra.lift _ _ _ _), MonoidAlgebra.lift_apply]
  exact ((map_finsuppSum (Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p]).toLinearMap) ..).trans (by simp)).symm
theorem innerOperator_of_LJ_AN_LI_K0_GB_GC_SK1 : ClosedWordsLiftUpToInner → LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → WordDecomposition₂ → LeadingTermLieRepresentative → LeadingTermCalculusVariant → LeadingTermsLift := by
  rintro lj an - k0 - - sk p _ X M m δ₀ ⟨⟨w₀, s₀⟩, d₀⟩
  obtain ⟨e, he⟩ := (sk p X M).1
  obtain ⟨w, l, l1, l2⟩ := lj p X M w₀ (m + 2)
  let W : Submodule ℂ_[p] X.F := (SurfaceGroupOuterActions.evP ⊤ (m + 2)).map (LinearMap.funLeft _ _ M.q)
  let L : X.F →ₗ[ℂ_[p]] ℂ_[p] := l.sum fun v r => r • LinearMap.proj v
  have hL : ∀ f, L f = l.sum fun v r => r • f v := fun f => by simp [L, Finsupp.sum]
  have pl : ∀ f ∈ W, IsKilledByIteratedDifferences ⊤ (m + 2) f := by
    rintro _ ⟨f, a, rfl⟩
    exact ⟨a.1.comp M.con.2.1, fun l e _ => funext fun z => (A.iteratedDifference_comp_of_equivariant _ _ M.q.map_mul _ l z).trans (congrFun (a.2 _ (by simpa using e) fun _ _ => trivial) _)⟩
  have z : ∀ f ∈ W, ∀ i, wordAddInnerOperator w L f (X.z (M.e i)) = gcP f (FreeAlgebra.lift ℚ_[p] M.ι (δ₀ i)) := by
    rintro _ ⟨f, a, rfl⟩ i
    rw [wordAddInnerOperator, hL]
    exact (l2 f a _).symm.trans ((congrArg _ (congrFun M.cap.1 i)).trans ((s₀ f a i).trans (evalPairing_comp_lift M f _).symm))
  obtain ⟨D, hD⟩ := wordAddInnerOperator_homogeneous an w L W (fun f h => ⟨pl f h, by
    obtain ⟨f, a, rfl⟩ := h
    exact fun x => ⟨⟨_, A.polynomial_translate_left a (M.q x), funext fun y => congrArg f (map_mul ..).symm⟩, _, A.polynomial_translate_right a (M.q x), funext fun y => congrArg f (map_mul ..).symm⟩⟩) fun f h g i => by
      rw [← M.e.apply_symm_apply i, z f h, gcP_eq_rightDifferenceAction_apply_one, levelLoweringOperators_kill (levelLoweringOperators_A (freeAlgebra_lift_mem_span_pow _ (d₀ _))) g]; rfl
  obtain ⟨w', L', h1, h2, h3, h4, h5⟩ := innerOperator_induction an k0 e he W (fun f h => ⟨pl f h, by
      obtain ⟨f, a, rfl⟩ := h
      refine ⟨_, (SurfaceGroupOuterActions.ev_sum (fun u => SurfaceGroupOuterActions.evOp_logarithm openImage_an_holds (M.ψ u)) e).pl ⊤ _ f isOpen_univ a, funext fun y => ?_⟩
      simp [eu, Finsupp.sum, ActionLogarithm₂, SurfaceGroupOuterActions.ActionLogarithm, ← map_pow, M.cap.2.1]⟩) D (fun f h => (hD f h).2) _ (fun _ => .rfl)
    ⟨w, L, fun j f h => (ev_ev an w).pl ⊤ _ _ isOpen_univ (by rwa [zero_add] at h), fun f h => by rw [Pl_top_zero_iff_eq_zero.1 h, map_zero], fun f _ h => by
      choose g hg using h
      exact ⟨l.sum fun v r => r * g v, by simp [hL, ← hg, Finsupp.sum, Algebra.smul_def]⟩, fun f h a b => by simpa only [hL, Pi.mul_apply] using l1 f h a b, fun f h => (hD f h).1⟩ m le_rfl
  obtain ⟨δ, s, d⟩ := exists_sy_and_hs an k0 w' m (h1 1)
  obtain ⟨v, v1, v2⟩ := exists_tensor_pairing_eq_functional an m L' h2 h3
  have v3 := mem_lieSpan_of_derivation_pairing (unipotentFunctions_RP_of_AN an) v2 (fun f h a b => h4 f h (unipotent_mono a le_rfl (by omega)) (unipotent_mono b le_rfl (by omega))) v1
  have k : ∀ t, FreeAlgebra.lift ℚ_[p] M.ι (FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ M.e.symm) t) = t := fun t =>
    DFunLike.congr_fun (show (FreeAlgebra.lift ℚ_[p] M.ι).comp _ = .id _ _ from FreeAlgebra.hom_ext (funext fun i => by simp)) t
  refine ⟨δ, -v, d, neg_mem (by rwa [OnePunctureFrame.ι, M.e.surjective.range_comp]), fun i => ?_⟩
  rw [← k (_ - _)]
  refine (TwoSidedIdeal.mem_comap _).1 ((TwoSidedIdeal.span_le.2 ?_ : A.SurfaceRelationIdeal M.C ≤ .comap (FreeAlgebra.lift ℚ_[p] M.ι) _) ((fm_holds₂ p M.C m _ fun i => freeAlgebra_lift_mem_span_pow _ (sub_mem (sub_mem (d.2 _) (freeAlgebra_lift_mem_span_pow _ (d₀ i)))
    (sub_mem (freeAlgebraHomogeneousPart_mul_mem (neg_mem v1) (generator_mem_homogeneousPart_one _) rfl) (freeAlgebraHomogeneousPart_mul_mem (generator_mem_homogeneousPart_one _) (neg_mem v1) (add_comm ..))))).1 (fun f a i => .trans ?_ (evalPairing_comp_lift M f _)) i))
  · rintro _ rfl
    exact (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span (by simp [mu]))
  have h : f ∘ M.q ∈ W := ⟨f, a, rfl⟩
  have q := (congrFun ((h5 _ h).trans (hD _ h).1.symm) _).trans (z _ h i)
  rw [wordAddInnerOperator, s _ (pl _ h), v2 _ (by simpa using show IsKilledByIteratedDifferences ⊤ _ _ from (evP ⊤ _).sub_mem (unipotent_top_mul_right_sub (pl _ h) _) ((unipotent_top_succ_iff.1 (pl _ h)).2 _)), ← pairing_lie_generator, ← gcP] at q
  rw [k, ← Ring.lie_def, neg_lie]
  simp only [evalPairing_eq_at_one, map_sub, map_neg] at q ⊢
  rw [← q]
  simp [SurfaceGroupOuterActions.ev]
end ProPGrothendieck.SurfaceGroupOuterActions.K
