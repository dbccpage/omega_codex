import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PowersInSubgroups

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {n : ℕ} (F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p])
def operatorMatrixPairs : Subalgebra ℂ_[p] (End ℂ_[p] (Y.Q → ℂ_[p]) × Matrix (Fin n) (Fin n) ℂ_[p]) where
  carrier := {z | ∀ x, z.1 (F x) = F (z.2 *ᵥ x)}
  mul_mem' a b x := by rw [Prod.fst_mul, Prod.snd_mul, End.mul_apply, b x, a, mulVec_mulVec]
  add_mem' a b x := by rw [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, b x, a, add_mulVec, map_add]
  algebraMap_mem' c x := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {F} {O : Subgroup Y.Q} (i : ∀ x, F x = 0 → x = 0) (ho : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l) {Z : Ac Y} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (ac : ∀ e, (pb (Z.κ e), padicComplexMatrixRep ρ e⁻¹) ∈ operatorMatrixPairs F)
include i
theorem matrix_eq_of_apply_mulVec_eq {M M' : Matrix (Fin n) (Fin n) ℂ_[p]} (h : ∀ x, F (M *ᵥ x) = F (M' *ᵥ x)) : M = M' := toLin'.injective (LinearMap.ext fun x => sub_eq_zero.1 (i _ (by rw [map_sub]; exact sub_eq_zero.2 (h x))))
include ho
theorem eo_iff_snd_eq_of_mem_operatorMatrixPairs {z w} (a : z ∈ operatorMatrixPairs F) (b : w ∈ operatorMatrixPairs F) : EqOnHomology O z.1 w.1 ↔ z.2 = w.2 :=
  ⟨fun h => matrix_eq_of_apply_mulVec_eq i fun x => (a x).symm.trans ((h _ ((ho _).2 ⟨x, rfl⟩)).trans (b x)), fun h l u => by obtain ⟨x, rfl⟩ := (ho l).1 u; rw [a x, b x, h]⟩
include ac
theorem isNilpotent_and_mem_operatorMatrixPairs_of_lg {e N} (h : IsUnipotentLogarithm O (Z.κ e⁻¹) N) : IsNilpotent (padicComplexMatrixRep ρ e - 1) ∧ (N, lm p (padicComplexMatrixRep ρ e)) ∈ operatorMatrixPairs F := by
  obtain ⟨m, a, rfl⟩ := h
  have c := sub_mem (ac e⁻¹) (one_mem _)
  rw [inv_inv] at c
  have u : (padicComplexMatrixRep ρ e - 1) ^ m = 0 := (eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho (pow_mem c m) (zero_mem _)).1 a
  refine ⟨⟨m, u⟩, ?_⟩
  rw [(hasPrimePowerDerivative_unipotentLog u).lm]
  convert sum_mem (t := Finset.range m) fun j _ => (operatorMatrixPairs F).smul_mem (pow_mem c (j + 1)) ((-1) ^ j / (j + 1) : ℂ_[p]) using 1
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
theorem exists_weight_ne_zero (vu : InertiaLongWordsVanish) (fl : InertiaFlagsKept) (bw : UnipotentSubgroupWeights) {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E} (h2 : ∀ e, Z.H2 e) (sw : IsInertiaFamily 𝓦 Θ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (Z.pr.ker.map Z.κ)) (o : IsOpenCharacteristicSubgroup O) (P : Subgroup Z.E) [nP : P.Normal]
    (lD : ∀ d ∈ GeometricInertiaClosure 𝓦 P, ∃ N, IsUnipotentLogarithm O (Z.κ d⁻¹) N) {I} (hI : I ∈ 𝓦) {t} (ht : t ∈ I) (q : ¬ IsOfFinOrder (ch t)) (f : _ →ₗ[ℂ_[p]] ℂ_[p]) {β} (h : ∀ A ∈ ul ρ (GeometricInertiaClosure 𝓦 P), f (padicComplexMatrixRep ρ t * A * padicComplexMatrixRep ρ t⁻¹) = β * f A)
    {e} (a : e ∈ I) (b : e ∈ P) (c : Z.pr e = 1) (k : f (lm p (padicComplexMatrixRep ρ e)) ≠ 0) : ∃ w ≠ 0, HasRationalWeight (ch t) β w := by
  obtain ⟨ju, vu⟩ := vu p Y Z 𝓦 Θ h2 sw so
  obtain ⟨cI, jI, -⟩ := sw.2.2.1 I hI
  have le : I ⊓ Z.pr.ker ⊓ P ≤ GeometricInertiaClosure 𝓦 P := fun d m => mem_geometricInertiaClosure hI m.2 m.1.2 m.1.1
  have cj : ∀ t ∈ I, ∀ d ∈ I ⊓ Z.pr.ker, t * d * t⁻¹ ∈ I ⊓ Z.pr.ker := fun t u d m => ⟨I.mul_mem (I.mul_mem u m.1) (I.inv_mem u), Z.pr.normal_ker.conj_mem d m.2 t⟩
  obtain ⟨A, m, A0, hA⟩ := exists_eigenvector_mem_of_eigenfunctional (LinearMap.mulRight ℂ_[p] (padicComplexMatrixRep ρ t⁻¹) ∘ₗ LinearMap.mulLeft ℂ_[p] (padicComplexMatrixRep ρ t)) (ul ρ (I ⊓ Z.pr.ker ⊓ P)) f β (fun A m =>
    ⟨padicComplexMatrixRep_conj_mem_log_span (fun d u => matrix_pow_size_eq_zero_of_isNilpotent (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac (lD d (le u)).choose_spec).1) (fun d u => ⟨cj t ht d u.1, nP.conj_mem d u.2 t⟩) m, h A (Submodule.span_mono (Set.image_mono le) m)⟩)
    (Submodule.subset_span ⟨e, ⟨⟨a, c⟩, b⟩, rfl⟩) k
  obtain ⟨N, u, v⟩ : ∃ N ∈ uu O ((I ⊓ Z.pr.ker).map Z.κ), (N, A) ∈ operatorMatrixPairs F := by
    clear hA A0
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨d, u, rfl⟩ := m
      obtain ⟨N, l⟩ := lD d (le u)
      exact ⟨N, Submodule.subset_span ⟨_, ⟨_, inv_mem u.1, rfl⟩, l⟩, (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac l).2⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _⟩
    | add A B _ _ x y => obtain ⟨N, x, x'⟩ := x; obtain ⟨M, y, y'⟩ := y; exact ⟨_, add_mem x y, add_mem x' y'⟩
    | smul r A _ x => obtain ⟨N, x, x'⟩ := x; exact ⟨_, Submodule.smul_mem _ r x, (operatorMatrixPairs F).smul_mem x' r⟩
  refine (bw p Y _ ((I ⊓ Z.pr.ker).map Z.κ) (Z.κ t) _ mo (compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) (cI.inter (isClosed_singleton.preimage Z.con.2.2)) fun q => ⟨jI ⟨q, rfl⟩, (Z.inn 1 q).2⟩)
    (Subgroup.map_mono inf_le_right) ?_ (hm_ch_of_h2 (h2 t)) q (Subgroup.le_normalizer_map Z.κ ⟨t, Subgroup.mem_normalizer_iff.2 fun d => ⟨cj t ht d, fun m => by simpa [mul_assoc] using cj _ (inv_mem ht) _ m⟩, rfl⟩)
    (fl p Y Z 𝓦 Θ h2 sw ju I hI t ht) O o N u β ((eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho (mul_mem v (ac t)) ((operatorMatrixPairs F).smul_mem (mul_mem (ac t) v) β)).2 ?_) fun z => A0 ((eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho v (zero_mem _)).1 z)).1
  · rintro _ ⟨d, m, rfl⟩ U u
    obtain ⟨R, -, g⟩ := vu U u
    obtain ⟨M, M0, w⟩ := exists_pow_mem_geometricInertiaClosure R hI m.2 m.1
    exact ⟨M, M0, ((g 1).2.2.2.1 _ ⟨_, w, map_pow ..⟩).2⟩
  · show A * padicComplexMatrixRep ρ t⁻¹ = β • (padicComplexMatrixRep ρ t⁻¹ * A)
    rw [← mul_smul_comm, ← show padicComplexMatrixRep ρ t * A * padicComplexMatrixRep ρ t⁻¹ = β • A from hA, mul_assoc, ← mul_assoc (padicComplexMatrixRep ρ t⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
end ProPGrothendieck.SO.F

namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem mul_mem_span_long_words_of_le_add {K A S : Type} [Field K] [Ring A] [Algebra K A] (R : S → A) {i j : ℕ} {x y : A} (a : x ∈ Submodule.span K ((fun w : List S => (w.map R).prod) '' {w | i ≤ w.length}))
    (b : y ∈ Submodule.span K ((fun w : List S => (w.map R).prod) '' {w | j ≤ w.length})) {k} (h : k ≤ i + j) : x * y ∈ Submodule.span K ((fun w : List S => (w.map R).prod) '' {w | k ≤ w.length}) := by
  have := Submodule.mul_mem_mul a b
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, a, rfl⟩, _, ⟨v, b, rfl⟩, rfl⟩
  exact ⟨u ++ v, h.trans ((add_le_add a b).trans_eq List.length_append.symm), by simp⟩
theorem inertiaLogWeight_of_unipotentSubgroupWeights (sg : InertiaGeneralElement) (gm : LogsModBracketsAndInner) (vu : InertiaLongWordsVanish) (sn : OuterModuleInertiaStatement) (fl : InertiaFlagsKept) (bw : UnipotentSubgroupWeights) : InertiaLogWeight := by
  intro p _ Y Z 𝓦 Θ h2 sw so mo I hI s hs O o k hk
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
  obtain ⟨P, cP, uP⟩ := (vu p Y Z 𝓦 Θ h2 sw so).2 O o
  have i : ∀ x : _ → ℂ_[p], lgF φ x = 0 → x = 0 := fun x => eq_zero_of_scalarCombination_eq_zero φ li
  have ac' : ∀ e, (pb (Z.κ e), padicComplexMatrixRep ρ e⁻¹) ∈ operatorMatrixPairs (lgF φ) := fun e x => (ac e x).1.symm
  have lD : ∀ d ∈ GeometricInertiaClosure 𝓦 P, ∃ N, IsUnipotentLogarithm O (Z.κ d⁻¹) N := fun d m => ((uP 1).2.2.2.1 _ ⟨_, inv_mem m, rfl⟩).2
  have u0 : ∀ d ∈ GeometricInertiaClosure 𝓦 P, (padicComplexMatrixRep ρ d - 1) ^ n = 0 := fun d m => matrix_pow_size_eq_zero_of_isNilpotent (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (lD d m).choose_spec).1
  have un : ∀ d ∈ GeometricInertiaClosure 𝓦 P, (padicComplexMatrixRep ρ d - 1) ^ (n + 1) = 0 := fun d m => by rw [pow_succ, u0 d m, zero_mul]
  have sm : ∀ {I}, I ∈ 𝓦 → ∀ {e}, e ∈ I → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun a _ b => ((sw.2.2.1 _ a).2.2.2.1 _ b).1
  have cr : Continuous (padicComplexMatrixRep ρ) := rp.1.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])
  obtain ⟨m, μ, π', rμ, kμ, sπ, hΘ, eq, -, ker⟩ := gm p Y Z 𝓦 Θ h2 sw n ρ P rp.1 rp.2.1 fun e u => isNilpotent_bc_sub_one_iff.1 ⟨_, un e u⟩
  obtain ⟨π, rfl⟩ := π'.exists_extend
  replace sπ : ∀ v, ∃ A ∈ ul ρ (GeometricInertiaClosure 𝓦 P), π A = v := fun v => (sπ v).elim fun A a => ⟨A, A.2, a⟩
  have cj : ∀ e, ∀ A ∈ ul ρ (GeometricInertiaClosure 𝓦 P), padicComplexMatrixRep ρ e * A * padicComplexMatrixRep ρ e⁻¹ ∈ ul ρ (GeometricInertiaClosure 𝓦 P) ∧ π (padicComplexMatrixRep ρ e * A * padicComplexMatrixRep ρ e⁻¹) = padicComplexMatrixRep μ e *ᵥ π A := fun e A a =>
    have := padicComplexMatrixRep_conj_mem_log_span un (conj_mem_Dp (fun I b => (sw.2.2.1 I b).2.2.1) e) a
    ⟨this, eq e ⟨A, a⟩ ⟨_, this⟩ (by simp only [baseChange_eq_padicComplexMatrixRep]; rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one])⟩
  have nr : HoldsNearIdentityInKernel 𝓦 (μ · = 1) := fun I b => (P.isOpen.eventually_mem (one_mem _)).mono fun e x y z => kμ (mem_geometricInertiaClosure b x z y)
  have th : Θ _ μ = 1 := by
    obtain ⟨s, hs, ψ, ψ1, hψ⟩ := sg p Y Z 𝓦 Θ h2 sw I hI (fun _ => m) (fun _ => μ) P.toOpenSubgroup fun _ => ⟨rμ, nr, fun e u => isNilpotent_bc_sub_one_iff.1
      (isNilpotent_adjoint_subquotient_sub_one (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (cP _ (inv_mem u)).choose_spec).1 (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (cP _ (inv_mem (inv_mem u))).choose_spec).1 _ π sπ (cj e))⟩
    refine sub_eq_zero.1 ((((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ?_)).pow 2).mul_right_eq_zero.1 hΘ)
    have : 0 ∈ (Θ _ μ).charpoly.roots := (Polynomial.mem_roots (charpoly_monic _).ne_zero).2 (by simp [eval_charpoly, det_neg, z])
    obtain ⟨a, ha, a0⟩ := Multiset.mem_map.1 (hψ 0 ▸ this :)
    obtain ⟨v, v0, α, hv, hα⟩ := exists_left_eigenvector_of_log_charpoly_root (hasPrimePowerDerivative_padicComplexMatrixRep_pow rμ.1 rμ.2.1 (sm hI hs)) (Polynomial.isRoot_of_mem_roots ha)
    let f := dotProductBilin ℂ_[p] ℂ_[p] v ∘ₗ π
    have fe : ∀ A, f A = v ⬝ᵥ π A := fun _ => rfl
    obtain ⟨J, hJ, e, eJ, eP, e1, f0⟩ : ∃ J ∈ 𝓦, ∃ e ∈ J, e ∈ P.toSubgroup ∧ Z.pr e = 1 ∧ f (lm p (padicComplexMatrixRep ρ e)) ≠ 0 := by
      by_contra! H
      have := geometricInertiaClosure_induction (𝓦 := 𝓦) (P := P.toSubgroup) {d | f (unipotentLog₂ p (n + 1) (padicComplexMatrixRep ρ d)) = 0} (isClosed_eq (f.continuous_of_finiteDimensional.comp (by unfold unipotentLog₂; fun_prop)) continuous_const) (by simp [unipotentLog₂])
        fun J hJ e a b c y d g => (form_unipotentLog_mul_eq (padicComplexMatrixRep ρ) _ un (mem_geometricInertiaClosure hJ b c a) f f.continuous_of_finiteDimensional (fun y u => by
          rw [← (hasPrimePowerDerivative_unipotentLog (un _ (mem_geometricInertiaClosure hJ b c a))).lm, fe, (cj y (lm p (padicComplexMatrixRep ρ e)) (Submodule.subset_span ⟨e, mem_geometricInertiaClosure hJ b c a, rfl⟩)).2, ← baseChange_eq_padicComplexMatrixRep μ, show μ y = 1 from kμ u, ← map_one μ, baseChange_eq_padicComplexMatrixRep, map_one, one_mulVec]
          exact H J hJ e a b c) d).trans g
      refine v0 (dotProduct_eq_zero_iff.1 fun w => ?_)
      obtain ⟨A, a, rfl⟩ := sπ w
      refine (Submodule.span_le (p := LinearMap.ker f)).2 ?_ a
      rintro _ ⟨d, u, rfl⟩
      exact (congrArg f (hasPrimePowerDerivative_unipotentLog (un d u)).lm).trans (this d u)
    obtain ⟨N, N0, t, tJ, pt, ht⟩ := exists_pow_projection_eq_of_eventually (sw.2.2.1 J hJ).1 (sw.2.2.1 J hJ).2.2.2.2 ((sw.2.2.1 I hI).2.2.2.1 s hs).2 (((sw.2.2.2 m μ rμ).1 nr I hI).2 J hJ)
    replace ht : padicComplexMatrixRep μ t = padicComplexMatrixRep μ s ^ N := by rw [← map_pow, ← baseChange_eq_padicComplexMatrixRep, ← ht (pow_mem hs N) tJ pt]; rfl
    have ct : zC p (ch t) = zC p (ch s) ^ N := by rw [ch, ← pt, map_pow, map_pow, Units.val_pow_eq_pow_val, map_pow]
    have cs := hasPrimePowerDerivative_character_pow h2 (sm hI hs)
    have pw : ∀ N, v ᵥ* padicComplexMatrixRep μ s ^ N = α ^ N • v := fun N => by
      induction N with
      | zero => simp
      | succ N q => rw [pow_succ, ← vecMul_vecMul, q, smul_vecMul, hv, smul_smul, pow_succ]
    obtain ⟨w, w0, M, M0, hw⟩ := exists_weight_ne_zero i ho ac' vu fl bw h2 sw so mo o _ lD hJ tJ (fun z => by
      obtain ⟨M, M0, z⟩ := isOfFinOrder_iff_pow_eq_one.1 z
      rw [cs.fin (mul_ne_zero N0 M0.ne') (by rw [pow_mul, ← ct, ← map_pow, ← Units.val_pow_eq_pow_val, z, Units.val_one, map_one]), map_zero] at ψ1
      exact zero_ne_one ψ1) f (β := α ^ N) (fun A a => by rw [fe, (cj t A a).2, dotProduct_mulVec, ht, pw, smul_dotProduct]; rfl) eJ eP e1 f0
    rw [ct, ← pow_mul, ← zpow_natCast _ N, ← _root_.zpow_mul] at hw
    have := congrArg ψ (smul_eq_zsmul_of_pow_eq_zpow hα cs ((ch s).isUnit.map _).ne_zero hw)
    rw [map_nsmul, map_zsmul, a0, ψ1] at this
    simp [N0, M0, w0] at this
  have : ∀ k : GeometricInertiaUnion 𝓦, ∃ R : Matrix _ _ ℂ_[p], ∀ x, lgF φ (R *ᵥ x) = lg k.1 (lgF φ x) := fun ⟨_, J, a, e, b, _, c⟩ => ⟨_, fun x => c ▸ (ac e x).2 (sm a (inv_mem b))⟩
  choose R hR using this
  let W := fun i => Submodule.span ℂ_[p] ((fun w : List (GeometricInertiaUnion 𝓦) => (w.map R).prod) '' {w | i ≤ w.length})
  have w1 : ul ρ (GeometricInertiaClosure 𝓦 P) ≤ W 1 := Submodule.span_le.2 (by
    have := geometricInertiaClosure_induction (𝓦 := 𝓦) (P := P.toSubgroup) {d | padicComplexMatrixRep ρ d - 1 ∈ W 1} ((W 1).closed_of_finiteDimensional.preimage (f := fun d => padicComplexMatrixRep ρ d - 1) (by fun_prop)) (by simp) fun J hJ e a b c y _ g => by
      have : padicComplexMatrixRep ρ e - 1 ∈ W 1 := sub_one_mem_of_unipotentLog_mem (u0 e (mem_geometricInertiaClosure hJ b c a)) _ (fun _ x _ y => mul_mem_span_long_words_of_le_add R x y one_le_two) (Submodule.subset_span ⟨[⟨_, J, hJ, e⁻¹, inv_mem a, by rw [map_inv, c, inv_one], rfl⟩], Nat.le_refl 1, by
        rw [← (hasPrimePowerDerivative_unipotentLog (un e (mem_geometricInertiaClosure hJ b c a))).lm]
        refine (List.prod_singleton ..).trans (matrix_eq_of_apply_mulVec_eq i fun x => (hR ..).trans ?_)
        have := (ac e⁻¹ x).2
        rw [inv_inv] at this
        exact (this (sm hJ a)).symm⟩)
      refine Set.mem_of_eq_of_mem (y := (padicComplexMatrixRep ρ e - 1) * (padicComplexMatrixRep ρ y - 1) + (padicComplexMatrixRep ρ e - 1) + (padicComplexMatrixRep ρ y - 1)) ?_ (add_mem (add_mem (mul_mem_span_long_words_of_le_add R this g one_le_two) this) g)
      rw [map_mul]; noncomm_ring
    rintro _ ⟨d, u, rfl⟩
    exact (congrArg (· ∈ W 1) (hasPrimePowerDerivative_unipotentLog (un d u)).lm).mpr ((hasPrimePowerDerivative_unipotentLog (un d u)).mem _ (W 1).closed_of_finiteDimensional fun j => map_pow (padicComplexMatrixRep ρ) d _ ▸ this _ (pow_mem u _)))
  obtain ⟨J, hJ, e, eJ, e1, rfl⟩ := hk
  have hA : lm p (padicComplexMatrixRep ρ e⁻¹) ∈ ul ρ (GeometricInertiaClosure 𝓦 P) := by
    obtain ⟨M, M0, w⟩ := exists_pow_mem_geometricInertiaClosure P hJ (e := e⁻¹) (by rw [map_inv, e1, inv_one]) (inv_mem eJ)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 M0 : (M : ℂ_[p]) ≠ 0), ← ((hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm hJ (inv_mem eJ))).pw M).lm, ← map_pow]
    exact Submodule.subset_span ⟨_, w, rfl⟩
  have ae := fun x => (ac e x).2 (sm hJ (inv_mem eJ))
  have as := fun x => (ac s x).2 (sm hI (inv_mem hs))
  have x1 := hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm hI hs)
  have x2 := hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm hI (inv_mem hs))
  have x3 := hasPrimePowerDerivative_padicComplexMatrixRep_pow rμ.1 rμ.2.1 (sm hI hs)
  rw [show lm p (padicComplexMatrixRep μ s) = _ from sn p Y Z 𝓦 Θ h2 sw m μ rμ nr th I hI s hs] at x3
  simp only [baseChange_eq_padicComplexMatrixRep] at ae as
  generalize lm p (padicComplexMatrixRep ρ e⁻¹) = A at hA ae
  generalize lm p (padicComplexMatrixRep ρ s⁻¹) = X at x2 as
  generalize lm p (padicComplexMatrixRep ρ s) = X' at x1
  generalize lm p (zC p (ch s)) = c at x3
  obtain rfl : X' = -X := by
    have := x1.mul x2
    simp only [← map_pow, ← map_mul, inv_pow, mul_inv_cancel, map_one, mul_one, one_mul] at this
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique this (hasPrimePowerDerivative.cst 1))
  have x4 := (x1.mul (hasPrimePowerDerivative.cst A)).mul x2
  simp only [← map_pow, inv_pow, mul_one, one_mul, mul_zero, add_zero] at x4
  have x5 := x4.lin π π.continuous_of_finiteDimensional
  simp only [fun e => (cj e A hA).2] at x5
  simp only [map_pow] at x5
  have x6 := x3.lin ((mulVecBilin ℂ_[p] ℂ_[p]).flip (π A)) (LinearMap.continuous_of_finiteDimensional _)
  simp only [LinearMap.flip_apply, mulVecBilin_apply, one_mulVec, smul_mulVec] at x6
  have x7 := (ker ⟨_, sub_mem (x4.mem _ (Submodule.closed_of_finiteDimensional _) fun j => sub_mem (cj _ A hA).1 hA) (Submodule.smul_mem _ c hA)⟩).1
    (show π (_ - _) = 0 by rw [map_sub, tendsto_nhds_unique x5 x6, map_smul, sub_self])
  have w2 : -X * A + A * X - c • A ∈ W 2 := (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) : _ ≤ W 2) x7
  · obtain ⟨b, hb, bs⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 w2
    refine ⟨b, fun w u => hb u, fun l u => ?_⟩
    obtain ⟨x, rfl⟩ := (ho l).1 u
    have : ∀ w : List (GeometricInertiaUnion 𝓦), w.foldr (lg ·.1) (lgF φ x) = lgF φ ((w.map R).prod *ᵥ x) := fun w => by
      induction w with
      | nil => simp
      | cons a w q => rw [List.foldr_cons, q, ← hR, mulVec_mulVec, List.map_cons, List.prod_cons]
    have t := congrArg (fun M => lgF φ (M *ᵥ x)) bs
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, map_sum, smul_mulVec, map_smul, sub_mulVec, add_mulVec, neg_mul, neg_mulVec, map_sub, map_add, map_neg] at t
    simp only [br, this, ← ae, ← as, mulVec_mulVec, Finsupp.sum, t]
    abel
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨M, a, b⟩ := (((mapClusterPt_one_atTop_pow q).frequently rp.2.2).and_eventually (eventually_ne_atTop 0)).exists
    exact (congrArg (· ∈ W 2) ((hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm hI ((sw.2.2.1 I hI).2.1 ⟨q, rfl⟩))).fin b (by rw [← map_pow, ← map_pow, ← baseChange_eq_padicComplexMatrixRep, a, ← map_one ρ, baseChange_eq_padicComplexMatrixRep, map_one]))).mpr (zero_mem _)
  · rintro _ ⟨A, B, rfl⟩
    exact sub_mem (mul_mem_span_long_words_of_le_add R (w1 A.2) (w1 B.2) le_rfl) (mul_mem_span_long_words_of_le_add R (w1 B.2) (w1 A.2) le_rfl)
end ProPGrothendieck.SO.F
