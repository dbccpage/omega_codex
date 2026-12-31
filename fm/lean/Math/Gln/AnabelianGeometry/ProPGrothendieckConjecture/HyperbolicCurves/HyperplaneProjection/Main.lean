import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Filtration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.VertexGroupConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LinearConstancy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Pullback

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J MvPolynomial
open scoped Pointwise Matrix
section
variable {D R R' : Type} [Field D] [CommRing R] [CommRing R'] {h : ℕ}
theorem map_bilinearForm_comp {T : Type} [FunLike T R R'] [RingHomClass T R R'] (φ : T) (u v : Ix h → R) : φ (sy u v) = sy (φ ∘ u) (φ ∘ v) := by
  simp [sy, map_sum]
def gpT (y e a : Ix h → R) : Ix h → R := sy y e • a - sy y a • e
theorem bilinearForm_projection_eq_zero (y e a : Ix h → R) : sy y (gpT y e a) = 0 := by
  rw [gpT, (isLinearMap_sy y).map_sub, (isLinearMap_sy y).map_smul, (isLinearMap_sy y).map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
variable [Algebra D R] [Algebra D R'] (F : MvPolynomial (Ix h ⊕ Ix h) D)
def projectedEvaluation (y e : Ix h → R) (u : Ix h ⊕ Ix h → R) : R := aeval (Sum.elim (gpT y e (u ∘ .inl)) (gpT y e (u ∘ .inr))) F
theorem map_projectedEvaluation (φ : R →ₐ[D] R') (y e u) : φ (projectedEvaluation F y e u) = projectedEvaluation F (φ ∘ y) (φ ∘ e) (φ ∘ u) := by
  rw [projectedEvaluation, projectedEvaluation, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  rcases i with i | i <;> simp [gpT, map_bilinearForm_comp φ, Function.comp_def]
theorem isHomogeneous_one_projection (e a : Ix h → D) (i) : (gpT X (C ∘ e) (C ∘ a) i : MvPolynomial (Ix h) D).IsHomogeneous 1 := by
  have s : ∀ v : Ix h → D, (sy X (C ∘ v) : MvPolynomial (Ix h) D).IsHomogeneous 1 := fun v =>
    .sum _ _ _ fun j _ => ((isHomogeneous_X D _).mul (isHomogeneous_C _ _)).sub ((isHomogeneous_X D _).mul (isHomogeneous_C _ _))
  exact ((s e).mul (isHomogeneous_C _ _)).sub ((s a).mul (isHomogeneous_C _ _))
theorem exists_nat_bilinearForm_ne_zero {y : Ix h → D} (o : y ≠ 0) : ∃ e : Ix h → ℕ, sy y (Nat.cast ∘ e) ≠ 0 := by
  classical
  obtain ⟨i, o⟩ := Function.ne_iff.1 o
  rcases i with i | i
  · exact ⟨Pi.single (.inr i) 1, by simpa [sy, Pi.single_apply] using o⟩
  · exact ⟨Pi.single (.inl i) 1, by simpa [sy, Pi.single_apply] using o⟩
theorem exists_homogeneous_equations_isotropy_locus [CharZero D] {Z : Set (Ix h → D)} (v : NodalCurveReduction.FormVanishesOn F Z) : ∃ 𝓕 : Set (MvPolynomial (Ix h) D), 𝓕.Countable ∧ (∀ f ∈ 𝓕, (∃ d, f.IsHomogeneous d) ∧ ∀ y ∈ Z, eval y f = 0) ∧
    ∀ y ≠ 0, (∀ f ∈ 𝓕, eval y f = 0) → ∀ a b, sy y a = 0 → sy y b = 0 → NodalCurveReduction.e2 F a b = 0 := by
  have k : ∀ (y e : Ix h → D) (u : Ix h ⊕ Ix h → D), eval y (projectedEvaluation F X (C ∘ e) (C ∘ u)) = projectedEvaluation F y e u := fun y e u => by
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, map_projectedEvaluation]; congr 1 <;> funext i <;> simp
  have k' : ∀ (y e : Ix h → D) (u : Ix h ⊕ Ix h → D), eval u (projectedEvaluation F (C ∘ y) (C ∘ e) X) = projectedEvaluation F y e u := fun y e u => by
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, map_projectedEvaluation]; congr 1 <;> funext i <;> simp
  refine ⟨Set.range fun n : (Ix h → ℕ) × (Ix h ⊕ Ix h → ℕ) => projectedEvaluation F X (C ∘ Nat.cast ∘ n.1) (C ∘ Nat.cast ∘ n.2), Set.countable_range _, ?_, fun y o z a b ha hb => ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨⟨_, (isHomogeneous_two_mul_of_bihomogeneous v.1).aeval (n := 1) _ fun i => ?_⟩, fun y m => (k _ _ _).trans (v.2 y m _ _ (bilinearForm_projection_eq_zero _ _ _) (bilinearForm_projection_eq_zero _ _ _))⟩
    rcases i with i | i <;> exact isHomogeneous_one_projection _ _ i
  obtain ⟨e, o⟩ := exists_nat_bilinearForm_ne_zero o
  have : (projectedEvaluation F (C ∘ y) (C ∘ Nat.cast ∘ e) X : MvPolynomial (Ix h ⊕ Ix h) D) = 0 := funext_set (fun _ => Set.range (Nat.cast : ℕ → D)) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun u m => by
    choose n m using m
    rw [k', map_zero, ← k, show u = Nat.cast ∘ fun i => n i trivial from funext fun i => (m i trivial).symm]
    exact z _ ⟨(e, _), rfl⟩
  have t : ∀ a, sy y a = 0 → gpT y (Nat.cast ∘ e) ((sy y (Nat.cast ∘ e))⁻¹ • a) = a := fun a ha => by
    rw [gpT, (isLinearMap_sy y).map_smul, ha, smul_inv_smul₀ o]; simp
  have := (k' y _ (Sum.elim ((sy y (Nat.cast ∘ e))⁻¹ • a) ((sy y (Nat.cast ∘ e))⁻¹ • b))).symm.trans (by rw [this, map_zero])
  rwa [projectedEvaluation, Sum.elim_comp_inl, Sum.elim_comp_inr, t a ha, t b hb] at this
end
theorem gp_le (co : RestrictionCompositionFormRules) {p : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {X : ClosedCurveField p} {t B J} {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} {π} (mp : IsUnramifiedContinuousMap X t B J π) (kp : MapsKernelsToKernels X t B π S)
    {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) {m : ℕ} {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) : S.CocycleValueSpan O x ζ ≤ CocycleValueSpan₂ X t B π O x ζ := by
  refine Submodule.span_mono ?_
  rintro w ⟨ψ, c, z, e1, e2, e3⟩
  refine ⟨ψ, c, z, e1, e2, ?_⟩
  obtain ⟨N, n⟩ := exists_openNormalSubgroup_subset_of_mem_nhds _ (ker_mem_nhds_one_of_pow_eq_one systemsCocyclesSecondHomology_holds hx z (pow_pos (Fact.out : p.Prime).pos m) fun i => by
    rw [show ψ (x i) = _ from congrFun e1 i, Function.comp, ← map_pow, hζ i, map_one])
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := zc_mono_of_eqOn (fun u hu => (n u hu).1) z fun u hu => (n u hu).2.symm
  rw [← ((co p X Y.odd t B J Y.Q π mp N.toOpenSubgroup).2 1 c z1).1 ψ c (fun u hu => (n u hu).2.symm) fun _ _ => rfl]
  exact kp N c z1 fun f v V hV => (cv_congr_of_eqOn (lb_HC fieldNaturality_holds) S N.toOpenSubgroup z1 (fun u hu => ⟨(n u hu).2, rfl⟩) f v hV).symm.trans (e3 f v V hV)
theorem three_le_rank_of_linearIndependent {K I V : Type} [Field K] [Fintype I] {n : ℕ} (A : Matrix (Fin n) I K) (g : Fin n → V → K) (α : Fin 3 → I → K)
    (li : LinearIndependent K fun j v => ∑ i, (A *ᵥ α j) i * g i v) : 3 ≤ A.rank := by
  have : LinearIndependent K fun i => A.mulVecLin.rangeRestrict (α i) := by
    refine .of_comp (Fintype.linearCombination K g ∘ₗ Submodule.subtype _) ?_
    convert li using 1
    funext i V
    simp [Fintype.linearCombination_apply]
  exact (Fintype.card_fin 3).symm.trans_le this.fintype_card_le_finrank
theorem form_eq_zero_of_map_form_eq_zero {C D : Type} [Field C] [Field D] (e : C →+* D) {h : ℕ} {F : MvPolynomial (Ix h ⊕ Ix h) C} {y a b : Ix h → C} (o : y ≠ 0) (ha : sy y a = 0) (hb : sy y b = 0)
    (k : e ∘ y ≠ 0 → ∀ a b, sy (e ∘ y) a = 0 → sy (e ∘ y) b = 0 → NodalCurveReduction.e2 (F.map e) a b = 0) : NodalCurveReduction.e2 F a b = 0 := by
  have := k (fun q => o (funext fun j => e.injective ((congrFun q j).trans (map_zero _).symm))) (e ∘ a) (e ∘ b)
    (by rw [← map_bilinearForm_comp, ha, map_zero]) (by rw [← map_bilinearForm_comp, hb, map_zero])
  apply e.injective
  rw [map_zero, ← this, NodalCurveReduction.e2, NodalCurveReduction.e2, eval_map, ← Sum.comp_elim]
  exact eval₂_comp _ _ _
theorem exists_db_of_jt_eq_zero (zo : OrderOfZeroOfForms) (rw : UnramifiedMapRows) {p : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {X : ClosedCurveField p} {t B J} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {π} (mp : IsUnramifiedContinuousMap X t B J π)
    {O : OpenNormalSubgroup Y.Q} {h n : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O.toSubgroup x) (j : ∀ s ∈ J, π s ∈ O) {g : Fin n → X.Ω} {A} (b : IsFormMatrix X t B J π O.toSubgroup x g A)
    {d : Derivation (Qb p) X.Ω X.Ω} (hd : d t = 1) (V : X.PP t Bᶜ) {y β : Ix h → ℂ_[p]} (hy : ∀ β, sy y β = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x β) V) (n1 : ‖β‖ ≤ 1) (n0 : β ≠ 0)
    (z : ∀ j < 2, jt d g (A *ᵥ β) V j = 0) : ∃ k, HasDoubleZeroRow p β y (CocycleValueSpan₂ X t B π O.toSubgroup x) k := by
  obtain ⟨ρ, w, s1, s2⟩ := zo p X Y.odd t B J Y.Q π mp n g (A *ᵥ β) d 2 hd b.2.1 V V.2 z
  obtain ⟨k, R, o⟩ := rw p X t B J Y S π mp O h x hx j V ρ w β y 2 s1 n1 n0 two_pos hy fun W o => by
    rw [b.2.2]; exact s2 W o
  rw [show (1 / ((2 : ℕ) + 1) : ℝ) = 1 / 3 by norm_num] at o
  exact ⟨k, R, o⟩
theorem sourcePointsOnTargetCurve_of_affineModelOfSource (co : RestrictionCompositionFormRules) (zc : ExistsFormMatrix) (zo : OrderOfZeroOfForms) (rw : UnramifiedMapRows) (up : GenericPointsLieOnCurves) (tg : TargetOverLimitField) (af : AffineModelOfSource) : SourcePointsOnTargetCurve := by
  intro p _ _ X t B J Y S π mp G _ _ h r x F α ly dim cs kp li
  obtain ⟨D, _, _, _, _, e, Ψ, s, c', N, e1, sat, lm, e2, vn⟩ := tg p Y.Q G Y.g h r x Y.pro ly S F dim cs
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
  obtain ⟨O, eO⟩ : ∃ O : OpenNormalSubgroup Y.Q, r.ker = O.toSubgroup := ⟨⟨⟨r.ker, ly.2.1⟩, inferInstance⟩, rfl⟩
  rw [eO] at hx li e2 ⊢
  obtain ⟨J', hJ, -, m'⟩ := (co p X Y.odd t B J Y.Q π mp O.toOpenSubgroup).1
  replace m' : IsUnramifiedContinuousMap X t B J' π := m' Y.Q id continuousOn_id fun _ _ _ _ => rfl
  have j' : ∀ s ∈ J', π s ∈ O := fun s o => ((hJ s).1 o).2
  obtain ⟨n, g, A, b⟩ := zc p X t B J' Y S π m' O h x hx j'
  obtain ⟨d, hd⟩ := exists_derivation_parameter_eq_one ev_holds₂ Y.odd mp.rc.1
  obtain ⟨c, hc⟩ := af p X Y.odd t B h n g A d mp.rc.2.1 hd b.1 (three_le_rank_of_linearIndependent A (fun i (V : X.PP t Bᶜ) => X.ev V (g i)) α (by simpa only [← b.2.2] using li))
  obtain ⟨𝓕, f1, f2, f3⟩ := exists_homogeneous_equations_isotropy_locus _ vn
  obtain ⟨E, E1, E2⟩ := up p h D Fact.out (by rw [← map_natCast e, e1, NodalCurveReduction.norm_prime_padicComplex₁₃]) ℂ_[p] e (CocycleValueSpan₂ X t B π O.toSubgroup x) Ψ s c c' N 𝓕 e1 (NodalCurveReduction.padicComplex_uncountable p) sat lm
    (fun m ζ o => (e2 ζ).trans (Submodule.span_mono (Set.image_mono (gp_le co mp kp hx o)))) f1 f2
  refine (hc E E1).mono ?_
  rintro _ ⟨V, ⟨z, z1, z2, z3, z4, z5⟩, rfl⟩
  have y : ∀ β, sy (c.jt z 0) β = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x β) V := fun β => (z5 0 β).trans (b.2.2 β V).symm
  refine ⟨V, fun a a' ha hb => form_eq_zero_of_map_form_eq_zero (e : ℂ_[p] →+* D) z3.2.1 ((y a).trans ha) ((y a').trans hb) fun o => f3 _ o (E2 z z1 z2 z3 z4 fun β n1 n0 T => ?_), rfl⟩
  refine exists_db_of_jt_eq_zero zo rw S m' hx j' b hd V y n1 n0 fun j o => ?_
  rw [← z5]
  interval_cases j
  exacts [T.2.1, T.2.2]
end ProPGrothendieck.HyperbolicCurves
