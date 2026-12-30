import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.WallCrossing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q) {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
include S
theorem subdiscEvaluationData_valid {O : Subgroup Y.Q} (sx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) [IsDomain (subdiscRing A O)] {σ m} (en : EnumeratesComplementOfPair₂ i e) (km : subdiscGaloisCompatible A O x i e σ m) (ky : CurveLayerCondition A O)
    (d0 : ∃ ψ, memCharacterSubdisc A O ψ ∧ ψ.1 (x i) ≠ 1) (cd : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → memCharacterSubdisc A O ζ → φ ζ = 0) → ∀ ψ, memCharacterSubdisc A O ψ → φ ψ = 0) : (subdiscEvaluationData A O x i e σ m).Ok := by
  classical
  have vr := vanishingOnSubdisc_of_kernelValuesFinrank ⟨characterDiscOfFreeGroup_holds, properRingLawsAndGerms_holds, properSmallGrowthVanishing_holds, qc_holds, tt_holds, j_sl, galoisActionAndLayers_holds, weightsZeroAndOne_holds, koszulCocycleRows_holds, kernelValuesFinrank_holds⟩
  have hp := Y.odd
  obtain ⟨-, e2, e4⟩ := characterDiscOfFreeGroup_holds p Y S O h x sx ch
  obtain ⟨w1, w2⟩ := properRingLawsAndGerms_holds p Y S O h x sx ch
  have rj := koszulCocycleRows_holds p Y S O h x sx ch X A i
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := sx.2; hz i ▸ (z i).2
  have ks : ∀ (ψ : CharacterSpace₂ p O) j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (kc O x i ψ.1 j) ∧ kc O x i ψ.1 j ∘ x = kv i j (ψ.1 ∘ x - 1) := fun ψ j =>
    Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ c ∘ x = kv i j (ψ.1 ∘ x - 1)) (((e4 ψ.1 _ ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)).imp fun _ u => ⟨u.1, u.2.1⟩)
  have ne := fun j => (en.2 (e j)).1 ⟨j, rfl⟩
  let q := subdiscQuotientMap A O
  have inj : ∀ f : AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → memCharacterSubdisc A O ζ → f.1 ζ = 0) → q f = 0 := fun f u => (subdiscQuotientMap_eq A O _).2 (cd f f.2 u)
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨fun ψ => ψ.1 (x i) - 1, sub_mem (w1 (x i)) (one_mem _)⟩
  have δ0 : q δ ≠ 0 := fun e => d0.elim fun ξ k => k.2 (sub_eq_zero.1 ((subdiscQuotientMap_eq A O _).1 e ξ k.1))
  refine ⟨(subdiscQuotientMap_on A O).forall.2 fun f h => inj f fun ζ t d => h ⟨ζ, t, d⟩, fun ζ q h z => ?_, fun v H => ?_, q δ, δ0, fun ζ H => ⟨fun y0 => ?_, fun T hS => ?_⟩⟩
  · refine congrFun ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V (j : Fin r) => A.bz ζ.1.1 (kc O x i ζ.1.1 (e j)) V) (fun j => (rj i).2.2.1 ζ.1 _ ζ.2.1 (ks ζ.1 _).1) q) ?_) z
    have h' := frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h)
    refine Set.Infinite.mono ?_ h'
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  · obtain ⟨l, k, V, lf, -⟩ := ky Set.univ univ_mem
    obtain ⟨v, rfl⟩ : ∃ w : Fin r → AnalyticFunctionAlgebra₂ p O, q ∘ w = v := (subdiscQuotientMap_on A O).comp_left v
    have lk : ∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, l u = 0 := fun u b => b.2 l lf.hb.2.1 lf.hb.1.1
    obtain ⟨w3, w4⟩ := w2 l lf.hb.1
    have wt : ∀ a (s : Finset (Fin r)), IsAnalyticAlongLineWithGrowth l (1 / ((1 : ℕ) + 1) + 0) (∑ j ∈ s, (fun ψ : CharacterSpace₂ p O => A.bz ψ.1 (kc O x i ψ.1 (e j)) (V a)) * (v j).1) := fun a s => by
      have u := fun j => w4 _ _ (((rj j).2.2.2 l lf.hb.1).2 (V a) 1 _ one_pos (lf.hb.2.2 a) rfl).1
      induction s using Finset.cons_induction with
      | empty => simpa using ((u i).1 _ _ (w3 _ (zero_mem _))).1
      | cons j s _ ih =>
        rw [Finset.sum_cons]
        exact ((w4 _ _ ((u _).1 _ _ (w3 _ (v j).2)).1).1 _ _ ih).2 le_rfl
    refine funext fun j => (mul_eq_zero.1 ((map_mul q _ _).symm.trans (inj (δ * v j) fun ζ t d => ?_))).resolve_left δ0
    obtain ⟨⟨f, hf, -⟩, u⟩ := (w4 _ _ (w3 _ (δ * v j).2)).2.2 ζ t
    rw [← (u f hf).2.1, germ_eq_zero_of_vanishing_off_zero hp lf.hb.1 t (φ := fun ψ => if memCharacterSubdisc A O ψ then (δ * v j).1 ψ else 0) ⟨hf.1, fun z ψ a b => (if_pos fun u c => by
      rw [b u c.1, d u c, lk u c]; simp).trans (hf.2 z ψ a b)⟩ ((w4 _ _ (w3 _ (zero_mem _))).2.2 ζ t).1 fun n z ψ o z0 => ite_eq_right_iff.2 fun dψ => ?_, map_zero]
    obtain ⟨c1, c2⟩ := q3_sum hp A sx.1 ψ.2.1 (fun j => (v j).1 ψ) _ (fun j => (ks ψ (e j)).1) .univ
    obtain ⟨β, hβ⟩ := lf.bb n z ψ _ o z0 c1 fun a => by
      have := vr p Y S O h x sx ch _ l _ _ lf.hb.1 (by norm_num) (wt a .univ) lk (fun ζ t d => (Finset.sum_apply _ _ _).trans (H ⟨ζ, t, d⟩ (V a))) n z ψ o dψ
      rw [c2]
      simpa [mul_comm] using this
    have b : ∀ u, ∑ k, (v k).1 ψ * ((ψ.1 (x i) - 1) * u (e k) - (ψ.1 (x (e k)) - 1) * u i) = β * sy u (ψ.1 ∘ x - 1) := fun u => by
      have : ∑ k, (v k).1 ψ • kv i (e k) (ψ.1 ∘ x - 1) = β • (ψ.1 ∘ x - 1) := funext fun a => by
        simpa [← (ks ψ _).2] using hβ _ (xO a)
      have := congrArg (formLinearMap u) this
      rw [map_sum, map_smul] at this
      simp only [map_smul] at this
      simpa [formLinearMap, symplecticForm_koszulVector] using this
    have b0 := b (Pi.single i.swap 1)
    have b1 := b (Pi.single (e j) 1)
    simp only [Pi.single_apply, (ne _).2, q3_ne i, (ne j).1.symm, en.1.eq_iff, if_false, mul_zero, sub_zero, Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at b0 b1
    change (ψ.1 (x i) - 1) * (v j).1 ψ = 0
    rcases mul_eq_zero.1 b0.symm with g | g
    · rw [mul_comm, b1, g, zero_mul]
    · rw [show ψ.1 (x i) - 1 = 0 by simpa using mul_eq_zero_of_symplectic_single_swap i 1 _ g, zero_mul]
  · obtain ⟨ζ, ⟨k, t⟩, d⟩ := ζ
    replace H : ζ.1 (x i) - 1 ≠ 0 := H
    obtain ⟨l₀, -, -, hl₀, -⟩ := e2 ζ
    have z0 : ∀ V, A.bz ζ.1 (ζ.1 - 1) V = 0 := fun V => by
      simpa using congrFun (((rj i).2.2.2 l₀ hl₀).1 k 0 ζ ⟨by simp, fun u hu => by simp [pow_add, pow_mul, t u hu]⟩) V
    have i2 := fun c V u => (rj i).2.1 ζ.1 c V u (z0 V)
    have y2 : ∀ V, (fun k => A.bz ζ.1 (kc O x i ζ.1 k) V) = 0 := fun V => by
      have a := i2 _ V (ks ζ i).1
      rw [(ks ζ i).2, symplecticForm_koszulVector, sub_self, mul_eq_zero_iff_left H] at a
      have s : (fun k => A.bz ζ.1 (kc O x i ζ.1 k) V) = Pi.single i.swap (A.bz ζ.1 (kc O x i ζ.1 i.swap) V) := funext fun k => by
        by_cases c : k = i.swap
        · simp [c]
        rw [Pi.single_eq_of_ne c]
        by_cases c' : k = i
        · exact c' ▸ a
        obtain ⟨j, rfl⟩ := (en.2 k).2 ⟨c', c⟩
        exact congrFun (congrFun y0 V) j
      have := i2 (ζ.1 - 1) V ⟨ζ.2.1.1, ζ.2.1.1.sub continuousOn_const, ζ.2.1.2.2.1, fun u hu w hw => ⟨(ζ.2.1.2.2.2 u hu w hw).1, by
        simp only [Pi.sub_apply, Pi.one_apply, (ζ.2.1.2.2.2 u hu w hw).1]; ring⟩⟩
      rw [z0, mul_zero, s] at this
      rw [s, (mul_eq_zero_iff_right H).1 (mul_eq_zero_of_symplectic_single_swap i _ _ this.symm), Pi.single_zero]
    have fi : LinearMap.ker (formLinearMap (ζ.1 ∘ x - 1)) ≤ A.KernelCocycleValues O x ζ.1 := fun w u => by
      obtain ⟨c, c1, c2, -⟩ := (e4 ζ.1 w ζ.2.1).2 u
      refine Submodule.subset_span ⟨c, c1, c2, funext fun V => (mul_eq_zero_iff_left H).1 ?_⟩
      rw [i2 c V c1, y2]
      simp [sy]
    have a := Submodule.finrank_mono fi
    have b := q3_dim (ζ.1 ∘ x - 1)
    rw [kernelValuesFinrank_holds p Y S O h x sx ch X A tg nc ζ ⟨k, t⟩] at a
    obtain ⟨-, z, -, c⟩ := sx
    have := c.1
    omega
  · obtain ⟨l, k, V, lf, hV⟩ := ky T hS
    obtain ⟨γ, P, a, u⟩ := exists_line_subdiscEvaluationData S A sx ch tg σ m ζ en km (sub_ne_zero.1 H) lf
    exact ⟨γ, P, _, u, fun _ => hV _⟩
theorem isDomain_subdiscRing (cd : SubdiscAnalyticVanishing) (sx : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q)) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) : IsDomain (subdiscRing A ⊤) := by
  replace cd := cd p Y S ⊤ h x sx ch X A tg nc rfl
  obtain ⟨l, fo⟩ := (cd 0 (zero_mem _)).2.2
  obtain ⟨w3, w4⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x sx ch).2 l fo.1
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, ⟨continuousOn_const, continuousOn_const, rfl, fun a _ b _ => by simp⟩, fun u m => (m trivial).elim⟩
  have t : Tr ζ := ⟨0, fun u _ => by simp [ζ]⟩
  have d : A.KillsWeightOneKernel ζ := fun _ _ => rfl
  have w := fun φ : AnalyticFunctionAlgebra₂ p ⊤ => (w4 _ _ (w3 _ φ.2)).2.2 ζ t
  refine (Ideal.Quotient.isDomain_iff_prime (subdiscIdeal A ⊤)).2 ⟨(Ideal.ne_top_iff_one _).2 fun o => one_ne_zero (o ζ d), fun {a b} o => ?_⟩
  obtain ⟨f, hf, -⟩ := (w a).1
  obtain ⟨g, hg, -⟩ := (w b).1
  have := (w (a * b)).1.unique (((w a).2 f hf).2.2 _ g hg).2 (y₂ := 0) ⟨⟨0, series_bounded_zero le_rfl⟩, fun z ψ _ c => (o ψ fun u m => by
    rw [c u trivial, (fo.2 u).2 m]; simp [ζ]).trans (mp_zero z).symm⟩
  exact (mul_eq_zero.1 this : f = 0 ∨ g = 0).imp (fun c : f = 0 => (cd _ a.2).1 l ζ fo t d (c ▸ hf)) fun c : g = 0 => (cd _ b.2).1 l ζ fo t d (c ▸ hg)
omit S
theorem subdiscAutomorphismSubgroup_of_subdiscAnalyticVanishing (cd : ProPGrothendieck.HyperbolicCurves.SubdiscAnalyticVanishing) : ProPGrothendieck.HyperbolicCurves.SubdiscAutomorphismSubgroup := by
  rintro p _ Y S _ h x hs ch X A tg cs rfl ky r i e N en d0 tv nm
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S _ h x hs ch X A i j).1) i
  have := isDomain_subdiscRing S A cd hs ch tg cs
  obtain ⟨σ, m, km⟩ := exists_subdiscGaloisCompatible S A hs ch en d0
  exact scalar_on_cohomology_or_matricesSpanTop A H en (toSubdiscFractionField_eq A ⊤) d0 (toSubdiscFractionField_isFreeProPOn₅ A ⊤) σ m km
    (scalar_or_full_matrix_dichotomy stableSubalgebraDichotomy_holds _ (subdiscEvaluationData_valid S A hs ch tg cs en km ky d0 fun φ a => (cd p Y S ⊤ h x hs ch X A tg cs rfl φ a).2.1)) N tv nm
end ProPGrothendieck.HyperbolicCurves
