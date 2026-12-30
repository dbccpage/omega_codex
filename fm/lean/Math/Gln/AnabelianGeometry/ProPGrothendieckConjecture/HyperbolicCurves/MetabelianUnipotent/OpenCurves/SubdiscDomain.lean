import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WallCrossing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.LineThroughPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.FreeLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.NonzeroRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
theorem restrictNonzeroRows_subdiscEvaluationSystem_ok : AL' fun p _ _ _ _ _ A O _ x => A.IsProPGroupOfCurve₂ → SubgroupLayerCondition O → ∀ [IsDomain (subdiscRing A O)] σ m, subdiscGaloisCompatibleAction A O x σ m → CurveLayerCondition A O → (∃ ψ, memCharacterSubdisc A O ψ ∧ ψ.1 (x 0) ≠ 1) →
    (∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → memCharacterSubdisc A O ζ → φ ζ = 0) → ∀ ψ, memCharacterSubdisc A O ψ → φ ψ = 0) → (restrictNonzeroRows (subdiscEvaluationSystem A O x σ m)).Ok := by
  classical
  obtain ⟨ec', wa, -, -, -, -, -, -, zz, -⟩ := j_P
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr tg ch _ σ m km ky d0 cd
  have k2 := exists_line_through_subdisc_point p X hp Q A O r x r1 fr tg ch σ m
  obtain ⟨-, -, -, e4, -⟩ := ec' p Q O r x hp r1 fr
  obtain ⟨w1, w2⟩ := wa p Q O r x hp r1 fr
  obtain ⟨-, i2, i3, i4⟩ := rowsStatement_holds p X hp Q A O r x r1 fr
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := fr.2.2; hz i ▸ (z i).2
  let q := subdiscQuotientMap A O
  have inj : ∀ f : AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → memCharacterSubdisc A O ζ → f.1 ζ = 0) → q f = 0 := fun f u => (subdiscQuotientMap_eq A O _).2 (cd f f.2 u)
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨fun ψ => ψ.1 (x 0) - 1, sub_mem (w1 (x 0)) (one_mem _)⟩
  have δ0 : q δ ≠ 0 := fun e => d0.elim fun ξ k => k.2 (sub_eq_zero.1 ((subdiscQuotientMap_eq A O _).1 e ξ k.1))
  refine restrictNonzeroRows_valid _ r1 (fun ζ q h z => ?_) (fun v h => ?_) ⟨q δ, δ0, fun ζ h S hS => ?_⟩
  · refine congrFun ((zz p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V (j : Fin r) => A.yv O x ζ.1.1 V j.succ) (fun j => i3 ζ.1 j.succ ζ.2.1) q) ?_) z
    have h' := frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h)
    refine Set.Infinite.mono ?_ h'
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  · obtain ⟨l, k, V, lf, -⟩ := ky Set.univ univ_mem
    obtain ⟨v, rfl⟩ : ∃ w : Fin r → AnalyticFunctionAlgebra₂ p O, q ∘ w = v := (subdiscQuotientMap_on A O).comp_left v
    have lk : ∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, l u = 0 := fun u b => b.2 l lf.hb.2.1 lf.hb.1.1
    obtain ⟨w3, w4⟩ := w2 l lf.hb.1
    have wt : ∀ i (s : Finset (Fin r)), IsAnalyticAlongLineWithGrowth l (1 / ((1 : ℕ) + 1) + 0) (∑ j ∈ s, (fun ψ : CharacterSpace₂ p O => A.yv O x ψ.1 (V i) j.succ) * (v j).1) := fun i s => by
      have u := fun j => w4 _ _ ((i4 l lf.hb.1).2 (V i) 1 j one_pos (lf.hb.2.2 i))
      induction s using Finset.cons_induction with
      | empty => simpa using ((u 0).1 _ _ (w3 _ (zero_mem _))).1
      | cons j s _ ih =>
        rw [Finset.sum_cons]
        exact ((w4 _ _ ((u _).1 _ _ (w3 _ (v j).2)).1).1 _ _ ih).2 le_rfl
    refine funext fun j => (mul_eq_zero.1 ((map_mul q _ _).symm.trans (inj (δ * v j) fun ζ t d => ?_))).resolve_left δ0
    obtain ⟨⟨f, hf, -⟩, u⟩ := (w4 _ _ (w3 _ (δ * v j).2)).2.2 ζ t
    rw [← (u f hf).2.1, germ_eq_zero_of_vanishing_off_zero hp lf.hb.1 t (φ := fun ψ => if memCharacterSubdisc A O ψ then (δ * v j).1 ψ else 0) ⟨hf.1, fun z ψ a b => (if_pos fun u c => by
      rw [b u c.1, d u c, lk u c]; simp).trans (hf.2 z ψ a b)⟩ ((w4 _ _ (w3 _ (zero_mem _))).2.2 ζ t).1 fun n z ψ o z0 => ite_eq_right_iff.2 fun dψ => ?_, map_zero]
    obtain ⟨c1, c2, -⟩ := e4 ψ.1 (Fin.cons 0 fun j => (v j).1 ψ) ψ.2.1
    obtain ⟨β, hβ⟩ := lf.bb n z ψ _ o z0 c1 fun i => by
      have := boundedHom_characterSpace_function_aux hp r1 fr _ l _ _ lf.hb.1 (by norm_num) (wt i .univ) lk (fun ζ t d => (Finset.sum_apply _ _ _).trans (h ⟨ζ, t, d⟩ (V i))) n z ψ o dψ
      rw [i2 _ _ _ c1, c2, dotProduct, Fin.sum_univ_succ]
      simpa using this
    have b0 : 0 = β * (ψ.1 (x 0) - 1) := (congrFun c2 0).symm.trans (hβ _ (xO 0))
    have b1 : (v j).1 ψ = β * (ψ.1 (x j.succ) - 1) := (congrFun c2 j.succ).symm.trans (hβ _ (xO _))
    change (ψ.1 (x 0) - 1) * (v j).1 ψ = 0
    rw [b1]
    linear_combination -(ψ.1 (x j.succ) - 1) * b0
  · obtain ⟨l, k, V, lf, hV⟩ := ky S hS
    obtain ⟨γ, P, i, u⟩ := k2 ζ l k V km (sub_ne_zero.1 h) lf
    exact ⟨γ, P, _, u, fun _ => hV _⟩
theorem isDomain_subdiscRing_of_analyticVanishing (cd : CD5) : F5 fun _ _ _ _ _ _ A _ _ => IsDomain (subdiscRing A ⊤) := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg
  replace cd := cd p X hp Q A ⊤ r x r1 fr rfl tg
  obtain ⟨l, fo⟩ := (cd 0 (zero_mem _)).2.2
  obtain ⟨w3, w4⟩ := (ringLawsAndGerms_holds p Q ⊤ r x hp r1 fr).2 l fo.1
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨1, ⟨continuousOn_const, continuousOn_const, rfl, fun a _ b _ => by simp⟩, fun u m => (m trivial).elim⟩
  have t : Tr ζ := ⟨0, fun u _ => by simp [ζ]⟩
  have d : A.KillsWeightOneKernel ζ := fun _ _ => rfl
  have w := fun φ : AnalyticFunctionAlgebra₂ p ⊤ => (w4 _ _ (w3 _ φ.2)).2.2 ζ t
  refine (Ideal.Quotient.isDomain_iff_prime (subdiscIdeal A ⊤)).2 ⟨(Ideal.ne_top_iff_one _).2 fun o => one_ne_zero (o ζ d), fun {a b} o => ?_⟩
  obtain ⟨f, hf, -⟩ := (w a).1
  obtain ⟨g, hg, -⟩ := (w b).1
  have := (w (a * b)).1.unique (((w a).2 f hf).2.2 _ g hg).2 (y₂ := 0) ⟨⟨0, series_bounded_zero le_rfl⟩, fun z ψ _ c => (o ψ fun u m => by
    rw [c u trivial, (fo.2 u).2 m]; simp [ζ]).trans (mp_zero z).symm⟩
  exact (mul_eq_zero.1 this : f = 0 ∨ g = 0).imp (fun c : f = 0 => (cd _ a.2).1 l ζ fo t d (c ▸ hf)) fun c : g = 0 => (cd _ b.2).1 l ζ fo t d (c ▸ hg)
theorem openSubdiscAutomorphismSubgroup_of_admissible (kt : AdmissibleCurveCondition) (cd : CD5) : OpenSubdiscAutomorphismSubgroup := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg ok N d0 tv nm
  have ch : SubgroupLayerCondition (⊤ : Subgroup Q) := fun _ _ _ => by simp
  have H := dp_h exponentialLogarithm_ec_holds ringLawsAndGerms_holds proTwoSectionsEllipticCurve_holds hp ch r1 fr (rowsStatement_holds p X hp Q A ⊤ r x r1 fr).1
  have : IsDomain (subdiscRing A ⊤) := isDomain_subdiscRing_of_analyticVanishing cd p X hp Q A ⊤ r x r1 fr rfl tg
  obtain ⟨σ, m, km⟩ := exists_subdiscGaloisCompatibleAction p X hp Q A ⊤ r x r1 fr ch d0
  exact scalar_on_cohomology_or_exists_analytic A H r1 (toSubdiscFractionField_eq A ⊤) d0 (toSubdiscFractionField_isFreeProPOn₅ A ⊤) σ m km
    (scalar_or_full_matrix_dichotomy stableSubalgebraDichotomy_holds _ (restrictNonzeroRows_subdiscEvaluationSystem_ok p X hp Q A ⊤ r x r1 fr tg ch σ m km (kt p X hp Q A ok) d0 fun φ a => (cd p X hp Q A ⊤ r x r1 fr rfl tg φ a).2.1)) N tv nm
end ProPGrothendieck.HyperbolicCurves
