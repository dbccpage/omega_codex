import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineThroughPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
def restrictNonzeroRows {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) : DichotomyData C r :=
  { Λ := K.Λ, F := K.F, T := {ζ : K.T // K.y ζ ≠ 0}, Z := K.Z, E := K.E, ev := fun ζ => K.ev ζ.1, y := fun ζ => K.y ζ.1, 𝓩 := K.𝓩, 𝓔 := K.𝓔, σ := K.σ, m := K.m }
theorem restrictNonzeroRows_valid {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) (r1 : 1 ≤ r)
    (zz : ∀ ζ (q : MvPolynomial (Fin r) C), (∃ᶠ z in K.𝓩, MvPolynomial.eval (K.y ζ z) q = 0) → ∀ z, MvPolynomial.eval (K.y ζ z) q = 0)
    (van : ∀ v : Fin r → K.Λ, (∀ ζ z, K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) = 0) → v = 0)
    (le : ∃ δ ≠ 0, ∀ ζ, K.ev ζ δ ≠ 0 → ∀ S ∈ K.𝓩, ∃ γ P z, K.IsLineWithRows ζ γ P z ∧ ∀ i, z i ∈ S) : (restrictNonzeroRows K).Ok := by
  have van' : ∀ v : Fin r → K.Λ, (∀ ζ, K.y ζ ≠ 0 → ∀ z, K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) = 0) → v = 0 := fun v h => van v fun ζ z => by
    by_cases o : K.y ζ = 0
    · rw [o, Pi.zero_apply, zero_dotProduct]
    · exact h ζ o z
  obtain ⟨δ, δ0, le⟩ := le
  refine ⟨fun f h => congrFun (van' (fun _ => f) fun ζ o z => ?_) ⟨0, r1⟩, fun ζ => zz ζ.1, fun v h => van' v fun ζ o => h ⟨ζ, o⟩, δ, δ0, fun ζ o => ⟨ζ.2, fun S hS => ?_⟩⟩
  · have : K.ev ζ ∘ (fun _ : Fin r => (f : K.Λ)) = 0 := funext fun _ => h ⟨ζ, o⟩
    exact (congrArg _ this).trans (dotProduct_zero _)
  · obtain ⟨γ, P, z, L, e⟩ := le ζ.1 o S hS
    exact ⟨γ, P, z, ⟨L.at0, L.det, L.sv, L.sa⟩, e⟩
theorem restrictNonzeroRows_ok : AL' fun p _ _ _ _ _ A O _ x => A.IsProPGroupOfCurve₂ → SubgroupLayerCondition O → ∀ [IsDomain (AnalyticFunctionAlgebra₂ p O)] σ m, A.KummerCondition₃ O x σ m → CurveLayerCondition A O → (restrictNonzeroRows (A.kk O x σ m)).Ok := by
  obtain ⟨ec', wa, -, vn, cn, -, -, -, zz, -⟩ := j_P
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr tg ch _ σ m km ky
  have k2 := exists_line_through_point_free_layer p X hp Q A O r x r1 fr tg ch σ m
  obtain ⟨e1, -, -, e4, -⟩ := ec' p Q O r x hp r1 fr
  obtain ⟨w1, w2⟩ := wa p Q O r x hp r1 fr
  obtain ⟨-, i2, i3, i4⟩ := rowsStatement_holds p X hp Q A O r x r1 fr
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := fr.2.2; hz i ▸ (z i).2
  have inj : ∀ f : AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → f.1 ζ = 0) → f = 0 := fun f h => by
    by_contra c
    exact (cn p Q O r x hp r1 fr).2.1 ⟨f.1, f.2, fun e => c (Subtype.ext e), fun ζ t e => e (h ζ t)⟩
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨fun ψ => ψ.1 (x 0) - 1, sub_mem (w1 (x 0)) (one_mem _)⟩
  have δ0 : δ ≠ 0 := fun e => by
    obtain ⟨ψ, h⟩ := (e1 fun _ => p + 1).1 fun _ => by
      rw [add_sub_cancel_right, mp_norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    have : ψ.1 (x 0) - 1 = 0 := congrFun (congrArg Subtype.val e) ψ
    rw [show ψ.1 (x 0) = p + 1 from congrFun h 0, add_sub_cancel_right, Nat.cast_eq_zero] at this
    exact (Fact.out : p.Prime).ne_zero this
  refine restrictNonzeroRows_valid _ r1 (fun ζ q h z => ?_) (fun v h => ?_) ⟨δ, δ0, fun ζ h S hS => ?_⟩
  · refine congrFun ((zz p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V (j : Fin r) => A.yv O x ζ.1.1 V j.succ) (fun j => i3 ζ.1 j.succ ζ.2) q) ?_) z
    have h' := frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h)
    refine Set.Infinite.mono ?_ h'
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  · obtain ⟨l, k, V, lf, -⟩ := ky Set.univ univ_mem
    change Fin r → AnalyticFunctionAlgebra₂ p O at v
    obtain ⟨w3, w4⟩ := w2 l lf.hb.1
    have wt : ∀ i (s : Finset (Fin r)), IsAnalyticAlongLineWithGrowth l (1 / ((1 : ℕ) + 1) + 0) (∑ j ∈ s, (fun ψ : CharacterSpace₂ p O => A.yv O x ψ.1 (V i) j.succ) * (v j).1) := fun i s => by
      have u := fun j => w4 _ _ ((i4 l lf.hb.1).2 (V i) 1 j one_pos (lf.hb.2.2 i))
      induction s using Finset.cons_induction with
      | empty => simpa using ((u 0).1 _ _ (w3 _ (zero_mem _))).1
      | cons j s _ ih =>
        rw [Finset.sum_cons]
        exact ((w4 _ _ ((u _).1 _ _ (w3 _ (v j).2)).1).1 _ _ ih).2 le_rfl
    refine funext fun j => (mul_eq_zero.1 (inj (δ * v j) fun ζ t => ?_)).resolve_left δ0
    obtain ⟨⟨f, hf, -⟩, u⟩ := (w4 _ _ (w3 _ (δ * v j).2)).2.2 ζ t
    rw [← (u f hf).2.1, germ_eq_zero_of_vanishing_off_zero hp lf.hb.1 t hf ((w4 _ _ (w3 _ (zero_mem _))).2.2 ζ t).1 fun n z ψ o z0 => ?_, map_zero]
    obtain ⟨c1, c2, -⟩ := e4 ψ.1 (Fin.cons 0 fun j => (v j).1 ψ) ψ.2.1
    obtain ⟨β, hβ⟩ := lf.bb n z ψ _ o z0 c1 fun i => by
      have := vn p Q O r x hp r1 fr l _ _ lf.hb.1 (by norm_num) (wt i .univ) (fun ζ t => (Finset.sum_apply _ _ _).trans (h ⟨ζ, t⟩ (V i))) n z ψ o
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
theorem dichotomy_on_free_characteristic_layer : AL' fun p _ _ Q _ _ A O _ x => A.IsProPGroupOfCurve₂ → SubgroupLayerCondition O → CurveLayerCondition A O → ∀ N : Subgroup (MulAut Q), (∀ n ∈ N, IsTrivialOnHoms p O n) → A.AutomorphismSubgroupCondition₂ O N → (∀ n ∈ N, ActsByScalars p O n) ∨ HoldsOffThinTorsionSet (AutomorphismSetConditionAt (p := p) O x N) := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr tg ch ky N tv nm
  have H := dp_h exponentialLogarithm_ec_holds ringLawsAndGerms_holds proTwoSectionsEllipticCurve_holds hp ch r1 fr (rowsStatement_holds p X hp Q A O r x r1 fr).1
  have := H.dm
  obtain ⟨σ, m, km⟩ := k1_of j_P rowsStatement_holds p X hp Q A O r x r1 fr ch
  exact dp_main A H r1 σ m km (scalar_or_full_matrix_dichotomy stableSubalgebraDichotomy_holds _ (restrictNonzeroRows_ok p X hp Q A O r x r1 fr tg ch σ m km ky)) N tv nm
theorem z2p_of (z1 : Z1) : Z2' := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr o tg r5 b
  subst o
  exact dichotomy_on_free_characteristic_layer p X hp Q A ⊤ r x r1 fr tg (fun _ _ _ => by simp) (z1 p X hp Q A ⊤ r x r1 fr rfl tg r5 b)
end ProPGrothendieck.HyperbolicCurves
