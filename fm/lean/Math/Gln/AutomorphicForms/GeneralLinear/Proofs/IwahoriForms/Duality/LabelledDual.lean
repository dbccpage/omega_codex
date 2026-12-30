import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualAction
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LabelledPrincipalSeries

theorem act_comp {H : Type} [Group H] (θ : H → H) (hθ : ∀ a b, θ (a * b) = θ a * θ b) (m : H →₀ ℂ) (F : H → ℂ) (g : H) : WhittakerRays.act m (fun x => F (θ x)) g = WhittakerRays.act (m.mapDomain θ) F (θ g) := by
  unfold WhittakerRays.act
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ a b; ring)]
  exact Finsupp.sum_congr fun x _ => by show _ * F (θ (g * x)) = _; rw [hθ]

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SymmetricFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → DualInvolutionLocalProperties → DualOfInducedFunction → DualMapsClassToClass → St_Xdl := by
  intro hq _ _ hbas hcmp _ _ _ _ _ _ _ hwl _ _ _ _ _ _ _ _ _ hdlJ hxdL hclD k _ _ _ v ϖ t f g L hLab hF hfg
  have B := hbas k
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have := (hq k).2.1
  obtain ⟨w, a, hw1, hw2⟩ := hfg.exists
  have hn : f.n = g.n := by rw [← hw1.1, ← hw2.1, Multiset.card_map]
  obtain ⟨n, pos, φ₀, h₀⟩ := f
  obtain ⟨n', pos', φ₁, h₁⟩ := g
  have hn' : n = n' := hn
  subst hn'
  obtain ⟨hlen, hne, φ, F, hCl, hF0, ⟨hInd, ⟨t₁, ht₁, hLj⟩, hrel⟩, hrel'⟩ := hF
  obtain ⟨h1, hw1', hw2', -, -, -⟩ := hwl (Ad k) n
  obtain ⟨k1, kw1, kw2, -, -, -⟩ := hwl (v.adicCompletion k) n
  have levelCharacter_mul : ∀ g g' : G k n, wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(h1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← hw2']; group
  have thG_th : ∀ g : G k n, wl n * transposeInverse₃ (wl n * transposeInverse₃ g * wl n) * wl n = g := fun g => by
    rw [(h1 _ _).1, (h1 _ _).1, hw1', (h1 g g).2.1]
    calc wl n * (wl n * g * wl n) * wl n = (wl n * wl n) * g * (wl n * wl n) := by group
      _ = g := by rw [hw2']; group
  have thK_mul : ∀ g g' : GL (Fin n) (v.adicCompletion k), wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(k1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← kw2]; group
  have thK_th : ∀ g : GL (Fin n) (v.adicCompletion k), wl n * transposeInverse₃ (wl n * transposeInverse₃ g * wl n) * wl n = g := fun g => by
    rw [(k1 _ _).1, (k1 _ _).1, kw1, (k1 g g).2.1]
    calc wl n * (wl n * g * wl n) * wl n = (wl n * wl n) * g * (wl n * wl n) := by group
      _ = g := by rw [kw2]; group
  set θ : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k) := fun x => wl n * transposeInverse₃ x * wl n with hθ
  have aJe : ∀ (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (y : G k n), aJ v m (dl φ) y = aJ v (m.mapDomain θ) φ (wl n * transposeInverse₃ y * wl n) := fun m y => by
    unfold aJ act
    rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ a b; ring), Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ a b; ring),
      Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ a b; ring)]
    refine Finsupp.sum_congr fun x _ => ?_
    show _ * φ _ = _
    rw [levelCharacter_mul, (hdlJ k v n x).1]
  have acte : ∀ (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) x, act m (fun x => F (θ x)) x = act (m.mapDomain θ) F (θ x) := fun m x => act_comp θ thK_mul m F x
  refine ⟨by simpa using hlen, fun x hx => ?_, dl φ, fun x => F (θ x), hclD k n pos φ₀ φ₁ h₀ h₁ φ hfg hCl, ?_, ⟨hxdL k v ϖ t n L F hLab hlen hInd, ⟨t₁, ht₁, fun κ hκ x => ?_⟩, fun m hm => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    exact inv_ne_zero (hne x' (List.mem_reverse.1 hx'))
  · intro h0
    apply hF0
    funext x
    have := congrFun h0 (θ x)
    simp only [hθ, thK_th] at this
    exact this
  · show F (θ (x * κ)) = F (θ x)
    have e : θ (x * κ) = θ x * θ κ := thK_mul x κ
    rw [e]
    refine hLj (θ κ) ⟨(hdlJ k v n κ).2.1 hκ.1, fun a b => ?_⟩ (θ x)
    have e1 : κ⁻¹.val - 1 = -(κ⁻¹.val * (κ.val - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel]; simp
    have e2 : ((θ κ).val - 1) a b = (κ⁻¹.val - 1) (Fin.rev b) (Fin.rev a) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, (hdlJ k v n κ).2.2 a b, Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.rev_inj, eq_comm]
    rw [e2, e1, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    calc ‖κ⁻¹.val (Fin.rev b) i‖ * ‖(κ.val - 1) i (Fin.rev a)‖ ≤ 1 * ‖t₁‖ :=
          mul_le_mul ((((hcmp k n).ko v κ).1 hκ.1 _ _).2) (hκ.2 _ _) (norm_nonneg _) zero_le_one
      _ = ‖t₁‖ := one_mul _
  · have h2 : act (m.mapDomain θ) F = 0 := by
      funext x
      have := congrFun hm (θ x)
      rw [acte] at this
      simp only [hθ, thK_th] at this
      exact this
    funext y
    rw [aJe, hrel _ h2]; rfl
  · have h2 : aJ v (m.mapDomain θ) φ = 0 := by
      funext y
      have := congrFun hm (wl n * transposeInverse₃ y * wl n)
      rw [aJe, thG_th] at this
      exact this
    funext x
    rw [acte, hrel' _ h2]; rfl

end GeneralLinearForms.Proofs₂.IwahoriDualAction
