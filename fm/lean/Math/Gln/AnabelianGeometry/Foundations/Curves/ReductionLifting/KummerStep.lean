import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.GeneratorDivisorDivisible
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerStepUnramified
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerStepConclusion
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerExtensionGalois

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

set_option linter.unusedVariables false in
theorem tower_lift_degree_prime_step (hL : DivisibleDivisorFunctionLifting) (hS : KummerStepGoodReduction) (hN : ReductionOfNonPowerIsNonPower)
    (hD : UnramifiedLTowerHasGoodReduction) (E : Type) [Field E] (O : ValuationSubring E)
    (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (l : ℕ) (hE : IsClosedEquicharRankOneValuedField E O)
    (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O F Fb S)
    (K : Type) [Field K] [Algebra Fb K] [Algebra (IsLocalRing.ResidueField O) K]
    [IsScalarTower (IsLocalRing.ResidueField O) Fb K] [FiniteDimensional Fb K]
    (hdegK : ∃ a : ℕ, Module.finrank Fb K = l ^ a)
    (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra K Fb'] [IsScalarTower Fb K Fb']
    [Algebra (IsLocalRing.ResidueField O) Fb'] [IsScalarTower (IsLocalRing.ResidueField O) K Fb']
    [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb']
    [FiniteDimensional Fb Fb'] [IsGalois Fb Fb'] (hKl : Module.finrank K Fb' = l)
    (hunr : IsUnramifiedOffPlaces R.redSet Fb') (hres : TowerLiftConclusion E O F Fb S R K) :
    TowerLiftConclusion E O F Fb S R Fb' := by
  obtain ⟨F'', _, _, _, _, hfd'', hgal'', hr'', hunr'', R'', hc'', hrat'', hrs'', hred''⟩ := hres
  have := hfd''
  have := hgal''
  have : IsAlgClosed E := hE.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.1
  have hdeg'' : ∃ a : ℕ, Module.finrank F F'' = l ^ a := by rw [hr'']; exact hdegK
  have : FiniteDimensional K Fb' := Module.Finite.of_restrictScalars_finite Fb K Fb'
  have : IsGalois K Fb' := IsGalois.tower_top_of_isGalois Fb K Fb'
  obtain ⟨ζK, hζK⟩ := exists_isPrimitiveRoot_of_algebra (k := IsLocalRing.ResidueField O) (L := K) l hl0
  obtain ⟨yb, gb, hyb, hgen⟩ := exists_kummer_generator_of_prime_finrank hl hKl hζK
  have hnp := not_pow_of_kummer_generator hl hKl hζK hyb hgen
  have hgb0 : gb ≠ 0 := fun h => hnp 0 (by rw [zero_pow hl.ne_zero, h])
  obtain ⟨-, -, hdiv, -⟩ := CBaseT_base (IsLocalRing.ResidueField O) K R''.Gr.isFunField_reduction
  obtain ⟨Db, hDb⟩ := hdiv gb hgb0
  have hdv := dvd_divisor_kummer_generator_off_placesOverSet R.Gr.isFunField_reduction R''.Gr.isFunField_reduction l hl hl0 R.redSet hunr gb yb hyb hgen Db hDb
  have hlift : ∀ W, (¬ ∃ P ∈ PlacesOverSet S, R''.Gr.RedAt P W) → (l : ℤ) ∣ Db W := by
    intro W hW
    apply hdv W
    rw [← hrs'']
    exact hW
  obtain ⟨f, hf, cb, hfu, hcb0, hresf⟩ := hL E O F'' K (PlacesOverSet S) l hE hl hl0 R'' gb Db hgb0 hDb hlift
  have hredf : R''.Gr.red f = gb * cb ^ l := by rw [Defs_red_mem _ hf]; exact hresf
  have hr0 : R''.Gr.red f ≠ 0 := by rw [hredf]; exact mul_ne_zero hgb0 (pow_ne_zero _ hcb0)
  have hnpres : ¬ ∃ c : K, c ^ l = R''.Gr.res ⟨f, hf⟩ := by
    rintro ⟨c, hc⟩
    apply hnp (c / cb)
    rw [div_pow, hc, hresf, mul_div_cancel_right₀ _ (pow_ne_zero _ hcb0)]
  have hnpf : ∀ b : F'', b ^ l ≠ f := by
    intro b hb
    have hbA : b ∈ R''.Gr.A := by
      rw [← R''.Gr.A.valuation_le_one_iff]
      have := (R''.Gr.A.valuation_le_one_iff f).2 hf
      rw [← hb, map_pow] at this
      exact (pow_le_one_iff_of_nonneg zero_le hl.ne_zero).1 this
    apply hnpres
    refine ⟨R''.Gr.res ⟨b, hbA⟩, ?_⟩
    rw [← map_pow]
    congr 1
    exact Subtype.ext hb
  have : Fact (Irreducible (X ^ l - C f)) := ⟨X_pow_sub_C_irreducible_of_prime hl hnpf⟩
  set yb' := yb * algebraMap K Fb' cb with hyb'def
  have hyb' : yb' ^ l = algebraMap K Fb' (R''.Gr.red f) := by
    rw [hyb'def, mul_pow, hyb, ← map_pow, ← map_mul, hredf]
  have hgen' : K⟮yb'⟯ = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_simple_le_iff]
    have hc0 : algebraMap K Fb' cb ≠ 0 := (_root_.map_ne_zero _).2 hcb0
    have : yb = yb' * algebraMap K Fb' cb⁻¹ := by
      rw [hyb'def, map_inv₀, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
    rw [this]
    exact mul_mem (mem_adjoin_simple_self K yb') (IntermediateField.algebraMap_mem _ _)
  have hσ := exists_algEquiv_apply_eq_pow_mul_pow hN hD E O F Fb S l hE hl hl0 R K Fb' hKl hζK F'' hdeg'' hunr''
    R'' hc'' hred'' f hf hfu hr0 yb' hyb' hgen'
  have hlE := natCast_ne_zero_of_isClosedEquicharValuedField hE l hl0
  obtain ⟨ζE, hζE⟩ := exists_isPrimitiveRoot_of_algebra (k := E) (L := F) l hlE
  obtain ⟨hfdF', hgalF', hrF'⟩ := isGalois_adjoinRoot_X_pow_sub_C_and_finrank hl f hfu.1 hζE hσ
  have hp0 : (X ^ l - C f) ≠ 0 := X_pow_sub_C_ne_zero hl.pos f
  have : FiniteDimensional F'' (AdjoinRoot (X ^ l - C f)) := (AdjoinRoot.powerBasis hp0).finite
  have hy : AdjoinRoot.root (X ^ l - C f) ^ l = algebraMap F'' (AdjoinRoot (X ^ l - C f)) f := by
    rw [AdjoinRoot.algebraMap_eq]; exact adjoinRoot_root_pow_eq_of f
  have hyF : IntermediateField.adjoin F'' ({AdjoinRoot.root (X ^ l - C f)} : Set _) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F'' ({AdjoinRoot.root (X ^ l - C f)} : Set _) :=
      (AdjoinRoot.adjoinRoot_eq_top (f := X ^ l - C f)) ▸ Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin F'' _ hx
  obtain ⟨R0, hc0, hrat0, -, hred0, -⟩ := hS E O F'' K (PlacesOverSet S) l hE hl hl0 R'' f hf hfu hnpres
    (AdjoinRoot (X ^ l - C f)) (AdjoinRoot.root _) hy hyF Fb' yb'
    (by rw [hyb', Defs_red_mem _ hf]) hgen'
  have hunr' := isUnramifiedOffPlaces_of_kummer R''.Gr.fun_F l hl hlE (PlacesOverSet S) f hfu _ hy hyF
  have hrank : Module.finrank F (AdjoinRoot (X ^ l - C f)) = Module.finrank Fb Fb' := by
    rw [hrF', hr'', ← hKl, Module.finrank_mul_finrank]
  have hdeg' : ∃ a : ℕ, Module.finrank F (AdjoinRoot (X ^ l - C f)) = l ^ a := by
    obtain ⟨a, ha⟩ := hdegK
    exact ⟨a + 1, by rw [hrF', hr'', ha, pow_succ]⟩
  exact towerLiftConclusion_of_kummer_reduction hD E O F Fb S l hE hl hl0 R K Fb' F'' R'' hunr'' hc'' hrat'' hred''
    (AdjoinRoot (X ^ l - C f)) hdeg' hrank hunr' R0 hc0 hrat0 hred0

end G
end PadicSections
