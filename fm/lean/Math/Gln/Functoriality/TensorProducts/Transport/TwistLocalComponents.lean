import Gln.Functoriality.TensorProducts.Transport.TwistStandardModule
import Gln.Functoriality.TensorProducts.Transport.UnitaryTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
namespace TwistTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule StdAt tw IsSubquotientLocalComponent InIndI Fin' famC)
open AutomorphicRepComparison.DeterminantTwist₂ (cx mulFn_absDetPow_apply mulFn_absDetPow_injective rt_mulFn_cx sm_cx_holds sm_mulFn_cx isAdelicLieCompactSubmodule_twist tw_tw tw_tw' tw_mono absDetPow_mul cx_eq_one_of_mem_KA cx_eq_one_of_mem_KI exists_open_fix_mulFn_absDetPow finiteUnder_mulFn_absDetPow)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem derivativeClosedSmoothness_twist (x : ℝ) {V : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) : ∀ φ ∈ tw x V, RankinSelbergTheory.Sm φ := by
  rintro _ ⟨φ, hφ, rfl⟩; exact sm_mulFn_cx x (sV φ hφ)

theorem irreducibleSubquotient_twist (x : ℝ) {V₀ V₁ : Submodule ℂ (Fa K n)} (h : IsIrreducibleAdelicSubquotient V₀ V₁) (sV : ∀ φ ∈ V₁, RankinSelbergTheory.Sm φ) :
    IsIrreducibleAdelicSubquotient (tw x V₀) (tw x V₁) := by
  obtain ⟨s0, s1, lt, mx⟩ := h
  have sV0 : ∀ φ ∈ V₀, RankinSelbergTheory.Sm φ := fun φ h => sV φ (lt.le h)
  refine ⟨isAdelicLieCompactSubmodule_twist x s0 sV0, isAdelicLieCompactSubmodule_twist x s1 sV, lt_of_le_of_ne (tw_mono x lt.le) fun e => lt.ne ?_, fun U hU h0 h1 => ?_⟩
  · rw [← tw_tw x V₀, e, tw_tw]
  · have sU : ∀ φ ∈ U, RankinSelbergTheory.Sm φ := fun φ h => derivativeClosedSmoothness_twist x sV φ (h1 h)
    have q0 : V₀ ≤ tw (-x) U := by have := tw_mono (-x) h0; rwa [tw_tw] at this
    have q1 : tw (-x) U ≤ V₁ := by have := tw_mono (-x) h1; rwa [tw_tw] at this
    rcases mx _ (isAdelicLieCompactSubmodule_twist (-x) hU sU) q0 q1 with e | e
    · left; rw [← tw_tw' x U, e]
    · right; rw [← tw_tw' x U, e]

theorem ab_prod {ι : Type} (s : Finset ι) (z : ι → IdeleGroup₃ K) (c : ℂ) :
    (abI (∏ i ∈ s, z i) : ℂ) ^ c = ∏ i ∈ s, (abI (z i) : ℂ) ^ c := by
  induction s using Finset.induction_on with
  | empty => simp [ideleNorm_one₂]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, abI_mul_cpow, ih]

theorem inInd_tw (x : ℝ) {r : ℕ} {m : Fin r → ℕ} (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp K (Fin (m i)))
    {f : Fa K (∑ i, m i)} (h : InIndI σ f) : InIndI (fun i => (σ i).twAbs (x : ℂ)) (mulFn (cx x) f) := by
  obtain ⟨hF, hk⟩ := h
  refine ⟨⟨sm_mulFn_cx x hF.sm, exists_open_fix_mulFn_absDetPow x hF.lev, finiteUnder_mulFn_absDetPow x (by rintro _ ⟨k, hk, rfl⟩; exact cx_eq_one_of_mem_KI x hk) hF.kf⟩,
    fun k hk' => ?_⟩
  obtain ⟨Φ, hΦ, hf⟩ := hk k hk'
  have hfin : ∀ i, ∀ φ ∈ (σ i).fin, mulFn (cx x) φ ∈ ((σ i).twAbs (x : ℂ)).fin := fun i φ hφ => by
    have U := AutomorphicRepComparison.u1 K (m i) (hm i) ((σ i).twAbs (x : ℂ))
    have U0 := AutomorphicRepComparison.u1 K (m i) (hm i) (σ i)
    rw [← U.1, U0.2.2.2.2 x]
    exact Submodule.mem_map_of_mem (show φ ∈ (AutomorphicRepComparison.fin (σ i) : Set (Fa K (m i))) by rw [U0.1]; exact hφ)
  let L : ((∀ i, GK K (m i)) → ℂ) →ₗ[ℂ] ((∀ i, GK K (m i)) → ℂ) := mulFn fun y => ∏ i, cx x (y i)
  refine ⟨L Φ, AutomorphicRepresentationsGL.Loc.span_map L (fun F hF => ?_) Φ hΦ, fun p y hl => ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := hF
    refine ⟨fun i => mulFn (cx x) (φ i), fun i => hfin i _ (hφ i), funext fun y => ?_⟩
    show (∏ i, cx x (y i)) * ∏ i, φ i (y i) = ∏ i, cx x (y i) * φ i (y i)
    rw [Finset.prod_mul_distrib]
  · show cx x (p * k) * f (p * k) = _ * ((∏ i, cx x (y i)) * Φ y)
    have e : cx x p = ∏ i, cx x (y i) := by
      simp only [cx]; rw [IsobaricSumTheory.ELev3.det_eq_prod_of_adelicLevi hl, ab_prod]
    rw [absDetPow_mul, cx_eq_one_of_mem_KA x hk', mul_one, hf p y hl, e]; ring

theorem localComponent_twist₂ (x : ℝ) {W V : Submodule ℂ (Fa K n)} (v : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin n) v))
    (h : IsSubquotientLocalComponent W V v ρ.π) : IsSubquotientLocalComponent (tw x W) (tw x V) v (ρ.tw (x : ℂ)).π := by
  obtain ⟨T, ⟨y₀, n₀⟩, hT⟩ := h
  have mem : ∀ {U : Submodule ℂ (Fa K n)} {ψ : Fa K n}, ψ ∈ U → mulFn (cx x) ψ ∈ tw x U :=
    fun h => Submodule.mem_map_of_mem h
  refine ⟨mulFn (cx x) ∘ₗ T, ⟨y₀, fun e => n₀ ?_⟩, fun y => ⟨mem (hT y).1, fun g => ?_⟩⟩
  · obtain ⟨w, hw, hw'⟩ := e
    have e2 : mulFn (cx x) w = mulFn (cx x) (T y₀) := hw'
    rw [← mulFn_absDetPow_injective x e2]; exact hw
  · have c : cx x (finitePlaceEmbeddingGL v g) = (‖g.val.det‖ : ℂ) ^ (x : ℂ) := by rw [cx, IsobaricSumTheory.InducedHeckeEigenvalues.ideleNorm_det_localInclusion]
    show mulFn (cx x) (T (((‖g.val.det‖ : ℂ) ^ (x : ℂ)) • ρ.π g y)) - rt (finitePlaceEmbeddingGL v g) (mulFn (cx x) (T y)) ∈ tw x W
    rw [map_smul, map_smul, rt_mulFn_cx, c, ← smul_sub, ← map_sub]
    exact Submodule.smul_mem _ _ (mem ((hT y).2 g))
end TwistTransport
end FontaineMazurTheory
