import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.ContinuousVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part04

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan (hop coe_hop_eq_hecke)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

abbrev ev (g : G k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ g

theorem cs_eq2 (g g' : G k n) (c : ℂ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => v g = c * v g' :=
  (IsClosedSubmodulePred.eq (ev g) (c • ev g')).congr fun v => by simp

theorem cs_eq1 (g g' : G k n) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => v g = v g' := IsClosedSubmodulePred.eq (ev g) (ev g')

theorem cs_lev (S : Set (Pl k)) (M : (Ad k)ˣ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => Lev S M v :=
  IsClosedSubmodulePred.all fun y => IsClosedSubmodulePred.all fun g => IsClosedSubmodulePred.all fun _ => cs_eq1 (g * y) g

theorem isClosedSubmodulePred_equivariant (X : Subgroup (G k n)) (χ : G k n → ℂ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => Ety X χ v :=
  IsClosedSubmodulePred.all fun x => IsClosedSubmodulePred.all fun _ => IsClosedSubmodulePred.all fun g => cs_eq2 (g * x) g (χ x)

theorem cSub_invQ (p : ℕ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => IsInvariantRationalUnipotentFromRow p (v : G k n → ℂ) :=
  IsClosedSubmodulePred.all fun γ => IsClosedSubmodulePred.all fun g => IsClosedSubmodulePred.all fun _ => cs_eq1 (rat γ * g) g

theorem cs_cen (η : (Ad k)ˣ → ℂ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => ∀ z g, v (blockScalarDiagonal n z * g) = η z * v g :=
  IsClosedSubmodulePred.all fun z => IsClosedSubmodulePred.all fun g => cs_eq2 (blockScalarDiagonal n z * g) g (η z)

theorem cs_sat (hcos : St_cos) (u : Pl k) (β : Multiset ℂ) (hβ : β.card = n) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => Sat u v β :=
  (IsClosedSubmodulePred.const hβ).and ((IsClosedSubmodulePred.all fun x => IsClosedSubmodulePred.all fun _ => IsClosedSubmodulePred.all fun g => cs_eq1 (g * finitePlaceEmbedding u x) g).and
    (IsClosedSubmodulePred.all fun ϖ => IsClosedSubmodulePred.all fun hϖ => IsClosedSubmodulePred.all fun i => IsClosedSubmodulePred.all fun hi => IsClosedSubmodulePred.all fun g =>
      (IsClosedSubmodulePred.eq ((ev g).comp (hop hcos u i ϖ hϖ hi)) ((√(q u) ^ (i * (n - i)) * β.esymm i) • ev g)).congr fun v => by
        have := congrFun (coe_hop_eq_hecke hcos u i ϖ hϖ hi v) g
        simp [this]))

variable [AdeleTopologyProperties k]

theorem avg_clm (ha : St_avg) (i : ℕ) (g : G k n) :
    ∃ l : AdelicBoundedContinuous k n →L[ℂ] ℂ, ∀ v, l v = avg fun x : Blk n i → Ad k => v (uni x * g) := by
  have A := ha k (Blk n i)
  have hc : ∀ v : AdelicBoundedContinuous k n, Continuous fun x : Blk n i → Ad k => v (uni x * g) := fun v =>
    v.continuous.comp (GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.cont_uni.mul continuous_const)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun v => avg fun x : Blk n i → Ad k => v (uni x * g)
      map_add' := fun v w => by
        unfold avg
        rw [← integral_add (A.int _ (hc v)) (A.int _ (hc w))]
        rfl
      map_smul' := fun c v => by
        unfold avg
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        rfl } 1 (fun v => ?_), fun v => rfl⟩
  rw [one_mul]
  exact A.le _ _ fun x => v.norm_coe_le_norm _

theorem isClosedSubmodulePred_cuspidal (ha : St_avg) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k n => IsCuspidalFunction₂ (v : G k n → ℂ) :=
  (cSub_invQ n).and (IsClosedSubmodulePred.all fun i => IsClosedSubmodulePred.all fun _ => IsClosedSubmodulePred.all fun _ => IsClosedSubmodulePred.all fun g => by
    obtain ⟨l, hl⟩ := avg_clm (n := n) ha i g
    exact (IsClosedSubmodulePred.eq l 0).congr fun v => by rw [hl]; simp)

end GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
