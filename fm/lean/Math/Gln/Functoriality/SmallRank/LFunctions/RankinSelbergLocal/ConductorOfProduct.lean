import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
open NumberField Matrix Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LevelSatakeConductor
open AutomorphicRepresentationsGL SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open RankinSelbergTheory.E5 (IsCongruentOneMatrix localCharacterConductorExponent Level SatAE)

theorem level : Level := fun K _ _ n U hU => by
  obtain ⟨m, hf, hm⟩ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.rpK K n).basis U (hU.mem_nhds (one_mem U))
  have hf' : {v | m v ≠ 0}.Finite := hf
  refine ⟨hf'.toFinset, (hf'.toFinset.sup m) + 1, fun y h1 h2 => hm y fun v => ?_⟩
  by_cases hv : v ∈ hf'.toFinset
  · have c : Cong v (hf'.toFinset.sup m + 1) (Loc.cp v y).val := fun i j => h1 v hv i j
    have p : 0 < m v := Nat.pos_of_ne_zero (by simpa using hv)
    exact (mem_principalCongruenceSubgroupGL_pos p).2 (c.mono ((Finset.le_sup hv).trans (Nat.le_succ _)))
  · have e : m v = 0 := by simpa using hv
    show Loc.cp v y ∈ PrincipalCongruenceSubgroupGL v (Fin n) (m v)
    rw [e, principalCongruenceSubgroupGL_zero]; exact h2 v hv

theorem satake_almost_everywhere : SatAE := fun K _ _ n π hn u => by
  obtain ⟨α, a⟩ := RankinSelbergTheory.C4.ae_hecke π
  exact ⟨a.mono fun v h => ⟨_, h⟩, fun ω v h => ((LocalCoefficients.BaseChangeRankOne.one_loc ω v).hecke (Hecke.loc_cont ω v) _).2 ⟨h, rfl⟩⟩

def TrivialOnHigherUnits {K : Type} [Field K] [NumberField K] (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (m : ℕ) : Prop :=
  ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m → ω u = 1
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ω ω' : (Fv K v)ˣ →* ℂˣ}
theorem TrivialOnHigherUnits.mono {m n : ℕ} (h : TrivialOnHigherUnits v ω m) (l : m ≤ n) : TrivialOnHigherUnits v ω n := fun u a b =>
  h u a (b.trans (pow_le_pow_of_le_one (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v).le l))
theorem exists_trivialOnHigherUnits (hω : Continuous ω) : ∃ m, TrivialOnHigherUnits v ω m := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL ((LocalCoefficients.BaseChangeRankOne.ker_open (ι := Fin 1) hω).mem_nhds (one_mem _))
  refine ⟨m + 1, fun u h1 h2 => ?_⟩
  have c : Cong v (m + 1) (GeneralLinearGroup.scalar (Fin 1) u).val := fun i j => by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i 0
    simpa using h2
  have := hm _ (principalCongruenceSubgroupGL_anti (Nat.le_succ m) ((mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).2 c))
  simpa using this
theorem trivialOnHigherUnits_conductorExponent (h : ∃ m, TrivialOnHigherUnits v ω m) : TrivialOnHigherUnits v ω (localCharacterConductorExponent v ω) := Nat.sInf_mem (s := {m : ℕ | TrivialOnHigherUnits v ω m}) h
theorem cond_le {m : ℕ} (h : TrivialOnHigherUnits v ω m) : localCharacterConductorExponent v ω ≤ m := Nat.sInf_le (s := {m : ℕ | TrivialOnHigherUnits v ω m}) h

theorem condMul : RankinSelbergTheory.E5.CondMul := fun K _ _ v ω ω' hω h => by
  have s := trivialOnHigherUnits_conductorExponent (exists_trivialOnHigherUnits hω)
  have s' : TrivialOnHigherUnits v ω' (localCharacterConductorExponent v ω') := Nat.sInf_mem (s := {m : ℕ | TrivialOnHigherUnits v ω' m})
    (Nat.nonempty_of_pos_sInf (show 0 < localCharacterConductorExponent v ω' by omega))
  have a : TrivialOnHigherUnits v (ω * ω') (localCharacterConductorExponent v ω') := fun u p q => by
    rw [MonoidHom.mul_apply, s.mono h.le u p q, s' u p q, one_mul]
  refine le_antisymm (cond_le a) (not_lt.1 fun l => ?_)
  have t := trivialOnHigherUnits_conductorExponent ⟨_, a⟩
  have b : TrivialOnHigherUnits v ω' (max (localCharacterConductorExponent v (ω * ω')) (localCharacterConductorExponent v ω)) := fun u p q => by
    have a1 := t.mono (le_max_left _ _) u p q
    rw [MonoidHom.mul_apply, s.mono (le_max_right _ _) u p q, one_mul] at a1
    exact a1
  have := cond_le b
  omega

end RankinSelbergTheory.LevelSatakeConductor
