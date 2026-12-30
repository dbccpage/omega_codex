import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ColumnShift
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.CongruenceInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem eqv [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {Φ : G k (m + 1) → ℂ} (hF : Continuous Φ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ) {y : G k (m + 1)}
    (hy : gv v y = 1) {n : GL (Fin (m + 1)) (v.adicCompletion k)} (hn : Uni n) (g : G k (m + 1)) :
    co c 0 Φ (y * finitePlaceEmbedding v n * g) = psi (algebraMap k _ c * ev v (SymmetricFunctions.sup 0 n)) * co c 0 Φ (y * g) := by
  rw [comm1 B.cmp hy, mul_assoc, (hC k (m + 1) c Φ (m + 1) hF hI 0 (Nat.zero_le _)).2.2.1 _ _
    (((B.mat _ _).z0 _).2.2.1.1 (uni_jFin B.bas B.cmp v hn)), sup_jFin B.bas B.cmp B.mat]

theorem rinv [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) {c : k} {Φ : G k (m + 1) → ℂ} {t : G k (m + 1)} (h : ∀ x, Φ (x * t) = Φ x) (g : G k (m + 1)) :
    co c 0 Φ (g * t) = co c 0 Φ g := by
  rw [← (B.co1 k (m + 1) c).rt 0 Φ t g]
  have : (fun x => Φ (x * t)) = Φ := funext h
  rw [this]

theorem uni_up (B : ConverseTheoremPreliminaries.St_base) {R : Type} [CommRing R] {u : GL (Fin m) R} (hu : Uni u) : Uni (up m.le_succ u) :=
  ((B.mat R (m + 1)).z0 _).2.1.2 (((B.mat R (m + 1)).up m m.le_succ u).2.2.1 0 (((B.mat R m).z0 u).2.1.1 hu))

theorem fourierCoeff_iwasawa_reduction [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {Φ : G k (m + 1) → ℂ} (hF : Continuous Φ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ)
    (hK : ∀ κ ∈ KO v m, ∀ g, Φ (g * finitePlaceEmbedding v (up m.le_succ κ)) = Φ g) {y : G k (m + 1)} (hy : gv v y = 1)
    {u d κ : GL (Fin m) (v.adicCompletion k)} (hu : Uni u) (hκ : κ ∈ KO v m) :
    co c 0 Φ (y * finitePlaceEmbedding v (up m.le_succ (u * d * κ))) =
      psi (algebraMap k _ c * ev v (SymmetricFunctions.sup 0 (up m.le_succ u))) * co c 0 Φ (y * finitePlaceEmbedding v (up m.le_succ d)) := by
  have e : y * finitePlaceEmbedding v (up m.le_succ (u * d * κ)) = y * finitePlaceEmbedding v (up m.le_succ u) * finitePlaceEmbedding v (up m.le_succ d) * finitePlaceEmbedding v (up m.le_succ κ) := by
    simp only [map_mul, mul_assoc]
  rw [e, rinv B (hK κ hκ), eqv B hC hF hI hy (uni_up B hu)]

theorem psi_col (B : ConverseTheoremPreliminaries.St_base) {c : k} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) {z : Fin m → v.adicCompletion k} (hz : ∀ i, ‖z i‖ ≤ 1) :
    psi (algebraMap k _ c * ev v (SymmetricFunctions.sup 0 (col m z : GL (Fin (m + 1)) (v.adicCompletion k)))) = 1 := by
  have h1 : ‖SymmetricFunctions.sup 0 (col m z : GL (Fin (m + 1)) (v.adicCompletion k))‖ ≤ 1 := by
    rw [((B.mat _ (m + 1)).col m z z).2.2 0]
    split_ifs
    · unfold lastEntry
      refine norm_sum_le' B.bas _ _ zero_le_one fun a _ => ?_
      split_ifs
      · exact hz a
      · rw [norm_zero]; exact zero_le_one
    · rw [norm_zero]; exact zero_le_one
  have := (dif_iff B.bas B.dif hU 1).2 (by rw [norm_one]) _ h1
  rwa [one_mul] at this

theorem fourierCoeff_mul_column [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (hw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {ϖ} {Φ : G k (m + 1) → ℂ} (hU : WhittakerRays.IsUnramifiedCharacterOff c {v}ᶜ) (hϖ : Unif v ϖ)
    (hF : Continuous Φ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (hN : LocalLevelBound.IsWhittakerNormalForm v ϖ c Φ) {x : Fin m → v.adicCompletion k} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : G k (m + 1)} (hy : gv v y = 1) (h : GL (Fin m) (v.adicCompletion k)) :
    co c 0 Φ (y * up m.le_succ (finitePlaceEmbedding v h) * finitePlaceEmbedding v (col m x)) = co c 0 Φ (y * up m.le_succ (finitePlaceEmbedding v h)) := by
  have hK : ∀ κ ∈ KO v m, ∀ g, Φ (g * finitePlaceEmbedding v (up m.le_succ κ)) = Φ g := fun κ hκ g => by
    rw [← adelicBlockEmbed_localEmbed B.cmp]; exact hN.1 κ hκ g
  obtain ⟨l, ⟨u, κ, hu, hκ, e⟩, -⟩ := hw k v m ϖ hϖ h
  have q := adelicBlockEmbed_localEmbed B.cmp v h
  rw [show up m.le_succ (finitePlaceEmbedding v h : G k m) = finitePlaceEmbedding v (up m.le_succ h) from q]
  by_cases hl : l = 0
  · have e1 : y * finitePlaceEmbedding v (up m.le_succ h) * finitePlaceEmbedding v (col m x) =
        y * finitePlaceEmbedding v (up m.le_succ u) * (finitePlaceEmbedding v (col m (κ.val *ᵥ x)) * finitePlaceEmbedding v (up m.le_succ κ)) := by
      have d1 : dg (fun j => ϖ ^ l j) = 1 := by
        subst hl; apply Units.ext; simp [dg]
      rw [e, d1, mul_one, ← map_mul (finitePlaceEmbedding v), ← ((B.mat _ (m + 1)).cj m m.le_succ κ x).1]
      simp only [map_mul, mul_assoc]
    have hz : ∀ i, ‖(κ.val *ᵥ x) i‖ ≤ 1 := fun i => by
      have := bd_vec B.bas zero_le_one zero_le_one (fun a b => (((B.cmp k m).ko v κ).1 hκ a b).1) hx i
      rwa [mul_one] at this
    have e2 : y * finitePlaceEmbedding v (up m.le_succ h) = y * finitePlaceEmbedding v (up m.le_succ u) * finitePlaceEmbedding v (up m.le_succ κ) := by
      have d1 : dg (fun j => ϖ ^ l j) = 1 := by
        subst hl; apply Units.ext; simp [dg]
      rw [e, d1, mul_one]; simp only [map_mul, mul_assoc]
    rw [e1, e2, eqv B hC hF hI hy (uni_up B hu), eqv B hC hF hI hy (uni_up B hu), ← mul_assoc, rinv B (hK κ hκ), rinv B (hK κ hκ)]
    have := eqv B hC hF hI hy (uni_col B.mat m (κ.val *ᵥ x)) (c := c) 1
    rw [mul_one, mul_one, psi_col B hU hz, one_mul] at this
    rw [this]
  · have z0 : co c 0 Φ (y * finitePlaceEmbedding v (up m.le_succ h)) = 0 := by
      rw [e, fourierCoeff_iwasawa_reduction B hC hF hI hK hy hu hκ, ← adelicBlockEmbed_localEmbed B.cmp, hN.2 y l hy hl, mul_zero]
    have e1 : y * finitePlaceEmbedding v (up m.le_succ h) * finitePlaceEmbedding v (col m x) = y * finitePlaceEmbedding v (col m (h.val *ᵥ x)) * finitePlaceEmbedding v (up m.le_succ h) := by
      rw [mul_assoc, ← map_mul, ((B.mat _ (m + 1)).cj m m.le_succ h x).1, map_mul, mul_assoc]
    rw [e1, eqv B hC hF hI hy (uni_col B.mat m _), z0, mul_zero]

end GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance
