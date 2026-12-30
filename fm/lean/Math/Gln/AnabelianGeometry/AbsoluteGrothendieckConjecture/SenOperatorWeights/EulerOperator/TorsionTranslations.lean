import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.CommutesWithPushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEquivariant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TranslationCommutesDerivation

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def characterDiscDerivation (N : Matrix (Fin h) (Fin h) ℂ_[p]) : Derivation ℂ_[p] (padicComplexPowerSeries p h) (padicComplexPowerSeries p h) :=
  ∑ i, ((1 + X i) * ∑ j, C (N i j) * logOneAddX₂ p j : padicComplexPowerSeries p h) • pderiv (R := ℂ_[p]) i

variable (N : Matrix (Fin h) (Fin h) ℂ_[p])

theorem characterDiscDerivation_apply (f : padicComplexPowerSeries p h) : characterDiscDerivation N f = LogarithmicVectorField p N f := by
  have : ∀ (s : Finset (Fin h)) (D : Fin h → Derivation ℂ_[p] (padicComplexPowerSeries p h) (padicComplexPowerSeries p h)),
      (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := fun s D => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]
  rw [characterDiscDerivation, this]
  rfl

theorem discEuler_add (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f + g) = LogarithmicVectorField p N f + LogarithmicVectorField p N g := by
  simp only [← characterDiscDerivation_apply, map_add]
theorem discEuler_sub (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f - g) = LogarithmicVectorField p N f - LogarithmicVectorField p N g := by
  simp only [← characterDiscDerivation_apply, map_sub]
theorem discEuler_neg (f : padicComplexPowerSeries p h) : LogarithmicVectorField p N (-f) = -LogarithmicVectorField p N f := by
  simp only [← characterDiscDerivation_apply, map_neg]
theorem discEuler_sum {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    LogarithmicVectorField p N (∑ j ∈ s, f j) = ∑ j ∈ s, LogarithmicVectorField p N (f j) := by
  simp only [← characterDiscDerivation_apply, map_sum]
theorem discEuler_mul (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f * g) = LogarithmicVectorField p N f * g + f * LogarithmicVectorField p N g := by
  simp only [← characterDiscDerivation_apply, Derivation.leibniz, smul_eq_mul]
  ring
theorem discEuler_C (c : ℂ_[p]) : LogarithmicVectorField p N (C c) = 0 := by simp [LogarithmicVectorField]
theorem discEuler_zero : LogarithmicVectorField p N 0 = 0 := by simp [LogarithmicVectorField]
theorem discEuler_one : LogarithmicVectorField p N 1 = 0 := by simpa using discEuler_C N 1

theorem discEuler_eq_sum_pderiv (f : padicComplexPowerSeries p h) :
    LogarithmicVectorField p N f = ∑ i, (1 + X i) * pderiv (R := ℂ_[p]) i f * ∑ j, C (N i j) * logOneAddX₂ p j :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem discEuler_zA_th (a : Fin h → ℤ_[p]) : LogarithmicVectorField p N (zA p (th p a)) =
    (∑ j, C (∑ i, GaussFieldAbelConverse.zc p (a i) * N i j) * logOneAddX₂ p j) * zA p (th p a) := by
  simp only [discEuler_eq_sum_pderiv, th_pderiv]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem iA_eq_zA (f : padicIntMvPowerSeries p h) : iA p f = zA p f := by
  rw [iA, AbsoluteGrothendieck.W71.Du.rankOneBaseCp_iota_eq]

def openDiscConvergentSubring (p : ℕ) [Fact p.Prime] (h : ℕ) : Subring (padicComplexPowerSeries p h) where
  carrier := {f | ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r}
  mul_mem' := Hd_mul₂
  add_mem' := Hd_add₂
  one_mem' := fun _ _ => one_mem _
  zero_mem' := fun _ _ => zero_mem _
  neg_mem' := Hd_neg₂

theorem mem_openDiscConvergentSubring {f : padicComplexPowerSeries p h} : f ∈ openDiscConvergentSubring p h ↔ ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r := Iff.rfl
theorem zA_mem_H (f : padicIntMvPowerSeries p h) : zA p f ∈ openDiscConvergentSubring p h := iA_eq_zA f ▸ Hd_iA f
theorem C_mem_openDiscConvergentSubring (c : ℂ_[p]) : (C c : padicComplexPowerSeries p h) ∈ openDiscConvergentSubring p h := Hd_C c
theorem X_mem_openDiscConvergentSubring (i : Fin h) : (X i : padicComplexPowerSeries p h) ∈ openDiscConvergentSubring p h := Hd_X i
theorem log_mem_openDiscConvergentSubring (i : Fin h) : logOneAddX₂ p i ∈ openDiscConvergentSubring p h := Hd_log₂ i
theorem one_add_X_mul_pderiv_mem_H {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (i : Fin h) : (1 + X i) * pderiv (R := ℂ_[p]) i f ∈ openDiscConvergentSubring p h :=
  Hd_invariantDerivation hf i
theorem sum_log_mem_H (a : Fin h → ℂ_[p]) : ∑ j, C (a j) * logOneAddX₂ p j ∈ openDiscConvergentSubring p h :=
  sum_mem fun j _ => mul_mem (C_mem_openDiscConvergentSubring _) (log_mem_openDiscConvergentSubring j)
theorem discEuler_mem_H {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) : LogarithmicVectorField p N f ∈ openDiscConvergentSubring p h :=
  sum_mem fun i _ => by rw [mul_right_comm]; exact mul_mem (one_add_X_mul_pderiv_mem_H hf i) (sum_log_mem_H _)

theorem shift_one_eq_id : shift p (1 : Fin h → ℂ_[p]) = id := funext shift_one_eq_self
theorem torsion_exists_one_pow_prime_pow_eq_one : ∃ k : ℕ, ∀ i, (1 : Fin h → ℂ_[p]) i ^ p ^ k = 1 := ⟨0, fun _ => by simp⟩
theorem torsionShift_C₃ (ζ : Fin h → ℂ_[p]) (c : ℂ_[p]) : shift p ζ (C c) = C c := torsionShift_C ζ c

variable {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)

def openDiscShiftRingHom : openDiscConvergentSubring p h →+* padicComplexPowerSeries p h where
  toFun f := shift p ζ f
  map_one' := by simpa using torsionShift_C₃ ζ 1
  map_zero' := by simpa using torsionShift_C₃ ζ 0
  map_mul' f g := torsionShift_mul hζ f.2 g.2
  map_add' f g := torsionShift_add hζ f.2 g.2

include hζ
theorem shift_H {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) : shift p ζ f ∈ openDiscConvergentSubring p h := Hd_shift₂ hζ hf
theorem shift_add_of_mem_openDisc {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    shift p ζ (f + g) = shift p ζ f + shift p ζ g := torsionShift_add hζ hf hg
theorem shift_mul_of_mem_openDisc {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    shift p ζ (f * g) = shift p ζ f * shift p ζ g := torsionShift_mul hζ hf hg
theorem shift_sub_of_mem_openDisc {f g : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (hg : g ∈ openDiscConvergentSubring p h) :
    shift p ζ (f - g) = shift p ζ f - shift p ζ g := (openDiscShiftRingHom hζ).map_sub ⟨f, hf⟩ ⟨g, hg⟩
theorem shift_sum_of_mem_openDisc {ι : Type} (s : Finset ι) {f : ι → padicComplexPowerSeries p h} (hf : ∀ i, f i ∈ openDiscConvergentSubring p h) :
    shift p ζ (∑ i ∈ s, f i) = ∑ i ∈ s, shift p ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using torsionShift_C₃ ζ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, shift_add_of_mem_openDisc hζ (hf a) (sum_mem fun i _ => hf i), ih]
theorem shift_log (i : Fin h) : shift p ζ (logOneAddX₂ p i) = logOneAddX₂ p i := torsionShift_log hζ i
theorem shift_sum_log (a : Fin h → ℂ_[p]) :
    shift p ζ (∑ j, C (a j) * logOneAddX₂ p j) = ∑ j, C (a j) * logOneAddX₂ p j := by
  rw [shift_sum_of_mem_openDisc hζ _ fun j => mul_mem (C_mem_openDiscConvergentSubring _) (log_mem_openDiscConvergentSubring j)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [shift_mul_of_mem_openDisc hζ (C_mem_openDiscConvergentSubring _) (log_mem_openDiscConvergentSubring j), torsionShift_C₃, shift_log hζ]
theorem shift_one_add_X_mul_pderiv {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (i : Fin h) :
    shift p ζ ((1 + X i) * pderiv (R := ℂ_[p]) i f) = (1 + X i) * pderiv (R := ℂ_[p]) i (shift p ζ f) :=
  AbsoluteGrothendieck.W72.TorsionTranslation.shift_th (norm_torsionPoint_sub_one_lt_one hζ) hf i

theorem shift_discEuler_comm {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) : shift p ζ (LogarithmicVectorField p N f) = LogarithmicVectorField p N (shift p ζ f) := by
  rw [discEuler_eq_sum_pderiv, discEuler_eq_sum_pderiv, shift_sum_of_mem_openDisc hζ _ fun i => mul_mem (one_add_X_mul_pderiv_mem_H hf i) (sum_log_mem_H (N i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [shift_mul_of_mem_openDisc hζ (one_add_X_mul_pderiv_mem_H hf i) (sum_log_mem_H _), shift_one_add_X_mul_pderiv hζ hf, shift_sum_log hζ]

theorem exists_rootOfUnity_shift_groupElement : ∃ (k : ℕ) (c : (Fin h → ℤ_[p]) → ℂ_[p]), ∀ a, c a ^ p ^ k = 1 ∧
    shift p ζ (zA p (th p a)) = C (c a) * zA p (th p a) ∧
    shift p ζ (zA p (th p a - 1)) = C (c a) * zA p (th p a) - 1 := by
  obtain ⟨k, hk⟩ := hζ
  refine ⟨k, fun a => evZ p ζ (iA p (th p a)), fun a => ⟨torsion_evZ_iA_th_pow_eq_one hk a, ?_, ?_⟩⟩
  · simpa only [iA_eq_zA] using torsionShift_iA_th ⟨k, hk⟩ a
  · rw [map_sub, map_one]
    simpa only [iA_eq_zA] using torsionShift_iA_th_sub_one ⟨k, hk⟩ a

def iwasawaShiftRingHom : padicIntMvPowerSeries p h →+* padicComplexPowerSeries p h := (openDiscShiftRingHom hζ).comp ((zA p).codRestrict (openDiscConvergentSubring p h) zA_mem_H)
theorem shZ_apply (f : padicIntMvPowerSeries p h) : iwasawaShiftRingHom hζ f = shift p ζ (zA p f) := rfl

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
