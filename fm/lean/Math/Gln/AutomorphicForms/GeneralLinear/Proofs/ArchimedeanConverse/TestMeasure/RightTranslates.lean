import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.CoefficientLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm act_cont avg_sum)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (dec ty co_lev archComponent_eq_one_of_near_zero₃ near_on near_one)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem near_mk {n : ℕ} (S : Set (Pl k)) (N : (Ad k)ˣ) (z : G k n) (h1 : glInfiniteComponent z = 1)
    (h : ∀ v, gv v z = 1 ∨ (v ∈ S ∧ gv v z ∈ KO v n ∧ ∀ a b, ‖((gv v z).val - 1) a b‖ ≤ ‖pv v N.val‖)) : Near S 0 N z :=
  ⟨by rw [h1]; simp, fun v hv => (h v).resolve_right fun h' => hv h'.1, fun v => (h v).elim
    (fun e => by rw [e]; exact ⟨one_mem _, fun a b => by simp⟩) fun h' => h'.2⟩

theorem level_singleton_one {n : ℕ} {u₀ : Pl k} {M : (Ad k)ˣ} (nM : ‖pv u₀ M.val‖ = 1) (T : Set (Pl k)) (hu : u₀ ∈ T) {Λ : G k n → ℂ}
    (h : Lev T M Λ) : Lev (({u₀} : Finset (Pl k)) : Set (Pl k)) 1 Λ := by
  intro y g hy
  refine h y g (near_mk T M y (archComponent_eq_one_of_near_zero₃ hy) fun v => ?_)
  by_cases hv : v = u₀
  · subst hv
    refine Or.inr ⟨hu, (hy.2.2 v).1, fun a b => ?_⟩
    rw [nM]; simpa using (hy.2.2 v).2 a b
  · exact Or.inl (hy.2.1 v (by simpa using hv))

variable [AdeleTopologyProperties k]

theorem z00 (B : ConverseTheoremPreliminaries.St_base) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ}
    {μ : G k (m + 1) →₀ ℂ} {Θ₁ : G k (m + 1) → ℂ} (hc : Continuous Θ₁) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁) (hl : Lev S M₀ Θ₁)
    (hΛ : ∀ Λ : G k (m + 1) → ℂ, Lev S M₀ Λ → ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x →
      ∀ p, 0 < p → p ≤ m → IsPartialWhittakerType c S p Λ → act μ Λ (g * x) = 0) :
    ColumnMeansVanishOn c {g | ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ₁) := by
  intro p hp0 hpm g hg
  obtain ⟨q, x, z, hq, hqs, hx, hz, hzc, rfl⟩ := dec B.cmp B.mat hg
  obtain ⟨h1, h2, h3, _⟩ := hC k (m + 1) c Θ₁ (m + 1) hc hi p (by omega)
  rw [hL k (m + 1) c p μ Θ₁ hc]
  refine (avg_sum B.avg μ.support μ (fun y x' => co c p Θ₁ (col p x' * (q * x * z) * y)) fun y _ =>
    h1.comp (((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const).mul continuous_const)).trans ?_
  have := hΛ (fun g => avg fun x' : Fin p → Ad k => co c p Θ₁ (col p x' * (g * z))) ?_ q x hq hqs hx p hp0 hpm ?_
  · rw [act_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    funext x'
    rw [mul_assoc (col p x'), mul_assoc (q * x) z y, hzc y, ← mul_assoc (q * x)]
  · intro y g hy
    show avg _ = avg _
    congr 1
    funext x'
    rw [mul_assoc g y z, ← hzc y, ← mul_assoc g, ← mul_assoc, co_lev hL c p hc hl y _ hy]
  · intro y g hy _
    show avg _ = _ * avg _
    simp only [mul_assoc y g z]
    exact ty B.mat B.avg h1 h2 h3 y (g * z) hy

theorem z00_sum_rightTranslate (B : ConverseTheoremPreliminaries.St_base) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {Y Y' : Set (G k (m + 1))} {Φ : G k (m + 1) → ℂ} (hc : Continuous Φ)
    (h : ColumnMeansVanishOn c Y Φ) (ν : G k (m + 1) →₀ ℂ) (hY : ∀ g ∈ Y', ∀ y ∈ ν.support, g * y ∈ Y) : ColumnMeansVanishOn c Y' (act ν Φ) := by
  intro p hp0 hpm g hg
  rw [hL k (m + 1) c p ν Φ hc]
  have h1 := GeneralLinearForms.Proofs₂.ClosurePreservation.co_cont B.psi B.avg c p hc
  refine (avg_sum B.avg ν.support ν (fun y x' => co c p Φ (col p x' * g * y)) fun y _ =>
    h1.comp (((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const).mul continuous_const)).trans ?_
  refine Finset.sum_eq_zero fun y hy => ?_
  have := h p hp0 hpm (g * y) (hY g hg y hy)
  simp only [mul_assoc] at this ⊢
  rw [this, mul_zero]

theorem mul_mem_center_mul_mirabolic {R : Type} [CommRing R] {A B : GL (Fin (m + 1)) R} (hA : IsUnipotentFromRow m A) (hB : IsUnipotentFromRow m B) : HasLastRowZeroOffDiagonal (A * B) := by
  intro b hb
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = Fin.last m
  · have := hB (Fin.last m) b (by simp) (Fin.le_last b)
    rw [if_neg (fun e => by rw [← e] at hb; simp at hb)] at this
    rw [hc, this, mul_zero]
  · have := hA (Fin.last m) c (by simp) (Fin.le_last c)
    rw [if_neg (fun e => hc e.symm)] at this
    rw [this, zero_mul]

end GeneralLinearForms.Proofs₂.TestMeasureVanishing
