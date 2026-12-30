import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.MirabolicCentreDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm bound act_cont moderateGrowth_act avg_sum co_cont)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem act_single {H : Type} [Group H] (y : H) (F : H → ℂ) (g : H) : act (Finsupp.single y 1) F g = F (g * y) := by
  simp [act]

variable [AdeleTopologyProperties k]

theorem co_lev (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {n : ℕ} (c : k) (p : ℕ) {T : Set (Pl k)} {M : (Ad k)ˣ} {Φ : G k n → ℂ}
    (hΦ : Continuous Φ) (h : Lev T M Φ) : Lev T M (co c p Φ) := by
  intro y g hy
  have e : act (Finsupp.single y 1) Φ = Φ := funext fun g => by rw [act_single, h y g hy]
  have := congrFun (hL k n c p (Finsupp.single y 1) Φ hΦ) g
  rw [e, act_single] at this
  exact this.symm

theorem z00 (K : AdelicBasicFactsHold) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ}
    {μ : G k (m + 1) →₀ ℂ} {Θ₁ : G k (m + 1) → ℂ} (hc : Continuous Θ₁) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁) (hl : Lev S M₀ Θ₁)
    (hΛ : ∀ Λ : G k (m + 1) → ℂ, Lev S M₀ Λ → ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x →
      ∀ p, 0 < p → p ≤ m → IsPartialWhittakerType c S p Λ → act μ Λ (g * x) = 0) : ColumnMeansVanishOn c (CentreMirabolicLocus S) (act μ Θ₁) := by
  intro p hp0 hpm g hg
  obtain ⟨q, x, z, hq, hqs, hx, hz, hzc, rfl⟩ := dec K.cmp K.mat hg.2
  obtain ⟨h1, h2, h3, _⟩ := hC k (m + 1) c Θ₁ (m + 1) hc hi p (by omega)
  rw [hL k (m + 1) c p μ Θ₁ hc]
  refine (avg_sum K.avg μ.support μ (fun y x' => co c p Θ₁ (col p x' * (q * x * z) * y)) fun y _ =>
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
    exact ty K.mat K.avg h1 h2 h3 y (g * z) hy

theorem coefficient_act_eq_mul_local_factors (K : AdelicBasicFactsHold) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ}
    {μ : G k (m + 1) →₀ ℂ} {U : Set (G k (m + 1))} {Θ₁ Θβ : G k (m + 1) → ℂ} {ai : GL (Fin m) (EE k) → ℂ}
    (hc : Continuous Θ₁) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁) (hl : Lev S M₀ Θ₁) (hU : ∀ η ∈ U, Near S 0 M₀ η)
    (hw : ∀ (x : GL (Fin m) (EE k)) y, glInfiniteComponent y = 1 → co c 0 Θ₁ (uh (jE x) * y) = ai x * co c 0 Θβ y)
    (hΛ : ∀ Λ : G k (m + 1) → ℂ, Lev S M₀ Λ → ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x → IsPartialWhittakerType c S 0 Λ →
      (∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g = b * η → act μ Λ (g * x) = Λ (b * x)) ∧
      ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g ≠ b * η) → act μ Λ (g * x) = 0))
    (x : GL (Fin m) (EE k)) (h : G k m) (y : G k (m + 1)) (hh : IsTrivialOffPlaces S h) (hy : Ofs S y) (hy1 : glInfiniteComponent y = 1) :
    co c 0 (act μ Θ₁) (uh (jE x * h) * y) = ai x * aS c U h * co c 0 Θβ y := by
  have hm := K.mat (Ad k) (m + 1)
  obtain ⟨_, _, h3, _⟩ := hC k (m + 1) c Θ₁ (m + 1) hc hi 0 (by omega)
  have ty0 : IsPartialWhittakerType c S 0 (co c 0 Θ₁) := fun y g hy _ => h3 y g ((hm.z0 y).2.2.1.1 ((hm.z0 y).2.1.2 hy))
  have hj : ∀ v, gv v (uh (jE x) : G k (m + 1)) = 1 := fun v => by rw [localComponent_adelicBlockEmbed₂, ((K.cmp k m).jE x).2 v, map_one]
  have ho : IsTrivialOffPlaces S (uh h : G k (m + 1)) := ⟨by rw [archComponent_adelicBlockEmbed, hh.1, map_one], fun v hv => by rw [localComponent_adelicBlockEmbed₂, hh.2 v hv, map_one]⟩
  have e : uh (jE x * h) * y = uh h * (uh (jE x) * y) := by
    rw [map_mul, comm K.cmp (Or.inr ho.1) fun v => Or.inl (hj v), mul_assoc]
  obtain ⟨h1, h2⟩ := hΛ _ (co_lev hL c 0 hc hl) (uh h) (uh (jE x) * y) ho
    (((hm.up m m.le_succ h).2.1 m le_rfl).2 ((K.mat (Ad k) m).z0 h).2.2.2.2.1)
    (fun u hu => by rw [map_mul, hj, hy u hu, one_mul]) ty0
  rw [hL k (m + 1) c 0 μ Θ₁ hc, e]
  by_cases E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh h = b * η
  · obtain ⟨hb, η, hη, eq⟩ := E.choose_spec
    have hη' := near_on (hU η hη)
    have hbo : IsTrivialOffPlaces S E.choose := by
      refine ⟨?_, fun v hv => ?_⟩
      · have := congrArg glInfiniteComponent eq
        rw [map_mul, ho.1, hη'.1, mul_one] at this
        exact this.symm
      · have := congrArg (gv v) eq
        rw [map_mul, ho.2 v hv, hη'.2 v hv, mul_one] at this
        exact this.symm
    rw [h1 _ η hη ((hm.z0 _).1.1 hb) eq, ty0 _ _ ((hm.z0 _).2.1.1 hb) hbo, hw x y hy1, aS, dif_pos E]
    ring
  · rw [h2 fun b η hη hb eq => E ⟨b, (hm.z0 b).1.2 hb, η, hη, eq⟩, aS, dif_neg E]
    ring

end GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
