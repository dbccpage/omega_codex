import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.ExponentialIndependence

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h R : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {f g : PowerSeries CC}

def HolClosedUnderOps (β : (Fin h → ℤ_[p]) → CC) : Prop :=
  ∀ r, 0 < r → ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g) ∧
    IsHolomorphicOverRadius β r (PowerSeries.derivative (R := CC) f) ∧ ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f

theorem hol_add_of_closed (hC : HolClosedUnderOps β) (hf : Hol β f) (hg : Hol β g) : Hol β (f + g) :=
  fun r hr => (hC r hr _ _ (hf r hr) (hg r hr)).1
theorem hol_mul_of_closed (hC : HolClosedUnderOps β) (hf : Hol β f) (hg : Hol β g) : Hol β (f * g) :=
  fun r hr => (hC r hr _ _ (hf r hr) (hg r hr)).2.1
theorem hol_derivative_of_closed (hC : HolClosedUnderOps β) (hf : Hol β f) : Hol β (PowerSeries.derivative (R := CC) f) :=
  fun r hr => (hC r hr _ _ (hf r hr) (hf r hr)).2.2.1
theorem hol_zero_series : Hol β (0 : PowerSeries CC) := fun _ _ => ⟨∅, fun _ => 0, by simp, by simp⟩
theorem hol_exp_mul_of_conv (a : Fin h → ℤ_[p]) (hg : ∀ r, Conv r g) : Hol β (es (β a) * g) :=
  fun _ _ => holR_es_mul_of_conv a (hg _)
theorem hol_exp_series (a : Fin h → ℤ_[p]) : Hol β (es (β a)) := by
  simpa using hol_exp_mul_of_conv (β := β) (g := 1) a fun _ => conv_one
theorem hol_of_forall_conv (hL : Lin io β) (hg : ∀ r, Conv r g) : Hol β g := by
  simpa [lin_map_zero hL, expSeries_zero₅] using hol_exp_mul_of_conv (β := β) (g := g) 0 hg
theorem hol_C_of_lin (hL : Lin io β) (c : CC) : Hol β (PowerSeries.C c) := hol_of_forall_conv hL fun _ => conv_C c
theorem holomorphicClosure_hol_X (hL : Lin io β) : Hol β (PowerSeries.X : PowerSeries CC) := hol_of_forall_conv hL fun _ => conv_X
theorem hol_smul_of_closed (hC : HolClosedUnderOps β) (hL : Lin io β) (c : CC) (hf : Hol β f) : Hol β (c • f) := by
  rw [PowerSeries.smul_eq_C_mul]; exact hol_mul_of_closed hC (hol_C_of_lin hL c) hf
theorem hol_neg_of_closed (hC : HolClosedUnderOps β) (hL : Lin io β) (hf : Hol β f) : Hol β (-f) := by
  simpa using hol_smul_of_closed hC hL (-1) hf
theorem hol_sub_of_closed (hC : HolClosedUnderOps β) (hL : Lin io β) (hf : Hol β f) (hg : Hol β g) : Hol β (f - g) := by
  rw [sub_eq_add_neg]; exact hol_add_of_closed hC hf (hol_neg_of_closed hC hL hg)
theorem hol_sum_of_closed (hC : HolClosedUnderOps β) {ι : Type*} (s : Finset ι) (u : ι → PowerSeries CC)
    (hu : ∀ i ∈ s, Hol β (u i)) : Hol β (∑ i ∈ s, u i) :=
  Finset.sum_induction u (Hol β) (fun _ _ => hol_add_of_closed hC) hol_zero_series hu

theorem holomorphicClosure_mem_KK_iff (hC : HolClosedUnderOps β) (hL : Lin io β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → Fin h → ℤ_[p]) (x : CC) (w : Fin R → PowerSeries CC) :
    w ∈ KK β T δ x ↔ IsEig β T x w ∧ dd β δ w = 0 := by
  let S : Submodule CC (Fin R → PowerSeries CC) :=
    { carrier := {w | IsEig β T x w ∧ dd β δ w = 0}
      add_mem' := by
        rintro w w' ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h1', h2'⟩, h3'⟩
        refine ⟨⟨fun i => hol_add_of_closed hC (h1 i) (h1' i), fun i => ?_⟩, ?_⟩
        · have e1 := h2 i
          have e2 := h2' i
          simp only [ThetaConnection] at e1 e2 ⊢
          simp only [Pi.add_apply, map_add, Matrix.mulVec_add]
          linear_combination e1 + e2
        · simp only [dd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          simp only [dd] at h3 h3'
          rw [h3, h3', add_zero]
      zero_mem' := by
        refine ⟨⟨fun _ => hol_zero_series, fun i => by simp [ThetaConnection]⟩, by simp [dd]⟩
      smul_mem' := by
        rintro c w ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun i => hol_smul_of_closed hC hL c (h1 i), fun i => ?_⟩, ?_⟩
        · have e1 := h2 i
          simp only [ThetaConnection] at e1 ⊢
          simp only [Pi.smul_apply, Matrix.mulVec_smul]
          simp only [PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C,
            smul_eq_mul]
          linear_combination PowerSeries.C c * e1
        · simp only [dd, Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum]
          simp only [dd] at h3
          rw [h3, smul_zero] }
  have e : KK β T δ x = S :=
    le_antisymm (Submodule.span_le.2 fun w hw => hw) fun w hw => Submodule.subset_span hw
  rw [e]; rfl

end
end AbsoluteGrothendieck.W72.Iso
