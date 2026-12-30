import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.NeighbourhoodMeasure

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r m : ℕ}

theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _
theorem modulus_continuous₂ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

abbrev IntegrationDomain (𝕜 : Type) [RCLike 𝕜] (r m : ℕ) : Type := (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin m → 𝕜)

variable {S : Type} [TopologicalSpace S]

def ParametrisedIntegrand (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (s : S) (p : IntegrationDomain 𝕜 r m) : ℂ :=
  inI (fun x => Φ (s, x, p.2)) p.1.1 p.1.2

theorem continuousOn_parametrisedIntegrand (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) :
    ContinuousOn (fun q : S × IntegrationDomain 𝕜 r m => ParametrisedIntegrand Φ q.1 q.2) {q | ∀ i, q.2.1.2 i ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h0 : ∀ q : {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0}, ∀ i, q.1.2.1.2 i ≠ 0 := fun q => q.2
  have e : Set.domRestrict {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} (fun q : S × IntegrationDomain 𝕜 r m => ParametrisedIntegrand Φ q.1 q.2)
      = fun q => Φ (q.1.1, dg (fun i => Units.mk0 _ (h0 q i)) * q.1.2.1.1, q.1.2.2) *
        ∏ i : Fin r, mp (q.1.2.1.2 i) (2 * i.val - r) := by
    funext q; rw [Set.domRestrict_apply]; simp only [ParametrisedIntegrand, inI]; rw [dif_pos (h0 q)]
  rw [e]
  have ht : ∀ i, Continuous fun q : {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} => q.1.2.1.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have hD : Continuous fun q : {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} => dg (fun i => Units.mk0 _ (h0 q i)) := by
    rw [Units.continuous_iff]; constructor
    · show Continuous fun q : {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} => diagonal fun i => q.1.2.1.2 i
      exact Continuous.matrix_diagonal (continuous_pi ht)
    · show Continuous fun q : {q : S × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} =>
        diagonal fun i => ((Units.mk0 _ (h0 q i))⁻¹ : 𝕜ˣ).val
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact Continuous.matrix_diagonal (continuous_pi fun i => (ht i).inv₀ fun q => h0 q i)
  refine (hΦ.comp ?_).mul (continuous_finsetProd _ fun i _ => ?_)
  · exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((hD.mul (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  · unfold mp
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact Continuous.log (modulus_continuous₂.comp (ht i)) fun q => (md_pos (h0 q i)).ne'

def CompactBox₂ (𝕜 : Type) [RCLike 𝕜] (r m : ℕ) : Set (IntegrationDomain 𝕜 r m) :=
  ({o | IsUnitaryGL o} ×ˢ (Set.pi Set.univ fun _ => {z : 𝕜 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})) ×ˢ
    (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 1)

theorem isCompact_Kc₂ (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) : IsCompact (CompactBox₂ 𝕜 r m) := by
  have h1 : IsCompact {z : 𝕜 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
    have := (isCompact_closedBall (0 : 𝕜) 2).inter_right (isClosed_le continuous_const continuous_norm :
      IsClosed {z : 𝕜 | (1 / 2 : ℝ) ≤ ‖z‖})
    convert this using 1
    ext z; simp [and_comm]
  exact (hK.prod (isCompact_univ_pi fun _ => h1)).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)

theorem ne_zero_of_mem_compactBox {p : IntegrationDomain 𝕜 r m} (hp : p ∈ CompactBox₂ 𝕜 r m) (i : Fin r) : p.1.2 i ≠ 0 := by
  have := (hp.1.2 i (Set.mem_univ i)).1
  intro h; rw [h, norm_zero] at this; norm_num at this

theorem parametrisedIntegrand_bounded_on_compact (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ)
    (hΦ : Continuous Φ) (A : Set S) (hA : IsCompact A) : ∃ C, ∀ s ∈ A, ∀ p ∈ CompactBox₂ 𝕜 r m, ‖ParametrisedIntegrand Φ s p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hA.prod (isCompact_Kc₂ (m := m) hK)).exists_bound_of_continuousOn
    ((continuousOn_parametrisedIntegrand Φ hΦ).mono fun q hq => ne_zero_of_mem_compactBox hq.2)
  exact ⟨C, fun s hs p hp => hC (s, p) ⟨hs, hp⟩⟩

def Sp (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) : Prop :=
  ∀ s (t : Fin r → 𝕜ˣ) o Y, IsUnitaryGL o → Φ (s, dg t * o, Y) ≠ 0 →
    (∀ i, 1 / 2 ≤ ‖(t i).val‖ ∧ ‖(t i).val‖ ≤ 2) ∧ ∀ c d, ‖Y c d‖ ≤ 1

theorem parametrisedIntegrand_eq_zero_of_notMem {Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ} (hS : Sp Φ) (s : S) (p : IntegrationDomain 𝕜 r m)
    (ho : IsUnitaryGL p.1.1) (hp : p ∉ CompactBox₂ 𝕜 r m) : ParametrisedIntegrand Φ s p = 0 := by
  unfold ParametrisedIntegrand inI
  split_ifs with h
  · by_contra hne
    obtain ⟨h1, h2⟩ := hS s _ _ _ ho (left_ne_zero_of_mul hne)
    exact hp ⟨⟨ho, fun i _ => h1 i⟩, fun c _ d _ => by simpa using h2 c d⟩
  · rfl

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
