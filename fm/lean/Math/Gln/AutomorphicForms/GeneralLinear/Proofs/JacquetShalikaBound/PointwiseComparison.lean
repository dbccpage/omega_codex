import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.KirillovLastRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

variable [AdeleTopologyProperties k]

theorem fourierCoefficient_rightTranslate (hco : CoefficientOperatorProperties k n 1) (hR : RightTranslationProperties k n) (d : G k n) (φ : AdelicBoundedContinuous k n) (x : G k n) : co 1 0 (RightTranslationOperator₂ d φ) x = co 1 0 φ (x * d) := by
  have e : (⇑(RightTranslationOperator₂ d φ) : G k n → ℂ) = fun z => φ (z * d) := funext fun z => hR.app d z φ
  rw [e, hco.rt]

theorem co_uni (hco2 : St_co2) (hps : AdelicAnalysis.St_psi) (hM : MatApi (Ad k) n) {ψ : AdelicBoundedContinuous k n} (h : IsInvariantRationalUnipotentFromRow n ψ) {u : G k n} (hu : Uni u) (z : G k n) :
    ‖co 1 0 ψ (u * z)‖ = ‖co 1 0 ψ z‖ := by
  rw [(hco2 k n 1 ψ h 0).2.1 u z ((hM.z0 u).2.2.1.1 hu), norm_mul, (hps k).2.1, one_mul]

theorem pt (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hM : MatApi (Ad k) n) (hco : CoefficientOperatorProperties k n 1) (hco2 : St_co2) (hps : AdelicAnalysis.St_psi)
    (hR : RightTranslationProperties k n) (hn : 0 < n) (v : Pl k) (hMv : MatApi (v.adicCompletion k) n) {φ φ₂ : AdelicBoundedContinuous k n} (t : Fin n → (Ad k)ˣ)
    (h1 : IsInvariantRationalUnipotentFromRow n φ) (h2 : IsInvariantRationalUnipotentFromRow n φ₂) (hK : ∀ M, Lev {v} M φ) (hd1 : glInfiniteComponent (dg t) = 1) (hd2 : ∀ w ≠ v, gv w (dg t) = 1)
    {Ma Me M₂ : (Ad k)ˣ} (hL2 : Lev {v} Me φ₂)
    (kf : ∀ g : G k n, glInfiniteComponent g = 1 → IsTrivialOff {v} g → IsUnipotentFromRow (n - 1) g → (∀ x, gv v x = 1 → co 1 0 φ₂ (g * x) = 0) ∨
      ∃ u σ, Uni u ∧ Near {v} 0 Ma σ ∧ g = u * σ ∧ ∀ x, gv v x = 1 → co 1 0 φ₂ (σ * x) = co 1 0 (RightTranslationOperator₂ (dg t) φ) x)
    (hlt : ‖pv v M₂.val‖ < 1) (hle : ‖pv v M₂.val‖ ≤ ‖pv v Me.val‖) (g : G k n) (hcut : cut M₂ (lastRow₄ g)) :
    co 1 0 φ₂ g = 0 ∨ (NK v g ∧ ‖co 1 0 φ₂ g‖ = ‖co 1 0 φ (dg t * g)‖) := by
  obtain ⟨κ, hκ, hrow⟩ := TestFunctionUnits.exists_near_lastRow_mul_eq_lastRow_one hb hc hM hn {v} M₂ (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hlt) g hcut
  rw [Finset.coe_singleton] at hκ
  have hrow := hrow v (Finset.mem_singleton_self v)
  set g' : G k n := finitePlaceEmbedding v (gv v g * gv v κ) with hg'
  set x : G k n := finitePlaceEmbedding v (gv v g)⁻¹ * g with hxd
  have hx : gv v x = 1 := by simp [hxd, (hc.jF v _).2.1]
  have hgk : g * κ = g' * x := by
    refine hc.ext _ _ ?_ fun w => ?_
    · simp [hg', hxd, (hc.jF v _).1, TestFunctionUnits.near_inf hκ]
    · by_cases hw : w = v
      · subst hw; simp [hg', hxd, (hc.jF w _).2.1]
      · simp [hg', hxd, (hc.jF v _).2.2 w hw, hκ.2.1 w (by simpa using hw)]
  have g1 : glInfiniteComponent g' = 1 := (hc.jF v _).1
  have g2 : IsTrivialOff {v} g' := fun w hw => (hc.jF v _).2.2 w (by simpa using hw)
  have g3 : IsUnipotentFromRow (n - 1) g' := TestFunctionUnits.mirabolic_of_local_lastRow_eq hb hM hn g' g1 fun w => by
    by_cases hw : w = v
    · subst hw; rw [(hc.jF w _).2.1]; exact hrow
    · rw [(hc.jF v _).2.2 w hw]
  have e1 : co 1 0 φ₂ g = co 1 0 φ₂ (g' * x) := by
    rw [← hgk, TestFunctionUnits.coeff_mul_eq_of_level hco 0 hL2 (near_mono' hκ fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hle) g]
  rcases kf g' g1 g2 g3 with z | ⟨u, σ, hu, hσ, hus, hW⟩
  · exact Or.inl (by rw [e1]; exact z x hx)
  · refine Or.inr ⟨⟨(gv v u)⁻¹, TestFunctionUnits.uni_inv hM v hMv hu, ?_⟩, ?_⟩
    · have : gv v g * gv v κ = gv v u * gv v σ := by
        rw [← map_mul (gv v) u σ, ← hus, hg', (hc.jF v _).2.1]
      have e : (gv v u)⁻¹ * gv v g = gv v σ * (gv v κ)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← this, mul_inv_cancel_right]
      rw [e]; exact mul_mem (hσ.2.2 v).1 (inv_mem (hκ.2.2 v).1)
    · have cm : x * σ = σ * x := TestFunctionUnits.comm hc hσ fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hx
      have l1 : ‖co 1 0 φ₂ g‖ = ‖co 1 0 φ (x * dg t)‖ := by
        rw [e1, hus, mul_assoc, co_uni hco2 hps hM h2 hu, hW x hx, fourierCoefficient_rightTranslate hco hR]
      have e2 : dg t * g * κ = (dg t * u * (dg t)⁻¹) * (dg t * x * σ) := by
        rw [mul_assoc (dg t) g, hgk, hus, mul_assoc u, ← cm]; group
      have l2 : ‖co 1 0 φ (dg t * g)‖ = ‖co 1 0 φ (x * dg t)‖ := by
        rw [← TestFunctionUnits.coeff_mul_eq_of_level hco 0 (hK M₂) hκ (dg t * g), e2, co_uni hco2 hps hM h1 (MirabolicFactorization.conj_uni t u hu),
          TestFunctionUnits.coeff_mul_eq_of_level hco 0 (hK Ma) hσ, comm_v hc hd1 hd2 hx]
      rw [l1, l2]

end GeneralLinearForms.Proofs₂.JacquetShalikaComparison
