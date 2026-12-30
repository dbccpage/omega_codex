import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.IntegralTorusCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.ZerosFromWhittaker
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCutoffOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem on_eq (hc : AdelicGLComponentProperties k n) {v : Pl k} {y : G k n} (hy : IsTrivialOffPlaces {v} y) : y = finitePlaceEmbedding v (gv v y) := by
  apply hc.ext
  · rw [hy.1, (hc.jF v _).1]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [(hc.jF u _).2.1]
    · rw [hy.2 u (by simpa using hu), (hc.jF v _).2.2 u hu]

theorem on_jFin (hc : AdelicGLComponentProperties k n) (v : Pl k) (g : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v g : G k n) :=
  ⟨(hc.jF v g).1, fun u hu => (hc.jF v g).2.2 u (by simpa using hu)⟩

theorem mirabolic_localEmbedding (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (p : ℕ) (g : GL (Fin n) (v.adicCompletion k)) (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow p (finitePlaceEmbedding v g : G k n) := by
  intro a c hpa hca
  apply hb.ext
  · show (glInfiniteComponent (finitePlaceEmbedding v g : G k n)).val a c = _
    rw [(hc.jF v g).1, Units.val_one, one_apply]; split_ifs <;> simp
  · intro u
    show (gv u (finitePlaceEmbedding v g : G k n)).val a c = _
    by_cases hu : u = v
    · subst hu; rw [(hc.jF u g).2.1, hg a c hpa hca]; split_ifs <;> simp
    · rw [(hc.jF v g).2.2 u hu, Units.val_one, one_apply]; split_ifs <;> simp

theorem mirabolic_localComponent (hm : St_mat) (v : Pl k) (p : ℕ) (g : G k n) (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow p (gv v g) :=
  (((hm (Ad k) n).map _ (pv v)).2.2.2 g).2.2.1 p hg

theorem partialScalar_one_one {R : Type} [CommRing R] : (blockScalarDiagonal 1 (1 : Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < 1 then ((1 : Rˣ) : R) else 1) = 1
  simp

theorem whittakerCoeff_mul_mirabolic_one [AdeleTopologyProperties k] (hb : St_bas) (hC : St_cmp) (hm : St_mat) (h2 : St_co2) (v : Pl k) (α : ℂ) (φ φ₀ : AdelicBoundedContinuous k n) (hinv : IsInvariantRationalUnipotentFromRow n φ₀)
    (hray : ∀ y, gv v y = 1 → IsWhittakerRayAt v 1 φ α y)
    (hmean : ∀ z, gv v z = 1 → ∀ t : (v.adicCompletion k)ˣ, (‖t.val‖ ≤ 1 → co 1 0 φ₀ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t))) ∧
        (1 < ‖t.val‖ → co 1 0 φ₀ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = 0))
    (b : GL (Fin n) (v.adicCompletion k)) (hb1 : IsUnipotentFromRow 1 b) (hn0 : 0 < n) (y : G k n) (hy : gv v y = 1) :
    ((∀ i : Fin n, i.val = 0 → 1 < Valued.v (b.val i i)) → co 1 0 φ₀ (y * finitePlaceEmbedding v b) = 0) ∧
    ∀ j : ℕ, (∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(j : ℤ))) →
      co 1 0 φ₀ (y * finitePlaceEmbedding v b) = psi (ev v (sup 0 b)) * (α / √(q v) ^ (n - 1)) ^ j * co 1 0 φ₀ y := by
  have hne : b.val ⟨0, hn0⟩ ⟨0, hn0⟩ ≠ 0 := fun h0 => by
    have h3 : (b⁻¹).val ⟨0, hn0⟩ ⟨0, hn0⟩ * b.val ⟨0, hn0⟩ ⟨0, hn0⟩ = 1 := by rw [← e00 _ b hb1 _ rfl, inv_mul_cancel, Units.val_one, one_apply_eq]
    rw [h0, mul_zero] at h3; exact zero_ne_one h3
  set τ : (v.adicCompletion k)ˣ := Units.mk0 _ hne with hτ
  have hτ' : ∀ i : Fin n, i.val = 0 → b.val i i = τ.val := fun i hi => by
    have : i = ⟨0, hn0⟩ := Fin.ext hi
    rw [this]; rfl
  have hw := wq1 (hb k) hC hm h2 1 φ₀ hinv v b hb1 τ hτ' y hy
  rw [map_one, one_mul] at hw
  have h0y : co 1 0 φ₀ y = co 1 0 φ y := by
    have := (hmean y hy 1).1 (by simp)
    rwa [partialScalar_one_one, map_one, mul_one] at this
  have hq1 : 1 < q v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  refine ⟨fun h1 => ?_, fun j hj => ?_⟩
  · have : 1 < ‖τ.val‖ := by
      by_contra hle
      have := ((((hb k).nrm v τ.val).2.2 1).1).1 (by rw [norm_one]; exact not_lt.1 hle)
      rw [map_one] at this
      exact absurd (h1 ⟨0, hn0⟩ rfl) (not_lt.2 this)
    rw [hw, (hmean y hy τ).2 this, mul_zero]
  · have hτv : Valued.v τ.val = WithZero.exp (-(j : ℤ)) := hj ⟨0, hn0⟩ rfl
    have hτn : ‖τ.val‖ ≤ 1 := by
      rw [(((hb k).nrm v _).2.1 j).1 hτv]; exact zpow_le_one_of_nonpos₀ hq1.le (by omega)
    have f3 := hray y hy τ j hτv
    have hs : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < √(q v) := Real.sqrt_pos.2 (by linarith)
      exact_mod_cast this.ne'
    have f5 : co 1 0 φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 τ)) = α ^ j * co 1 0 φ y / ((√(q v) : ℝ) : ℂ) ^ (j * (n - 1)) := by
      rw [eq_div_iff (pow_ne_zero _ hs)]; exact f3
    rw [hw, (hmean y hy τ).1 hτn, f5, h0y, mul_comm j, pow_mul, div_pow]
    ring

end GeneralLinearForms.Proofs₂.LocalCutoffOperators
