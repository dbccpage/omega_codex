import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem exists_nonUnitalRingHom_jFin_eq_emb (v : Pl k) (n : ℕ) : ∃ ι : v.adicCompletion k →ₙ+* Ad k, (∀ x, ι x = ev v x) ∧
    (finitePlaceEmbedding v : GL (Fin n) (v.adicCompletion k) →* G k n) = emb ι := ⟨_, fun _ => rfl, rfl⟩

theorem ev_mul (hb : AdeleComponentProperties k) (z : Ad k) (v : Pl k) (x : v.adicCompletion k) : z * ev v x = ev v (pv v z * x) := by
  apply hb.ext
  · rw [map_mul, (hb.ev v x).1, (hb.ev v _).1, mul_zero]
  · intro w
    by_cases hw : w = v
    · subst hw; rw [map_mul, (hb.ev w x).2.1, (hb.ev w _).2.1]
    · rw [map_mul, (hb.ev v x).2.2 w hw, (hb.ev v _).2.2 w hw, mul_zero]

theorem localComponent_diagonalUnits (v : Pl k) (t : Fin n → (Ad k)ˣ) : gv v (dg t) = dg fun i => Units.map (pv v).toMonoidHom (t i) :=
  map_diagonalUnits₂ (pv v) t

theorem key1 (hc : AdelicGLComponentProperties k n) (v : Pl k) (t : Fin n → (Ad k)ˣ) (g : G k n) (e : Fin n → (v.adicCompletion k)ˣ)
    (u y : GL (Fin n) (v.adicCompletion k)) :
    dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * (u * y)) =
      finitePlaceEmbedding v (dg ((fun i => Units.map (pv v).toMonoidHom (t i)) * e) * u * (dg ((fun i => Units.map (pv v).toMonoidHom (t i)) * e))⁻¹) *
        (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y)) := by
  apply hc.ext
  · simp only [map_mul, (hc.jF v _).1, mul_one, one_mul]
  · intro w
    by_cases hw : w = v
    · subst hw
      simp only [map_mul, (hc.jF w _).2.1, localComponent_diagonalUnits, diagonalUnits_mul₇]; group
    · simp only [map_mul, (hc.jF v _).2.2 w hw, mul_one, one_mul]

theorem key2 (hc : AdelicGLComponentProperties k n) (v : Pl k) (t : Fin n → (Ad k)ˣ) (g : G k n) (z : GL (Fin n) (v.adicCompletion k)) :
    dg t * finitePlaceEmbedding v z * g = dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * z * gv v g) := by
  apply hc.ext
  · simp only [map_mul, (hc.jF v _).1, mul_one]
  · intro w
    by_cases hw : w = v
    · subst hw
      simp only [map_mul, (hc.jF w _).2.1]; group
    · simp only [map_mul, (hc.jF v _).2.2 w hw, mul_one]

theorem diagonalUnits_mem_maximalCompact (hc : AdelicGLComponentProperties k n) (v : Pl k) (e : Fin n → (v.adicCompletion k)ˣ) (he : ∀ i, ‖(e i).val‖ = 1) : dg e ∈ KO v n := by
  refine (hc.ko v (dg e)).2 fun a b => ⟨?_, ?_⟩
  · show ‖(diagonal fun i => (e i).val) a b‖ ≤ 1
    by_cases h : a = b
    · subst h; simp [he]
    · simp [Matrix.diagonal_apply_ne _ h]
  · show ‖(diagonal fun i => ((e i)⁻¹ : (v.adicCompletion k)ˣ).val) a b‖ ≤ 1
    by_cases h : a = b
    · subst h; simp [he]
    · simp [Matrix.diagonal_apply_ne _ h]

end GeneralLinearForms.Proofs₂.MirabolicFactorization
