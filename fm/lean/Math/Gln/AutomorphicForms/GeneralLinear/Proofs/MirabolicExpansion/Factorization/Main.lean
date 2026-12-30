import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem loc {v : Pl k} (hq : 2 ≤ q v) (hsh : ShintaniFormula₂) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n)
    (hp1 : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (hp0 : psi (0 : Ad k) = 1)
    (W : G k n → ℂ) (c : k) (D : (Ad k)ˣ) (ϖ : (v.adicCompletion k)ˣ) (a : Multiset ℂ) (hD : IsDif D) (hϖ : Unif v ϖ)
    (ha : a.prod ≠ 0) (hS : Sat v W a)
    (hE : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g) (t : Fin n → (Ad k)ˣ) (g : G k n)
    (hB : ∀ i : Fin n, i.val + 1 < n → ‖pv v (algebraMap k _ c * (rt t i).val)‖ = ‖pv v D.val‖) (hg : gv v g ∈ KO v n) :
    Pieri a (fun l => W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) * (√(q v) : ℂ) ^ twoRhoPairing l) := by
  obtain ⟨ι, hι, hj⟩ := exists_nonUnitalRingHom_jFin_eq_emb v n
  have hDv : pv v D.val ≠ 0 := (Units.map (pv v).toMonoidHom D).ne_zero
  obtain ⟨e, he1, he2⟩ := ex_e (fun i => Units.map (pv v).toMonoidHom (t i)) (pv v (algebraMap k _ c)) (pv v D.val) hDv
    (fun i hi => by
      have := hB i hi
      rw [map_mul] at this; rw [← unitsMap_root]; exact this)
  have hek := diagonalUnits_mem_maximalCompact hc v e he1
  let ψl : AddChar (v.adicCompletion k) ℂ :=
    { toFun := fun x => psi (D.val * ev v x)
      map_zero_eq_one' := by rw [← hι, map_zero, mul_zero, hp0]
      map_add_eq_mul' := fun x y => by rw [← hι, map_add, mul_add, hp1, hι, hι] }
  have hψ : ∀ x, ψl x = psi (D.val * ev v x) := fun _ => rfl
  have hP := hsh k v n ϖ ψl (fun y => W (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))) a hϖ ?_ ?_ hS.1 ha ?_ ?_ ?_
  · convert hP using 3 with l
    rw [key2 hc, map_mul, ← mul_assoc, hS.2.1 _ hg, mul_assoc (gv v g)⁻¹ (dg e), diagonalUnits_comm₂, ← mul_assoc, map_mul _ _ (dg e),
      ← mul_assoc, hS.2.1 _ hek]
  · intro x hx
    have := (hD.2.2 v 1).2 (by simp) x (((hb.nrm v x).1).2 hx)
    rwa [one_mul] at this
  · by_contra H
    push Not at H
    have h1 : ‖(ϖ.val)⁻¹‖ ≤ 1 := (hD.2.2 v (ϖ.val)⁻¹).1 fun x hx => by
      have := H x (((hb.nrm v x).1).1 hx)
      rwa [hψ, div_eq_inv_mul] at this
    have h2 : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [norm_inv, h2, _root_.zpow_neg_one, inv_inv] at h1
    linarith
  · intro u y hu
    rw [key1 hc, hE _ _ (by rw [hj]; exact emb_uni _ _ (conj_uni _ _ hu)), hψ, hj, emb_sup, hι, ev_mul hb,
      conj_sup _ u _ _ he2, ← ev_mul hb]
  · intro x hx y
    rw [← mul_assoc, map_mul, ← mul_assoc, hS.2.1 x hx]
  · intro i hi y
    have h3 := hS.2.2 ϖ hϖ i hi (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))
    have h4 : ∀ h : GL (Fin n) (v.adicCompletion k), dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * (y * h)) =
        dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y) * finitePlaceEmbedding v h := fun h => by
      rw [← mul_assoc, map_mul, ← mul_assoc]
    simp only [h4]
    exact h3

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → SymmetricFunctions.PieriFunctionUniqueness → SymmetricFunctions.ShintaniFormula₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → St_co2 → CoefficientSatakeParameters → St_fac := by
  intro hq huq hsh hb hc hpsi hmat h2 h5 k _ _ _ n c D v ϖ a hD hϖ ha
  refine ⟨sel n a, fun φ S t g hφ hsat hv hB hg => ?_⟩
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hpsi k).2.2.2.1 0
    rwa [map_zero] at this
  have hP := loc ((hq k).1 v) hsh (hb k) (hc k n) (hpsi k).1 hp0 (co c 0 φ) c D ϖ a hD hϖ ha (h5 k n c φ 0 v a hsat)
    (fun y g hy => (h2 k n c φ hφ 0).2.1 y g (((hmat (Ad k) n).z0 y).2.2.1.1 hy)) t g (fun i hi => (hB i).2.2 hi v hv) hg
  have hs := pieri_normalised_spec huq hP
  have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
    rw [← diagonalUnits_one₃]; congr 1
  have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
  simp only [h0, hr, map_one, mul_one, zpow_zero] at hs
  refine ⟨hs.1, fun l => ?_⟩
  have hq0 : (√(q v) : ℂ) ^ twoRhoPairing l ≠ 0 := by
    apply zpow_ne_zero
    have : 0 < √(q v) := Real.sqrt_pos.2 (by linarith [(hq k).1 v])
    exact_mod_cast this.ne'
  have := hs.2 l
  field_simp
  linear_combination this

end GeneralLinearForms.Proofs₂.MirabolicFactorization
