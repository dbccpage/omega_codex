import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.HeckeOrbits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] {n : ℕ}

theorem per_const_mul (u : ℝ) (F : G k n → ℂ) (c : ℂ) : per u (fun x => c * F x) = c * per u F := by
  unfold per
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

theorem scale (hM : St_mat) (hsl : St_sl) (hO : ReductionTheoryDef3) (hn : 0 < n) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n))
    (φ : AdelicBoundedContinuous k' n) (χ : (Ad k)ˣ →* ℂ) (u : ℝ) (hφ : IsInvariantRationalUnipotentFromRow n φ) (hχ : IsChar χ)
    (hz : ∀ y g, φ (blockScalarDiagonal n (X.ιu (zr k y)) * g) * χ (zr k y ^ n) = exp (-(n * u * y) * I) * φ g)
    (hpl : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hc1 : AdelicGLComponentProperties k 1) {v : Pl k} {e : ℂ} (he : IsUnramifiedWithValueAt χ v e)
    (y : GL (Fin n) (v.adicCompletion k)) (j : ℤ) (hj : Valued.v (GeneralLinearGroup.det y).val = WithZero.exp (-j))
    (B : G k' n) :
    per u (AsaiIntegrand X φ χ (X.j le_rfl (finitePlaceEmbedding v y) * B)) =
      (e ^ j)⁻¹ * exp (-(u * ((-(j : ℝ) * Real.log (q v) : ℝ) : ℂ)) * I) * per u (AsaiIntegrand X φ χ B) := by
  rw [(asaiIntegrand_sl hM hsl hO hn X hE φ χ u hφ hχ hz).2.1 B (finitePlaceEmbedding v y)]
  have h1 : χ (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n)) = e ^ j := by rw [det_jFin hpl]; exact he _ j hj
  have h2 : lnd (finitePlaceEmbedding v y : G k n) = -(j : ℝ) * Real.log (q v) := by
    show ln (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n)) = _
    rw [det_jFin hpl]; exact ln_det_jFin_dia_eq_neg_mul_log hb hc1 v _ j hj
  rw [h1, h2]

theorem hecke_step (hM : St_mat) (hsl : St_sl) (hO : ReductionTheoryDef3) (hn : 0 < n) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n))
    (φ : AdelicBoundedContinuous k' n) (χ : (Ad k)ˣ →* ℂ) (u : ℝ) (hφ : IsInvariantRationalUnipotentFromRow n φ) (hχ : IsChar χ)
    (hz : ∀ y g, φ (blockScalarDiagonal n (X.ιu (zr k y)) * g) * χ (zr k y ^ n) = exp (-(n * u * y) * I) * φ g)
    (hcos : St_cos) (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k' n)
    {v : Pl k} {w : Pl k'} (L : v.adicCompletion k →+* w.adicCompletion k') (hL : ∀ x, Valued.v (L x) = Valued.v x)
    (hq : q w = q v) {a : Multiset ℂ} (ha : Sat w φ a) {i : ℕ} (hi : i ≤ n) {ϖ : (v.adicCompletion k)ˣ}
    (hϖ : Unif v ϖ) (B : G k' n) :
    ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n),
      per u (AsaiIntegrand X φ χ (B * finitePlaceEmbedding w (GeneralLinearGroup.map L y.out))) =
    √(q v) ^ (i * (n - i)) * a.esymm i * per u (AsaiIntegrand X φ χ B) := by
  have hfin := orbit_finite hcos hi hϖ
  have hsl' := asaiIntegrand_sl hM hsl hO hn X hE φ χ u hφ hχ hz
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← hsl'.2.2 hfin.toFinset (fun y => B * finitePlaceEmbedding w (GeneralLinearGroup.map L y.out)), ← per_const_mul]
  congr 1; funext x
  rw [← finsum_mem_eq_finite_toFinset_sum (fun y => AsaiIntegrand X φ χ (B * finitePlaceEmbedding w (GeneralLinearGroup.map L y.out)) x) hfin]
  simp only [AsaiIntegrand]
  rw [← finsum_mem_mul]
  simp_rw [← mul_assoc]
  obtain ⟨hϖ', hsum⟩ := hecke_loc hcos hb hb' hc hc' L hL hq hi hϖ (fun h => φ (X.j le_rfl x * B * finitePlaceEmbedding w h))
    (fun κ hκ h => by simp only [map_mul, ← mul_assoc]; exact ha.2.1 κ hκ _)
  beta_reduce at hsum
  rw [hsum]
  have := ha.2.2 _ hϖ' i hi (X.j le_rfl x * B)
  unfold hecke at this
  rw [this, hq]
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
