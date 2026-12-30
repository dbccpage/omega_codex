import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiHeckeAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] {n : ℕ}

theorem FB_mul_right_of_invariant (X : Ext k k') (φ : G k' n → ℂ) (χ : (Ad k)ˣ →* ℂ) (B Z : G k' n) (hZ : ∀ g, φ (g * Z) = φ g) :
    AsaiIntegrand X φ χ (B * Z) = AsaiIntegrand X φ χ B := by
  funext x; simp only [AsaiIntegrand]; rw [← mul_assoc, hZ]

theorem FB_one_eq_mul_character_det (X : Ext k k') (φ : G k' n → ℂ) (χ : (Ad k)ˣ →* ℂ) :
    AsaiIntegrand X φ χ 1 = fun g => φ (X.j le_rfl g) * χ (GeneralLinearGroup.det g) := by
  funext x; simp only [AsaiIntegrand, mul_one]

def TranslatedAsaiPeriod (X : Ext k k') (φ : G k' n → ℂ) (χ : (Ad k)ˣ →* ℂ) (u : ℝ) {v : Pl k} {w w' : Pl k'}
    (L : v.adicCompletion k →+* w.adicCompletion k') (L' : v.adicCompletion k →+* w'.adicCompletion k')
    (g h : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map L g) * finitePlaceEmbedding w' (GeneralLinearGroup.map L' h)))
end

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.SymmetricFunctions.St_cos → GeneralLinearForms.SymmetricFunctions.St_adj → GeneralLinearForms.AdelicAnalysis.St_bas →
    GeneralLinearForms.AdelicAnalysis.St_box → GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 → GeneralLinearForms.ReductionTheory.St_sl →
    GeneralLinearForms.RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → GeneralLinearForms.RankinSelbergIntegrals.AsaiPeriodUnramifiedCharacter := by
  intro hq1 hup hpl hcos hadj hbas _ hcmp _ hM hO hsl hext
  intro k k' _ _ _ _ _ _ _ n X φ χ u v w w' a b e hn hφ hχ he hsplit hne hw hw' hr hr' hsa hsb hz hper
  have hE : ExtensionEmbeddingProperties X (le_refl n) := hext k k' X n n le_rfl
  have hb := hbas k
  have hb' := hbas k'
  have hc := hcmp k n
  have hc' := hcmp k' n
  have hc1 := hcmp k 1
  obtain ⟨w0, w0', _, hiff, hf0, hf0'⟩ := hsplit
  have hsp : ∀ x : Pl k', x.under (𝓞 k) = v → x = w ∨ x = w' := by
    intro x hx
    rcases (hiff x).1 hx with h0 | h0 <;> rcases (hiff w).1 hw with h1 | h1 <;> rcases (hiff w').1 hw' with h2 | h2 <;>
      first | exact Or.inl (h0.trans h1.symm) | exact Or.inr (h0.trans h2.symm) | exact absurd (h1.trans h2.symm) hne
  have hfw : w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
    rcases (hiff w).1 hw with h | h <;> rw [h] <;> assumption
  have hfw' : w'.asIdeal.inertiaDeg (𝓞 k) = 1 := by
    rcases (hiff w').1 hw' with h | h <;> rw [h] <;> assumption
  have hqw : q w = q v := by
    have := ((hup k k').2.2 w).2; rw [hfw, pow_one, hw] at this; exact this
  have hqw' : q w' = q v := by
    have := ((hup k k').2.2 w').2; rw [hfw', pow_one, hw'] at this; exact this
  have hL : ∀ x, Valued.v (X.loc w v hw x) = Valued.v x := fun x => by rw [X.val w v hw x, hr, pow_one]
  have hL' : ∀ x, Valued.v (X.loc w' v hw' x) = Valued.v x := fun x => by rw [X.val w' v hw' x, hr', pow_one]
  obtain ⟨ϖ, hϖ⟩ := (hpl k n v).1
  have hqpos : (0 : ℝ) < q v := by linarith [(hq1 k).1 v]
  have hqne : ((q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  let P := TranslatedAsaiPeriod X φ χ u (X.loc w v hw) (X.loc w' v hw')
  have key_scale : ∀ (y : GL (Fin n) (v.adicCompletion k)) (j : ℤ),
      Valued.v (GeneralLinearGroup.det y).val = WithZero.exp (-j) → ∀ g h,
      P (y * g) (y * h) = (e ^ j)⁻¹ * exp (-(u * ((-(j : ℝ) * Real.log (q v) : ℝ) : ℂ)) * I) * P g h := by
    intro y j hj g h
    have hB : finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) (y * g)) * finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') (y * h)) =
        X.j le_rfl (finitePlaceEmbedding v y) * (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) g) *
          finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h)) := by
      rw [j_jFin hM hc' hc X hE hne hw hw' hsp y, map_mul, map_mul, map_mul, map_mul]
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, jFin_comm hc' hne]
    show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) (y * g)) *
      finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') (y * h)))) = _ * per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map
        (X.loc w v hw) g) * finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h)))
    rw [hB]
    exact scale hM hsl hO hn X hE φ χ u hφ hχ hz hpl hb hc1 he y j hj _
  have hc_pow : ∀ i : ℕ, ((qs v (u * I))⁻¹ / e) ^ i =
      (e ^ (i : ℤ))⁻¹ * exp (-(u * ((-((i : ℤ) : ℝ) * Real.log (q v) : ℝ) : ℂ)) * I) := by
    intro i
    rw [div_pow, zpow_natCast, div_eq_mul_inv, mul_comm]
    congr 1
    unfold qs
    rw [cpow_neg, inv_inv, ← cpow_nat_mul, cpow_def_of_ne_zero hqne, ← ofReal_log hqpos.le]
    congr 1; push_cast; ring
  refine hadj k v n ϖ P a b ((qs v (u * I))⁻¹ / e) hϖ hsa.1 hsb.1 ?_ ?_ ?_ ?_ ?_
  · show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) 1) *
      finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') 1))) ≠ 0
    simp only [map_one, mul_one, FB_one_eq_mul_character_det]
    exact hper
  · intro x hx g h
    have hxw : GeneralLinearGroup.map (X.loc w v hw) x ∈ KO w n := by
      have := hE.ko w v hw x hx; rwa [(hM _ n).reductionTheoryField1.1] at this
    have hxw' : GeneralLinearGroup.map (X.loc w' v hw') x ∈ KO w' n := by
      have := hE.ko w' v hw' x hx; rwa [(hM _ n).reductionTheoryField1.1] at this
    refine ⟨?_, ?_, ?_⟩
    · show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) (g * x)) *
        finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h))) = per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map
          (X.loc w v hw) g) * finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h)))
      rw [map_mul, map_mul, mul_assoc, jFin_comm hc' hne (GeneralLinearGroup.map (X.loc w v hw) x), ← mul_assoc,
        FB_mul_right_of_invariant X φ χ _ _ (hsa.2.1 _ hxw)]
    · show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) g) *
        finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') (h * x)))) = per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map
          (X.loc w v hw) g) * finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h)))
      rw [map_mul, map_mul, ← mul_assoc, FB_mul_right_of_invariant X φ χ _ _ (hsb.2.1 _ hxw')]
    · rw [key_scale x 0 (valuation_det_of_mem_integralGL x hx) g h]
      simp only [zpow_zero, inv_one, one_mul, Int.cast_zero, neg_zero, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero]
  · intro i hi g h
    rw [key_scale _ i (valuation_det_dia_uniformizer hi hϖ) g h, hc_pow]
  · intro i hi g h
    have e1 : ∀ y : GL (Fin n) (v.adicCompletion k) ⧸ KO v n, P (g * y.out) h =
        per u (AsaiIntegrand X φ χ ((finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) g) * finitePlaceEmbedding w' (GeneralLinearGroup.map
          (X.loc w' v hw') h)) * finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) y.out))) := by
      intro y
      show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) (g * y.out)) *
        finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') h))) = _
      rw [map_mul, map_mul, mul_assoc, jFin_comm hc' hne _ (GeneralLinearGroup.map (X.loc w' v hw') h), ← mul_assoc]
    rw [finsum_mem_congr rfl (fun y _ => e1 y)]
    exact hecke_step hM hsl hO hn X hE φ χ u hφ hχ hz hcos hb hb' hc hc' _ hL hqw hsa hi hϖ _
  · intro i hi g h
    have e1 : ∀ y : GL (Fin n) (v.adicCompletion k) ⧸ KO v n, P g (h * y.out) =
        per u (AsaiIntegrand X φ χ ((finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) g) * finitePlaceEmbedding w' (GeneralLinearGroup.map
          (X.loc w' v hw') h)) * finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') y.out))) := by
      intro y
      show per u (AsaiIntegrand X φ χ (finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) g) *
        finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') (h * y.out)))) = _
      rw [map_mul, map_mul, ← mul_assoc]
    rw [finsum_mem_congr rfl (fun y _ => e1 y)]
    exact hecke_step hM hsl hO hn X hE φ χ u hφ hχ hz hcos hb hb' hc hc' _ hL' hqw' hsb hi hϖ _

end GeneralLinearForms.Proofs₂.AsaiPeriod
