import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.AsaiLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.AsaiLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem padInt_self {n : ℕ} (l : Fin n → ℤ) : padWithZeros n l = l := by funext i; simp [padWithZeros]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_fac → ExtensionEmbeddingPropertiesHold → PairLocalPieriSeries → AsaiLocalPieriSeries → AsaiIntegrandLocalFactors := by
  intro hq hup hP hC hM hF hE hlP hlA k k' _ _ _ _ _ _ _ n X η χ S A D e a E hn hD hW hB hv hw ha v hvS
  obtain ⟨ϖ, hϖ⟩ := (hP k n v).1
  obtain ⟨hχ, hcase, hAs⟩ := hv v hvS
  have EX := hE k k' X.toExt n n le_rfl
  have Ck := hC k n
  have Ck' := hC k' n
  have qpos : 0 < q v := lt_of_lt_of_le two_pos ((hq k).1 v)
  have qne : (q v : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have nov : ∀ w : Pl k', w.under (𝓞 k) = v → w ∉ placesOver₉ k' (S : Set (Pl k)) := fun w u h => hvS (by
    have h' : w.under (𝓞 k) ∈ (S : Set (Pl k)) := h
    rw [u] at h'; exact h')
  have k1 : ∀ w : Pl k', gv w (1 : G k' n) ∈ KO w n := fun w => by rw [map_one]; exact one_mem _
  obtain ⟨φ₁, hφ₁, hne⟩ := nonzero X η S A a hW v hvS ϖ hϖ ha
  rcases hcase with ⟨w, w', hne', hww, f1, f2⟩ | ⟨w, hw1, f2⟩
  · have u1 : w.under (𝓞 k) = v := (hww w).2 (Or.inl rfl)
    have u2 : w'.under (𝓞 k) = v := (hww w').2 (Or.inr rfl)
    have s1 := nov w u1
    have s2 := nov w' u2
    obtain ⟨p1, e1⟩ := hw w s1
    obtain ⟨p2, e2⟩ := hw w' s2
    obtain ⟨s, hs⟩ := hF k' n X.c D w _ (A w) hD (unif_loc X.toExt w v u1 e1 ϖ hϖ) p1
    obtain ⟨s', hs'⟩ := hF k' n X.c D w' _ (A w') hD (unif_loc X.toExt w' v u2 e2 ϖ hϖ) p2
    have P1 := (hs φ₁ _ 1 1 hφ₁.1.1 (hφ₁.2.2 w s1) s1 hB (k1 w)).1 hne
    have P2 := (hs' φ₁ _ 1 1 hφ₁.1.1 (hφ₁.2.2 w' s2) s2 hB (k1 w')).1 hne
    have q1 : q w = q v := by have := ((hup k k').2.2 w).2; rw [u1, f1, pow_one] at this; exact this
    have q2 : q w' = q v := by have := ((hup k k').2.2 w').2; rw [u2, f2, pow_one] at this; exact this
    refine ⟨ϖ, fun l => (if 0 ≤ lastEntry l then s l / (√(q w) : ℂ) ^ twoRhoPairing l * (s' l / (√(q w') : ℂ) ^ twoRhoPairing l) else 0) * e v ^ ∑ j, l j,
      hϖ, fun g l hg => ?_, fun Y L hY hL => ?_⟩
    · beta_reduce
      refine assemble hP hM X η χ S A (e v) a hW v hvS hχ ϖ hϖ
        (fun l => s l / (√(q w) : ℂ) ^ twoRhoPairing l * (s' l / (√(q w') : ℂ) ^ twoRhoPairing l)) (fun g hg φ hφ l => ?_) g l hg
      have kw' := localComponent_extensionEmbedding_mem_integralGL X EX v w' u2 g hg
      have kw : gv w (finitePlaceEmbedding w' (dg fun j => (Units.map (X.loc w' v u2).toMonoidHom ϖ) ^ l j) * X.j le_rfl g) ∈ KO w n := by
        rw [map_mul, (Ck'.jF w' _).2.2 w hne', one_mul]
        exact localComponent_extensionEmbedding_mem_integralGL X EX v w u1 g hg
      have a1 := (hs φ _ 1 _ hφ.1.1 (hφ.2.2 w s1) s1 hB kw).2 l
      have a2 := (hs' φ _ 1 _ hφ.1.1 (hφ.2.2 w' s2) s2 hB kw').2 l
      rw [j_split X.toExt hM EX Ck Ck' v w w' hne' hww, map_diagonalGL_zpow (hM _ n), map_diagonalGL_zpow (hM _ n)]
      simp only [← mul_assoc] at a1 a2 ⊢
      rw [a1, a2]
      ring
    · rw [hAs.1 w w' hne' u1 u2]
      refine hlP n n (A w) (A w') s s' (q v) (e v) Y L hn le_rfl qpos P1.1 P2.1 P1.2 P2.2 ?_
      convert hL using 1
      funext l
      rw [padInt_self]
      simp only [lt_irrefl, or_false, sub_self, zero_div, q1, q2]
      split_ifs <;> ring
  · have u1 : w.under (𝓞 k) = v := (hw1 w).2 rfl
    have s1 := nov w u1
    obtain ⟨p1, e1⟩ := hw w s1
    obtain ⟨s, hs⟩ := hF k' n X.c D w _ (A w) hD (unif_loc X.toExt w v u1 e1 ϖ hϖ) p1
    have P1 := (hs φ₁ _ 1 1 hφ₁.1.1 (hφ₁.2.2 w s1) s1 hB (k1 w)).1 hne
    have q1 : √(q w) = q v := by
      have := ((hup k k').2.2 w).2
      rw [u1, f2] at this
      rw [this, Real.sqrt_sq qpos.le]
    refine ⟨ϖ, fun l => (if 0 ≤ lastEntry l then s l / (√(q w) : ℂ) ^ twoRhoPairing l else 0) * e v ^ ∑ j, l j,
      hϖ, fun g l hg => ?_, fun Y L hY hL => ?_⟩
    · beta_reduce
      refine assemble hP hM X η χ S A (e v) a hW v hvS hχ ϖ hϖ
        (fun l => s l / (√(q w) : ℂ) ^ twoRhoPairing l) (fun g hg φ hφ l => ?_) g l hg
      have a1 := (hs φ _ 1 _ hφ.1.1 (hφ.2.2 w s1) s1 hB (localComponent_extensionEmbedding_mem_integralGL X EX v w u1 g hg)).2 l
      rw [j_inert X.toExt hM EX Ck Ck' v w hw1, map_diagonalGL_zpow (hM _ n)]
      exact a1
    · rw [hAs.2 w u1 f2, one_mul]
      refine hlA n (A w) s (e v * Y) L hn P1.1 P1.2 ?_
      convert hL using 1
      funext l
      have z : (q v : ℂ) ^ twoRhoPairing l ≠ 0 := zpow_ne_zero _ qne
      simp only [q1, Real.rpow_zero, ofReal_one, one_mul, mul_zpow]
      split_ifs
      · field_simp
      · simp

end GeneralLinearForms.Proofs₂.AsaiLocalFactors
