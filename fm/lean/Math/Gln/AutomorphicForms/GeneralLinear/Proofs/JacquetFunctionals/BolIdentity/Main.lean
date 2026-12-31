import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.TorusCharacters

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {n : ℕ}

theorem diagonalUnits_const_one : dg (fun _ : Fin n => (1 : ℂˣ)) = 1 := by
  apply Units.ext
  show diagonal (fun _ : Fin n => ((1 : ℂˣ) : ℂ)) = 1
  simp

theorem uni_one : Uni (1 : GL (Fin n) ℂ) := fun a b _ => by simp [Matrix.one_apply]

theorem law {L : List CharacterEntry} {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (y : GL (Fin n) ℂ) (t : Fin n → ℂˣ) (g : GL (Fin n) ℂ) (hy : Uni y) :
    f (y * dg t * g) = normalisedTorusCharacter n L t * f g := hf.2 y t g hy

theorem elem_ne (el : ElementaryMatricesGenerateUnipotent) {p q a b : Fin n} (hpq : p.val + 1 = q.val) (hab : a < b) (hne : ¬(a = p ∧ b = q)) {L : List CharacterEntry} {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ NormalisedPrincipalSeries L) (z : ℂ) (g : GL (Fin n) ℂ) : LeftExpTranslate q p f (ex (single a b z) * g) = LeftExpTranslate q p f g := by
  funext w
  obtain ⟨nn, hn, e⟩ := m2 el hpq hab hne w z
  unfold LeftExpTranslate
  rw [← mul_assoc, e]
  have := law hf nn (fun _ => 1) (ex (single q p w) * g) hn
  rw [diagonalUnits_const_one, mul_one, diagonalCharacter_one, one_mul, ← mul_assoc] at this
  exact this

theorem elem_eq (el : ElementaryMatricesGenerateUnipotent) {p q : Fin n} (hpq : p.val + 1 = q.val) {L : List CharacterEntry} {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (k' : ℕ)
    (hL : rB ℂ (L.getD q 0) - rB ℂ (L.getD p 0) = ((k' + 1 : ℕ) : ℂ)) (z : ℂ) (g : GL (Fin n) ℂ) :
    db^[k' + 1] (LeftExpTranslate q p f (ex (single p q z) * g)) 0 = db^[k' + 1] (LeftExpTranslate q p f g) 0 := by
  have hqp : q ≠ p := by intro e; rw [e] at hpq; omega
  have hlt : p < q := by show p.val < q.val; omega
  refine bol_identity_at_zero z (so_Fg el hqp hf.1 g) (k' + 1) (fun w => cz z w ^ ((L.getD q 0).1 - (L.getD p 0).1 + (k' : ℤ))) _ ?_ (by simp [cz]) ?_
  · intro w hw
    exact ⟨_, ((differentiableAt_zpow.2 (Or.inl hw)).comp w (hasDerivAt_cz z w).differentiableAt).hasDerivAt⟩
  · intro w hw
    have hd : cz z w ≠ 0 := hw
    have e := m3 el hqp w z (Units.mk0 (cz z w) hd) rfl
    have h1 : LeftExpTranslate q p f (ex (single p q z) * g) w = normalisedTorusCharacter n L (tt p q (Units.mk0 (cz z w) hd)) * LeftExpTranslate q p f g (mz z w) := by
      unfold LeftExpTranslate
      rw [← mul_assoc, e, mul_assoc _ _ g]
      exact law hf _ _ _ (uni_ex el hlt _)
    rw [h1, torusChar_coroot_eq_zpow_mul_normSq_pow hpq L k' hL]
    simp only [Units.val_mk0]
    rw [zpow_add₀ hd, zpow_natCast, mul_pow]; ring

theorem torus (el : ElementaryMatricesGenerateUnipotent) {p q : Fin n} (hqp : q ≠ p) {L : List CharacterEntry} {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (k : ℕ) (t : Fin n → ℂˣ) :
    db^[k] (LeftExpTranslate q p f (dg t)) 0 = normalisedTorusCharacter n L t * conj ((t p : ℂ) / (t q : ℂ)) ^ k * db^[k] (LeftExpTranslate q p f 1) 0 := by
  have e : LeftExpTranslate q p f (dg t) = fun w => (fun _ => normalisedTorusCharacter n L t) w * (fun w => LeftExpTranslate q p f 1 ((t p : ℂ) / (t q : ℂ) * w)) w := by
    funext w
    unfold LeftExpTranslate
    rw [m1 el hqp]
    have := law hf 1 t (ex (single q p ((t p : ℂ) / (t q : ℂ) * w)) * 1) uni_one
    rw [one_mul, mul_one] at this
    beta_reduce
    rw [mul_one]; exact this
  have hs := so_Fg el hqp hf.1 1
  have hm : ∀ w : ℂ, HasDerivAt (fun w => (t p : ℂ) / (t q : ℂ) * w) ((t p : ℂ) / (t q : ℂ)) w := fun w => by
    simpa using (hasDerivAt_id w).const_mul ((t p : ℂ) / (t q : ℂ))
  rw [e, iterate_dbar_holomorphic_mul_eqOn isOpen_univ (SO.const _) (fun w _ => dbar_const₂ _ w) (so_comp hs (so_holo isOpen_univ fun w _ => ⟨_, hm w⟩)) k (Set.mem_univ 0)]
  beta_reduce
  rw [iterate_db_comp_mul hs, mul_zero]; ring

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → ElementaryMatricesGenerateUnipotent → St_D → BolLemma := by
  intro _ _ _ _ el hD n p q k L ℓ hpq hk hL hℓ f hf y t hy
  have hqp : q ≠ p := by intro e; rw [e] at hpq; omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hm := ((hD n p q (k' + 1)).2 ℓ hℓ).2 f hf.1
  have h1 : ℓ (fun x => f (x * (y * dg t))) = db^[k' + 1] (LeftExpTranslate q p f (y * dg t)) 0 := by
    rw [← D_eq el hqp hf.1, ← hm]; rfl
  have h2 : ℓ f = db^[k' + 1] (LeftExpTranslate q p f 1) 0 := by
    rw [← D_eq el hqp hf.1]; exact hℓ f hf.1
  have hN : ∀ y : GL (Fin n) ℂ, Uni y → ∀ g, db^[k' + 1] (LeftExpTranslate q p f (y * g)) 0 = db^[k' + 1] (LeftExpTranslate q p f g) 0 := by
    refine (el ℂ n).2 (fun y => ∀ g, db^[k' + 1] (LeftExpTranslate q p f (y * g)) 0 = db^[k' + 1] (LeftExpTranslate q p f g) 0) (fun g => by rw [one_mul]) ?_
    intro y a b z hab hy g
    rw [mul_assoc, hy]
    by_cases hc : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := hc
      exact elem_eq el hpq hf k' hL z g
    · rw [elem_ne el hpq hab hc hf]
  rw [h1, h2, hN y hy, torus el hqp hf]
  have := torusChar_adjustedList hqp.symm (k' + 1) L t
  unfold normalisedTorusCharacter at this
  rw [this]; rfl

end GeneralLinearForms.Proofs₂.BolIdentity
