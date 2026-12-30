import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
open NumberField IsDedekindDomain Matrix Filter Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.JacquetPiatetskiShapiroShalikaNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf tρ tΛ emb Xs residueCardNegPow_ne_zero tρ_app)
section lemmas
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GG (k + 1 + 1) v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V} {L N : ℤ} {t : Fin (k + 1) → ℂ}
theorem all_low (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → L ≤ μ (Fin.last k))
    {μ : Fin (k + 1) → ℤ} (h : torusWhittakerCoeff π Λ y μ ≠ 0) (i) : L ≤ μ i :=
  (hL μ h).trans (hA μ h (Fin.le_last i))
theorem sum_low (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → L ≤ μ (Fin.last k))
    {μ : Fin (k + 1) → ℤ} (h : torusWhittakerCoeff π Λ y μ ≠ 0) : ((k + 1 : ℕ) : ℤ) * L ≤ ∑ i, μ i := by
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => all_low hA hL h i
  simpa using this
theorem zetaSeriesCoeff_eq_zero_of_lt (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → L ≤ μ (Fin.last k))
    (hN : N < ((k + 1 : ℕ) : ℤ) * L) : zetaSeriesCoeff π Λ y N t = 0 := by
  have : ∑ᶠ μ ∈ {μ : Fin (k + 1) → ℤ | Antitone μ ∧ ∑ i, μ i = N}, torusWhittakerCoeff π Λ y μ * schur μ t = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
    rw [finsum_eq_if]
    split_ifs with hμ
    swap
    · rfl
    by_cases c : torusWhittakerCoeff π Λ y μ = 0
    · rw [c, zero_mul]
    · have := sum_low hA hL c
      have e : ∑ i, μ i = N := hμ.2
      omega
  rw [zetaSeriesCoeff, this, mul_zero]
theorem normalizedZetaCoeff_eq_zero_of_lt (P : ℂ[X]) (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → L ≤ μ (Fin.last k))
    (hN : N < ((k + 1 : ℕ) : ℤ) * L) : normalizedZetaCoeff π Λ P y N t = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [zetaSeriesCoeff_eq_zero_of_lt hA hL (N := N - i) (by omega), mul_zero]
theorem torusWhittakerCoeff_zero : torusWhittakerCoeff π Λ y 0 = Λ y := by
  rw [torusWhittakerCoeff, show tμ (k + 1) v 0 = 1 by simp, map_one, Wf, map_one]
  simp [δnh]
theorem zetaSeriesCoeff_zero (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → 0 ≤ μ (Fin.last k)) :
    zetaSeriesCoeff π Λ y 0 t = Λ y := by
  have : ∑ᶠ μ ∈ {μ : Fin (k + 1) → ℤ | Antitone μ ∧ ∑ i, μ i = 0}, torusWhittakerCoeff π Λ y μ * schur μ t = Λ y := by
    refine (finsum_eq_single _ (0 : Fin (k + 1) → ℤ) fun μ hμ => ?_).trans ?_
    swap
    · rw [finsum_eq_if, if_pos ⟨fun _ _ _ => le_rfl, by simp⟩, torusWhittakerCoeff_zero, LC.schur_zero, mul_one]
    · rw [finsum_eq_if]
      split_ifs with h
      swap
      · rfl
      by_cases c : torusWhittakerCoeff π Λ y μ = 0
      · rw [c, zero_mul]
      · refine absurd (funext fun i => ?_) hμ
        have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => all_low hA hL c i).1 h.2 i (Finset.mem_univ _)
        exact a
  rw [zetaSeriesCoeff, this, zpow_zero, one_mul]
theorem coeff_zero_scaledProduct {P : ℂ[X]} (h : P.eval 0 = 1) : (scaledProduct P t).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, scaledProduct, eval_prod]
  simp [eval_comp, h]
theorem normalizedZetaCoeff_zero {P : ℂ[X]} (h : P.eval 0 = 1) (hA : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ)
    (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → 0 ≤ μ (Fin.last k)) : normalizedZetaCoeff π Λ P y 0 t = Λ y := by
  rw [normalizedZetaCoeff, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
    rw [zetaSeriesCoeff_eq_zero_of_lt hA hL (by push_cast; omega), mul_zero]]
  simp only [zero_add, Nat.cast_zero, sub_zero]
  rw [coeff_zero_scaledProduct h, one_mul, zetaSeriesCoeff_zero hA hL]
end lemmas
theorem tor_uni {m : ℕ} {t : Fin m → ℂ} (h : Uni t) : Tor t := fun i e => by
  have := h i
  rw [e, norm_zero] at this
  exact zero_ne_one this
theorem uni_inv {m : ℕ} {t : Fin m → ℂ} (h : Uni t) : Uni fun i => (t i)⁻¹ := fun i => by
  rw [norm_inv, h i, inv_one]
theorem unr_inv {F : Type} [Field F] [NumberField F] {v : Pl F} {ψ : AddChar (Fv F v) Circle} (h : Unram v ψ) : Unram v ψ⁻¹ :=
  ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
    let ⟨x, a, b⟩ := h.2; ⟨x, a, by rwa [AddChar.inv_apply', inv_ne_one]⟩⟩
end WeilDeligneDictionary.JacquetPiatetskiShapiroShalikaNewVector
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL WeilDeligneDictionary.JacquetPiatetskiShapiroShalikaNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf tρ tΛ emb Xs residueCardNegPow_ne_zero tρ_app)
theorem newV : Ser → FeC → Essential → Supp → Grp → NewVectorTheorem := by
  intro hS hF hE hU hG x m ρ ψ Λ P Pd c f D a fa
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := D.pos; omega⟩
  have S := D.ws
  have un := D.unr
  obtain ⟨p0, d0⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one D.le
  have unI := unr_inv un
  have tS := S.tilde_whittakerData
  have tK : ∀ {y}, IsIntegralGLFixed ρ.π y → IsIntegralGLFixed (tρ ρ.π) y := fun h κ a => by
    rw [tρ_app, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_embed, h _ (BaseChangeAndInduction.S1.invTranspose_mem_integralGL a)]
  have fe : ∀ y, IsIntegralGLFixed ρ.π y → ∀ t, Uni t → ∀ N, _ := fun y h t u N => hF x (k + 1) ρ ψ Λ P Pd c f D y t N h u
  have X1 : Xs x.v (-1) ≠ 0 := residueCardNegPow_ne_zero _
  have c0 := D.ne
  have P0 : ∀ t : Fin (k + 1) → ℂ, Uni t → ∏ i, t i ≠ 0 := fun t u => Finset.prod_ne_zero_iff.2 fun i _ => tor_uni u i
  refine ⟨?_, fun l y hy => ?_⟩
  · obtain ⟨y, yK, yE⟩ := hE x (k + 1) ρ ψ Λ P Pd c f D
    have h1 := (hU x k _ ρ.π ψ Λ y P 1 0 S un yK p0 fun N t u => by
      rw [yE N t (tor_uni u)]; simp).1
    have hA := (hS x (k + 1) _ ρ.π ψ Λ y S un yK).1
    have dual : ∀ (M : ℤ) (t : Fin (k + 1) → ℂ), Uni t → normalizedZetaCoeff (tρ ρ.π) (tΛ ρ.π Λ) Pd y M t =
        if M = ((k + 1 : ℕ) : ℤ) * (-f) then (c ^ (k + 1) * (Xs x.v (-1) ^ (((k + 1 : ℕ) : ℤ) * f))⁻¹) * (∏ i, t i) ^ (-f) else 0 := by
      intro M t u
      have e := fe y yK _ (uni_inv u) (-M - ((k + 1 : ℕ) : ℤ) * f)
      simp only [inv_inv] at e
      rw [show -M - ((k + 1 : ℕ) : ℤ) * f + ((k + 1 : ℕ) : ℤ) * f = -M by ring, neg_neg, yE _ _ (tor_uni (uni_inv u))] at e
      have e2 : normalizedZetaCoeff (tρ ρ.π) (tΛ ρ.π Λ) Pd y M t * Xs x.v (-1) ^ (-M) = _ := e
      by_cases h : M = ((k + 1 : ℕ) : ℤ) * (-f)
      · rw [if_pos h]
        rw [if_pos (by rw [h]; ring), mul_one, Finset.prod_inv_distrib, _root_.inv_zpow', h,
          show -(((k + 1 : ℕ) : ℤ) * -f) = ((k + 1 : ℕ) : ℤ) * f by ring] at e2
        rw [mul_right_comm, ← e2, h, mul_inv_cancel_right₀ (zpow_ne_zero _ X1)]
      · rw [if_neg h]
        rw [if_neg (fun z => h (by rw [mul_neg]; linarith)), mul_zero] at e2
        exact (mul_eq_zero.1 e2).resolve_right (zpow_ne_zero _ X1)
    have h2 := (hU x k _ (tρ ρ.π) ψ⁻¹ (tΛ ρ.π Λ) y Pd _ (-f) tS unI (tK yK) d0 dual).1
    refine ⟨y, ?_, (hG x k _ ρ.π ψ Λ y a S un).2 ⟨yK, h1, fun μ h => fa ▸ h2 μ h⟩⟩
    have := normalizedZetaCoeff_zero (t := 1) p0 hA h1
    rw [yE 0 1 (fun _ => one_ne_zero), if_pos rfl] at this
    rw [← this]
    exact one_ne_zero
  · obtain ⟨yK, g0, g1⟩ := (hG x k _ ρ.π ψ Λ y l S un).1 hy
    have hA := (hS x (k + 1) _ ρ.π ψ Λ y S un yK).1
    have hA' := (hS x (k + 1) _ (tρ ρ.π) ψ⁻¹ (tΛ ρ.π Λ) y tS unI (tK yK)).1
    have ng : ∀ N (t : Fin (k + 1) → ℂ), N < 0 → normalizedZetaCoeff ρ.π Λ P y N t = 0 := fun N t h =>
      normalizedZetaCoeff_eq_zero_of_lt P hA g0 (by simpa using h)
    have ps : ∀ N (t : Fin (k + 1) → ℂ), Uni t → ((k + 1 : ℕ) : ℤ) * ((l : ℤ) - a) < N → normalizedZetaCoeff ρ.π Λ P y N t = 0 := fun N t u h => by
      have e := fe y yK t u N
      rw [normalizedZetaCoeff_eq_zero_of_lt Pd hA' g1 (by rw [fa]; linarith), zero_mul, eq_comm, mul_eq_zero] at e
      exact e.resolve_left (mul_ne_zero (pow_ne_zero _ c0) (zpow_ne_zero _ (P0 t u)))
    have key : (∀ N (t : Fin (k + 1) → ℂ), Uni t → normalizedZetaCoeff ρ.π Λ P y N t = 0) → y = 0 := fun h =>
      (hU x k _ ρ.π ψ Λ y P 0 0 S un yK p0 fun N t u => by rw [h N t u]; simp).2 rfl
    refine ⟨fun hl => key fun N t u => ?_, fun hl hy0 => key fun N t u => ?_⟩
    · rcases lt_or_ge N 0 with h | h
      · exact ng N t h
      · exact ps N t u (lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) (by omega)) h)
    · rcases lt_trichotomy N 0 with h | h | h
      · exact ng N t h
      · subst h
        rw [normalizedZetaCoeff_zero p0 hA g0, hy0]
      · exact ps N t u (by rw [hl]; simpa using h)
end WeilDeligneDictionary.GenericNewVector
end
