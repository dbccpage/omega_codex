import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.LabellingExistence
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem int_of_norm (x : K) (h : ∀ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) x‖ ≤ 1) : IsIntegral ℤ x := by
  have hv : ∀ w : RamanujanSelberg.Pl K, w.valuation K x ≤ 1 := by
    intro w
    have h1 := (SymplecticTransfer.mem_int_iff _).2 (h w)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact h1
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) (K := K) (x := x) hv
  exact RingOfIntegers.isIntegral_coe y

theorem lat_denom (a : FiniteAdelicGeneralLinear₂ K N) : ∃ n : ℕ, n ≠ 0 ∧ ∀ v : Fin N → K, Setup.InLat a v →
    ∀ i, IsIntegral ℤ ((n : K) * v i) := by
  choose n hn0 hn using fun p : Fin N × Fin N => ArtinGaloisProofs.z4trunc.denom1 (a.val p.1 p.2)
  refine ⟨∏ p, n p, Finset.prod_ne_zero_iff.2 fun p _ => hn0 p, fun v hv i => int_of_norm _ fun w => ?_⟩
  have e : (fun j => algebraMap K (w.adicCompletion K) (v j)) =
      (cpt w a).val *ᵥ (((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j)) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have e2 : algebraMap K (w.adicCompletion K) (((∏ p, n p : ℕ) : K) * v i) =
      (((((∏ p, n p : ℕ) : w.adicCompletion K)) • (cpt w a).val) *ᵥ
        (((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j))) i := by
    rw [Matrix.smul_mulVec, ← e]; simp
  rw [e2]
  refine ArtinGaloisProofs.z4trunc.mulVec_int (fun i j => ?_) (hv w) i
  show ‖((∏ p, n p : ℕ) : w.adicCompletion K) * (a.val i j) w‖ ≤ 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j)), Nat.cast_mul, mul_comm ((n (i, j) : ℕ) : w.adicCompletion K),
    mul_assoc, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hn (i, j) w)
  simpa using ArtinGaloisProofs.z4trunc.norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K)
    (x := ((∏ p ∈ Finset.univ.erase (i, j), n p : ℕ) : ℤ)))

theorem posDef_lb {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin N → ℂ, ε * ‖y‖ ^ 2 ≤ (star y ⬝ᵥ (A *ᵥ y)).re := by
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · refine ⟨1, one_pos, fun y => ?_⟩
    have : y = 0 := Subsingleton.elim _ _
    subst this; simp
  set f : (Fin N → ℂ) → ℝ := fun y => (star y ⬝ᵥ (A *ᵥ y)).re with hf
  have hcont : Continuous f := by
    simp only [hf, dotProduct, mulVec]; fun_prop
  have hS : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin N → ℂ) 1).Nonempty := ⟨fun _ => 1, by simp [pi_norm_const]⟩
  obtain ⟨y0, hy0, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hyp525 : y0 ≠ 0 := by rintro rfl; simp at hy0
  have exists_pow_mul_mem₂ : ∀ (t : ℝ) (u : Fin N → ℂ), f ((t : ℂ) • u) = t ^ 2 * f u := by
    intro t u
    simp only [hf, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  refine ⟨f y0, hA.re_dotProduct_pos hyp525, fun y => ?_⟩
  by_cases hy : y = 0
  · subst hy; simp [hf]
  have ht : 0 < ‖y‖ := norm_pos_iff.2 hy
  set u : Fin N → ℂ := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hu_def
  have hu : u ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ ht.ne']
  have hyu : y = ((‖y‖ : ℝ) : ℂ) • u := by
    rw [hu_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
  have hm : f y0 ≤ f u := hmin hu
  have e : f y = ‖y‖ ^ 2 * f u := by
    conv_lhs => rw [hyu]
    exact exists_pow_mul_mem₂ _ _
  show f y0 * ‖y‖ ^ 2 ≤ f y
  rw [e]; nlinarith [sq_nonneg ‖y‖]

theorem emb_bound (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin N → K) (φ : K →+* ℂ) (i : Fin N), ‖φ (v i)‖ ^ 2 ≤ C * X.columnLength x v := by
  have hpos : ∀ σ : X.Φ, ((hm (x σ))⁻¹).PosDef := fun σ => ((show ∀ σ, (hm (x σ)).PosDef from hx) σ).inv
  choose ε hε hlb using fun σ => posDef_lb (hpos σ)
  refine ⟨∑ σ, (ε σ)⁻¹, Finset.sum_nonneg fun σ _ => (inv_pos.2 (hε σ)).le, fun v φ i => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : X.Φ, ‖φ (v i)‖ = ‖σ.1 (v i)‖ := by
    by_cases h : φ ∈ X.Φ
    · exact ⟨⟨φ, h⟩, rfl⟩
    · have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp φ) = φ := by ext x; simp
      have h2 : (starRingEnd ℂ).comp φ ∈ X.Φ := (X.typ _).mpr (by rw [hcc]; exact h)
      exact ⟨⟨_, h2⟩, by simp⟩
  have hnn : ∀ τ : X.Φ, 0 ≤ (star (fun i => τ.1 (v i)) ⬝ᵥ ((hm (x τ))⁻¹ *ᵥ fun i => τ.1 (v i))).re :=
    fun τ => le_trans (by have := hε τ; positivity) (hlb τ _)
  have hV : X.columnLength x v = ∑ τ : X.Φ, (star (fun i => τ.1 (v i)) ⬝ᵥ ((hm (x τ))⁻¹ *ᵥ fun i => τ.1 (v i))).re := rfl
  have h1 : ‖σ.1 (v i)‖ ≤ ‖fun i => σ.1 (v i)‖ := norm_le_pi_norm (fun i => σ.1 (v i)) i
  have h2 : (star (fun i => σ.1 (v i)) ⬝ᵥ ((hm (x σ))⁻¹ *ᵥ fun i => σ.1 (v i))).re ≤ X.columnLength x v := by
    rw [hV]; exact Finset.single_le_sum (fun τ _ => hnn τ) (Finset.mem_univ σ)
  have h3 : (ε σ)⁻¹ ≤ ∑ τ, (ε τ)⁻¹ := Finset.single_le_sum (fun τ _ => (inv_pos.2 (hε τ)).le) (Finset.mem_univ σ)
  have h0 : 0 ≤ X.columnLength x v := by rw [hV]; exact Finset.sum_nonneg fun τ _ => hnn τ
  have hεσ := hε σ
  rw [hσ]
  calc ‖σ.1 (v i)‖ ^ 2 ≤ ‖fun i => σ.1 (v i)‖ ^ 2 := by gcongr
    _ = (ε σ)⁻¹ * (ε σ * ‖fun i => σ.1 (v i)‖ ^ 2) := by field_simp
    _ ≤ (ε σ)⁻¹ * X.columnLength x v := by gcongr; exact (hlb σ _).trans h2
    _ ≤ (∑ τ, (ε τ)⁻¹) * X.columnLength x v := by gcongr

theorem short_finite (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (B : ℝ) :
    {v : Fin N → K | Setup.InLat a v ∧ X.columnLength x v ≤ B}.Finite := by
  obtain ⟨n, hn0, hn⟩ := lat_denom (N := N) a
  obtain ⟨C, hC0, hC⟩ := emb_bound X hx
  have hF : {y : K | IsIntegral ℤ y ∧ ∀ φ : K →+* ℂ, ‖φ y‖ ≤ n * (C * B + 1)}.Finite :=
    NumberField.Embeddings.finite_of_norm_le K ℂ _
  have hP := Set.Finite.pi (t := fun _ : Fin N => {y : K | IsIntegral ℤ y ∧ ∀ φ : K →+* ℂ, ‖φ y‖ ≤ n * (C * B + 1)})
    (fun _ => hF)
  have hinj : Function.Injective fun v : Fin N → K => fun i => (n : K) * v i := by
    intro v w h; funext i; exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn0) (congrFun h i)
  refine (hP.preimage hinj.injOn).subset ?_
  rintro v ⟨hv, hB⟩
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  intro i
  refine ⟨hn v hv i, fun φ => ?_⟩
  have h1 := hC v φ i
  have h2 : ‖φ (v i)‖ ≤ C * B + 1 := by
    have h3 : C * X.columnLength x v ≤ C * B := mul_le_mul_of_nonneg_left hB hC0
    nlinarith [sq_nonneg (‖φ (v i)‖ - 1)]
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  gcongr

theorem stab (X : Setup K N) (hstd : X.Std) {g : GL (Fin N) K} {z : X.Z} (hz : z.1 ∈ X.cone)
    (hfix : X.vertexAction₂ g z = z) : g = 1 := by
  set a : FiniteAdelicGeneralLinear₂ K N := z.2.out with ha
  have hz2 : ((a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = z.2 := QuotientGroup.out_eq' z.2
  have hpow : ∀ k : ℕ, X.vertexAction₂ (g ^ k) z = z := by
    intro k
    induction k with
    | zero => exact ArtinGaloisProofs.z6quo.T_one X z
    | succ k ih =>
      show ArtinGaloisProofs.z6quo.T X (g ^ (k + 1)) z = z
      rw [pow_succ, ArtinGaloisProofs.z6quo.T_mul]
      show X.vertexAction₂ (g ^ k) (X.vertexAction₂ g z) = z
      rw [hfix, ih]
  have hlat : ∀ h : GL (Fin N) K, X.vertexAction₂ h z = z → ∀ v, Setup.InLat a v → Setup.InLat a (h.val *ᵥ v) := by
    intro h hh v hv
    have h1 := ArtinGaloisProofs.z4trunc.inLat_smul (X := X) hstd h hv
    rw [hz2] at h1
    have h2 : iK K N h • z.2 = z.2 := congrArg Prod.snd hh
    rw [h2] at h1; exact h1
  have hlen : ∀ h : GL (Fin N) K, X.vertexAction₂ h z = z → ∀ v, X.columnLength z.1 (h.val *ᵥ v) = X.columnLength z.1 v := by
    intro h hh v
    have h1 : X.act h z.1 = z.1 := congrArg Prod.fst hh
    conv_lhs => rw [← h1]
    exact ArtinGaloisProofs.z4trunc.vector_length_act_mulVec X h z.1 v
  obtain ⟨n0, hn00, hn0⟩ := ArtinGaloisProofs.z4trunc.denom a
  let e : Fin N → Fin N → K := fun j => (n0 : K) • (Pi.single j (1 : K) : Fin N → K)
  have he : ∀ j, Setup.InLat a (e j) := by
    intro j
    have := hn0 (Pi.single j (1 : K)) (fun i => by
      rcases eq_or_ne i j with rfl | h
      · simpa using isIntegral_one
      · simpa [Pi.single_apply, h] using isIntegral_zero)
    exact this
  let S : Fin N → Set (Fin N → K) := fun j => {v | Setup.InLat a v ∧ X.columnLength z.1 v ≤ X.columnLength z.1 (e j)}
  have hS : ∀ j, (S j).Finite := fun j => short_finite X hz a _
  have : ∀ j, Finite (S j) := fun j => (hS j).to_subtype
  let F : ℕ → ∀ j, S j := fun k j => ⟨(g ^ k).val *ᵥ e j, hlat _ (hpow k) _ (he j), (hlen _ (hpow k) _).le⟩
  obtain ⟨k1, k2, hne, hk⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hcol : (g ^ k1).val = (g ^ k2).val := by
    ext i j
    have h1 := congrFun (congrArg Subtype.val (congrFun hk j)) i
    simp only [F, e, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn00) h1
  have hgk : g ^ k1 = g ^ k2 := Units.ext hcol
  have hfo : IsOfFinOrder g := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine isOfFinOrder_iff_pow_eq_one.2 ⟨k2 - k1, by omega, ?_⟩
      have h2 : g ^ k2 = g ^ k1 * g ^ (k2 - k1) := by rw [← pow_add]; congr 1; omega
      rw [hgk] at h2
      exact mul_eq_left.1 h2.symm
    · refine isOfFinOrder_iff_pow_eq_one.2 ⟨k1 - k2, by omega, ?_⟩
      have h2 : g ^ k1 = g ^ k2 * g ^ (k1 - k2) := by rw [← pow_add]; congr 1; omega
      rw [← hgk] at h2
      exact mul_eq_left.1 h2.symm
  have hU : a⁻¹ * iK K N g * a ∈ X.U := by
    have h2 : iK K N g • z.2 = z.2 := congrArg Prod.snd hfix
    rw [← hz2] at h2
    have h3 : iK K N g • ((a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = ((iK K N g * a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := rfl
    rw [h3] at h2
    have h4 := QuotientGroup.eq.1 h2.symm
    rwa [mul_assoc]
  exact X.neat g a hU hfo

end ArtinGaloisProofs.LabellingExistence
