import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.Dominance
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Kronecker
noncomputable section
namespace ArtinGaloisProofs.pipar
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGaloisProofs.TorusLaurentCharacters
open scoped Classical

theorem top_val {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {V : Type}
    [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi)
    (ν : (D.K →+* ℂ) → Fin D.N → ℤ) (hν : IsTopDualWeight D j ρi ν) :
    ∀ ι, Phi D j ι → ∀ c, ν ι c = wt (cj D ι) c - wt ι (Fin.rev c) := by
  obtain ⟨l, e, hla, hId⟩ := rho_diagonal_apply_eq_sum D j hW hE
  choose P P' x k0 k1 hPP hP'P hdom htor hx0 hx1 using fun i => exists_weight_basis_highest_lowest (l.hw i)
  choose Q Q' y m0 m1 hQQ hQ'Q hdom' htor' hy0 hy1 using fun i => exists_weight_basis_highest_lowest (l.hw' i)
  set BQ : Matrix l.δ l.δ ℂ := piMat (fun i => P i ⊗ₖ Q i) with hBQ
  set BQ' : Matrix l.δ l.δ ℂ := piMat (fun i => P' i ⊗ₖ Q' i) with hBQ'
  have hB1 : BQ * BQ' = 1 := by
    rw [hBQ, hBQ', piMat_mul]
    simp_rw [← mul_kronecker_mul, hPP, hQQ, one_kronecker_one]
    exact piMat_one
  have hB2 : BQ' * BQ = 1 := by
    rw [hBQ, hBQ', piMat_mul]
    simp_rw [← mul_kronecker_mul, hP'P, hQ'Q, one_kronecker_one]
    exact piMat_one
  let ENT : ((D.K →+* ℂ) × Fin D.N → ℂˣ) → Matrix l.δ l.δ ℂ := fun u =>
    piMat (fun i => l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) ⊗ₖ l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c)))
  let chi : ((D.K →+* ℂ) × Fin D.N → ℂˣ) → l.δ → ℂ := fun u r => ∏ i,
    ((∏ c, ((u (AutomorphicRepresentationsGL.coE i, c) : ℂˣ) : ℂ) ^ (x i (r i).1 c)) * ∏ c, ((u (cj D (AutomorphicRepresentationsGL.coE i), c) : ℂˣ) : ℂ) ^ (y i (r i).2 c))
  have hENT : ∀ u, ENT u * BQ = BQ * diagonal (chi u) := by
    intro u
    have hi : ∀ i, (l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) ⊗ₖ l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c))) * (P i ⊗ₖ Q i)
        = (P i ⊗ₖ Q i) * diagonal (fun km : Fin (l.d i) × Fin (l.d' i) =>
          (∏ c, ((u (AutomorphicRepresentationsGL.coE i, c) : ℂˣ) : ℂ) ^ (x i km.1 c)) * ∏ c, ((u (cj D (AutomorphicRepresentationsGL.coE i), c) : ℂˣ) : ℂ) ^ (y i km.2 c)) := by
      intro i
      rw [← mul_kronecker_mul, htor i _ _ (val_diagonalUnit _), htor' i _ _ (val_diagonalUnit _), mul_kronecker_mul,
        diagonal_kronecker_diagonal]
    have hd : diagonal (chi u) = piMat (fun i => diagonal (fun km : Fin (l.d i) × Fin (l.d' i) =>
          (∏ c, ((u (AutomorphicRepresentationsGL.coE i, c) : ℂˣ) : ℂ) ^ (x i km.1 c)) * ∏ c, ((u (cj D (AutomorphicRepresentationsGL.coE i), c) : ℂˣ) : ℂ) ^ (y i km.2 c))) := by
      rw [piMat_diag]
    rw [hd, hBQ, piMat_mul, piMat_mul]
    exact congrArg piMat (funext hi)
  have hrho : ∀ u v, e (ρi (TwistedDiagonalPoint D j u) v) = ENT u *ᵥ e v := by
    intro u v; funext p
    rw [hId]
    simp only [mulVec, dotProduct, ENT, piMat, of_apply, kroneckerMap_apply]
  let wv : l.δ → V := fun r => e.symm (fun q => BQ q r)
  have hwv : ∀ u r, ρi (TwistedDiagonalPoint D j u) (wv r) = chi u r • wv r := by
    intro u r
    apply e.injective
    rw [hrho, map_smul]
    simp only [wv, LinearEquiv.apply_symm_apply]
    funext q
    have := congrFun (congrFun (hENT u) q) r
    rw [mul_apply, mul_diagonal] at this
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, mul_comm]
  let lf : l.δ → Module.Dual ℂ V := fun r => (LinearMap.proj r) ∘ₗ (Matrix.mulVecLin BQ') ∘ₗ e.toLinearMap
  have hlf_ap : ∀ r v, lf r v = (BQ' *ᵥ e v) r := fun r v => rfl
  have hBE : ∀ u, BQ' * ENT u = diagonal (chi u) * BQ' := by
    intro u
    calc BQ' * ENT u = BQ' * (ENT u * BQ) * BQ' := by
          simp only [Matrix.mul_assoc, hB1, Matrix.mul_one]
      _ = diagonal (chi u) * BQ' := by
          rw [hENT, ← Matrix.mul_assoc, hB2, Matrix.one_mul]
  have hlf : ∀ u r v, lf r (ρi (TwistedDiagonalPoint D j u) v) = chi u r * lf r v := by
    intro u r v
    rw [hlf_ap, hlf_ap, hrho, mulVec_mulVec, hBE, ← mulVec_mulVec, mulVec_diagonal]
  have hlw : ∀ r r', lf r (wv r') = if r = r' then 1 else 0 := by
    intro r r'
    rw [hlf_ap]
    simp only [wv, LinearEquiv.apply_symm_apply]
    have := congrFun (congrFun hB2 r) r'
    rw [mul_apply, one_apply] at this
    rw [← this]; rfl
  have hspan : ∀ ℓ : Module.Dual ℂ V, (∀ r, ℓ (wv r) = 0) → ℓ = 0 := by
    intro ℓ h0
    ext v
    have hv : v = ∑ r, (BQ' *ᵥ e v) r • wv r := by
      apply e.injective
      rw [map_sum]
      simp only [map_smul, wv, LinearEquiv.apply_symm_apply]
      funext q
      rw [Finset.sum_apply]
      have := congrFun (mulVec_mulVec (e v) BQ BQ') q
      rw [hB1, one_mulVec] at this
      rw [← this]
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hv, map_sum]
    simp [h0]
  let νr : l.δ → (D.K →+* ℂ) → Fin D.N → ℤ := fun r ι c => ∑ i,
    if hat D j (AutomorphicRepresentationsGL.coE i) = ι then sg D j (AutomorphicRepresentationsGL.coE i) * (x i (r i).1 c - y i (r i).2 c) else 0
  have hchi : ∀ k, InCompactTorus D k → ∀ r, chi (uk D j k) r = CompactTorusCharacter D j (νr r) k := by
    intro k hk r
    rw [compactTorusCharacter_eq_prod (j := j) hk, ← prod_places (j := j) (fun i => hat D j (AutomorphicRepresentationsGL.coE i)) (fun i => phi_hat D j _)
      (fun i c => sg D j (AutomorphicRepresentationsGL.coE i) * (x i (r i).1 c - y i (r i).2 c)) (tU D k)]
    simp only [chi]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [zpow_eq_torusCoordinate_zpow_sign_mul (j := j) hk, hat_conjEmbedding, sign_conjEmbedding]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← zpow_add₀ (tU D k _ c).ne_zero]
    congr 1; ring
  let rs : l.δ := fun i => if Phi D j (AutomorphicRepresentationsGL.coE i) then (k1 i, m0 i) else (k0 i, m1 i)
  have hwr : IsDualTorusWeight D j ρi (νr rs) := ⟨lf rs, fun h0 => by
      have := hlw rs rs
      rw [h0] at this
      simp at this, fun k hk => LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ← Yu_uk_eq_inv (j := j) hk, hlf, hchi k hk, smul_eq_mul]⟩
  have hdomr : ∀ ν', IsDualTorusWeight D j ρi ν' → WeightDominates D j (νr rs) ν' := by
    intro ν' hν'
    obtain ⟨ℓ, hℓ0, hℓ⟩ := hν'
    obtain ⟨r, hr⟩ : ∃ r, ℓ (wv r) ≠ 0 := by
      by_contra hc; push Not at hc; exact hℓ0 (hspan ℓ hc)
    have heq : ∀ k, InCompactTorus D k → CompactTorusCharacter D j ν' k = CompactTorusCharacter D j (νr r) k := by
      intro k hk
      have := LinearMap.congr_fun (hℓ k hk) (wv r)
      rw [LinearMap.comp_apply, ← Yu_uk_eq_inv (j := j) hk, hwv, map_smul, hchi k hk, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at this
      exact (mul_right_cancel₀ hr this).symm
    intro ι hι
    have hν : ν' ι = νr r ι := eq_of_compactTorusCharacter_eq D j ν' (νr r) heq ι hι
    rw [hν]
    apply pos_dom (d := fun a => νr rs ι a - νr r ι a)
    have hsplit : (fun a => νr rs ι a - νr r ι a) = fun a => ∑ i, (if hat D j (AutomorphicRepresentationsGL.coE i) = ι then
        sg D j (AutomorphicRepresentationsGL.coE i) * ((x i (rs i).1 a - y i (rs i).2 a) - (x i (r i).1 a - y i (r i).2 a)) else 0) := by
      funext a
      simp only [νr, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    apply pos_sum
    intro i _
    split_ifs with hh
    · by_cases hp : Phi D j (AutomorphicRepresentationsGL.coE i)
      · have h1 := pos_of_le (fun f hf => (hdom i (r i).1 f hf).2)
        have h2 := pos_of_le (fun f hf => (hdom' i (r i).2 f hf).1)
        convert pos_add h1 h2 using 1
        funext a; simp only [sg, hp, rs, if_true, Pi.add_apply, Pi.sub_apply]; ring
      · have h1 := pos_of_le (fun f hf => (hdom i (r i).1 f hf).1)
        have h2 := pos_of_le (fun f hf => (hdom' i (r i).2 f hf).2)
        convert pos_add h1 h2 using 1
        funext a; simp only [sg, hp, rs, if_false, Pi.add_apply, Pi.sub_apply]; ring
    · exact fun f _ => by simp [UnitaryTraceFormula.WeylCharacterFormula₂.pr]
  have h1 := hν.2 _ hwr
  have h2 := hdomr ν hν.1
  intro ι hι c
  have heq : ν ι c = νr rs ι c := by
    have h0 : ν ι c - νr rs ι c = 0 := dom_anti (fun a => ν ι a - νr rs ι a) (h1 ι hι).2
      (fun c => by
        have := (h2 ι hι).2 c
        simpa only [neg_sub] using this) c
    linarith
  rw [heq]
  have hconj : ∀ φ : D.K →+* ℂ, NumberField.ComplexEmbedding.conjugate φ = cj D φ := fun φ => conj_eq φ
  have hcx : (NumberField.InfinitePlace.mk ι).IsComplex := by
    rw [NumberField.InfinitePlace.isComplex_mk_iff, NumberField.ComplexEmbedding.isReal_iff, hconj]
    intro h
    have h' : Phi D j (cj D ι) := by rw [h]; exact hι
    exact (phi_xor D j ι).1 h' hι
  let i0 : AutomorphicRepresentationsGL.CP D.K := ⟨NumberField.InfinitePlace.mk ι, hcx⟩
  have hco : AutomorphicRepresentationsGL.coE i0 = ι ∨ AutomorphicRepresentationsGL.coE i0 = cj D ι := by
    rcases NumberField.InfinitePlace.embedding_mk_eq ι with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (hconj ι))
  have huniq : ∀ i : AutomorphicRepresentationsGL.CP D.K, hat D j (AutomorphicRepresentationsGL.coE i) = ι → i = i0 := by
    intro i hi
    apply Subtype.ext
    have hm : NumberField.InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := NumberField.InfinitePlace.mk_embedding i.1
    rw [← hm]
    show _ = NumberField.InfinitePlace.mk ι
    unfold hat at hi; split_ifs at hi
    · rw [hi]
    · rw [← hi, ← hconj, NumberField.InfinitePlace.mk_conjugate_eq]
  show (∑ i, if hat D j (AutomorphicRepresentationsGL.coE i) = ι then sg D j (AutomorphicRepresentationsGL.coE i) * (x i (rs i).1 c - y i (rs i).2 c) else 0) = _
  rw [Finset.sum_eq_single i0 (fun i _ hi => if_neg (fun h => hi (huniq i h))) (by simp)]
  rcases hco with h | h
  · have hp : Phi D j (AutomorphicRepresentationsGL.coE i0) := h ▸ hι
    have hh : hat D j (AutomorphicRepresentationsGL.coE i0) = ι := by unfold hat; rw [if_pos hp, h]
    rw [if_pos hh]
    have hrs : rs i0 = (k1 i0, m0 i0) := if_pos hp
    rw [hrs]
    simp only [sg, if_pos hp]
    rw [hx1, hy0, hla, h, hconj]
    simp only [Function.comp]
    ring
  · have hp : ¬ Phi D j (AutomorphicRepresentationsGL.coE i0) := by rw [h]; exact fun h' => (phi_xor D j ι).1 h' hι
    have hh : hat D j (AutomorphicRepresentationsGL.coE i0) = ι := by unfold hat; rw [if_neg hp, h, conjEmbedding_involutive]
    rw [if_pos hh]
    have hrs : rs i0 = (k0 i0, m1 i0) := if_neg hp
    rw [hrs]
    simp only [sg, if_neg hp]
    rw [hx0, hy1, hla, h, hconj, conjEmbedding_involutive]
    simp only [Function.comp]
    ring

end ArtinGaloisProofs.pipar
