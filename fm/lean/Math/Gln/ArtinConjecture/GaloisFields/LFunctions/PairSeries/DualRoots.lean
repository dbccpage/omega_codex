import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.SmallParameter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem dual_eig {U U' : WD x n} (B : GL (Fin n) ℂ) (h : ∀ w, (U.ρ w)ᵀ * B.val * U'.ρ w = B.val) (w : x.W)
    (r : Fin n → ℂ) (c : ℂ) (hc : c ≠ 0) (hr : (U.ρ w)ᵀ *ᵥ r = c • r) :
    U'.ρ w *ᵥ (B⁻¹.val *ᵥ r) = c⁻¹ • (B⁻¹.val *ᵥ r) := by
  have e1 : (U.ρ w)ᵀ *ᵥ (B.val *ᵥ (U'.ρ w *ᵥ (B⁻¹.val *ᵥ r))) = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have e2 : (U.ρ w⁻¹)ᵀ * (U.ρ w)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  have e3 : (U.ρ w⁻¹)ᵀ *ᵥ r = c⁻¹ • r := by
    have := congrArg (fun v => c⁻¹ • ((U.ρ w⁻¹)ᵀ *ᵥ v)) hr
    simp only [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [← this, Matrix.mulVec_mulVec, e2, Matrix.one_mulVec]
  have e4 := congrArg ((U.ρ w⁻¹)ᵀ *ᵥ ·) e1
  simp only [Matrix.mulVec_mulVec _ (U.ρ w⁻¹)ᵀ (U.ρ w)ᵀ, e2, e3, Matrix.one_mulVec] at e4
  have e5 := congrArg (B⁻¹.val *ᵥ ·) e4
  simpa [Matrix.mulVec_mulVec, Matrix.mulVec_smul] using e5

theorem star_coef {t : ℝ} {k : ℕ} {Φ : x.W} (hΦ : deg Φ = -1) {c : ℂ} (hc : ‖c‖ = 1) :
    star (nrm (t : ℂ) Φ * (coef x k k Φ * c)) = (nrm (-t : ℂ) Φ * (coef x k 0 Φ * c))⁻¹ := by
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := q_one_lt x; omega)
  have hstar : ∀ r : ℝ, star ((x.q : ℂ) ^ (r : ℂ)) = (x.q : ℂ) ^ (r : ℂ) := fun r => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    exact Complex.conj_ofReal _
  have e1 : nrm (t : ℂ) Φ * coef x k k Φ = (x.q : ℂ) ^ (((-t - k / 2 : ℝ)) : ℂ) := by
    rw [coef, nrm_frob _ hΦ, nrm_frob _ hΦ, nrm_frob _ hΦ, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0,
      ← Complex.cpow_add _ _ hq0]
    push_cast
    ring_nf
  have e2 : nrm (-t : ℂ) Φ * coef x k 0 Φ = (x.q : ℂ) ^ (-(((-t - k / 2 : ℝ)) : ℂ)) := by
    rw [coef, nrm_frob _ hΦ, pow_zero, one_mul, nrm_frob _ hΦ, ← Complex.cpow_add _ _ hq0]
    push_cast
    ring_nf
  rw [← mul_assoc, ← mul_assoc, e1, e2, star_mul', hstar, mul_inv, Complex.cpow_neg, inv_inv,
    Complex.inv_eq_conj hc]
  rfl

theorem conj_frobeniusRoots_le_dual {U U' : WD x n} (hU : ArtinGalois.Par.SmallF U) (hd : U.IsDual U') {Φ : x.W} (hΦ : deg Φ = -1) :
    (rt U Φ).map (starRingEnd ℂ) ≤ rt U' Φ := by
  obtain ⟨k, d, V, t, hV, hp, hm⟩ := hU
  obtain ⟨ψ, hψN, hψ⟩ := sum_tw hp
  obtain ⟨ψ', hψN', hψ'⟩ := sum_tw hm
  let Ur : Fin k → Prop := fun i => ∃ (r : ℕ) (c : ℂ) (b : Module.Basis (Fin (r + 1)) ℂ (Fin (d i) → ℂ)), ‖c‖ = 1 ∧
      (∀ l : Fin (r + 1), (V i).ρ Φ *ᵥ b l = (coef x r l Φ * c) • b l ∧ ∀ w, deg w = 0 → (V i).ρ w *ᵥ b l = b l) ∧
      (∀ l : Fin r, (V i).N *ᵥ b l.castSucc = b l.succ) ∧ (V i).N *ᵥ b (Fin.last r) = 0
  choose r c b hc hb hN hlast using fun i : {i // Ur i} => i.2
  let C : {i // Ur i} → ℂ := fun i => nrm (t i.1 : ℂ) Φ * (coef x (r i) (r i) Φ * c i)
  let v : {i // Ur i} → Fin n → ℂ := fun i => ψ (Pi.single i.1 (b i (Fin.last (r i))))
  have hbot : ∀ {i : Fin k}, ¬ Ur i → ∀ a, (∀ w, deg w = 0 → (V i).ρ w *ᵥ a = a) → a = 0 := fun {i} h =>
    (ess_cases (hV i).1 hΦ).resolve_right h
  have hspan : U.inertiaInvariantsKerMonodromy ≤ Submodule.span ℂ (Set.range v) := fun a ha => by
    obtain ⟨y, rfl⟩ := ψ.surjective a
    obtain ⟨h1, h2⟩ := (mem_inertiaInvariantKernel_iff U _).1 ha
    have g1 : ∀ i w, deg w = 0 → (V i).ρ w *ᵥ y i = y i := fun i w hw => by
      have := congr_fun (ψ.injective ((hψ w y).symm.trans (h1 w hw))) i
      simpa [nrm_zero _ hw] using this
    have g2 : ∀ i, (V i).N *ᵥ y i = 0 := fun i =>
      congr_fun (ψ.injective (((hψN y).symm.trans h2).trans (map_zero ψ).symm)) i
    rw [← Finset.univ_sum_single y, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : Ur i
    · let I : {i // Ur i} := ⟨i, hi⟩
      have e := (b I).sum_repr (y i)
      have hz : ∀ l : Fin (r I), (b I).repr (y i) l.castSucc = 0 := fun l => by
        have h3 := g2 i
        have hN' : ∀ l, (V i).N *ᵥ b I (Fin.castSucc l) = b I l.succ := hN I
        have hl' : (V i).N *ᵥ b I (Fin.last (r I)) = 0 := hlast I
        rw [← e, Matrix.mulVec_sum, Fin.sum_univ_castSucc] at h3
        simp only [Matrix.mulVec_smul, hN', hl', smul_zero, add_zero] at h3
        exact Fintype.linearIndependent_iff.1 ((b I).linearIndependent.comp _ (Fin.succ_injective _))
          (fun l => (b I).repr (y i) l.castSucc) h3 l
      rw [← e, Fin.sum_univ_castSucc]
      simp only [hz, zero_smul, Finset.sum_const_zero, zero_add, Pi.single_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
    · rw [hbot hi _ (g1 i)]
      simp
  have hsm : ∀ (i : Fin k) w (a : Fin (d i) → ℂ) z, nrm (t i : ℂ) w • ((V i).ρ w *ᵥ a) = z • a →
      U.ρ w *ᵥ ψ (Pi.single i a) = z • ψ (Pi.single i a) := fun i w a z e => by
    rw [hψ, ← map_smul]
    congr 1
    funext o
    by_cases ho : o = i
    · subst ho; simpa using e
    · simp [ho]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e := congr_fun (ψ.injective (((map_sum ψ (fun i => g i • Pi.single i.1 (b i (Fin.last (r i)))) _).trans
      (by simpa [v] using hg)).trans (map_zero ψ).symm)) i.1
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun o _ ho => by
      simp [Pi.single_eq_of_ne (fun h => ho (Subtype.ext h).symm)]) (by simp)] at e
    simpa using (smul_eq_zero.1 (by simpa using e : g i • b i (Fin.last (r i)) = 0)).resolve_right ((b i).ne_zero _)
  have hle := map_le_frobeniusRoots U Φ v C hli (fun i => (mem_inertiaInvariantKernel_iff U _).2 ⟨fun w hw => ?_, ?_⟩) (fun i => ?_)
  rotate_left
  · simpa using hsm i.1 w _ 1 (by rw [nrm_zero _ hw, (hb i _).2 w hw])
  · rw [hψN, ← map_zero ψ]
    congr 1
    funext o
    by_cases ho : o = i.1
    · subst ho; simp [hlast i]
    · simp [ho]
  · exact hsm i.1 Φ _ _ (by rw [(hb i _).1, smul_smul, Fin.val_last])
  have hcard : (rt U Φ).card ≤ Fintype.card {i // Ur i} := by
    obtain ⟨e, bb, ν, -, hrt, -, -⟩ := eig_basis U Φ
    rw [hrt, Multiset.card_map]
    show Fintype.card (Fin e) ≤ _
    rw [← Module.finrank_eq_card_basis bb, ← finrank_span_eq_card hli]
    exact Submodule.finrank_mono hspan
  have heq : Finset.univ.val.map C = rt U Φ := Multiset.eq_of_le_of_card_le hle (by simpa using hcard)
  rw [← heq, Multiset.map_map]
  obtain ⟨B, hBN, hBρ⟩ := hd
  let f : ∀ i : {i // Ur i}, (Fin n → ℂ) →ₗ[ℂ] ℂ := fun i =>
    ((b i).coord 0).comp ((LinearMap.proj i.1).comp ψ'.symm.toLinearMap)
  let R : {i // Ur i} → Fin n → ℂ := fun i l => f i (Pi.single l 1)
  have hR : ∀ i (A : Matrix (Fin n) (Fin n) ℂ) z, (∀ a, f i (A *ᵥ a) = z * f i a) → Aᵀ *ᵥ R i = z • R i :=
    fun i A z e => by
    funext l
    rw [Pi.smul_apply, smul_eq_mul]
    rw [← e]
    conv_rhs => rw [pi_eq_sum_univ' (A *ᵥ Pi.single l 1), map_sum]
    simp [R, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  have hfy : ∀ i y, f i (ψ' y) = (b i).coord 0 (y i.1) := fun i y => by simp [f]
  have hcoord : ∀ (i : {i // Ur i}) w z, (∀ l : Fin (r i + 1),
      (b i).coord 0 (nrm (-(t i.1) : ℂ) w • ((V i.1).ρ w *ᵥ b i l)) = z * (b i).coord 0 (b i l)) →
      ∀ a, f i (U.ρ w *ᵥ a) = z * f i a := fun i w z e a => by
    obtain ⟨y, rfl⟩ := ψ'.surjective a
    rw [hψ', hfy, hfy]
    exact LinearMap.congr_fun ((b i).ext (f₁ := ((b i).coord 0).comp
      (nrm (-(t i.1) : ℂ) w • ((V i.1).ρ w).mulVecLin)) (f₂ := z • (b i).coord 0) fun l => e l) (y i.1)
  have hfN : ∀ i a, f i (U.N *ᵥ a) = (0 : ℂ) * f i a := fun i a => by
    obtain ⟨y, rfl⟩ := ψ'.surjective a
    rw [hψN', hfy, zero_mul]
    refine LinearMap.congr_fun ((b i).ext (f₁ := ((b i).coord 0).comp ((V i.1).N).mulVecLin) (f₂ := 0) fun l => ?_) (y i.1)
    induction l using Fin.lastCases with
    | last => simp [hlast i]
    | cast l => simp [hN i, Fin.succ_ne_zero, (Fin.succ_ne_zero l).symm]
  refine map_le_frobeniusRoots U' Φ (fun i => B⁻¹.val *ᵥ R i) _ ?_ (fun i => (mem_inertiaInvariantKernel_iff U' _).2 ⟨fun w hw => ?_, ?_⟩) (fun i => ?_)
  · have hRli : LinearIndependent ℂ R := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have e : ∀ a : Fin n → ℂ, ∑ o, g o * f o a = 0 := fun a => by
        rw [pi_eq_sum_univ' a]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have := congr_fun hg l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, R] at this
        simp only [mul_left_comm _ (a l), ← Finset.mul_sum, this, mul_zero]
      have := e (ψ' (Pi.single i.1 (b i 0)))
      rw [Finset.sum_eq_single i (fun o _ ho => by
        rw [hfy, Pi.single_eq_of_ne (fun h => ho (Subtype.ext h))]; simp) (by simp), hfy] at this
      simpa using this
    exact hRli.map' (B⁻¹.val).mulVecLin (LinearMap.ker_eq_bot.2 fun a a' h => by
      simpa [Matrix.mulVec_mulVec] using congrArg (B.val *ᵥ ·) h)
  · simpa using dual_eig B hBρ w (R i) 1 one_ne_zero (hR i _ 1 (hcoord i w 1 fun l => by
      simp [nrm_zero _ hw, (hb i l).2 w hw]))
  · have e1 : U'.N = -(B⁻¹.val * (U.Nᵀ * B.val)) := by
      rw [hBN, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [e1, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hR i U.N 0 (hfN i)]
    simp
  · have hA := hR i (U.ρ Φ) (nrm (-(t i.1) : ℂ) Φ * (coef x (r i) 0 Φ * c i)) (hcoord i Φ _ fun l => by
      rw [(hb i l).1]
      by_cases hl : l = 0
      · subst hl; simp
      · simp [Finsupp.single_apply, hl])
    have hne : nrm (-(t i.1) : ℂ) Φ * (coef x (r i) 0 Φ * c i) ≠ 0 :=
      mul_ne_zero (nrm_ne _ _) (mul_ne_zero (Uν_ne _ _ _) (norm_ne_zero_iff.1 (by rw [hc i]; exact one_ne_zero)))
    rw [dual_eig B hBρ Φ (R i) _ hne hA, ← star_coef hΦ (hc i)]
    rfl

end ArtinGaloisProofs.a12_l1d
