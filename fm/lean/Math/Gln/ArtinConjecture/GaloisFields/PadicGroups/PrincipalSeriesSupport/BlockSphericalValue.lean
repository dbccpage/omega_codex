import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.EmbeddedConstituent
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.BlockEigenvalue
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n i m m' : ℕ}

theorem modulus_minusculeCoweight (m j : ℕ) (hj : j ≤ m) :
    δnh x.v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j)) = qv x.v ^ ((j : ℝ) * ((m : ℝ) - j) / 2) := by
  induction j with
  | zero => simp [δnh, LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, show ∀ r : Fin m, ¬ m ≤ r.val from fun r => by omega]
  | succ j ih =>
    have e : UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (j + 1) = insert ⟨m - (j + 1), by omega⟩ (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j) := by
      ext r; simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Fin.ext_iff]; omega
    have hn : (⟨m - (j + 1), by omega⟩ : Fin m) ∉ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j := by simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]; omega
    have hi : LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (j + 1)) =
        Pi.single (⟨m - (j + 1), by omega⟩ : Fin m) 1 + LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j) := by
      rw [e]; funext r
      by_cases hr : r = ⟨m - (j + 1), by omega⟩
      · subst hr; simp [LocalHarmonicAnalysis.Sph.ind, hn]
      · simp [LocalHarmonicAnalysis.Sph.ind, hr]
    rw [hi, LocalHarmonicAnalysis.Sph.δnh_add, LocalHarmonicAnalysis.Sph.δnh_single, ih (by omega), ← Real.rpow_add (residueCard_pos₃ x.v)]
    rw [Nat.cast_sub hj]; push_cast; ring_nf

theorem exists_E (hi : i ≤ n) (s : Equiv.Perm (Fin n)) : ∃ E : Fin i ⊕ Fin (n - i) ≃ Fin n,
    (∀ p, ((E p).val < i ↔ p.isLeft)) ∧ (∀ p q : Fin i, p < q → s (E (.inl p)) < s (E (.inl q))) ∧
      ∀ p q : Fin (n - i), p < q → s (E (.inr p)) < s (E (.inr q)) := by
  let Q : Finset (Fin n) := (Finset.univ.filter fun a : Fin n => a.val < i).map s.toEmbedding
  have hQ : Q.card = i := by simp [Q, Fin.card_filter_val_lt, hi]
  have hR : Qᶜ.card = n - i := by rw [Finset.card_compl, hQ, Fintype.card_fin]
  have mQ : ∀ k, k ∈ Q ↔ (s.symm k).val < i := fun k => by simp [Q, Equiv.eq_symm_apply]
  let E1 : Fin i ⊕ Fin (n - i) ≃ Fin n :=
    (((Q.orderIsoOfFin hQ).toEquiv.sumCongr (Qᶜ.orderIsoOfFin hR).toEquiv).trans
      (((Equiv.subtypeEquivRight fun k => (Iff.rfl : k ∈ Q ↔ k ∈ Q)).sumCongr
        (Equiv.subtypeEquivRight fun k => Finset.mem_compl)).trans (Equiv.sumCompl (· ∈ Q))))
  refine ⟨E1.trans s.symm, fun p => ?_, fun p q h => ?_, fun p q h => ?_⟩
  · rcases p with p | p
    · simp [E1, ← mQ]
    · simpa [E1, ← mQ] using Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ hR p)
  · simpa [E1] using h
  · simpa [E1] using h

theorem kap_eq (s : Equiv.Perm (Fin n)) (hi : i ≤ n) (E : Fin m ⊕ Fin m' ≃ Fin n)
    (hE : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i))
    (hs : ∀ p q : Fin m, p < q → s (E (.inl p)) < s (E (.inl q))) (r : Fin m) :
    kap s i (E (.inl r)) = ((s (E (.inl r))).val : ℤ) - r.val - if (E (.inl r)).val < i then 0 else (i : ℤ) := by
  set a := E (.inl r)
  have own : (Finset.univ.filter fun b : Fin n => (b.val < i ↔ a.val < i) ∧ s b < s a).card = r.val := by
    rw [← Fin.card_Iio r]
    refine (Finset.card_bij (fun q _ => E (.inl q)) (fun q hq => ?_) (fun p _ q _ e => Sum.inl.inj (E.injective e))
      fun b hb => ?_).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hE (.inl q) (.inl r)).1 rfl, hs _ _ (Finset.mem_Iio.1 hq)⟩
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨q, rfl⟩ := E.surjective b
      rcases q with q | q
      · refine ⟨q, Finset.mem_Iio.2 ?_, rfl⟩
        rcases lt_trichotomy q r with h | h | h
        · exact h
        · exact absurd h2 (by simp [h, a])
        · exact absurd (hs _ _ h) h2.not_gt
      · exact absurd ((hE (.inr q) (.inl r)).2 h1) (by simp)
  have tot : (Finset.univ.filter fun b : Fin n => s b < s a).card = (s a).val := by
    rw [← Fin.card_Iio (s a), ← Finset.card_map s.toEmbedding]
    congr 1; ext k; simp
  have spl := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun b : Fin n => s b < s a)
    (fun b => (b.val < i ↔ a.val < i))
  simp only [Finset.filter_filter, and_comm (a := s _ < s a)] at spl
  rw [own, tot] at spl
  rw [kap]
  by_cases ha : a.val < i
  · simp only [ha, iff_true] at spl ⊢
    simp only [if_true]; omega
  · simp only [ha, iff_false, not_not] at spl ⊢
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun b : Fin n => b.val < i)
      (fun b => s b < s a)
    simp only [Finset.filter_filter, Fin.card_filter_val_lt, Nat.min_eq_right hi, not_lt] at h3
    have h4 : (Finset.univ.filter fun b : Fin n => b.val < i ∧ s a ≤ s b) =
        Finset.univ.filter fun b : Fin n => b.val < i ∧ s a < s b := Finset.filter_congr fun b _ =>
      and_congr_right fun hb => ⟨fun h => lt_of_le_of_ne h fun e => ha (s.injective e ▸ hb), le_of_lt⟩
    rw [h4] at h3
    simp only [if_false]; omega

theorem block_val (σ : LocalCorrespondence.Irr x n) {χ : x.K →*₀ ℂ} {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) (hχϖ : χ ϖ = 1)
    {C : Fin n → (x.Kˣ →* ℂˣ)} (hi : i ≤ n) (s : Equiv.Perm (Fin n)) {S : Submodule ℂ σ.V} {Λ : σ.V →ₗ[ℂ] ℂ}
    (st : ∀ g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, ∀ a ∈ S, σ.π g a ∈ S) (kc : JacquetKernel σ i ≤ S ⊓ LinearMap.ker Λ)
    (inv : ∀ u ∈ (glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) ⊓ (glD x.v (Fin n)).L (ArtinGaloisProofs.JacquetAdmissibility.wt n i),
      ∀ a ∈ S, Λ (σ.π u a) = Λ a)
    (un : ∀ k (u : x.Kˣ), ‖(u : x.K)‖ = 1 → (C (s k) u : ℂ) = if k.val < i then 1 else χ u)
    (dl : ∀ a ∈ S, (Submodule.Quotient.mk a : Jac σ i) ∈ JacquetModuleEigenspace σ i χ →
      ∀ (d : Fin n → x.Kˣ) (z : Fin n → ℤ), (∀ k, ‖(d k : x.K)‖ = qv x.v ^ (-z k)) →
        Λ (σ.π (diagonalGL₂ d) a) = ((qv x.v ^ (-(∑ k, z k * kap s i k)) : ℝ) : ℂ) * (∏ k, diagonalModulusWeight C s k (d k)) * Λ a)
    (E : Fin m ⊕ Fin m' ≃ Fin n) (hE : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i))
    (hs : ∀ p q : Fin m, p < q → s (E (.inl p)) < s (E (.inl q)))
    (δ : ℕ) (hδ : ∀ r, (if (E (.inl r)).val < i then 0 else i) = δ)
    (T : Finset (Fin n)) (hT : ∀ b : Fin m', E (.inr b) ∉ T) (hTm : T.card ≤ m)
    {l : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i} (hl : l.1 = diagonalGL₂ fun k => if k ∈ T then ϖ else 1)
    {a : σ.V} (ha : a ∈ S) (hy : (Submodule.Quotient.mk a : Jac σ i) ∈ JacquetModuleEigenspace σ i χ) :
    ((JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2) (ArtinGaloisProofs.JacquetOperatorsCommute.JacquetHeckeOperator σ χ l (Submodule.Quotient.mk a)) =
      (qv x.v : ℂ) ^ (((T.card : ℂ) * ((m : ℂ) - T.card)) / 2 - (T.card : ℂ) * (((n : ℂ) - m) / 2 - δ)) *
        (Finset.univ.val.map fun r => (C (s (E (.inl r))) ϖ : ℂ)).esymm T.card * Λ a := by
  have q0 : (qv x.v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ x.v).ne'
  have lq : Complex.log (qv x.v : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ x.v).le, Complex.ofReal_ne_zero]
    exact (Real.log_pos (one_lt_residueCard₇ x.v)).ne'
  let c : Fin m → ℂ := fun r => (C (s (E (.inl r))) ϖ : ℂ)
  let zz : Fin m → ℂ := fun r => -(Complex.log (c r) / Complex.log (qv x.v : ℂ)) + ((n : ℂ) - m) / 2 - δ
  have hzz : ∀ r, (qv x.v : ℂ) ^ (-zz r) = c r * (qv x.v : ℂ) ^ (-(((n : ℂ) - m) / 2 - δ)) := fun r => by
    rw [show -zz r = Complex.log (c r) / Complex.log (qv x.v : ℂ) + -(((n : ℂ) - m) / 2 - δ) by simp only [zz]; ring,
      Complex.cpow_add _ _ q0]
    congr 1
    rw [Complex.cpow_def_of_ne_zero q0, mul_div_cancel₀ _ lq, Complex.exp_log (Units.ne_zero _)]
  rw [block_ev σ s st kc inv E hE hs zz ha hy (fun d => ?_) hw T hT hl, UnitarySimilitudeShimura.HeckePolynomialTransfer.ev, modulus_minusculeCoweight _ _ hTm]
  · rw [Finset.esymm_map_val, Complex.ofReal_cpow (residueCard_pos₃ x.v).le, Finset.mul_sum, Finset.mul_sum]
    refine congrArg (· * Λ a) (Finset.sum_congr rfl fun S hS => ?_)
    rw [Finset.prod_congr rfl fun r _ => hzz r, Finset.prod_mul_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.1 hS).2, ← Complex.cpow_nat_mul, sub_eq_add_neg _ ((T.card : ℂ) * _),
      Complex.cpow_add _ _ q0]
    push_cast; simp only [c]; ring_nf
  · have hz : ∀ r, ∃ z : ℤ, ‖(d r : x.K)‖ = qv x.v ^ (-z) := fun r => by
      obtain ⟨z, hz⟩ := exists_norm_zpow (d r).ne_zero
      exact ⟨-z, by rw [neg_neg, hz]⟩
    choose z hz using hz
    have hϖ : ‖(ϖ : x.K)‖ = (qv x.v)⁻¹ := (norm_of_val x.v hw).trans (_root_.zpow_neg_one _)
    set X : Fin n → x.Kˣ := fun k => Sum.elim d 1 (E.symm k)
    have hd2 : secondBlockDet i (diagonalGL₂ X) = ∏ b : {b : Fin n // i ≤ b.val}, (X b.1 : x.K) := by
      rw [secondBlockDet, diagonalGL₂, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]; rfl
    rw [dl a ha hy X (fun k => Sum.elim z 0 (E.symm k)) (fun k => by
      simp only [X]; rcases E.symm k with r | r <;> simp [hz])]
    rw [hd2, map_prod, ← Finset.prod_subtype (Finset.univ.filter fun b : Fin n => i ≤ b.val) (fun b => by simp)
        (fun b => χ (X b : x.K)), Finset.prod_filter, ← Finset.prod_inv_distrib]
    rw [show (qv x.v ^ (-∑ k, (fun k => Sum.elim z 0 (E.symm k)) k * kap s i k) : ℝ) =
      ∏ k, qv x.v ^ (-(Sum.elim z 0 (E.symm k) * kap s i k)) from by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert b s' hb ih =>
          rw [Finset.sum_insert hb, Finset.prod_insert hb, neg_add, zpow_add₀ (residueCard_pos₃ x.v).ne', ← ih]]
    rw [Complex.ofReal_prod, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine congrArg (· * Λ a) ?_
    rw [← E.prod_comp, Fintype.prod_sum_type, Fintype.prod_eq_one (f := fun b : Fin m' => _) fun b => by
      simp [X, diagonalModulusWeight], mul_one]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [X, E.symm_apply_apply, Sum.elim_inl, diagonalModulusWeight, kap_eq s hi E hE hs r]
    have hu : ‖((d r * (ϖ ^ z r)⁻¹ : x.Kˣ) : x.K)‖ = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_inv, norm_zpow, hϖ, hz,
        _root_.inv_zpow', mul_inv_cancel₀ (zpow_ne_zero _ (residueCard_pos₃ x.v).ne')]
    have hsplit : (C (s (E (.inl r))) (d r) : ℂ) =
        (if (E (.inl r)).val < i then 1 else χ (d r : x.K)) * c r ^ z r := by
      conv_lhs => rw [show d r = (d r * (ϖ ^ z r)⁻¹) * ϖ ^ z r by group]
      rw [map_mul, Units.val_mul, un _ _ hu, map_zpow, Units.val_zpow_eq_zpow_val]
      congr 1
      split_ifs <;> simp [hχϖ]
    have hne : χ (d r : x.K) ≠ 0 := (_root_.map_ne_zero χ).2 (d r).ne_zero
    have e1 : (if i ≤ (E (.inl r)).val then χ (d r : x.K) else 1)⁻¹ *
        (if (E (.inl r)).val < i then 1 else χ (d r : x.K)) = 1 := by
      by_cases h : (E (.inl r)).val < i <;> simp [h, not_le.2, hne, not_lt.1]
    have hδr := hδ r
    have hδ' : (if (E (.inl r)).val < i then (0 : ℤ) else i) = δ := by rw [← hδ r]; split_ifs <;> simp
    rw [hδ', hsplit, hz]
    have q1 : ((qv x.v ^ (-z r) : ℝ) : ℂ) = (qv x.v : ℂ) ^ ((-z r : ℤ) : ℂ) := by
      rw [Complex.cpow_intCast]; push_cast; rfl
    have q2 : ∀ w : ℂ, ((qv x.v ^ (-z r) : ℝ) : ℂ) ^ w = (qv x.v : ℂ) ^ (((-z r : ℤ) : ℂ) * w) := fun w => by
      rw [q1, Complex.cpow_def_of_ne_zero (by simp [q0]), Complex.cpow_def_of_ne_zero q0,
        Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (residueCard_pos₃ x.v).le]
      congr 1
      rw [Complex.log_exp (by simp [Complex.mul_im, Real.pi_pos]) (by simp [Complex.mul_im, Real.pi_pos.le])]
      ring
    have q3 : c r ^ z r = (qv x.v : ℂ) ^ ((z r : ℂ) * (Complex.log (c r) / Complex.log (qv x.v : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero q0, show Complex.log (qv x.v : ℂ) * ((z r : ℂ) *
        (Complex.log (c r) / Complex.log (qv x.v : ℂ))) = (z r : ℂ) * Complex.log (c r) by field_simp,
        Complex.exp_int_mul, Complex.exp_log (Units.ne_zero _)]
    rw [q2, q2, Complex.ofReal_zpow, ← Complex.cpow_intCast, q3]
    refine (show ∀ A B p1 p2 p3 : ℂ, A * B = 1 → A * p1 * (B * p2 * p3) = p1 * p2 * p3 from fun A B p1 p2 p3 h => by
      linear_combination (p1 * p2 * p3) * h) _ _ _ _ _ e1 |>.trans ?_
    rw [← Complex.cpow_add _ _ q0, ← Complex.cpow_add _ _ q0]
    congr 1; simp only [zz]; push_cast; ring

end ArtinGaloisProofs.BlockSatakeValues
