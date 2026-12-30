import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniVanishing
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShintaniRecursionProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions

theorem main : NumberFieldPlaces.St_q1 → St_cos → ShintaniFormula₂ := by
  intro hq hcos k _ _ v n ϖ ψ W a hϖ hψ1 hψ2 hcard hprod hW hK hH
  refine ⟨hcard, hprod, fun l hl => ?_, fun l hl i hi => ?_⟩
  · rw [zero_part ψ W hϖ hψ2 hW hK l hl, zero_mul]
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  set Q : ℂ := ((√(q v) : ℝ) : ℂ) with hQ
  have hq0 : (0 : ℝ) < q v := lt_of_lt_of_le (by norm_num) ((hq k).1 v)
  have hQ0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
  have hQ2 : Q ^ 2 = ((q v : ℝ) : ℂ) := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  let one : Finset (Fin n) → Fin n → ℤ := fun I j => if j ∈ I then 1 else 0
  let D : Finset (Fin n) → GL (Fin n) (v.adicCompletion k) := fun I => dg fun j => if j ∈ I then ϖ else 1
  let T : (Fin n → ℤ) → GL (Fin n) (v.adicCompletion k) := fun l => dg fun j => ϖ ^ l j
  let Nn : Finset (Fin n) → ℕ := fun I => (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card
  have hTD : ∀ I, T l * D I = T (l + one I) := fun I => by
    simp only [T, D]
    rw [← diagonalUnits_mul₆]
    congr 1
    funext j
    simp only [Pi.mul_apply, Pi.add_apply, one]
    split_ifs
    · rw [_root_.zpow_add_one]
    · rw [add_zero, mul_one]
  let r : Finset (Finset (Fin n) × GL (Fin n) (v.adicCompletion k)) :=
    ((Finset.powersetCard i Finset.univ) ×ˢ (Finset.univ.biUnion U)).filter fun x => x.2 ∈ U x.1
  have hr : ∀ p : Finset (Fin n) × GL (Fin n) (v.adicCompletion k),
      p ∈ r ↔ p.1 ∈ Finset.powersetCard i Finset.univ ∧ p.2 ∈ U p.1 := fun p => by
    simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.2⟩, h.2⟩⟩
  have hS : {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = i ∧ x.2 ∈ U x.1} = ↑r := by
    ext p
    simp [hr, Finset.mem_powersetCard]
  have h1 : ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), W (T l * h.out) =
      ∑ I ∈ Finset.powersetCard i Finset.univ, ((q v : ℝ) : ℂ) ^ Nn I * W (T (l + one I)) := by
    rw [← finsum_mem_eq_of_bijOn _ hbij (f := fun x => W (T l * (x.2 * D x.1))), hS, finsum_mem_coe_finset,
      Finset.sum_finset_product r _ _ hr]
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_congr rfl fun u hu => (W_int ψ W hϖ hψ1 hW l hl ((hU I).2 u hu).2 ((hU I).2 u hu).1 (D I)),
        Finset.sum_const, nsmul_eq_mul, hTD]
      congr 1
      have := (hU I).1
      rw [← Complex.ofReal_pow, ← this]
      simp
    · intro x _
      obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (x.2 * D x.1)
      show W (T l * (x.2 * D x.1)) = W (T l * (((x.2 * D x.1 : GL (Fin n) _) : _ ⧸ KO v n)).out)
      rw [hκ, ← mul_assoc (T l) (x.2 * D x.1) (κ : GL (Fin n) _), hK _ κ.2]
  have h2 := hH i hi (T l)
  rw [h1] at h2
  have h3 : ∀ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      ((q v : ℝ) : ℂ) ^ Nn I = Q ^ (i * (n - i)) * Q ^ twoRhoPairing (one I) := fun I hI => by
    have hc : I.card = i := (Finset.mem_powersetCard.1 hI).2
    have e := comb I
    rw [hc] at e
    rw [← hQ2, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_add₀ hQ0]
    congr 1
    push_cast [Nat.cast_sub hi]
    exact e
  have h4 : ∑ I ∈ Finset.powersetCard i Finset.univ, Q ^ twoRhoPairing (one I) * W (T (l + one I)) = a.esymm i * W (T l) := by
    refine mul_left_cancel₀ (pow_ne_zero (i * (n - i)) hQ0) ?_
    rw [Finset.mul_sum, ← mul_assoc]
    refine Eq.trans (Finset.sum_congr rfl fun I hI => ?_) (h2.trans ?_)
    · rw [h3 I hI, mul_assoc]
    · push_cast; rfl
  show ∑ I ∈ Finset.powersetCard i Finset.univ, W (T (l + one I)) * Q ^ twoRhoPairing (l + one I) = a.esymm i * (W (T l) * Q ^ twoRhoPairing l)
  rw [← mul_assoc, ← h4, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [twoRho_add₅, _root_.zpow_add₀ hQ0]
  ring

end GeneralLinearForms.Proofs₂.ShintaniRecursionProof
