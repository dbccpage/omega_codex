import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.InverseOrbitSums

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeWhittakerAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

abbrev one (I : Finset (Fin n)) : Fin n → ℤ := fun j => if j ∈ I then 1 else 0
abbrev T (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : GL (Fin n) (v.adicCompletion k) := dg fun j => ϖ ^ l j
abbrev CosetExponent (I : Finset (Fin n)) : ℕ := (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card

variable (ψ : AddChar (v.adicCompletion k) ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ)

theorem hk1 (hcos : St_cos) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ1 : ∀ x ∈ v.adicCompletionIntegers k, ψ x = 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (hK : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g) (i : ℕ) (hi : i ≤ n)
    (l : Fin n → ℤ) (hl : Antitone l) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), W (T ϖ l * h.out) =
      ∑ I ∈ Finset.powersetCard i Finset.univ, ((q v : ℝ) : ℂ) ^ CosetExponent I * W (T ϖ (l + one I)) := by
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  let D : Finset (Fin n) → GL (Fin n) (v.adicCompletion k) := fun I => dg fun j => if j ∈ I then ϖ else 1
  have hTD : ∀ I, T ϖ l * D I = T ϖ (l + one I) := fun I => by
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
  rw [← finsum_mem_eq_of_bijOn _ hbij (f := fun x => W (T ϖ l * (x.2 * D x.1))), hS, finsum_mem_coe_finset,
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
    show W (T ϖ l * (x.2 * D x.1)) = W (T ϖ l * (((x.2 * D x.1 : GL (Fin n) _) : _ ⧸ KO v n)).out)
    rw [hκ, ← mul_assoc (T ϖ l) (x.2 * D x.1) (κ : GL (Fin n) _), hK _ κ.2]

theorem hk2 (hcos : St_cos) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ1 : ∀ x ∈ v.adicCompletionIntegers k, ψ x = 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (hK : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g) (i : ℕ) (hi : i ≤ n)
    (l : Fin n → ℤ) (hl : Antitone l) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) (((blockScalarDiagonal i ϖ)⁻¹ : GL (Fin n) _) : _ ⧸ KO v n), W (T ϖ l * h.out) =
      ∑ I ∈ Finset.powersetCard i Finset.univ, ((q v : ℝ) : ℂ) ^ CosetExponent Iᶜ * W (T ϖ fun j => l j - if j ∈ I then 1 else 0) := by
  let w : GL (Fin n) (v.adicCompletion k) := ⟨submatrix 1 Fin.revPerm id, submatrix 1 id Fin.revPerm, by
    simpa using submatrix_mul_equiv (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) Fin.revPerm (.refl _) Fin.revPerm, by simp⟩
  have w1 : w ∈ KO v n := mem_integralGL_iff_valuation_le.2 fun a b => by simp only [w, submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  have w2 : ∀ i ≤ n, (blockScalarDiagonal i ϖ)⁻¹ * blockScalarDiagonal n ϖ * w = w * blockScalarDiagonal (n - i) ϖ := fun i hi => Units.ext (Matrix.ext fun a b => by
    show (diagonal _ * diagonal _ * _ : Matrix _ _ _) a b = (_ * diagonal _ : Matrix _ _ _) a b
    simp only [diagonal_mul_diagonal, diagonal_mul, mul_diagonal, w, submatrix_apply, Matrix.one_apply, Fin.ext_iff, Fin.revPerm_apply,
      Fin.val_rev, id, a.2, if_true]
    split_ifs <;> first | omega | simp)
  have z1 : (blockScalarDiagonal n ϖ⁻¹ : GL (Fin n) (v.adicCompletion k))⁻¹ = blockScalarDiagonal n ϖ := Units.ext (by
    show diagonal _ = diagonal _
    simp)
  have ce : ∀ g : GL (Fin n) _, blockScalarDiagonal n ϖ⁻¹ * g = g * blockScalarDiagonal n ϖ⁻¹ := fun g => Units.ext (by simp [blockScalarDiagonal, ← smul_one_eq_diagonal])
  have e : (blockScalarDiagonal n ϖ⁻¹ * blockScalarDiagonal (n - i) ϖ)⁻¹ * w = w * blockScalarDiagonal i ϖ := by
    rw [_root_.mul_inv_rev, z1, w2 _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
  rw [orb_sum (KO v n) (blockScalarDiagonal i ϖ) (blockScalarDiagonal (n - i) ϖ) (blockScalarDiagonal n ϖ⁻¹) w ce w1 e (fun y => W (T ϖ l * y))
    (fun g x hx => by rw [← mul_assoc, hK x hx])]
  have tz : T ϖ l * blockScalarDiagonal n ϖ⁻¹ = T ϖ fun j => l j - 1 := Units.ext (by
    show diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    simp [j.2, zpow_sub_one₀ ϖ.ne_zero])
  simp only [← mul_assoc, tz]
  rw [hk1 ψ W hcos hϖ hψ1 hW hK (n - i) (Nat.sub_le _ _) _ (fun a b h => sub_le_sub_right (hl h) 1)]
  refine Finset.sum_nbij' (fun I => Iᶜ) (fun I => Iᶜ) ?_ ?_ (fun I _ => compl_compl I) (fun I _ => compl_compl I) ?_
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hI.2, Fintype.card_fin, Nat.sub_sub_self hi]⟩
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hI.2, Fintype.card_fin]⟩
  · intro I _
    rw [compl_compl]
    congr 3
    funext j
    by_cases h : j ∈ I <;> simp [h, one]

end GeneralLinearForms.Proofs₂.HeckeWhittakerAction
