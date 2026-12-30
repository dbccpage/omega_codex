import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.DiagonalCharacterKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

open GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey (IsIntegralUpperTriangular partialDiagonal_mul_mul_inv_apply partialDiagonal_conj_integralUpperTriangular dia_conj_mem_IwS UT_mul_dg_and_inv blockUnipotent_mem_iwahoriCarrier formInner_sum_left_of_integrable card_b IwahoriCarrier)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem uni_ent {n i : ℕ} (w : Blk n i → v.adicCompletion k) (a b : Fin n) (hab : b ≤ a) : (uni w : GL (Fin n) (v.adicCompletion k)).val a b = if a = b then 1 else 0 := by
  show (1 + blk w : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b = _
  rw [Matrix.add_apply]
  simp only [blk, Matrix.of_apply]
  have : b.val ≤ a.val := hab
  rw [dif_neg (by omega), add_zero, Matrix.one_apply]

theorem inner_translate_eq_character_mul [TrivialFieldCondition k] [AdeleTopologyProperties k] (hg1 : St_g1) (hclX : ClassAdmissibility.ClassRightTranslate) (hipT : ClassAdmissibility.ClassInnerProductProperties) (hc : AdelicAnalysis.St_cmp) (Bs : AdelicAnalysis.AdeleComponentProperties k) (f : Form k)
    (hm : ReductionTheory.MatApi (v.adicCompletion k) f.n) {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) {t : v.adicCompletion k} {ξ} (hCh : IsUnitaryCharactersOfLevel v t ξ)
    (i : ℕ) {x ζ : G k f.n → ℂ} (hx : InCuspidalClass f x) (hζ : InCuspidalClass f ζ) (hI : IwX v t ξ ζ)
    (hl : ∀ l ∈ KO v f.n, Uni (transposeInverse₃ l) → (∀ a b : Fin f.n, b < a → ‖l.val a b‖ ≤ ‖t‖) → ∀ g, x (g * finitePlaceEmbedding v l) = x g)
    (w : Blk f.n i → v.adicCompletion k) (hw : ∀ p, ‖w p‖ ≤ 1) (κ : GL (Fin f.n) (v.adicCompletion k)) (hκ : κ ∈ KO v f.n) (d : Fin f.n → (v.adicCompletion k)ˣ)
    (hd : ∀ a, κ.val a a = d a) (hlow : ∀ a b, b < a → ‖κ.val a b‖ ≤ ‖t‖) :
    ip (fun g => x (g * finitePlaceEmbedding v (uni w * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v κ)) ζ = chi ξ d * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ζ := by
  have C := hc k f.n
  obtain ⟨y, D, l, hy, hU, hD, hlK, hlU, hls, hκe⟩ := hg1 k v f.n t κ hCh.2.1 hκ hlow
  obtain ⟨m1, m2⟩ := UT_mul_dg_and_inv C hm hy hU D hD
  have ht0 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have hchi : chi ξ d = chi ξ D := by
    obtain ⟨g₀, hg₀⟩ : ∃ g, ζ g ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hζ.choose.ne (funext hcon)
    have a1 : ζ (g₀ * finitePlaceEmbedding v κ) = chi ξ d * ζ g₀ := hI κ hκ d hd hlow g₀
    have a2 : ζ (g₀ * finitePlaceEmbedding v y * finitePlaceEmbedding v (dg D) * finitePlaceEmbedding v l) = chi ξ (fun _ => 1) * ζ (g₀ * finitePlaceEmbedding v y * finitePlaceEmbedding v (dg D)) :=
      hI l hlK (fun _ => 1) (fun a => by rw [GeneralLinearForms.Proofs₂.EigenfunctionalExtension.low_val hm hlU a a le_rfl, if_pos rfl]; rfl) hls _
    have a3 : ζ (g₀ * finitePlaceEmbedding v y * finitePlaceEmbedding v (dg D)) = chi ξ D * ζ (g₀ * finitePlaceEmbedding v y) :=
      hI (dg D) (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.diagonal_mem_maximalCompact hc v D hD) D (fun a => Matrix.diagonal_apply_eq _ a) (fun a b hab => by
        have : (dg D : GL (Fin f.n) (v.adicCompletion k)).val a b = 0 := Matrix.diagonal_apply_ne _ hab.ne'
        rw [this, norm_zero]; exact ht0) _
    have a4 : ζ (g₀ * finitePlaceEmbedding v y) = chi ξ (fun _ => 1) * ζ g₀ :=
      hI y hy (fun _ => 1) (fun a => by rw [hU a a le_rfl, if_pos rfl]; rfl) (fun a b hab => by rw [hU a b hab.le, if_neg hab.ne', norm_zero]; exact ht0) _
    rw [hκe, map_mul, map_mul, ← mul_assoc, ← mul_assoc, a2, a3, a4, chi_one, one_mul, one_mul] at a1
    exact (mul_right_cancel₀ hg₀ a1).symm
  set N : GL (Fin f.n) (v.adicCompletion k) := blockScalarDiagonal i ϖ * (y * dg D) * (blockScalarDiagonal i ϖ)⁻¹ with hN
  set X : G k f.n → ℂ := RightTranslationAt v (blockScalarDiagonal i ϖ) x with hX
  have hClX : InCuspidalClass f X := hclX k f x (finitePlaceEmbedding v (blockScalarDiagonal i ϖ)) hx
  have e : (fun g => x (g * finitePlaceEmbedding v (uni w * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v κ)) = fun g => (fun g' => X (g' * finitePlaceEmbedding v N)) (g * finitePlaceEmbedding v (uni w)) := by
    funext g
    show _ = x (g * finitePlaceEmbedding v (uni w) * finitePlaceEmbedding v N * finitePlaceEmbedding v (blockScalarDiagonal i ϖ))
    rw [hκe, map_mul (finitePlaceEmbedding v) (y * dg D) l, ← mul_assoc, hl l hlK hlU hls]
    rw [mul_assoc, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← map_mul]
    congr 3
    rw [hN]; group
  rw [e, formInner_rightTranslate_eq_char_mul hipT hCh f (hclX k f X (finitePlaceEmbedding v N) hClX) hζ hI (uni w) (blockUnipotent_mem_iwahoriCarrier Bs C w hw).1 (fun _ => 1) (fun a => by rw [uni_ent w a a le_rfl, if_pos rfl]; rfl) (fun _ => by simp)
    (fun a b hab => by rw [uni_ent w a b hab.le, if_neg hab.ne', norm_zero]; exact ht0), chi_one, one_mul,
    formInner_rightTranslate_eq_char_mul hipT hCh f hClX hζ hI N (dia_conj_mem_IwS C h1 i m1 m2).1 D (fun a => by
      rw [hN, partialDiagonal_mul_mul_inv_apply]
      have e2 : (y * dg D).val a a = (D a).val := by
        rw [Units.val_mul]
        show (y.val * Matrix.diagonal fun i => (D i).val) a a = _
        rw [Matrix.mul_diagonal, hU a a le_rfl, if_pos rfl, one_mul]
      rw [e2]
      by_cases ha : a.val < i
      · simp only [if_pos ha]
        rw [mul_right_comm, Units.mul_inv, one_mul]
      · simp only [if_neg ha, one_mul, mul_one]) hD (fun a b hab => by rw [hN, (partialDiagonal_conj_integralUpperTriangular h1 i m1 a b).1 hab, norm_zero]; exact ht0), hchi]

end GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
