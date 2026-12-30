import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem exists_polynomial_relation_clear_denominators {a : L} (ha : Transcendental K a) {m : ℕ} (Y : Fin m → L) (g : Fin m → K⟮a⟯)
    (hg : ∑ k, g k • Y k = 0) (k0 : Fin m) (hk0 : g k0 ≠ 0) :
    ∃ T : Fin m → K[X], ∑ k, aeval a (T k) * Y k = 0 ∧ T k0 ≠ 0 := by
  have hrep : ∀ k, ∃ P R : K[X], R ≠ 0 ∧ ((g k : K⟮a⟯) : L) * aeval a R = aeval a P := by
    intro k
    obtain ⟨P, R, hPR⟩ := (mem_adjoin_simple_iff K ((g k : K⟮a⟯) : L)).1 (g k).2
    by_cases hR : aeval a R = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hPR, hR, div_zero]; simp
    · refine ⟨P, R, fun h => hR (by rw [h, map_zero]), ?_⟩; rw [hPR, div_mul_cancel₀ _ hR]
  choose P R hR hPR using hrep
  have hRa : ∀ k, aeval a (R k) ≠ 0 := fun k h => ha ⟨R k, hR k, h⟩
  have hg' : ∑ k, ((g k : K⟮a⟯) : L) * Y k = 0 := by simpa [Algebra.smul_def] using hg
  refine ⟨fun k => P k * ∏ k' ∈ Finset.univ.erase k, R k', ?_, ?_⟩
  · calc ∑ k, aeval a (P k * ∏ k' ∈ Finset.univ.erase k, R k') * Y k
        = ∑ k, ((g k : K⟮a⟯) : L) * Y k * ∏ k', aeval a (R k') := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [map_mul, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun k => aeval a (R k)) (Finset.mem_univ k),
            ← hPR k]; ring
      _ = 0 := by rw [← Finset.sum_mul, hg', zero_mul]
  · intro h0
    rcases mul_eq_zero.1 h0 with h | h
    · apply hk0; apply Subtype.ext
      have h1 := hPR k0; rw [h, map_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hRa k0)
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun k _ => hR k)

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_eq_residue_of_mem₂ {i : Fin M.n} {x : F} (hx : x ∈ M.V i) : M.red i x = M.R i ⟨x, hx⟩ := by
  unfold GaussModel.red; rw [dif_pos hx]

theorem red_mul_of_mem₃ {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  rw [red_eq_residue_of_mem₂ M (mul_mem hx hy), red_eq_residue_of_mem₂ M hx, red_eq_residue_of_mem₂ M hy, ← map_mul]; rfl

theorem red_add_of_mem {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x + y) = M.red i x + M.red i y := by
  rw [red_eq_residue_of_mem₂ M (add_mem hx hy), red_eq_residue_of_mem₂ M hx, red_eq_residue_of_mem₂ M hy, ← map_add]; rfl

theorem gaussModel_red_one₂ (i : Fin M.n) : M.red i 1 = 1 := by
  rw [red_eq_residue_of_mem₂ M (one_mem _), ← map_one (M.R i)]; rfl

theorem red_pow_of_mem {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (n : ℕ) :
    M.red i (x ^ n) = M.red i x ^ n := by
  induction n with
  | zero => simp [gaussModel_red_one₂]
  | succ n ih => rw [pow_succ, red_mul_of_mem₃ M (pow_mem hx n) hx, ih, pow_succ]

theorem gaussModel_liesOverGaussPoint₂ (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩

theorem algebraMap_mem_V_iff₂ (i : Fin M.n) (c : Ω) : algebraMap Ω F c ∈ M.V i ↔ c ∈ b.O :=
  (gaussModel_liesOverGaussPoint₂ M i).1 c

theorem red_algebraMap_const (i : Fin M.n) (c : b.O) :
    M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [red_eq_residue_of_mem₂ M ((algebraMap_mem_V_iff₂ M i _).2 c.2)]; exact (M.rd i).2.2.2 c _

theorem eval_mem_and_red_eval_eq_aeval (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (P : b.O[X]) :
    P.eval₂ (ArtinSchreierPicard.up b.O) x ∈ M.V i ∧
      M.red i (P.eval₂ (ArtinSchreierPicard.up b.O) x) = aeval (M.red i x) (P.map b.r) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [red_add_of_mem M hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n c =>
    rw [eval₂_monomial, Polynomial.map_monomial, aeval_monomial]
    have hc : ArtinSchreierPicard.up b.O c ∈ M.V i := (algebraMap_mem_V_iff₂ M i _).2 c.2
    refine ⟨mul_mem hc (pow_mem hx n), ?_⟩
    rw [red_mul_of_mem₃ M hc (pow_mem hx n), red_pow_of_mem M hx]
    rw [show ArtinSchreierPicard.up b.O c = algebraMap Ω F c from rfl, red_algebraMap_const]

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_sum_of_mem (i : Fin M.n) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ k ∈ s, x k ∈ M.V i) : M.red i (∑ k ∈ s, x k) = ∑ k ∈ s, M.red i (x k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [red_eq_residue_of_mem₂ M (zero_mem _)]; exact map_zero _
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      red_add_of_mem M (hx k (Finset.mem_insert_self k s))
        (sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem residue_degree_le_finrank_adjoin (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (hta : Transcendental Ω a)
    (htr : Transcendental κ (M.red i a)) [FiniteDimensional Ω⟮a⟯ F] {m : ℕ} (y : Fin m → M.Fb i)
    (hy : LinearIndependent κ⟮M.red i a⟯ y) : m ≤ Module.finrank Ω⟮a⟯ F := by
  by_contra hlt
  push Not at hlt
  have hY : ∀ k, ∃ z : M.V i, M.R i z = y k := fun k => (M.rd i).2.2.1 (y k)
  choose z hz using hY
  let Y : Fin m → F := fun k => (z k : F)
  have hdep : ¬ LinearIndependent Ω⟮a⟯ Y := fun h => by
    have := h.fintype_card_le_finrank; simp at this; omega
  obtain ⟨g, hg, k0, hk0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨T, hT, hTk0⟩ := exists_polynomial_relation_clear_denominators hta Y g hg k0 hk0
  obtain ⟨n0, hn0⟩ : ∃ n, (T k0).coeff n ≠ 0 := by
    by_contra h; push Not at h; exact hTk0 (Polynomial.ext (by simpa using h))
  let S : Finset (Fin m × ℕ) := Finset.univ.biUnion fun k => (T k).support.image fun n => (k, n)
  have hmemS : ∀ k n, (T k).coeff n ≠ 0 → (k, n) ∈ S := fun k n h =>
    Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨n, mem_support_iff.2 h, rfl⟩⟩
  obtain ⟨⟨k1, n1⟩, h1S, hmax⟩ := S.exists_max_image (fun p => b.O.valuation ((T p.1).coeff p.2))
    ⟨(k0, n0), hmemS k0 n0 hn0⟩
  have hC : (T k1).coeff n1 ≠ 0 := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 h1S
    obtain ⟨n, hn, he⟩ := Finset.mem_image.1 hk
    cases he; exact mem_support_iff.1 hn
  set C := (T k1).coeff n1 with hCdef
  have hle : ∀ k n, b.O.valuation ((T k).coeff n) ≤ b.O.valuation C := by
    intro k n
    by_cases h : (T k).coeff n = 0
    · rw [h, map_zero]; exact zero_le
    · exact hmax (k, n) (hmemS k n h)
  have hCv : b.O.valuation C ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hC
  let T' : Fin m → Polynomial Ω := fun k => Polynomial.C C⁻¹ * T k
  have hcoef : ∀ k, (↑(T' k).coeffs : Set Ω) ⊆ b.O.toSubring := by
    intro k x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    show _ ∈ b.O
    rw [← b.O.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    calc (b.O.valuation C)⁻¹ * b.O.valuation ((T k).coeff n)
        ≤ (b.O.valuation C)⁻¹ * b.O.valuation C := by gcongr; exact hle k n
      _ = 1 := inv_mul_cancel₀ hCv
  let T'' : Fin m → b.O[X] := fun k => (T' k).toSubring b.O.toSubring (hcoef k)
  have hev : ∀ k, (T'' k).eval₂ (ArtinSchreierPicard.up b.O) a = aeval a (T' k) := by
    intro k
    conv_rhs => rw [← map_toSubring (T' k) b.O.toSubring (hcoef k)]
    rw [aeval_def, eval₂_map]; rfl
  have hsum : ∑ k, (T'' k).eval₂ (ArtinSchreierPicard.up b.O) a * Y k = 0 := by
    simp only [hev, T', map_mul, aeval_C]
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, hT, mul_zero]
  have hred := congrArg (M.red i) hsum
  rw [red_sum_of_mem M i _ _ (fun k _ => mul_mem (eval_mem_and_red_eval_eq_aeval M i ha (T'' k)).1 (z k).2)] at hred
  have hred' : ∑ k, aeval (M.red i a) ((T'' k).map b.r) * y k = 0 := by
    have h0 : M.red i 0 = 0 := by rw [red_eq_residue_of_mem₂ M (zero_mem _)]; exact map_zero _
    rw [h0] at hred; rw [← hred]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [red_mul_of_mem₃ M (eval_mem_and_red_eval_eq_aeval M i ha (T'' k)).1 (z k).2, (eval_mem_and_red_eval_eq_aeval M i ha (T'' k)).2,
      red_eq_residue_of_mem₂ M (z k).2, ← hz k]
  have hne : (T'' k1).map b.r ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P => P.coeff n1) h0
    simp only [coeff_map, coeff_zero] at h1
    have h2 : (T'' k1).coeff n1 = 1 := by
      apply Subtype.ext
      rw [coeff_toSubring']
      simp [T', coeff_C_mul, ← hCdef, inv_mul_cancel₀ hC]
    rw [h2, map_one] at h1; exact one_ne_zero h1
  let d : Fin m → κ⟮M.red i a⟯ := fun k => aeval (AdjoinSimple.gen κ (M.red i a)) ((T'' k).map b.r)
  have hd : ∀ k, (d k : M.Fb i) = aeval (M.red i a) ((T'' k).map b.r) := by
    intro k
    rw [show (d k : M.Fb i) = (κ⟮M.red i a⟯).val (d k) from rfl, ← aeval_algHom_apply]; rfl
  have hz' := Fintype.linearIndependent_iff.1 hy d (by
    simp only [Algebra.smul_def]; rw [← hred']
    refine Finset.sum_congr rfl (fun k _ => ?_); rw [← hd]; rfl) k1
  apply htr
  exact ⟨_, hne, by rw [← hd, hz']; rfl⟩

end
end PadicSections.G.LocalCurveModels
