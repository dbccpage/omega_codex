import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.DiagonalElements
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaHeckeSums
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm

variable {x : LocalCorrespondence.LF} {m : ℕ} {ψ : AddChar x.K Circle} {c : Fin (m + 1) → x.K}

def Cond (ψ : AddChar x.K Circle) (c : Fin (m + 1) → x.K) : Prop :=
  ∀ a : Fin (m + 1), a.val < m → (∀ y : x.K, ‖y‖ ≤ 1 → ψ (c a * y) = 1) ∧
    ∃ y : x.K, ‖y‖ ≤ RamanujanSelberg.q x.v ∧ ψ (c a * y) ≠ 1

theorem c_ne (hψ : Cond ψ c) {a : Fin (m + 1)} (ha : a.val < m) : c a ≠ 0 := by
  obtain ⟨y, -, h⟩ := (hψ a ha).2
  intro h0; rw [h0, zero_mul, AddChar.map_zero_eq_one] at h; exact h rfl

theorem c_ge (hψ : Cond ψ c) {a b : Fin (m + 1)} (ha : a.val < m) (hb : b.val < m) : ‖c a‖ ≤ ‖c b‖ := by
  by_contra hlt
  push Not at hlt
  have hr : ‖c b / c a‖ ≤ (qv x.v)⁻¹ := by
    rw [← SymplecticTransfer.norm_lt_one_iff, norm_div, div_lt_one (norm_pos_iff.2 (c_ne hψ ha))]; exact hlt
  obtain ⟨y, hy, hne⟩ := (hψ b hb).2
  have hy' : ‖y‖ ≤ qv x.v := hy
  have e : c b * y = c a * (c b / c a * y) := by field_simp [c_ne hψ ha]
  apply hne
  rw [e]
  refine (hψ a ha).1 _ ?_
  rw [norm_mul]
  calc ‖c b / c a‖ * ‖y‖ ≤ (qv x.v)⁻¹ * qv x.v :=
        mul_le_mul hr hy' (norm_nonneg _) (inv_nonneg.2 (residueCard_pos₃ x.v).le)
    _ = 1 := inv_mul_cancel₀ (residueCard_pos₃ x.v).ne'

def fD (c : Fin (m + 1) → x.K) (t : ℕ) : x.K := if h : t < m + 1 then c ⟨t, h⟩ / c 0 else 1
def ConjugationPartialProduct (c : Fin (m + 1) → x.K) (k : ℕ) : x.K := ∏ t ∈ Finset.range k, fD c t

theorem norm_conjugatingEntry_eq_one (hψ : Cond ψ c) (hm : 0 < m) {t : ℕ} (ht : t < m) : ‖fD c t‖ = 1 := by
  have h0 : (0 : Fin (m + 1)).val < m := hm
  rw [fD, dif_pos (by omega), norm_div, div_eq_one_iff_eq (norm_pos_iff.2 (c_ne hψ h0)).ne']
  exact le_antisymm (c_ge hψ (a := ⟨t, by omega⟩) ht h0) (c_ge hψ h0 (b := ⟨t, by omega⟩) ht)

theorem norm_Dc_eq_one (hψ : Cond ψ c) (hm : 0 < m) {k : ℕ} (hk : k ≤ m) : ‖ConjugationPartialProduct c k‖ = 1 := by
  rw [ConjugationPartialProduct, norm_prod]
  exact Finset.prod_eq_one fun t ht => norm_conjugatingEntry_eq_one hψ hm (by simp at ht; omega)

def eU (hψ : Cond ψ c) (hm : 0 < m) : Fin (m + 1) → x.Kˣ := fun i =>
  Units.mk0 (ConjugationPartialProduct c i.val) (norm_ne_zero_iff.1 (by rw [norm_Dc_eq_one hψ hm (Nat.lt_succ_iff.1 i.2)]; exact one_ne_zero))

theorem conj_val {N : ℕ} (e : Fin N → x.Kˣ) (u : x.G N) (i j : Fin N) :
    (dg e * u * (dg e)⁻¹).val i j = (e i : x.K) * u.val i j * ((e j)⁻¹ : x.Kˣ) := by
  rw [← diagonalGL_inv₃, Units.val_mul, Units.val_mul, diagonalGL_val, diagonalGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem twist_main (hm : 0 < m) {α : Fin (m + 1) → ℂ} {ϖ : x.Kˣ} {W : x.G (m + 1) → ℂ}
    (hϖ : RamanujanSelberg.Unif x.v ϖ) (hψ : Cond ψ c)
    (hN : ∀ u g : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) →
      W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then c i * u.val i j else 0) : ℂ) * W g)
    (hK : ∀ k ∈ IntegralGLSubgroup x.v (Fin (m + 1)), ∀ g, W (g * k) = W g) (hH : HeckeEig x α W)
    (h0 : ∀ i, α i ≠ 0) (l : Fin (m + 1) → ℤ) :
    W (tμ (m + 1) x.v l) = W 1 * ((δnh x.v l : ℂ) * dominantSchur l α) := by
  have h00 : (0 : Fin (m + 1)).val < m := hm
  have hd : dg (eU hψ hm) ∈ IntegralGLSubgroup x.v (Fin (m + 1)) :=
    diagonal_mem_integralGL_iff.2 fun i => norm_Dc_eq_one hψ hm (Nat.lt_succ_iff.1 i.2)
  let ψ' : AddChar (AdelicSymplecticBasics.Fv x.F x.v) Circle := ψ.compAddMonoidHom (AddMonoidHom.mulLeft (c 0))
  have hU : SymplecticTransfer.Unram x.v ψ' := ⟨fun y hy => (hψ 0 h00).1 y hy, (hψ 0 h00).2⟩
  have hK' : ∀ k ∈ IntegralGLSubgroup x.v (Fin (m + 1)), ∀ g, W (dg (eU hψ hm) * (g * k)) = W (dg (eU hψ hm) * g) :=
    fun k hk g => by rw [← mul_assoc, hK k hk]
  have hW' : ∀ u, UniT u → ∀ g, W (dg (eU hψ hm) * (u * g)) = (ψ' (supA u.val) : ℂ) * W (dg (eU hψ hm) * g) := by
    intro u hu g
    have := hN (dg (eU hψ hm) * u * (dg (eU hψ hm))⁻¹) (dg (eU hψ hm) * g) (fun i j hij => ?_) (fun i => ?_)
    · rw [show dg (eU hψ hm) * (u * g) = dg (eU hψ hm) * u * (dg (eU hψ hm))⁻¹ * (dg (eU hψ hm) * g) by group, this]
      have key : (∑ i, ∑ j, if i.val + 1 = j.val then c i * (dg (eU hψ hm) * u * (dg (eU hψ hm))⁻¹).val i j else 0) =
          c 0 * supA u.val := by
        rw [sup_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [conj_val, Units.val_inv_eq_inv_val]
          have hi : i.val < m := by have := j.2; omega
          have ci := c_ne hψ hi
          have c0 := c_ne hψ h00
          have di : ConjugationPartialProduct c i.val ≠ 0 := (eU hψ hm i).ne_zero
          have ej : ((eU hψ hm j : x.Kˣ) : x.K) = ConjugationPartialProduct c i.val * (c i / c 0) := by
            show ConjugationPartialProduct c j.val = _
            rw [← hij, ConjugationPartialProduct, Finset.prod_range_succ, fD, dif_pos (by omega)]
            rfl
          rw [ej]
          show c i * (ConjugationPartialProduct c i.val * u.val i j * (ConjugationPartialProduct c i.val * (c i / c 0))⁻¹) = c 0 * u.val i j
          field_simp
        · simp
      rw [key]
      rfl
    · have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
      rw [conj_val, hu i j (le_of_lt hij)]
      simp [Matrix.one_apply_ne hne]
    · rw [conj_val, hu i i le_rfl, Matrix.one_apply_eq, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have he : ∀ (T : Finset (Fin (m + 1))) (g : GL (Fin (m + 1)) (AdelicSymplecticBasics.Fv x.F x.v)),
      ∫ k : IntegralGLSubgroup x.v (Fin (m + 1)), W (dg (eU hψ hm) * (g * (k * tμ (m + 1) x.v (ind T)))) ∂normalizedHaar _ Set.univ =
        HeckeFormulaConstant x.v T * es T.card α * W (dg (eU hψ hm) * g) := fun T g => by
    have hle : T.card ≤ m + 1 := by simpa using Finset.card_le_univ T
    obtain ⟨J, hJ, hs⟩ := hsum hϖ hK hH hle
    exact integral_hecke_eq_eigenvalue_mul (W := fun g => W (dg (eU hψ hm) * g)) hle hJ hK' (es T.card α)
      (fun g => by simp only [← mul_assoc]; exact hs _) T rfl g
  have S := LocalHarmonicAnalysis.Sph.shintani (W := fun g => W (dg (eU hψ hm) * g)) hU h0 hK' hW' he l
  simp only [mul_one] at S
  have cm : dg (eU hψ hm) * tμ (m + 1) x.v l = tμ (m + 1) x.v l * dg (eU hψ hm) := by
    rw [tμ, ← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]
  rw [cm, hK _ hd, show dg (eU hψ hm) = 1 * dg (eU hψ hm) by rw [one_mul], hK _ hd] at S
  exact S
end ArtinGaloisProofs.CasselmanShalikaHeckeSums
