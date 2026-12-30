import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.GeometricSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.BorelValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def BorelCosetSummand (X : ℂ) (ω : GL (Fin n) (kv v) → ℂ) (x : GL (Fin n) (kv v) ⧸ KO v n) : ℂ :=
  if MatrixZetaIntegrals.Inv x.out then ω x.out * X ^ od (GeneralLinearGroup.det x.out).val else 0

theorem card_phi (x : ℝ) (hx : 0 < x) (z : Fin n → ℂ) (X : ℂ) (l : Fin n → ℕ) :
    ((∏ i : Fin n, x ^ ((n - 1 - i.val) * l i) : ℝ) : ℂ) *
      ∏ i, (z i * (√x : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) * X) ^ l i =
    ∏ i, (z i * (X * (√x : ℂ) ^ ((n : ℤ) - 1))) ^ l i := by
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [pow_mul, ← mul_pow]
  congr 1
  rw [← scal x hx i]
  ring

theorem borel_sum (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm)
    {ϖ : (kv v)ˣ} (hU : Unif v ϖ) (z : Fin n → ℂ) (ω : GL (Fin n) (kv v) → ℂ) (hB : IsBorelSphericalVector z ω) (X : ℂ)
    (hz : ∀ i, ‖z i * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1))‖ < 1) :
    HasSum (BorelCosetSummand X ω) (∏ i, (1 - z i * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1)))⁻¹) ∧ Summable (fun x => ‖BorelCosetSummand X ω x‖) := by
  have hq0 : 0 < q v := lt_of_lt_of_le two_pos ((h1 k).1 v)
  choose U hUc hUm using fun l : Fin n → ℕ => hherm k v n ϖ l hU
  set φ : (Fin n → ℕ) → ℂ := fun l => ∏ i, (z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) * X) ^ l i with hφ
  have hmem : ∀ l (x : GL (Fin n) (kv v) ⧸ KO v n), x ∈ U l → MatrixZetaIntegrals.Inv x.out ∧
      ∃ y, ∃ κ ∈ KO v n, Uni y ∧ x.out = y * dg (fun i => ϖ ^ l i) * κ := by
    intro l x hx
    rw [← QuotientGroup.out_eq' x] at hx
    exact (hUm l x.out).1 hx
  have hcp : ∀ l, ((U l).card : ℂ) * φ l = ∏ i, (z i * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1))) ^ l i := by
    intro l
    rw [hφ, ← card_phi (q v) hq0 z X l, ← hUc l, Complex.ofReal_natCast]
  refine sum_blocks U ?_ (BorelCosetSummand X ω) φ ?_ ?_ _ ?_ ?_
  · intro l l' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨-, y, κ, hκ, hy, e⟩ := hmem l x hx
    obtain ⟨-, y', κ', hκ', hy', e'⟩ := hmem l' x hx'
    have hu := (hiwa k v n ϖ hU x.out).unique (y₁ := fun j => (l j : ℤ)) (y₂ := fun j => (l' j : ℤ))
      ⟨y, κ, hy, hκ, by simpa only [zpow_natCast] using e⟩ ⟨y', κ', hy', hκ', by simpa only [zpow_natCast] using e'⟩
    exact hne (funext fun j => by exact_mod_cast congrFun hu j)
  · intro x hx
    simp only [BorelCosetSummand]
    rw [if_neg]
    intro hI
    obtain ⟨m, ⟨y, κ, hy, hκ, e⟩, -⟩ := hiwa k v n ϖ hU x.out
    have hm0 := type_nonneg h1 hc hm hU hI hy hκ m e
    refine hx (fun j => (m j).toNat) ?_
    rw [← QuotientGroup.out_eq' x]
    refine (hUm _ x.out).2 ⟨hI, y, κ, hκ, hy, ?_⟩
    rw [e]
    congr 3
    funext j
    rw [← zpow_natCast, Int.toNat_of_nonneg (hm0 j)]
  · intro l x hx
    obtain ⟨hI, y, κ, hκ, hy, e⟩ := hmem l x hx
    simp only [BorelCosetSummand, if_pos hI]
    rw [e, borel_val hm hU hB hy hκ, od_det_unipotent_mul_dg_mul_eq_sum hm hU hy hκ, hφ]
    simp only
    rw [← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (mul_pow _ _ _).symm)
  · simp only [hcp]
    exact geom_pi n ℂ _ hz
  · have hr := (geom_pi n ℝ (fun i => ‖z i * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1))‖) (fun i => by
      rw [norm_norm]; exact hz i)).summable
    refine hr.congr (fun l => ?_)
    rw [show ((U l).card : ℝ) * ‖φ l‖ = ‖((U l).card : ℂ) * φ l‖ by rw [norm_mul, Complex.norm_natCast], hcp l, norm_prod]
    exact Finset.prod_congr rfl (fun i _ => (norm_pow _ _).symm)

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
