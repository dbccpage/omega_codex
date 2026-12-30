import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithFormComponentLift
open Matrix Finset

theorem minor_dvd {V ι σ : Type} [CommRing V] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (k k' : Matrix ι ι V) (D : ι → V) (r c : σ → ι) (x : V)
    (h : ∀ f : σ → ι, Function.Injective f → x ∣ ∏ a, D (f a)) :
    x ∣ ((k * diagonal D * k').submatrix r c).det := by
  have : (k * diagonal D * k').submatrix r c = fun a => ∑ y, (k (r a) y * D y) • fun b => k' y (c b) := by
    ext a b : 2; simp [mul_apply (M := k * diagonal D), Finset.sum_apply]
  rw [this, show det (fun a => ∑ y, (k (r a) y * D y) • fun b => k' y (c b)) = _ from
    (detRowAlternating (n := σ) (R := V)).toMultilinearMap.map_sum _]
  refine dvd_sum fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  by_cases i : Function.Injective f
  · refine Dvd.dvd.mul_right ?_ _
    rw [prod_mul_distrib]
    exact (h f i).mul_left _
  · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 i
    rw [show (detRowAlternating (n := σ) (R := V)).toMultilinearMap (fun a b => k' (f a) (c b)) = 0 from
      det_zero_of_row_eq ne (by simp [e])]
    simp

theorem tail_le_of {V : Type} [CommRing V] [IsDomain V] {ξ : V} (h0 : ξ ≠ 0) (h1 : ¬ IsUnit ξ) {n : ℕ}
    {α β : Fin n → ℕ} (hβ : Antitone β) (G G' : Matrix (Fin n) (Fin n) V)
    (e : diagonal (fun l => ξ ^ α l) = G * diagonal (fun l => ξ ^ β l) * G') (c : Fin n) :
    ∑ a : Ici c, β a ≤ ∑ a : Ici c, α a := by
  have hd : ((diagonal fun l => ξ ^ α l).submatrix (fun a : Ici c => (a : Fin n)) (fun a : Ici c => (a : Fin n))).det =
      ξ ^ ∑ a : Ici c, α a := by
    rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
    simp only [Function.comp_apply, prod_pow_eq_pow_sum]
  have hm := minor_dvd G G' (fun l => ξ ^ β l) (fun a : Ici c => (a : Fin n)) (fun a : Ici c => (a : Fin n))
    (ξ ^ ∑ a : Ici c, β a) fun f hf => by
      rw [prod_pow_eq_pow_sum]
      refine pow_dvd_pow _ ?_
      have := LocalHarmonicAnalysis.GelfandKazhdan.tail_le (μ := fun l => (β l : ℤ)) (fun x y hxy => by show (β y : ℤ) ≤ β x; exact_mod_cast hβ hxy) c f hf
      exact_mod_cast this
  rw [← e, hd] at hm
  exact (pow_dvd_pow_iff h0 h1).1 hm

theorem exp_unique {V : Type} [CommRing V] [IsDomain V] {ξ : V} (h0 : ξ ≠ 0) (h1 : ¬ IsUnit ξ) {n : ℕ}
    {μ lam : Fin n → ℕ} (hμ : Antitone μ) (hl : Antitone lam) (G G' : GL (Fin n) V)
    (e : diagonal (fun l => ξ ^ μ l) = G.val * diagonal (fun l => ξ ^ lam l) * G'.val) : μ = lam := by
  have e' : diagonal (fun l => ξ ^ lam l) = (G⁻¹).val * diagonal (fun l => ξ ^ μ l) * (G'⁻¹).val := by
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have T : ∀ c : Fin n, ∑ a ∈ Ici c, μ a = ∑ a ∈ Ici c, lam a := fun c => by
    have a1 := tail_le_of h0 h1 hl _ _ e c
    have a2 := tail_le_of h0 h1 hμ _ _ e' c
    rw [sum_coe_sort (Ici c) lam, sum_coe_sort (Ici c) μ] at a1 a2
    omega
  funext l
  have s1 : ∀ f : Fin n → ℕ, ∑ a ∈ Ici l, f a = f l + ∑ a ∈ Ioi l, f a := fun f => by
    rw [← Finset.Ioi_insert, sum_insert (by simp)]
  have hI := T l
  rw [s1, s1] at hI
  by_cases hl1 : l.val + 1 < n
  · have hIoi : Ioi l = Ici (⟨l.val + 1, hl1⟩ : Fin n) := by
      ext x; simp only [mem_Ioi, mem_Ici, Fin.lt_def, Fin.le_def]; omega
    have := T ⟨l.val + 1, hl1⟩
    rw [hIoi] at hI
    omega
  · have hIoi : Ioi l = ∅ := by
      ext x; simp only [mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
    rw [hIoi] at hI
    simpa using hI

end ArtinAllFieldsProofs.SmithFormComponentLift
