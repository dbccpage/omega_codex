import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

theorem addMonoidHom_iterate_map_add {M : Type*} [AddMonoid M] (F : M →+ M) (k : ℕ) (x y : M) :
    (⇑F)^[k] (x + y) = (⇑F)^[k] x + (⇑F)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

theorem addMonoidHom_iterate_map_zero {M : Type*} [AddMonoid M] (F : M →+ M) (k : ℕ) : (⇑F)^[k] 0 = 0 :=
  Function.iterate_fixed (map_zero F) k

theorem addMonoidHom_iterate_map_sum {M : Type*} [AddCommMonoid M] (F : M →+ M) (k : ℕ) {κ : Type*} (s : Finset κ)
    (v : κ → M) : (⇑F)^[k] (∑ l ∈ s, v l) = ∑ l ∈ s, (⇑F)^[k] (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, addMonoidHom_iterate_map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addMonoidHom_iterate_map_add, ih]

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem sum_mem_tateAlgebra_and_gaussNorm_le {r : ℝ} (hr : 0 < r) {κ : Type*} (s : Finset κ)
    (f : κ → MvPowerSeries (Fin g) C') (hf : ∀ l ∈ s, f l ∈ tateAlgebraEqualRadius C' g r) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ l ∈ s, polyradiusGaussNorm (fun _ : Fin g => r) (f l) ≤ B) :
    (∑ l ∈ s, f l) ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (∑ l ∈ s, f l) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨zero_mem _, ?_⟩
    rw [show (0 : MvPowerSeries (Fin g) C') = MvPowerSeries.C (0 : C') by simp, polyradiusGaussNorm_C, norm_zero]
    exact hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun l hl => hf l (Finset.mem_insert_of_mem hl))
      (fun l hl => hb l (Finset.mem_insert_of_mem hl))
    have ha' := hf a (Finset.mem_insert_self _ _)
    exact ⟨add_mem ha' h1, (polyradiusGaussNorm_add_le_max (fun _ => hr) ha' h1).trans
      (max_le (hb a (Finset.mem_insert_self _ _)) h2)⟩

theorem leib_bound {ι : Type*} {r la : ℝ} (hr : 0 < r) (hla : 1 / r ≤ la)
    (na : (ι → MvPowerSeries (Fin g) C') →+ (ι → MvPowerSeries (Fin g) C'))
    (d : MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C')
    (Sec : Set (ι → MvPowerSeries (Fin g) C'))
    (hSec : ∀ v ∈ Sec, ∀ x, v x ∈ tateAlgebraEqualRadius C' g r)
    (hna : ∀ v ∈ Sec, na v ∈ Sec)
    (hleib : ∀ f, ∀ v ∈ Sec, na (f • v) = d f • v + f • na v)
    (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) :
    ∀ (k : ℕ) (K : ℝ) (f : MvPowerSeries (Fin g) C') (v : ι → MvPowerSeries (Fin g) C'),
      0 ≤ K → f ∈ tateAlgebraEqualRadius C' g r → v ∈ Sec →
      (∀ b x, polyradiusGaussNorm (fun _ : Fin g => r) (((⇑na)^[b] v) x) ≤ K * la ^ b) →
      (∀ x, ((⇑na)^[k] (f • v)) x ∈ tateAlgebraEqualRadius C' g r) ∧
      ∀ x, polyradiusGaussNorm (fun _ : Fin g => r) (((⇑na)^[k] (f • v)) x) ≤
        polyradiusGaussNorm (fun _ : Fin g => r) f * K * la ^ k := by
  have hla0 : 0 ≤ la := le_trans (by positivity) hla
  intro k
  induction k with
  | zero =>
    intro K f v hK hf hv hb
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [Function.iterate_zero, id, Pi.smul_apply, smul_eq_mul]
      exact Subring.mul_mem _ hf (hSec v hv x)
    · rw [Function.iterate_zero, id, Pi.smul_apply, smul_eq_mul, polyradiusGaussNorm_mul (fun _ => hr) hf (hSec v hv x),
        pow_zero, mul_one]
      have h0 := hb 0 x
      rw [Function.iterate_zero, id, pow_zero, mul_one] at h0
      exact mul_le_mul_of_nonneg_left h0 (polyradiusGaussNorm_nonneg _ _)
  | succ k ih =>
    intro K f v hK hf hv hb
    have e : (⇑na)^[k + 1] (f • v) = (⇑na)^[k] (d f • v) + (⇑na)^[k] (f • na v) := by
      rw [Function.iterate_succ_apply, hleib f v hv, addMonoidHom_iterate_map_add]
    obtain ⟨hdf, hdfb⟩ := hd f hf
    have hb' : ∀ b x, polyradiusGaussNorm (fun _ : Fin g => r) (((⇑na)^[b] (na v)) x) ≤ (K * la) * la ^ b := by
      intro b x
      rw [← Function.iterate_succ_apply, mul_assoc, ← pow_succ']
      exact hb (b + 1) x
    obtain ⟨m1, b1⟩ := ih K (d f) v hK hdf hv hb
    obtain ⟨m2, b2⟩ := ih (K * la) f (na v) (mul_nonneg hK hla0) hf (hna v hv) hb'
    rw [e]
    refine ⟨fun x => add_mem (m1 x) (m2 x), fun x => ?_⟩
    have hG := polyradiusGaussNorm_nonneg (fun _ : Fin g => r) f
    refine (polyradiusGaussNorm_add_le_max (fun _ => hr) (m1 x) (m2 x)).trans (max_le ?_ ?_)
    · have h1 : polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * la :=
        hdfb.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hla hG)
      have h2 : 0 ≤ K * la ^ k := mul_nonneg hK (pow_nonneg hla0 k)
      calc polyradiusGaussNorm (fun _ : Fin g => r) (((⇑na)^[k] (d f • v)) x)
          ≤ polyradiusGaussNorm (fun _ : Fin g => r) (d f) * K * la ^ k := b1 x
        _ = polyradiusGaussNorm (fun _ : Fin g => r) (d f) * (K * la ^ k) := by ring
        _ ≤ (polyradiusGaussNorm (fun _ : Fin g => r) f * la) * (K * la ^ k) := mul_le_mul_of_nonneg_right h1 h2
        _ = polyradiusGaussNorm (fun _ : Fin g => r) f * K * la ^ (k + 1) := by ring
    · exact (b2 x).trans (le_of_eq (by ring))

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
