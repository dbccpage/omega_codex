import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.ModerateGrowthTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockZetaTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) {n : ℕ} {H : Type} [Group H]
theorem localGodementJacquetZeta_zero (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (s : ℂ) : LocalGodementJacquetZeta μ j Ψ (0 : H → ℂ) s = 0 := by
  funext g; simp [LocalGodementJacquetZeta]
theorem localGodementJacquetZeta_smul (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (c s : ℂ) : LocalGodementJacquetZeta μ j Ψ (c • Φ) s = c • LocalGodementJacquetZeta μ j Ψ Φ s := by
  funext g
  simp only [LocalGodementJacquetZeta, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext x
  split_ifs <;> ring
theorem localGodementJacquetZeta_sum (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (s : ℂ) (P : (H → ℂ) → Prop)
    (hlin : ∀ (c : ℂ) Φ Φ', P Φ → P Φ' → LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s)
    {ι : Type} (hP : ∀ (t : Finset ι) (c : ι → ℂ) (F : ι → H → ℂ), (∀ q, P (F q)) → P (∑ q ∈ t, c q • F q))
    (t : Finset ι) (c : ι → ℂ) (F : ι → H → ℂ) (hF : ∀ q, P (F q)) :
    LocalGodementJacquetZeta μ j Ψ (∑ q ∈ t, c q • F q) s = ∑ q ∈ t, c q • LocalGodementJacquetZeta μ j Ψ (F q) s := by
  induction t using Finset.induction_on with
  | empty => simpa using localGodementJacquetZeta_zero μ j Ψ s
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin _ _ _ (hF a) (hP t c F hF), ih]
theorem localGodementJacquetZeta_iterated {i l : ℕ} (j : GL (Fin (i + l)) K →* H) (j₁ : GL (Fin i) K →* H) (j₂ : GL (Fin l) K →* H)
    (h : ∀ a d, j (bl a d) = j₂ d * j₁ a) (κ : GL (Fin (i + l)) K) (A : Mx i K → ℂ) (D : Mx l K → ℂ) (Θ : H → ℂ) (s₁ s₂ : ℂ) (g : H) :
    LocalGodementJacquetZeta μ (MonoidHom.id _) D (fun d => LocalGodementJacquetZeta μ (MonoidHom.id _) A (fun a => Θ (g * j (bl a d * κ))) s₁ 1) s₂ 1 =
      LocalGodementJacquetZeta μ j₂ D (LocalGodementJacquetZeta μ j₁ A (fun g => Θ (g * j κ)) s₁) s₂ g := by
  simp only [LocalGodementJacquetZeta, one_mul, MonoidHom.id_apply, map_mul, h, mul_assoc]
end

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}
theorem pairingCondition_rightTranslate {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (h : PP z c Θ) (y : G k (i + l)) : PP z c (fun g => Θ (g * y)) :=
  ⟨fun x g => by simp only [mul_assoc, h.1], fun γ γ' g => by simp only [mul_assoc, h.2.1], fun g => by simp only [mul_assoc, h.2.2]⟩
theorem pairingCondition_localZeta {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) {m : ℕ} (j : GL (Fin m) K →* G k (i + l)) (Ψ : Mx m K → ℂ) (s : ℂ)
    {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (h : PP z c Θ) : PP z c (LocalGodementJacquetZeta μ j Ψ Θ s) := by
  refine ⟨fun x g => by simp only [LocalGodementJacquetZeta, mul_assoc, h.1], fun γ γ' g => by simp only [LocalGodementJacquetZeta, mul_assoc, h.2.1], fun g => ?_⟩
  simp only [LocalGodementJacquetZeta, mul_assoc, h.2.2]
  rw [← integral_const_mul]
  congr 1; funext x
  split_ifs <;> ring
variable [AdeleTopologyProperties k]
theorem dn_congr {w y : ℝ} {e : G k i → ℂ} {F F' : G k (i + l) → ℂ} {d : G k l} (h : ∀ a, F (bl a d) = F' (bl a d)) :
    dn w y e F d = dn w y e F' d := by
  unfold dn dnI; simp only [h]
theorem blockPairing_sum_right {w y : ℝ} {e : G k i → ℂ} {d : G k l} {ι : Type} (t : Finset ι) (c : ι → ℂ) (F : ι → G k (i + l) → ℂ)
    (hI : ∀ r, Integrable (dnI y e (F r) d) (mb k i w)) :
    dn w y e (∑ r ∈ t, c r • F r) d = ∑ r ∈ t, c r * dn w y e (F r) d := by
  unfold dn
  have h1 : dnI y e (∑ r ∈ t, c r • F r) d = fun a => ∑ r ∈ t, c r * dnI y e (F r) d a := by
    funext a
    simp only [dnI, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1, integral_finsetSum _ (fun r _ => (hI r).const_mul _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul]; ring
theorem blockPairing_sum_left {w y : ℝ} {Θ : G k (i + l) → ℂ} {d : G k l} {ι : Type} (t : Finset ι) (c : ι → ℂ) (f : ι → G k i → ℂ)
    (hI : ∀ r, Integrable (dnI y (f r) Θ d) (mb k i w)) :
    dn w y (∑ r ∈ t, c r • f r) Θ d = ∑ r ∈ t, c r * dn w y (f r) Θ d := by
  unfold dn
  have h1 : dnI y (∑ r ∈ t, c r • f r) Θ d = fun a => ∑ r ∈ t, c r * dnI y (f r) Θ d a := by
    funext a
    simp only [dnI, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1, integral_finsetSum _ (fun r _ => (hI r).const_mul _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul]; ring
theorem blockPairing_smul_left {w y : ℝ} {Θ : G k (i + l) → ℂ} (c : ℂ) (e : G k i → ℂ) : dn w y (c • e) Θ = c • dn w y e Θ := by
  funext d
  simp only [dn, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← integral_const_mul]
  congr 2; funext a
  simp only [dnI, Pi.smul_apply, smul_eq_mul]; ring
end

end GeneralLinearForms.GodementJacquet.BlockZetaTerms
