import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Telescoping
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LargeElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.Units

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IdeleLocalComponents
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem q_ge (hs : St_sim) (k : Type) [Field k] [NumberField k] (v : Pl k) : 2 ≤ q v := by
  obtain ⟨⟨l, f, hl⟩, -, -⟩ := hs k
  obtain ⟨hp, hf, hq, -⟩ := hl v
  rw [hq]
  have h2 : (2 : ℝ) ≤ l v := by exact_mod_cast hp.two_le
  calc (2 : ℝ) ≤ (l v : ℝ) := h2
    _ = (l v : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (l v : ℝ) ^ f v := pow_le_pow_right₀ (by linarith) hf

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem smallM (A : AdeleComponentProperties k) (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (c : Pl k → ℝ) :
    ∃ M : (Ad k)ˣ, IsIntegralAdele₂ M.val ∧ ∀ v ∈ S, ‖pv v M.val‖ * c v ≤ 1 := by
  have hy : ∀ v, ∃ y : v.adicCompletion k, y ≠ 0 ∧ max (c v) 1 ≤ ‖y‖ := fun v =>
    GeneralLinearForms.Proofs₂.IdeleCompactness.exists_ne_zero_le_norm_adicCompletion A v (hq v) _
  choose y hy0 hyc using hy
  have hfin : ∀ g : ∀ v : Pl k, v.adicCompletion k, (∀ v ∉ S, g v = 1) → ∀ᶠ v in cofinite, ‖g v‖ ≤ 1 := fun g hg =>
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by
      by_contra h; exact hv (by rw [hg v h, norm_one]))
  obtain ⟨x, hx1, hxv⟩ := A.ex 1 (fun v => if v ∈ S then (y v)⁻¹ else 1)
    (hfin _ fun v hv => by simp only [if_neg hv])
  obtain ⟨x', hx1', hxv'⟩ := A.ex 1 (fun v => if v ∈ S then y v else 1)
    (hfin _ fun v hv => by simp only [if_neg hv])
  have hxx : x * x' = 1 := A.ext _ _ (by rw [map_mul, hx1, hx1', mul_one, map_one]) fun v => by
    rw [map_mul, hxv, hxv', map_one]
    split_ifs
    · exact inv_mul_cancel₀ (hy0 v)
    · exact mul_one 1
  refine ⟨⟨x, x', hxx, by rw [mul_comm]; exact hxx⟩, fun v => ?_, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [hxv]
    split_ifs
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ ((le_max_right _ _).trans (hyc v))
    · simp
  · show ‖pv v x‖ * c v ≤ 1
    rw [hxv, if_pos hv, norm_inv]
    have h1 : 0 < ‖y v‖ := norm_pos_iff.2 (hy0 v)
    rw [inv_mul_le_iff₀ h1, mul_one]
    exact (le_max_left _ _).trans (hyc v)

theorem one_le_torusHeight {K : Type} [NormedField K] (t : Fin n → Kˣ) : 1 ≤ hgt t := by
  calc (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) := by simp
    _ ≤ hgt t := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => one_le_maxInv_of_pos (npos (t j))

theorem loc {v : Pl k} {W : GL (Fin n) (v.adicCompletion k) → ℂ} {r : ℕ} {c B : ℝ}
    (hW : IsLocallyGaugeBounded v W r c B) (R : ℕ) (hR : r ≤ R) (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n) (hy : Uni y)
    (ho : gv v o ∈ KO v n) (j0 : Fin n) (h0 : t j0 = 1) :
    ‖W (gv v (y * dg t * o))‖ ≤ max B 1 * ∏ i : Fin n with i.val + 1 < n, mx ‖pv v (rt t i).val‖ ^ (n * R) ∧
      (W (gv v (y * dg t * o)) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → ‖pv v (rt t i).val‖ ≤ c) := by
  set tv : Fin n → (v.adicCompletion k)ˣ := fun j => Units.map (pv v).toMonoidHom (t j) with htv
  have hg : gv v (y * dg t * o) = gv v y * dg tv * gv v o := by
    rw [map_mul, map_mul, GeneralLinearForms.Proofs₂.MirabolicFactorization.localComponent_diagonalUnits]
  have hu : Uni (gv v y) := fun a b hab => by
    show pv v (y.val a b) = _
    rw [hy a b hab]; split_ifs <;> simp
  have hrt : ∀ i, (rt tv i).val = pv v (rt t i).val := fun i => by
    rw [htv, ← GeneralLinearForms.Proofs₂.MirabolicFactorization.unitsMap_root]; rfl
  have h0' : tv j0 = 1 := by simp only [htv, h0, map_one]
  obtain ⟨h1, h2⟩ := hW (gv v y) tv (gv v o) hu ho
  rw [hg]
  have hge := one_le_torusHeight tv
  have hB1 : 0 ≤ max B 1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨?_, fun hne i hi => by rw [← hrt]; exact h2 hne i hi⟩
  calc ‖W (gv v y * dg tv * gv v o)‖ ≤ B * hgt tv ^ r := h1
    _ ≤ max B 1 * hgt tv ^ R :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hge hR) (pow_nonneg (zero_le_one.trans hge) _) hB1
    _ ≤ max B 1 * (∏ i : Fin n with i.val + 1 < n, mx ‖(rt tv i).val‖ ^ n) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hge) (torusHeight_le_prod_maxInv_pow tv j0 h0') R) hB1
    _ = _ := by
        rw [← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hrt, ← pow_mul]
end

end GeneralLinearForms.GodementJacquet.IdeleLocalComponents
