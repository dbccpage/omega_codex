import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.GaloisTwist
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.FiniteExtensions.Compositum
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Uniformizer
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Basic
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)}

theorem ck_norm_prime_lt_one (C : PolarGapLaurentChart D ℂ_[l] K) : ‖(l : K)‖ < 1 :=
  norm_natCast_lt_one_of_Lr C.toLr (by
    rw [PadicSections.G.CyclotomicUniformizerNorm.norm_l]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt))

theorem exists_norm_le_lt_one_of_finite_ext (hAxV : AxV) (K0 : FinitePadicSubfield l) : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ a ∈ K0.1, ‖a‖ < 1 → ‖a‖ ≤ δ := by
  obtain ⟨e, he, h⟩ := hAxV l K0 0 zero_lt_one
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨(l : ℝ) ^ (-(1 : ℝ) / e), by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg hl1 (div_neg_of_neg_of_pos (by norm_num) he'), fun a ha h1 => ?_⟩
  by_cases a0 : a = 0
  · rw [a0, norm_zero]; positivity
  obtain ⟨z, hz⟩ := h a a0 (fun σ hσ => by rw [hσ.2 a ha, sub_self, norm_zero, zero_mul])
  rw [hz] at h1 ⊢
  have hzneg : z < 0 := by
    by_contra hc
    push Not at hc
    have : (0 : ℝ) ≤ (z : ℝ) / e := div_nonneg (by exact_mod_cast hc) he'.le
    exact absurd h1 (not_lt.mpr (Real.one_le_rpow hl1.le this))
  apply Real.rpow_le_rpow_of_exponent_le hl1.le
  have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
  exact div_le_div_of_nonneg_right this he'.le

theorem eq_zero_of_inertia_invariant (hN1 : N1) (hN2 : N2) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (hAxV : AxV) {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]
    {P : HeightTwoPeriodRing k ρ f R} (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (x : C.toCe.Z l)
    (hx : HoldsOnOpenSubgroup₂ fun σ => IsInertiaElement₄ k σ → V.g σ x = x) : x = 0 := by
  obtain ⟨k', hk'⟩ := hx
  set K0 := FiniteExtensionCompositum k k'
  have hl := (Fact.out : l.Prime)
  have hlK := ck_norm_prime_lt_one C
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hnf : ∀ n, ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ C.toCe.at x n = C.toCe.cl (1 + z) := fun n => by
    obtain ⟨z, h1, h2, -, h4⟩ := (((hN1 K C.toCe).2.2 1 zero_le_one).1 (C.toCe.at x n)).mp (x.1 n).2
    exact ⟨z, h1, h2, h4⟩
  choose z hzh hz1 hzx using hnf
  have hunit : ∀ m, IsUnit (1 + z m) := fun m => by
    obtain ⟨v, -, hv, -, -⟩ := (hN1 K C.toCe).1 (1 + z m) (by simpa [U1] using hz1 m)
    exact IsUnit.of_mul_eq_one _ hv
  have hfix : ∀ n j i, ∀ σ, IsInertiaElement₄ K0 σ → σ (C.co (z n) j i) = C.co (z n) j i := by
    intro n j i σ hσ
    have hσK : IsIsometryFixingField K0 σ := hσ.1
    have hσk : IsIsometryFixingField k σ := Gk_left_of_compositum hσK
    have hσk' : IsIsometryFixingField k' σ := Gk_right_of_compositum hσK
    have hgx : V.g σ x = x := hk' σ hσk' ⟨hσk, hσ.2⟩
    obtain ⟨ψ, hψ⟩ := exists_ringHom_co_eq_galois C hσk
    obtain ⟨hψn, hMo, hψh⟩ := galois_twist_isometry_and_compat C V.md.1 hσk ψ hψ
    obtain ⟨ψQ, hψQ, hψG⟩ := exists_induced_classMap_filtered C.toCe C.toCe ψ hMo
    obtain ⟨y, hy⟩ := exists_tower_at_eq_map C.toCe ψQ (hψG 1) x
    have hyn : ∀ m, C.toCe.at y m = C.toCe.cl (ψ (1 + z m)) := fun m => by
      rw [hy, hzx, hψQ _ (hunit m)]
    have hLf := V.md.2.2.2.2 σ hσk
    have hxy : x = y := by
      refine compatibleSeq_eq_of_sub_mem_filtration hN2 C.toCe hl hlK hρ0 hρ1 x y fun m => ?_
      have := hLf x m (1 + z m) (ψ (1 + z m)) (by simpa [U1] using hz1 m) (hzx m) (fun j i => by
        rw [hψ, sub_self, norm_zero]; exact hρ0)
      rw [show (V.g σ).toAddMonoidHom x = x from hgx] at this
      rw [hyn m]
      exact this
    have hcl : C.toCe.cl (1 + z n) = C.toCe.cl (1 + ψ (z n)) := by
      rw [← hzx, ← map_one ψ, ← map_add, ← hyn, hxy]
    have hd := (((hN1 K C.toCe).2.2 0 le_rfl).2 (z n) (ψ (z n)) (hzh n) (hψh _ (hzh n)) (hz1 n)
      (by rw [hψn]; exact hz1 n)).mp (by rw [hcl, sub_self]; exact zero_mem _)
    have hzz : ψ (z n) = z n := (sub_eq_zero.mp (norm_le_zero_iff.mp hd)).symm
    rw [← hψ, hzz]
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_norm_le_lt_one_of_finite_ext hAxV K0
  have hIV := inertiaFixedNormMemBase_of hAx
  have hxδ : ∀ n, C.toCe.at x n ∈ C.toCe.G δ := fun n => by
    have hzδ : ‖z n‖ ≤ δ := (C.nr (z n) δ hδ0).2 fun j i => by
      obtain ⟨a, ha, hna⟩ := hIV l K0 _ (hfix n j i)
      rw [hna]
      exact hδ a ha (by rw [← hna]; exact lt_of_le_of_lt (norm_co_le_norm C.toLr (z n) j i) (hz1 n))
    rw [hzx n]
    exact (((hN1 K C.toCe).2.2 δ hδ0).1 _).mpr ⟨z n, hzh n, hz1 n, hzδ, rfl⟩
  exact compatibleSeq_eq_of_sub_mem_filtration hN2 C.toCe hl hlK hδ0 hδ1 x 0 fun n => by
    have h0 : C.toCe.at (0 : C.toCe.Z l) n = 0 := rfl
    rw [h0, sub_zero]
    exact hxδ n

end PadicSections.G.LocalCurveModels
