import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.GaussNormOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdSixC2SecResValV3_main (hRU : Api_RedUnit5G.{0}) : CRdSixC2SecResValV3Stmt := by
  intro A K Kb _ _ _ _ O _ S hset R n hn f H D hf0 hfD Wb
  classical
  have : IsAlgClosed A := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hBE := CBaseT_base A K R.Gr.fun_F
  have hBk := CBaseT_base (IsLocalRing.ResidueField O) Kb R.Gr.isFunField_reduction
  have hall : AllDegOne A K := hBE.2.2.2.2.2.1
  have hallB : ∀ W : HPlace (IsLocalRing.ResidueField O) Kb, W.deg = 1 := hBk.2.2.2.2.2.1
  have : Infinite (HPlace (IsLocalRing.ResidueField O) Kb) := hBk.2.2.2.2.1
  obtain ⟨W', hW'⟩ := exists_ne Wb
  obtain ⟨P1, hP1⟩ := exists_redPt2_eq hRU hset hall R.Gr R.nd R.h W'
  obtain ⟨γ, hγ⟩ := hBk.1
  set N : ℕ := (2 * (γ : ℤ) + 1 - HDiv.deg D).toNat with hN
  have hNle : 2 * (γ : ℤ) + 1 - HDiv.deg D ≤ N := Int.self_le_toNat _
  set X : HDiv A K := D + N • Finsupp.single P1 (1 : ℤ) with hX
  have hdegX : 2 * (γ : ℤ) + 1 ≤ HDiv.deg X := by
    have e : HDiv.deg X = HDiv.deg D + N := by
      rw [hX, ← degHom_eq_hDiv_deg, map_add, map_nsmul, degHom_eq_hDiv_deg,
        degHom_eq_hDiv_deg, hDiv_deg_single_of_forall_deg_one hall]
      simp
    rw [e]; omega
  set Xb := R.Gr.redDiv2 R.h X with hXb
  have hdXb : HDiv.deg Xb = HDiv.deg X := deg_redDiv2_eq_deg R.Gr R.h hall hallB X
  have hdXb1 : HDiv.deg (Xb - Finsupp.single Wb (1 : ℤ)) = HDiv.deg X - 1 := by
    rw [← degHom_eq_hDiv_deg, map_sub, degHom_eq_hDiv_deg, degHom_eq_hDiv_deg,
      hDiv_deg_single_of_forall_deg_one hallB, hdXb]
  have r1 := riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_algClosed R.Gr.isFunField_reduction γ hγ Xb (by omega)
  have r2 := riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_algClosed R.Gr.isFunField_reduction γ hγ
    (Xb - Finsupp.single Wb (1 : ℤ)) (by omega)
  have hpos : 0 < Module.finrank (IsLocalRing.ResidueField O)
      (LSp (Xb - Finsupp.single Wb (1 : ℤ))) := by omega
  have : Module.Finite (IsLocalRing.ResidueField O) (LSp (Xb - Finsupp.single Wb (1 : ℤ))) :=
    Module.finite_of_finrank_pos hpos
  have hnle : ¬ LSp Xb ≤ LSp (Xb - Finsupp.single Wb (1 : ℤ)) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨ub, hub, hubn⟩ := SetLike.not_le_iff_exists.1 hnle
  have hub0 : ub ≠ 0 := by
    rintro rfl
    exact hubn (Submodule.zero_mem _)
  obtain ⟨u, huL, huA, hured⟩ :=
    exists_mem_lSp_red_eq hset hall R.Gr R.nd R.h γ hγ X (by omega) ub hub
  have hrf : R.Gr.red u ≠ 0 := hured ▸ hub0
  obtain ⟨hu0, Du, hDu, hDub⟩ := exists_isDivOf_red_redDiv2 hset hall R.Gr R.nd R.h huA hrf
  rw [hured] at hDub
  have hZ : ∀ P, 0 ≤ X P + Du P := PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hBE.2.1 (inL_of_mem_LSp₂ huL) hDu
  have hW0 : Xb Wb + R.Gr.redDiv2 R.h Du Wb = 0 :=
    CRdSixC2SecResValV3_edge hBk.2.1 hDub hub Wb hubn
  have hD1 : ∀ P : HPlace A K, R.Gr.RedAt P Wb → (D + Du) P = 0 := by
    intro P hPW
    have hpt : R.Gr.redPt2 R.h P (hall P) = Wb := redPt2_eq_of_redAt R.Gr R.h (hall P) hPW
    have hle := apply_le_redDiv2_apply_redPt2 R.Gr R.h hall (X + Du) (fun V => by simpa using hZ V) P
    rw [hpt, map_add, ← hXb] at hle
    have hR : (Xb + R.Gr.redDiv2 R.h Du) Wb = 0 := by rw [Finsupp.add_apply]; exact hW0
    rw [hR] at hle
    have hadd : (X + Du) P = X P + Du P := Finsupp.add_apply X Du P
    have hge := hZ P
    have hne : P1 ≠ P := by
      rintro rfl
      exact hW' (hpt.symm.trans hP1).symm
    have hXP : X P = D P := by
      rw [hX, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, if_neg hne]
      simp
    rw [Finsupp.add_apply]
    omega
  set w := f * u ^ n with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf0 (pow_ne_zero _ hu0)
  obtain ⟨c, hc⟩ := R.Gr.val_surj w
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hw0 ((Valuation.zero_iff _).1 hc)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hn
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hd
    exact inv_ne_zero hc0 hd.symm
  have hprod : f * (algebraMap A K d * u) ^ n = w * algebraMap A K c⁻¹ := by
    rw [hw, mul_pow, ← map_pow, hd]
    ring
  refine ⟨algebraMap A K d * u, mul_ne_zero ((map_ne_zero _).2 hd0) hu0, D + Du, ?_, ?_, hD1⟩
  · rw [hprod, map_mul, hc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  · have h := isDivOf_mul₃ hfD (isDivOf_pow₃ (isDivOf_mul₃ (isDivOf_algebraMap (K := A) (F := K) hd0) hDu) n)
    have e : H + (n : ℤ) • D + n • (0 + Du) = H + (n : ℤ) • (D + Du) := by
      rw [zero_add, smul_add, ← natCast_zsmul]
      abel
    rwa [e] at h

end G
end PadicSections

end
