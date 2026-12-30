import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.TwistedLevel
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.OrdinaryParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

theorem sum_k {N : ℕ} (hN : 1 ≤ N) (F : ℕ → ℝ) :
    ∑ k : Fin N with k.val < N - 1, F k.val = ∑ j ∈ Finset.range (N - 1), F j := by
  refine Finset.sum_bij' (fun k _ => k.val) (fun j hj => ⟨j, by rw [Finset.mem_range] at hj; omega⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro k hk; simpa using hk
  · intro j hj; simpa using hj

theorem sum_lin (b : ℝ) : ∀ M : ℕ, ∑ j ∈ Finset.range M, (b - j) = M * b - M * ((M : ℝ) - 1) / 2
  | 0 => by simp
  | M + 1 => by rw [Finset.sum_range_succ, sum_lin b M]; push_cast; ring

theorem th_eq (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) : ∃ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (Str D w → σ' = σ) ∧
    (¬ Str D w → IsThTw σ σ') ∧ ∃ e : σ'.V ≃ₗ[ℂ] σ.V, ∀ g v, e (σ'.π g v) = σ.π (localThetaTwist D w g) (e v) := by
  by_cases hs : Str D w
  · refine ⟨σ, fun _ => rfl, fun h => absurd hs h, LinearEquiv.refl ℂ σ.V, fun g v => ?_⟩
    rw [localThetaTwist, if_pos hs]
    rfl
  · refine ⟨thIrr σ, fun h => absurd h hs, fun _ => thIrr_tw σ, LinearEquiv.refl ℂ σ.V, fun g v => ?_⟩
    rw [localThetaTwist, if_neg hs]
    rfl

theorem tau_t {π : w.adicCompletion D.K} (ϖ : (LocalCorrespondence.lf w).Kˣ) (hϖ : (ϖ : (LocalCorrespondence.lf w).K) = π)
    (t : GL (Fin D.N) (w.adicCompletion D.K))
    (ht : t.val = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w then π else π⁻¹)) :
    localThetaTwist D w t = ArtinGalois.CyclicBaseChangeInputs.lp (D.N - 1) ϖ := by
  have hl : ∀ a : Fin D.N, a.val < D.N - 1 ↔ a ≠ lastIndex₂ D := by
    intro a
    have := a.isLt
    rw [Ne, Fin.ext_iff, show (lastIndex₂ D).val = D.N - 1 from rfl]
    omega
  by_cases hs : Str D w
  · rw [localThetaTwist, if_pos hs]
    apply Units.ext
    show t.val = _
    rw [ht]
    simp only [if_pos hs, ArtinGalois.CyclicBaseChangeInputs.lp, ArtinGalois.CyclicBaseChangeInputs.diagonalGL₂]
    congr 1
    funext a
    by_cases ha : a = lastIndex₂ D
    · simp [hl, ha]
    · simp [hl, ha, hϖ]
  · have h1 : t = inverseTransposeHom₄ (ArtinGalois.CyclicBaseChangeInputs.lp (x := LocalCorrespondence.lf w) (n := D.N) (D.N - 1) ϖ) := by
      apply Units.ext
      show t.val = Matrix.transpose ((ArtinGalois.CyclicBaseChangeInputs.lp (x := LocalCorrespondence.lf w) (n := D.N) (D.N - 1) ϖ)⁻¹ : GL (Fin D.N) (LocalCorrespondence.lf w).K).val
      rw [ht]
      simp only [if_neg hs, ArtinGalois.CyclicBaseChangeInputs.lp, ArtinGalois.CyclicBaseChangeInputs.diagonalGL₂]
      show _ = Matrix.transpose (Matrix.diagonal _)
      rw [Matrix.diagonal_transpose]
      congr 1
      funext a
      by_cases ha : a = lastIndex₂ D
      · simp [hl, ha]
      · simp [hl, ha, hϖ]
    rw [localThetaTwist, if_neg hs, h1]
    exact th_th' _

end ArtinGaloisProofs.OrdinaryPartLine

open ArtinGaloisProofs.OrdinaryPartLine ArtinGalois.Fam DworkFamily.St in
theorem ArtinGalois.Fam.ordinaryLocalLineOrZero_holds : ArtinGalois.Fam.OrdinaryLocalLineOrZero := by
  unfold ArtinGalois.Fam.OrdinaryLocalLineOrZero
  intro h42 hGen hTw hstrongMultOne hL hIntg hGK B D c _ _ n χ f φ hfin hm _ hcusp hsph hev hwt πU hπU
  obtain ⟨c0, hc0, hlevel⟩ := exists_c0 χ hfin hm
  refine ⟨c0, fun cc hcc w hp σ hloc Uw hUw t Tz ht hT => ?_⟩
  obtain ⟨v, hv, hov⟩ := w.2
  have h : ∃ v : D.P, PlaceLiesAbove w.1 v.1 := ⟨⟨v, hv⟩, hov⟩
  have hN7 : 7 ≤ D.N := B.h7
  have hNb : D.N = 2 * B.b + 1 := B.hp
  have hc1 : 1 ≤ cc := hc0.trans hcc
  have hπ0 : πU w ≠ 0 := (p_split hp (hπU w)).1
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (LocalCorrespondence.lf w.1).Kˣ, (ϖ : (LocalCorrespondence.lf w.1).K) = πU w := ⟨Units.mk0 _ hπ0, rfl⟩
  have hu : RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v ϖ := by
    show Valued.v (ϖ : (LocalCorrespondence.lf w.1).K) = _
    rw [hϖ]; exact hπU w
  let χw := extChi hu (Psi χ h) (Psi_one χ h) (Psi_mul χ h)
  have hw : ∀ z : (LocalCorrespondence.lf w.1).K, Valued.v z = 1 → χw z = Psi χ h z := fun z hz => extChi_unit hu _ _ _ hz
  have hχ : ArtinGalois.CyclicBaseChangeInputs.IsChi cc ϖ χw := by
    refine ⟨hu, extChi_pi hu _ _ _, fun u hu1 => ?_⟩
    have hu2 : Valued.v (u - 1) ≤ WithZero.exp (-(cc : ℤ)) := by
      refine hu1.trans (le_of_eq ?_)
      rw [map_pow, show Valued.v (ϖ : (LocalCorrespondence.lf w.1).K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_nsmul]
      simp
    have hv1 : Valued.v u = 1 := by
      have h2 : Valued.v (u - 1) < Valued.v (1 : (LocalCorrespondence.lf w.1).K) := by
        rw [map_one, ← WithZero.exp_zero]
        exact hu2.trans_lt (WithZero.exp_lt_exp.2 (by omega))
      have h3 := Valuation.map_add_eq_of_lt_left _ h2
      rw [add_sub_cancel, map_one] at h3
      exact h3
    rw [hw u hv1]
    exact hlevel w.1 w.2 h u hv1 (hu2.trans (WithZero.exp_le_exp.2 (by omega)))
  obtain ⟨σ', hs1, hs2, e, he⟩ := th_eq (D := D) σ
  have hgen' : σ'.Generic := by
    by_cases hs : Str D w.1
    · rw [hs1 hs]; exact hGen _ _ _ _ _ hcusp hloc
    · exact hTw _ _ _ _ (hs2 hs) (hGen _ _ _ _ _ hcusp hloc)
  have hStr : Str D w.1 ↔ D.AbP w.1 := by rw [Str, if_pos hp]
  obtain ⟨hCC, hint⟩ := hIntg B D φ hcusp hsph hwt w.1 w.2 σ hloc σ' hs1 hs2 cc ϖ χw hc1 hχ
  let s : Fin D.N → ℝ := fun k => -(1 / (w.1.asIdeal.ramificationIdx ℤ : ℝ)) *
    ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w.1}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
  have hs : ∀ k : Fin D.N, s k = -((fw w.1 : ℝ) * ((B.κ : ℝ) * ((B.b : ℝ) - k.val))) := s_eq hL hp
  have hSm : ∑ k : Fin D.N with k.val < D.N - 1, s k = -((fw w.1 : ℝ) * (B.κ * B.b)) := by
    simp only [hs]
    rw [sum_k (by omega) (fun j => -((fw w.1 : ℝ) * ((B.κ : ℝ) * ((B.b : ℝ) - j)))), Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_lin, show D.N - 1 = 2 * B.b by omega]
    push_cast; ring
  have hSN : ∑ k : Fin D.N with k.val < D.N, s k = 0 := by
    rw [Finset.filter_true_of_mem fun k _ => k.isLt]
    simp only [hs]
    rw [Fin.sum_univ_eq_sum_range (fun j => -((fw w.1 : ℝ) * ((B.κ : ℝ) * ((B.b : ℝ) - j)))),
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_lin, hNb]
    push_cast; ring
  have hvq := val_q (w := w.1) hL hp
  have hfw : (0 : ℝ) < fw w.1 := by exact_mod_cast residue_degree_above_p_pos w.1
  have hgap : ∀ k k' : Fin D.N, k.val + 1 = k'.val → s k + 2 * ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w.1).q : ℂ) ≤ s k' := by
    intro k k' hk
    rw [hs, hs, hvq, ← hk]
    have hκ : (2 : ℝ) ≤ B.κ := by exact_mod_cast B.hκ
    push_cast
    nlinarith
  let v0 : ℝ := ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w.1).q : ℂ) * (((D.N : ℝ) - 1) / 2) +
    ∑ k : Fin D.N with k.val < D.N - 1, s k
  have hv0 : v0 = (fw w.1 : ℝ) * ((1 - B.κ) * B.b) := by
    simp only [v0, hvq]
    rw [hSm, show (D.N : ℝ) = 2 * B.b + 1 by exact_mod_cast hNb]
    ring
  let P : Set ℂ := {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)‖}
  have hp1 : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
  have hnl := norm_lowestWeightEigenvalue (w := w.1) hL hp (hπU w)
  have h0 : (0 : ℂ) ∉ P := by
    simp only [P, Set.mem_setOf_eq, map_zero, norm_zero, hnl]
    exact (Real.rpow_pos_of_pos (by linarith) _).ne
  have hP : ∀ a : ℂ, a ≠ 0 → (a ∈ P ↔ ArtinGalois.ParahoricJacquetModule.val B.iC a = v0) := by
    intro a ha
    have hpos : 0 < ‖B.iC.symm a‖ := norm_pos_iff.2 ((map_ne_zero _).2 ha)
    simp only [P, Set.mem_setOf_eq, hnl, ArtinGalois.ParahoricJacquetModule.val, hv0]
    rw [neg_eq_iff_eq_neg, Real.logb_eq_iff_rpow_eq (by linarith) hp1.ne' hpos]
    exact eq_comm
  have hE := hev.1
  obtain ⟨hmain, hbot⟩ := local_main (x := LocalCorrespondence.lf w.1) (by omega : 1 ≤ D.N) σ σ' (localThetaTwist D w.1) (localThetaTwist_involutive w.1) e he hχ hc1
    Uw (fun g => by rw [← SetLike.mem_coe, hUw]; exact level_iff hm hE h w.2 hc1 hχ hw g)
    Tz t (tau_t ϖ hϖ t ht) hT (NebentypusEigenspace f cc w.1 σ Uw) (fun v => mem_nebentypusEigenspace hm hE h w.2 hc1 hχ hw σ Uw v)
    (ArtinGalois.ParahoricJacquetModule.val B.iC) v0 P h0 hP
  have hdual : ¬ D.AbP w.1 → σ.IsDual σ' := fun hs' => hGK _ _ _ _ (hs2 (mt hStr.1 hs'))
  have hsame : D.AbP w.1 → σ' = σ := fun hs' => hs1 (hStr.2 hs')
  have hcu : IsAlmostSphericalCuspForm φ := ⟨hcusp, hsph⟩
  have key : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ Φ : (LocalCorrespondence.lf w.1).W,
      (a (LocalCorrespondence.lf w.1) Φ : (LocalCorrespondence.lf w.1).K) = ϖ →
      (IsOrdinaryParameter a χw Φ (r (LocalCorrespondence.lf w.1) D.N σ') ((fw w.1 : ℝ) * (B.κ * B.b)) →
        Module.finrank ℂ (Submodule.span ℂ {v | v ∈ ArtinGalois.ParahoricJacquetModule.InvertiblePartEigenspace σ' (D.N - 1) cc ϖ χw ∧ ∃ cz,
          ArtinGalois.ParahoricJacquetModule.val B.iC cz = v0 ∧ ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.centralBlockOperator σ' (D.N - 1) ϖ) cz v}) = 1) ∧
      (¬ IsOrdinaryParameter a χw Φ (r (LocalCorrespondence.lf w.1) D.N σ') ((fw w.1 : ℝ) * (B.κ * B.b)) →
        Submodule.span ℂ {v | v ∈ ArtinGalois.ParahoricJacquetModule.InvertiblePartEigenspace σ' (D.N - 1) cc ϖ χw ∧ ∃ cz,
          ArtinGalois.ParahoricJacquetModule.val B.iC cz = v0 ∧ ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.centralBlockOperator σ' (D.N - 1) ϖ) cz v} = ⊥) := by
    intro a ε r hIs Φ hΦ
    have H := h42 B.p B.iC a ε r hIs (LocalCorrespondence.lf w.1) D.N cc σ' hgen' (by omega) hc1 ϖ χw hχ Φ hΦ s
      (by rw [hvq]; exact hfw) hgap hCC hint
    have ht : (∑ k : Fin D.N with k.val < D.N, s k) - ∑ k : Fin D.N with k.val < D.N - 1, s k =
        (fw w.1 : ℝ) * (B.κ * B.b) := by rw [hSN, hSm]; ring
    rw [← ht]
    exact H
  constructor
  · intro hord
    obtain ⟨a, ε, r, hIs⟩ := hL.2.2.1
    obtain ⟨Φ, hΦ⟩ := (hIs.1 (LocalCorrespondence.lf w.1)).1 ϖ
    have hΦ' : (a (LocalCorrespondence.lf w.1) Φ : (LocalCorrespondence.lf w.1).K) = ϖ := congrArg Units.val hΦ
    have hy := parameter_ordinary_of_ordinary χ h hL hfin hm hp σ σ' hloc hsame hdual hIs (π := ϖ) (by rw [hϖ]; exact hπU w) Φ hΦ' χw hw hord
    exact hmain.trans ((key a ε r hIs Φ hΦ').1 hy)
  · intro hord
    by_contra hne
    refine hord (ordinary_of_parameter_ordinary χ h hL hfin hm hstrongMultOne hcu (by omega) hp σ σ' hloc hsame hdual (π := ϖ)
      (by rw [hϖ]; exact hπU w) χw hw fun a ε r hIs Φ hΦ => ?_)
    by_contra hno
    exact hne (hbot ((key a ε r hIs Φ hΦ).2 hno))
