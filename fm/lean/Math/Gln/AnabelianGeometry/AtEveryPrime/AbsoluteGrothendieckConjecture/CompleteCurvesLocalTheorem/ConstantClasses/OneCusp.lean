import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.WedgeLinearTerm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.KernelSpaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Matrix
open AbsoluteGrothendieck.L0 (Eqv Tors Hol val form)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel AbsoluteGrothendieck.ConstantClassPlane.Top

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem oneCusp_of_constantClassHypotheses_atEveryPrime (H : ConstantClassHypotheses₂AtEveryPrime p) (hPd : kernelIsLagrangianAtEveryPrime p) : One_Cut_atEveryPrime p := by
  intro X M z x g α β y hM hx hη hne
  obtain ⟨D, φ, c, hφ, hβ', hcw, hbot, hcH, hCC, hCv, hsp⟩ := exists_oneCusp_data_Kx_eq_span_atEveryPrime H z x hM hx hη hne
  have hF := W71.discFunctionProperties_holds₃ p
  have hC := H.1
  have hDi := H.2.2.1 X M z x
  obtain ⟨h1, h2⟩ := hPd _ _ D
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  have hβ : ∀ a, D.β a = φ (z.β a) := congrFun hβ'
  have hc0 : ∀ r, PowerSeries.coeff 0 (c r) = 0 := fun r => φ.injective (by
    have h := coeff_zero_cu0_atEveryPrime D r
    rwa [hcw, mapSeriesVector, PowerSeries.coeff_map, ← map_zero φ] at h)
  obtain ⟨j, hj⟩ : ∃ j, PowerSeries.coeff 1 (c j) ≠ 0 := (exists_coeff_one_cu0_ne_zero_atEveryPrime D).imp fun j h e => h (by
    rw [hcw, mapSeriesVector, PowerSeries.coeff_map, e, map_zero])
  obtain ⟨L, hL⟩ : ∃ L, L = (wedgeFixedVectorMap c).restrictScalars z.G.CC := ⟨_, rfl⟩
  rw [← hL] at hsp
  have hL' : ∀ v, L v = wg c v := fun v => hL ▸ rfl
  have := (hc.2.2.2.2.2.2.1 x).1
  have hrk : ∀ Q ≤ z.K x, Module.finrank D.K (Submodule.span D.K (mapSeriesVector φ '' (Q.map L :
      Set (Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂) → PowerSeries z.G.CC)))) = Module.finrank z.G.CC Q := fun Q hQ => by
    have : FiniteDimensional z.G.CC Q := Submodule.finiteDimensional_of_le hQ
    rw [(finrank_span_mapSeriesVector φ _).2, ← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext ?_)
    have h3 := hDi.2.2.1 v (hQ v.2) ⟨c j, fun e => hj (by rw [e, map_zero]), by
      rw [smul_eq_smul_of_wedge_eq_zero ((hL' v).symm.trans hv) j, hCC]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
    rwa [hbot] at h3
  have hm : D.m = z.m x := by
    rw [ConstantClassModuloVectorDataAtEveryPrime.m, hsp, PtAtEveryPrime.m, hbot, finrank_bot, Nat.sub_zero]; exact hrk _ le_rfl
  have hYK : z.CuspValuedAtZeroSections x ≤ z.K x := Submodule.span_le.mpr fun _ h => h.1
  have : FiniteDimensional z.G.CC (z.CuspValuedAtZeroSections x) := Submodule.finiteDimensional_of_le hYK
  have hCv1 : ∀ u ∈ z.Cv 1, u = 0 := fun u hu => by
    rw [hCv 1 ⟨⟨0, fun _ => by simp⟩, fun _ _ => rfl⟩, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    funext r
    rw [Pi.smul_apply, hf.2.2.2.2.1 _ (hcH r), ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, smul_zero,
      Pi.zero_apply]
  have hY0 : ∀ w ∈ z.CuspValuedAtZeroSections x, ∀ r, PowerSeries.constantCoeff (w r) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx => exact congrFun (hCv1 _ hx.2)
    | zero => simp
    | add a b _ _ ha hb => exact fun r => by simp [ha r, hb r]
    | smul c a _ ha => exact fun r => by simp [ha r]
  have hKY : D.WedgeVanishingKernel = Submodule.span D.K (mapSeriesVector φ '' ((z.CuspValuedAtZeroSections x).map L :
      Set (Fin (M.FreeModuleRank₂ * M.FreeModuleRank₂) → PowerSeries z.G.CC))) := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨a, b⟩ := (ce_memKerY_atEveryPrime D w).mp hw
      refine Submodule.span_mono (Set.image_mono ?_) (mem_span_image_of_coeff_eq_zero φ 1 ((z.K x).map L) w (hsp ▸ a) b)
      rintro _ ⟨⟨v, hv, rfl⟩, h3⟩
      obtain ⟨u, h4, h5⟩ := exists_X_smul_mem_span_constantCoeff_eq hc0 hj (hL' v ▸ h3)
      exact ⟨v, (hDi.2.2.2 v hv).mpr ⟨u, ⟨_, PowerSeries.X_ne_zero, hCC ▸ h4⟩, h5⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine (ce_memKerY_atEveryPrime D _).mpr ⟨hsp ▸ Submodule.subset_span ⟨_, ⟨v, hYK hv, rfl⟩, rfl⟩, fun r => ?_⟩
      rw [mapSeriesVector, PowerSeries.coeff_map, hL', wg, coeff_one_wedge_entry hc0]
      simp [hY0 v hv]
  have hr : Module.finrank D.K D.WedgeVanishingKernel = Module.finrank z.G.CC (z.CuspValuedAtZeroSections x) := by rw [hKY]; exact hrk _ hYK
  rw [hm, hr] at h1
  have hb0 : Module.finrank z.G.CC (z.CuspSections₂ x) = 0 := by rw [hbot, finrank_bot]
  simp only [PtAtEveryPrime.ky, PtAtEveryPrime.jk, hb0, Nat.sub_zero]
  refine ⟨h1.le, ?_⟩
  by_contra hne
  push Not at hne
  have hJY : ∀ k, z.CuspValuedAtTorsionSections k x ≤ z.CuspValuedAtZeroSections x := fun k w hw => by
    obtain ⟨a, b⟩ := mem_K_and_val_mem_Cv_of_mem_JK_atEveryPrime hF hC z x k hw
    refine Submodule.subset_span ⟨a, ?_⟩
    simp only [fun r => (hf.2.2.2.2.1 _ ((((hc.2.2.2.2.2.2.1 x).2.1 w).mp a).1.1 r)).symm]
    exact b 1 (fun _ => by simp)
  have hall : ∀ k, z.CuspValuedAtZeroSections x ≤ z.CuspValuedAtTorsionSections k x := fun k => by
    obtain ⟨l, hl, hl'⟩ := hne k
    have : z.CuspValuedAtTorsionSections l x = z.CuspValuedAtZeroSections x := Submodule.eq_of_le_of_finrank_le (hJY l) (by omega)
    exact this ▸ antitone_JK₂_atEveryPrime z x hl
  have hf' := D.hFun D.K D.io M.h D.β D.io_norm D.β_lin
  have hCc : ∀ c : D.K, Hol D.β (PowerSeries.C c) := fun c r _ =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [hβ, PtAtEveryPrime.β, form, AbsoluteGrothendieck.L0.expSeries_zero₅], fun _ _ => convergent_C r c⟩
  have h0 := h2 fun w hw ψ' hψ' q => by
    obtain ⟨ψ, hψ, hψψ⟩ := exists_tors_addChar_eq_map φ z.β ψ' (hβ' ▸ hψ')
    have hv : ∀ f, Hol z.β f → val D.β ψ' (PowerSeries.map φ f) = φ (val z.β ψ f) := fun f h =>
      valAt_map_eq₂ φ z.β hφ hψψ h ((hf.2.1 ψ hψ).2.1 f h)
        (hβ' ▸ (hf'.2.1 ψ' hψ').2.1 _ (hβ' ▸ hol_map_of_isometry φ hφ z.β h))
    have hm2 := (hf'.2.1 ψ' hψ').2.2
    have hadd : ∀ f g, Hol D.β f → Hol D.β g → Hol D.β (f + g) := fun f g a b t ht =>
      (hf'.1 t ht _ _ (a t ht) (b t ht)).1
    have hmul : ∀ f g, Hol D.β f → Hol D.β g → Hol D.β (f * g) := fun f g a b t ht =>
      (hf'.1 t ht _ _ (a t ht) (b t ht)).2.1
    rw [hKY] at hw
    refine And.right (a := Hol D.β (w q)) ?_
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨v, hv', rfl⟩, rfl⟩ := hy
      obtain ⟨k, hk⟩ := hψ.1
      have h3 := (mem_K_and_val_mem_Cv_of_mem_JK_atEveryPrime hF hC z x k (hall k hv')).2 ψ hk
      rw [hCv ψ hψ, Submodule.mem_span_singleton] at h3
      obtain ⟨a, h3⟩ := h3
      have hvH := (((hc.2.2.2.2.2.2.1 x).2.1 v).mp (hYK hv')).1.1
      have h4 : ∀ r, val D.β ψ' (PowerSeries.map φ (v r)) = φ a * val D.β ψ' (PowerSeries.map φ (c r)) := fun r => by
        rw [hv _ (hcH r), hv _ (hvH r), ← map_mul]
        exact congrArg φ (congrFun h3 r).symm
      have h5 : ∀ r, Hol D.β (PowerSeries.map φ (v r)) := fun r => hβ' ▸ hol_map_of_isometry φ hφ z.β (hvH r)
      have h6 : ∀ r, Hol D.β (PowerSeries.map φ (c r)) := fun r => hβ' ▸ hol_map_of_isometry φ hφ z.β (hcH r)
      have e : mapSeriesVector φ (L v) q = PowerSeries.map φ (v q.divNat) * PowerSeries.map φ (c q.modNat) + PowerSeries.C (-1) *
          (PowerSeries.map φ (v q.modNat) * PowerSeries.map φ (c q.divNat)) := by
        rw [mapSeriesVector, hL', wg]; simp [sub_eq_add_neg]
      have h7 := hmul _ _ (h5 q.divNat) (h6 q.modNat)
      have h8 := hmul _ _ (h5 q.modNat) (h6 q.divNat)
      rw [e]
      refine ⟨hadd _ _ h7 (hmul _ _ (hCc _) h8), ?_⟩
      rw [(hm2.1 _ _ h7 (hmul _ _ (hCc _) h8)).1, (hm2.1 _ _ (hCc _) h8).2, (hm2.1 _ _ (h5 _) (h6 _)).2,
        (hm2.1 _ _ (h5 _) (h6 _)).2, hm2.2.1, h4, h4]
      ring
    | zero => exact ⟨by simpa using hCc 0, by simpa using hm2.2.1 0⟩
    | add a b _ _ ha hb =>
      exact ⟨hadd _ _ ha.1 hb.1, by rw [Pi.add_apply, (hm2.1 _ _ ha.1 hb.1).1, ha.2, hb.2, add_zero]⟩
    | smul c a _ ha =>
      rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul]
      exact ⟨hmul _ _ (hCc c) ha.1, by rw [(hm2.1 _ _ (hCc c) ha.1).2, ha.2, mul_zero]⟩
  rw [hm] at h0
  exact absurd hx (by rw [PtAtEveryPrime.Cl, h0]; exact lt_irrefl 0)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
