import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Cocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.TowerFormsPoints.KY Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vanishingCuspClass_of_in₂_atEveryPrime (h : InAtEveryPrime p) : VanishingCuspClassAtEveryPrime p := by
  classical
  intro X A M z c t y U hn hz ⟨hU, hVU, hy, hyV, hy0⟩
  have hp := ctx_two_le_prime_atEveryPrime X
  have hV := M.ex.1
  obtain ⟨act, cc, up, U1, hP, hF, hB, hcz, hG⟩ := (((h.h.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨e, H, hec, he1, hH, hHle, hex, huq, hal⟩ := weightOne_cocycle_at_cusp_atEveryPrime h.h X c t y U M.V act.G hy hU hVU hyV hV
    act.G_open hP.1 hP.2.1
  have hwa : ∀ j, ∀ v ∈ M.V, ∀ w ∈ M.V, form (z.c j) (M.ab (v * w)) = form (z.c j) (M.ab v) + form (z.c j) (M.ab w) :=
    fun j v hv w hw => by rw [CU.ab_mul₃_atEveryPrime M hv hw, form_apply_add]
  have hf0 : ∀ j, form (z.c j) (0 : M.B) = 0 := fun j => by simp [form]
  have hch : ∀ σ : padicInertiaSubgroup p, ∃ g, ∀ hσ : σ ∈ H, g ∈ M.V ∧ X.ρ ⟨σ, hP.1 (hHle hσ)⟩ y =
      g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨g, a1⟩ := hex ⟨σ, hP.1 (hHle hσ)⟩ hσ
      exact ⟨g, fun _ => a1⟩
    · exact ⟨1, fun a1 => (hσ a1).elim⟩
  choose g hg using hch
  have hkey : ∀ α H', CuspCocycleIsCoboundaryAtEveryPrime z y α H' → ∀ σ ∈ H ⊓ H', ∀ j,
      form (z.c j) (M.ab (g σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • α j - α j := fun α H' hc σ hσ j => by
    obtain ⟨b1, b2⟩ := hg σ hσ.1
    have b3 := hc.2 ⟨σ, _⟩ hσ.2 _ (M.V.inv_mem b1) (by
      rw [b2]
      simpa [mul_assoc] using he1 ▸ CuspGroups₂.padicInt_hom_mem_cyc p e hec _) j
    rw [ab_inv₂_atEveryPrime M b1, form_apply_neg] at b3
    linear_combination -b3
  refine ⟨?_, fun α H' hc => ⟨fun α' H'' hc' => funext fun j => ?_, ?_⟩⟩
  · choose a ha using fun j => hal (fun v => form (z.c j) (M.ab v))
      ((continuous_form₂ _).comp_continuousOn (ab_mul_and_continuousOn_atEveryPrime M).2) (hwa j) (by rw [hy0, hf0])
      fun σ hσ v hv => hG.2.2.2 σ hσ v hv j
    refine ⟨a, H, hH, fun σ hσ v hv h1 j => ?_⟩
    obtain ⟨s, b1, b2⟩ := hex σ hσ
    have b4 := (ab_cyc_atEveryPrime M hyV hy0 (huq σ s v hσ b1 hv b2 h1)).2
    have b5 := hwa j v hv s b1
    have b6 := ha j σ hσ s b1 b2
    rw [b4, hf0] at b5
    linear_combination -b5 - b6
  · refine sub_eq_zero.mp (eq_zero_of_fixed_tate_twist_atEveryPrime h hp z.G (H ⊓ H' ⊓ H'') ((hH.inter hc.1).inter hc'.1) _ fun u hu => ?_)
    rw [absGalois_smul_sub]
    linear_combination hkey α H' hc u hu.1 j - hkey α' H'' hc' u ⟨hu.1.1, hu.2⟩ j
  have hβ : beta p z.G.io z.G.θ cc = z.β := funext fun a => by simp only [PtAtEveryPrime.β, beta, hcz]
  have hE := h.eig hp _ _ _ act cc up U1 M.T hB (H ⊓ H') (M.D y) 1 (fun σ => M.ab (g σ)) α (hH.inter hc.1)
    (fun σ hσ => by
      have h1 := hF.2.2.2.2 ⟨σ, hP.1 (hHle hσ.1)⟩ (hHle hσ.1) _ hyV
      have h2 := CU.foxDerivative_conj_padicPow hV hP.2.2.1 hF.1 hF.2.2.2.1 e hec (he1 ▸ hyV) (he1 ▸ hy0) (inertiaCyclotomicCharVal p σ) (hg σ hσ.1).1
      rw [(hg σ hσ.1).2, h2, he1] at h1
      rw [pow_one]
      exact h1.symm)
    (fun σ hσ j => by rw [hcz]; exact hkey α H' hc σ hσ j) z.G.CC z.G.io z.G.θ
  rw [hβ, Nat.cast_one] at hE
  obtain ⟨-, -, hlin, -, -, hdd, hK, -⟩ := h.h.cl X M z
  have hw : (fun r => onZ z.G.io z.β (M.D y r)) ∈ z.K (linAtEveryPrime z α) := ((hK _).2.1 _).mpr
    ⟨⟨fun r => W72.Fox.hol_restriction_integral_series_atEveryPrime p h.h.fn z hlin _, hE⟩, by
      rw [hdd y hyV, hy0, show z.β 0 = 0 by simp [PtAtEveryPrime.β, form], expSeries_zero₅, sub_self]⟩
  have hval : ∀ l : X.F → ℤ_[p], IsHom p M.V l →
      ∑ r, W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) r * z.G.zp (l (M.b r)) = z.G.zp (l y) := fun l hl => by
    rw [← sum_constantCoeff_foxDerivative_mul_atEveryPrime M hyV l hl, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, W72.ev0, W71.Ch.onZ_const]
    rfl
  refine ⟨?_, _, hw, hval⟩
  have := (hK (linAtEveryPrime z α)).1
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hw⟩, fun h0 => ?_⟩
  have h1 : (fun r => onZ z.G.io z.β (M.D y r)) = 0 := congrArg Subtype.val h0
  obtain ⟨M1, hM1, hf1⟩ := (h.h.ex.2.2.2 X).1 M.V hV
  refine cusp_generator_ne_one₃_atEveryPrime h hU hy (h.perf X A M1 hn hf1 y (hM1 ▸ hyV)
    ⟨c, t, (hy ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1⟩ (funext fun i => W80.I.gaussField_zp_injective z.G ?_))
  have h2 := hval (fun v => M1.ab v i) (by rw [← hM1]; exact CU.isHom_ab_apply₅_atEveryPrime M1 i)
  rw [h1] at h2
  rw [← h2]
  simp [W72.ev0]

end

end AbsoluteGrothendieck.W82.Eg
