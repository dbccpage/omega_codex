import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.ActiveCaseStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.LimitsOfConjugates
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.InertiaKilled

noncomputable section

namespace PadicSections
namespace G

namespace PartnerPowersAtLevels

open HE

theorem isProfinitePow_ofNat₃ {G : Type} [Group G] [TopologicalSpace G] (x : G) (e : ℕ) :
    IsProfinitePow x (ProfiniteInteger.ofNat e) (x ^ e) := by
  intro N _ hN
  exact ⟨e, rfl, by simp [N.one_mem]⟩

theorem cGUp_open {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) (hF : (LevelConstants p l D m b).Finite) :
    IsOpen (LevelConstantsFixingSubgroup p l D e1 m b : Set (RatFuncZModGaloisGroup p)) := by
  unfold LevelConstantsFixingSubgroup ConstantsFixingSubgroup₂
  have : Finite (e1 '' LevelConstants p l D m b) := (hF.image e1).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := RatFunc (ZMod p))
    (S := e1 '' LevelConstants p l D m b) (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem closed_of_coset {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (S : Set G)
    (hS : ∀ u ∈ U, ∀ c ∈ S, u * c ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro c hc
  refine ⟨(fun v => v * c⁻¹) ⁻¹' (U : Set G), ?_, hU.preimage (continuous_mul_const _), ?_⟩
  · intro v hv hvS
    apply hc
    have := hS _ (U.inv_mem hv) v hvS
    simpa [mul_assoc] using this
  · simp [U.one_mem]

end PartnerPowersAtLevels

open HE PartnerPowersAtLevels

theorem conjugatePartnerAllLevels_holds : ConjugatePartnerAllLevels := by
  intro p l _ hl hpl ka K _ _ _ _ _ D hR io ch hK m t e1 MD hC hFin s ta hs x hx hx1
  obtain ⟨-, hDat, hBas, hThetaPointConjugateUpToTwist, hLev, -⟩ := hC
  obtain ⟨hMD, hC01, -⟩ := hDat
  have hO : OmAx l D := hR.2.1
  have : CompactSpace (RatFuncZModGaloisGroup p) := absoluteGaloisCompact_holds _
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds _
  have hta : ta ∈ (D.Km m).fixingSubgroup := hs.1
  have h1 : ((⟨ta, hta⟩ : (D.Km m).fixingSubgroup), x) ∈ MD.CC := by rw [hMD]; exact hx
  let S : ℕ → Set (RatFuncZModGaloisGroup p) := fun n =>
    {c | ∃ e : ℕ, 1 ≤ e ∧ (ta ^ e, (c * x * c⁻¹) ^ e) ∈ PartnerPairLimitSetOfLevel p l D e1 t (m + n) n}
  have hmono : ∀ n, S (n + 1) ⊆ S n := by
    rintro n c ⟨e, he, hmem⟩
    exact ⟨e, he, (hLev.1 (m + n) n (m + (n + 1)) (n + 1) (by omega) (by omega) (by omega)).1 hmem⟩
  have hne : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨e, he, hte⟩ :=
      UnramifiedCharacterCriterion.exists_pow_mem (GLa l D (m + n) n) (LevelConjugateLimits.isOpen_levelGroup₂ l D hl.pos hO _ _) ta
    have hxe : (ta ^ e, x ^ e) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by
      have h2 := hC01.pow _ _ _ _ (ProfiniteInteger.ofNat e) h1 (isProfinitePow_ofNat₃ _ e) (isProfinitePow_ofNat₃ x e)
      rw [hMD] at h2
      simpa using h2
    obtain ⟨c, y, hy, hxy⟩ := (hThetaPointConjugateUpToTwist (m + n) n (by omega) (ta ^ e) hte (x ^ e)).1 hxe
    refine ⟨c⁻¹, e, he, ?_⟩
    have hcy : (c⁻¹ * x * c⁻¹⁻¹) ^ e = y := by
      rw [conj_pow, hxy]; group
    rw [hcy]; exact hy
  have hcl : ∀ n, IsClosed (S n) := by
    intro n
    apply closed_of_coset (LevelConstantsFixingSubgroup p l D e1 (m + n) n) (cGUp_open p l D e1 _ _ (hFin _ _))
    rintro u hu c ⟨e, he, hmem⟩
    refine ⟨e, he, ?_⟩
    have := (hBas (m + n) n (by omega)).2.2.2.1 _ _ hmem u hu
    have heq : (u * c * x * (u * c)⁻¹) ^ e = u * (c * x * c⁻¹) ^ e * u⁻¹ := by
      rw [← conj_pow, mul_inv_rev]; simp only [mul_assoc]
    rw [heq]; exact this
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hmono hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hc
  refine ⟨c * x * c⁻¹, ?_, ?_, ?_⟩
  · have h2 := hC01.conj _ _ c h1
    rw [hMD] at h2
    exact h2
  · intro h
    apply hx1
    have := congrArg (fun z => c⁻¹ * z * c) h
    simpa [mul_assoc] using this
  · intro m' b hm'
    obtain ⟨e, he, hmem⟩ := hc (m' - m + b)
    exact ⟨e, he, (hLev.1 m' b (m + (m' - m + b)) (m' - m + b) hm' (by omega) (by omega)).1 hmem⟩

end G
end PadicSections

end
