import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelPairExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem exists_pair_common_kernel_atEveryPrime (hGal : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (R : ℕ) (b : Fin R → V) (hb : IsFreeProPBasis p V R b)
    {Φ : Set (V → ℂ_[p])} (hΦ : ∀ φ ∈ Φ, isContinuousHomToCp p V φ) (HW : Subgroup (padicInertiaSubgroup p))
    (hHWo : IsOpen (HW : Set (padicInertiaSubgroup p)))
    (hS : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ HW → ∀ (v : V) (hm : ρ σ (v : F) ∈ V), (∀ φ ∈ Φ, φ v = 0) →
      ∀ φ ∈ Φ, φ ⟨ρ σ (v : F), hm⟩ = 0) :
    ∃ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab ∧
      (∀ v : V, ab (v : F) = 0 ↔ ∀ φ ∈ Φ, φ v = 0) ∧ spannedByWeightsZeroOne p ρ V act.G := by
  obtain ⟨hp, -, hPro, -, hAct, hG1⟩ := hGal
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := cl_basis p ρ hPro hG1 hW hV hb
  have hGo : IsOpen ((H ⊓ HW : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hHWo
  have hGH : H ⊓ HW ≤ H := inf_le_left
  have hG0 : H ⊓ HW ≤ H0 := hGH.trans hH0
  have hKG : actionPreservesSubgroup p ρ (H ⊓ HW) V := cl_keeps_mono p ρ hGH hK
  obtain ⟨h, κ, hκ, hker⟩ := cl_lat p (commonKernelSubmodule p b Φ) (commonKernelSubmodule_sat p b Φ)
  have h1 : ∀ a, a ᵥ* abelianizationMatrix hb hKG 1 = a := by
    intro a
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a
    refine (cl_ab_vecMul p ρ hAct hb hKG 1 (H ⊓ HW).one_mem v).trans ?_
    congr 1
    apply Subtype.ext
    rw [restrictedAutomorphism_coe, map_one, MulAut.one_apply]
  have hmul : ∀ σ ∈ H ⊓ HW, ∀ τ ∈ H ⊓ HW,
      abelianizationMatrix hb hKG (σ * τ) = abelianizationMatrix hb hKG τ * abelianizationMatrix hb hKG σ :=
    fun σ hσ τ hτ => abelianizationMatrix_mul hb hKG hAct hG0 hσ hτ
  have hst : ∀ σ ∈ H ⊓ HW, ∀ a ∈ commonKernelSubmodule p b Φ, a ᵥ* abelianizationMatrix hb hKG σ ∈ commonKernelSubmodule p b Φ := by
    intro σ hσ a ha
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a
    have e := cl_ab_vecMul p ρ hAct hb hKG ⟨σ, hG0 hσ⟩ hσ v
    rw [show padicAbelianization hb v ᵥ* abelianizationMatrix hb hKG σ = _ from e, commonKernelSubmodule_ab p hPro hV hb hΦ]
    rw [commonKernelSubmodule_ab p hPro hV hb hΦ] at ha
    exact hS ⟨σ, hG0 hσ⟩ hσ.2 v ((hKG ⟨σ, hG0 hσ⟩ hσ v).2 v.2) ha
  obtain ⟨M, hM1, hMm, hMκ⟩ :=
    cl_mat p (H ⊓ HW) (commonKernelSubmodule p b Φ) (abelianizationMatrix hb hKG) hst h1 hmul κ hκ hker
  refine ⟨h, cl_act p (H ⊓ HW) hGo M hM1 hMm, cl_ab p hb κ,
    ⟨hG0, hKG, cl_ab_hom p hb κ, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    obtain ⟨a', rfl⟩ := hκ a
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a'
    exact ⟨v, v.2, cl_ab_V p hb κ v⟩
  · intro σ hσ v hv i
    have e3 := cl_act_int (G := H ⊓ HW) (hG := hGo) (h1 := hM1) (hmul := hMm) hσ (cl_ab p hb κ v) i
    refine Eq.trans (congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ?_) e3.symm
    have e1 : cl_ab p hb κ (ρ σ v) = κ (padicAbelianization hb (restrictedAutomorphism hKG σ hσ ⟨v, hv⟩)) :=
      cl_ab_V p hb κ (restrictedAutomorphism hKG σ hσ ⟨v, hv⟩)
    have e2 : cl_ab p hb κ v = κ (padicAbelianization hb ⟨v, hv⟩) := cl_ab_V p hb κ ⟨v, hv⟩
    show cl_ab p hb κ (ρ σ v) i = (M σ *ᵥ cl_ab p hb κ v) i
    rw [e1, e2, hMκ σ hσ, cl_ab_vecMul p ρ hAct hb hKG σ hσ]
  · intro v
    rw [cl_ab_V p hb κ v, hker, commonKernelSubmodule_ab p hPro hV hb hΦ v]
  · intro φ hφ
    refine Submodule.span_mono ?_ (hsp φ hφ)
    rintro _ ⟨i, rfl⟩
    have hxi := cl_eig_mono p ρ hGH (hx i).2
    rcases (hx i).1 with h0 | h0
    · rw [h0] at hxi; exact Or.inl hxi
    · rw [h0] at hxi; exact Or.inr hxi

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
