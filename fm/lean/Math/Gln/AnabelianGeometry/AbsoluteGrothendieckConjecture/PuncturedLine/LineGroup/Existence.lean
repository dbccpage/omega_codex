import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.RationalFunctionGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.Extension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Splitting

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem puncturedLineGroupExists_of_puncturedLineGroupType : Nu_Cut p → Mk_Cut p → ProPPadicPowers p → PuncturedLineGroupType p → PuncturedLineGroupExists p := by
  intro hNu hMk hZp hPi hp G1 n d ε hG hn hd hfix hε
  have hD : ∀ T : padicRationalFunctionGaloisGroup p, restrictToConstants₂ T ∈ G1 → ∀ a : Qb p, some a ∈ Set.range d → restrictToConstants₂ T a = a :=
    fun T hT a ⟨c, hc⟩ => hfix ⟨_, hT⟩ c a hc
  obtain ⟨E, _, _, _, _, _, _, pr, π, c1, s1, c2, s2, k, hE⟩ := exists_extension_by_quotient_of_kernel (restrictToConstants₂ (p := p)) geometricGaloisInclusion (maxProPUnramifiedOutsideFixingSubgroup (Set.range d)) G1
    continuous_restrictToConstants restrictToConstants_surjective continuous_geometricGaloisInclusion geometricGaloisInclusion_injective restrictToConstants_eq_one_iff (isClosed_maxProPUnramifiedOutsideFixingSubgroup _) hG fun T hT γ hγ =>
      ⟨constantsLiftConj (res_Lift T) γ, InM_conj (res_Lift T) (hD T hT) hγ,
        geometricGaloisInclusion_eq_conj T (conj_spec (res_Lift T) γ)⟩
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1
    (by rw [MonoidHom.coe_ker]; exact (isClosed_singleton.preimage c1).isCompact)
  have hν : ∀ c : Fin n, ∃ (O : ValuationSubring (RatFuncAlgClosure p)) (γ : RatFuncAbsGaloisGroup p), ScalesUniformiserRootsAtPlace p ε O (d c) γ := fun c => by
    obtain ⟨⟨O, hO⟩, -, h3⟩ := hNu.2 (d c)
    exact ⟨O, h3 ε O hε hO⟩
  choose O ν hν using hν
  have hIs : IsPi p (fun c => π (ν c)) d π ε := ⟨hd, c2, s2, k, hε, fun c => ⟨O c, ν c, hν c, IsConj.refl _⟩⟩
  obtain ⟨hP, -, x', hx', hM⟩ := hPi pr.ker n Fin.elim0 Fin.elim0 _ d π ε hn hIs
  have hmk : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x' c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x' c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E) := by
    intro c
    obtain ⟨g, hg⟩ := isConj_iff.1 (hx' c)
    obtain ⟨e, e1, e2⟩ := hZp pr.ker (π (ν c)) hP
    refine ⟨(MulAut.conj g).toMonoidHom.comp e, (continuous_const.mul e1).mul continuous_const, ?_, fun γ => ?_⟩
    · change g * e _ * g⁻¹ = _
      rw [e2, hg]
    · obtain ⟨T, t1, t2⟩ := hE γ
      have hT : isConstantsLift T.toRingEquiv ((pr γ : G1) : padicAbsGaloisGroup p) := t1 ▸ res_Lift T
      obtain ⟨t, ht⟩ := hMk pr.ker π ε (O c) (d c) (ν c) (constantsLiftConj hT (ν c)) _ T.toRingEquiv e hP c2 hε (hν c)
        (hfix (pr γ) c) hT.1 hT.2 (conj_spec hT _) e1 e2
      have h1 := t2 _ _ (geometricGaloisInclusion_eq_conj T (conj_spec hT (ν c)))
      rw [ht] at h1
      refine ⟨MulAut.conjNormal γ g * t * g⁻¹, ?_⟩
      have h2 := mul_inv_eq_iff_eq_mul.1 h1.symm
      rw [← eq_inv_mul_iff_mul_eq] at h2
      rw [← hg]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, MulAut.conjNormal_apply, h2]
      group
  obtain ⟨s, s3, s4, -⟩ := AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.splits_main hp G1 E pr n Fin.elim0 Fin.elim0 x' c1 s1 hP hM hmk
    (Subgroup.isClosed_of_isOpen _ hG) ⟨0, by omega⟩
  let ρ1 : G1 →* MulAut pr.ker := (MulAut.conjNormal (H := pr.ker)).comp s
  let inc : G1.subgroupOf (padicInertiaSubgroup p) →* G1 := MonoidHom.mk' (fun τ => ⟨_, τ.2⟩) fun _ _ => rfl
  refine ⟨G1.subgroupOf (padicInertiaSubgroup p), pr.ker, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ1, ρ1.comp inc, fun c => π (ν c), π, ⟨hG, ?_, fun τ => Iff.rfl, fun τ σ h => ?_⟩, hIs,
    fun σ => ⟨hfix σ, ?_⟩⟩
  · refine continuous_induced_rng.2 ?_
    exact ((s3.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul (s3.comp continuous_fst).inv
  · rw [show σ = inc τ from Subtype.ext h]; rfl
  · obtain ⟨T, t1, t2⟩ := hE (s σ)
    rw [s4] at t1
    have hT : isConstantsLift T.toRingEquiv (σ : padicAbsGaloisGroup p) := t1 ▸ res_Lift T
    exact ⟨T.toRingEquiv, hT.1, hT.2, fun γ γ' h => Subtype.ext (t2 γ γ' (geometricGaloisInclusion_eq_conj T h))⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
