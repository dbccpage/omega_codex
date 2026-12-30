import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.TowerTransport
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PrimeFields
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.OrdinarityInvariance

noncomputable section

open Classical

namespace PadicSections.G.TwistRightHalf

open PadicSections.B PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.DivisorTransportEquiv PadicSections.G.GenusTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap
  PadicSections.G.FixedFieldEquivMap PadicSections.G.TowerTransport₃ PadicSections.G.KummerTransportInverse PadicSections.G.ModelTransportIff PadicSections.G.TwistHalves PadicSections.G.OrdinarityInvariance

theorem twistRightStatement_of_frobeniusTwistComposition (hMdE : MdE) (hGnB : GnB) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hEx2 : CurveMapExistence)
    (hTwA : FrobeniusTwistComposition₂) : TwistRightStatement := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 _
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  haveI : PerfectRing k p := inferInstance
  let φ : (𝒯.twR p).T' ≃+* 𝒯.T' := RingEquiv.refl 𝒯.T'
  have hφ : ∀ c, φ (algebraMap k (𝒯.twR p).T' c) = algebraMap k 𝒯.T' (frobeniusEquiv k p c) := by
    intro c; rw [frobeniusEquiv_apply]; rfl
  have hρ : ∀ g x, 𝒯.ρ' g (φ x) = φ ((𝒯.twR p).ρ' g x) := fun _ _ => rfl
  have hσd : ∀ g c, frobeniusEquiv k p (𝒯.d g c) = 𝒯.d g (frobeniusEquiv k p c) := by
    intro g c; rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, map_pow]
  have hσp : ∀ c, frobeniusEquiv k p c = c ^ p := fun c => by rw [frobeniusEquiv_apply, frobenius_def]
  obtain ⟨o1, o2, o3, ⟨g', hg', o4⟩, o5⟩ := h𝒯
  have hE0 := eF_algebraMap φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ (Sab 𝒯.d 𝒯.ρ' ∅)
  refine ⟨⟨o1, tower_transport₂ φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ l 𝒯.d hσd o2, o3,
      ⟨g', hg', (genus_iff (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ _) _ hE0 g').2 o4⟩,
      (curve_condition_iff_field_change (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ _) _ hE0).2 o5⟩,
    fun Ω _ _ _ _ h1 h2 N hN => ⟨?_, ?_⟩⟩
  · have hO : ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ,
        OrG p l Ω (𝒯.twR p).ρ' (Sab 𝒯.d 𝒯.ρ' ∅) χ ↔ OrG p l Ω 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) χ :=
      fun χ => ordinary_iff_of_tower_transport hMdE hGnB hDe hDe2 hCa0 hEx2 hTwA p l (Fact.out) (Ne.symm hl.symm) Ω h2 φ hφ
        𝒯.ρ' (𝒯.twR p).ρ' hρ 𝒯.d o2.1 _ inf_le_left χ
    constructor
    · rintro ⟨a1, ⟨χ, b1, b2, b3, b4⟩, a3⟩
      exact ⟨a1, ⟨χ, b1, b2, b3, fun i => (hO (χ i)).1 (b4 i)⟩, a3⟩
    · rintro ⟨a1, ⟨χ, b1, b2, b3, b4⟩, a3⟩
      exact ⟨a1, ⟨χ, b1, b2, b3, fun i => (hO (χ i)).2 (b4 i)⟩, a3⟩
  · rintro ⟨hN', e, ψ, ε, hψ, hD⟩
    have hE := eF_algebraMap φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N
    have hes := he_symm (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N) (frobeniusEquiv k p) hE
    haveI : CharP (fx k 𝒯.ρ' N) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    refine ⟨(nhk_iff_of_semilinear_equiv (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N) _ hE).1 hN', e,
      ψ.comp ((eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N).symm.toRingHom.comp (frobenius _ p)), ε,
      fun c => ?_, ?_⟩
    · have h3 : (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N).symm (algebraMap k _ c ^ p) =
          algebraMap k _ c := by
        rw [RingEquiv.symm_apply_eq, hE, hσp, map_pow]
      exact (congrArg ψ h3).trans (hψ c)
    · intro n f D D₁ hf hDf hD₁ x hx
      obtain ⟨χ, hχ', hχ⟩ := hx
      have hKu := kuT φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ p hσp l N χ _ hχ'
      rw [← QuotientAddGroup.mk_nsmul, picardMap_mk] at hKu
      have hdv : IsDivOf k (fx k 𝒯.ρ' N) (f ^ p) (l ^ n • p • D) := by
        have := divOf_nsmul f (l ^ n • D) p hDf
        rwa [smul_comm] at this
      have hdv' := (divOf_iff _ _ hes _ _).1 hdv
      exact hD n ((eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N).symm (f ^ p))
        (@dm _ _ _ _ _ _ _ _ (eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N).symm _ hes (p • D)) D₁
        (fun h0 => pow_ne_zero p hf
          ((eF φ _ hφ 𝒯.ρ' (𝒯.twR p).ρ' hρ N).symm.injective (h0.trans (map_zero _).symm)))
        (by
          convert hdv' using 2
          all_goals first
            | exact (divisorMap_nsmul _ _ _ _ _).symm
            | exact heq_of_eq (divisorMap_nsmul _ _ _ _ _).symm
            | rfl)
        hD₁ x ⟨χ, hKu, hχ⟩

end PadicSections.G.TwistRightHalf
