import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.TowerTransport
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.KummerClass

noncomputable section

open Classical

namespace PadicSections.G.TwistLeftHalf

open PadicSections.B PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.DivisorTransportEquiv PadicSections.G.GenusTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap
  PadicSections.G.FixedFieldEquivMap PadicSections.G.TowerTransport₃ PadicSections.G.KummerTransportInverse PadicSections.G.TwistHalves

theorem towerTwistHalfStatement_of : TowerTwistHalfStatement := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 _
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  haveI : PerfectRing k p := inferInstance
  let φ : (𝒯.twL p).T ≃+* 𝒯.T := RingEquiv.refl 𝒯.T
  have hφ : ∀ c, φ (algebraMap k (𝒯.twL p).T c) = algebraMap k 𝒯.T (frobeniusEquiv k p c) := by
    intro c; rw [frobeniusEquiv_apply]; rfl
  have hρ : ∀ g x, 𝒯.ρ g (φ x) = φ ((𝒯.twL p).ρ g x) := fun _ _ => rfl
  have hσd : ∀ g c, frobeniusEquiv k p (𝒯.d g c) = 𝒯.d g (frobeniusEquiv k p c) := by
    intro g c; rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, map_pow]
  have hσp : ∀ c, frobeniusEquiv k p c = c ^ p := fun c => by rw [frobeniusEquiv_apply, frobenius_def]
  obtain ⟨o1, o2, o3, o4, o5⟩ := h𝒯
  refine ⟨⟨tower_transport₂ φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ l 𝒯.d hσd o1, o2, o3, o4, o5⟩,
    fun Ω _ _ _ _ h1 h2 N hN => ⟨?_, ?_⟩⟩
  · have hg : ∀ g : ℕ, IsGenus k (fx k (𝒯.twL p).ρ (Sab 𝒯.d (𝒯.twL p).ρ ∅)) g ↔
        IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g := fun g =>
      genus_iff (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ _) _ (eF_algebraMap φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ _) g
    constructor
    · rintro ⟨a1, a2, χ, a3, a4⟩; exact ⟨a1, a2, χ, a3, fun g hg' => a4 g ((hg g).2 hg')⟩
    · rintro ⟨a1, a2, χ, a3, a4⟩; exact ⟨a1, a2, χ, a3, fun g hg' => a4 g ((hg g).1 hg')⟩
  · rintro ⟨hN', e, ψ, ε, hψ, hD⟩
    have hes := he_symm (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N) (frobeniusEquiv k p)
      (eF_algebraMap φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N)
    refine ⟨hN', e + 1, (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N).toRingHom.comp ψ, ε, fun c => ?_, ?_⟩
    · have h3 := congrArg (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N) (hψ c)
      have h4 := eF_algebraMap φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N c
      rw [hσp] at h4
      erw [map_pow, h4, map_pow, ← pow_mul, ← pow_succ'] at h3
      exact h3
    · intro n f D D₁ hf hDf hD₁ x hx
      obtain ⟨χ, hχ', hχ⟩ := hx
      have hD₁' := (divOf_iff (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N).symm _ hes _ _).1 hD₁
      have key := hD n f D (@dm _ _ _ _ _ _ _ _ (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N).symm _ hes D₁) hf hDf
        (by
          convert hD₁' using 2
          all_goals first
            | exact (divisorMap_nsmul _ _ _ _ _).symm
            | exact heq_of_eq (divisorMap_nsmul _ _ _ _ _).symm
            | exact (RingEquiv.symm_apply_apply _ _).symm
            | exact heq_of_eq (RingEquiv.symm_apply_apply _ _).symm
            | simp
            | rfl) _ ⟨χ, hχ', kuT φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ p hσp l N χ x hχ⟩
      have := congrArg (pm (eF φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N) _ (eF_algebraMap φ _ hφ 𝒯.ρ (𝒯.twL p).ρ hρ N)) key
      erw [picardMap_mk, divisorMap_divisorMap_symm, map_zsmul, map_nsmul, picardMap_picardMap_symm] at this
      erw [this, pow_succ, mul_smul]

end PadicSections.G.TwistLeftHalf
