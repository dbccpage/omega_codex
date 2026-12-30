import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.DerivativeChainRule
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.CartierInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.ModelMap
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.KummerClassPower
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.ExponentChoice

noncomputable section

open Classical

namespace PadicSections.G.OrdinarityInvariance

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.GenusTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap
  PadicSections.G.FixedFieldEquivMap PadicSections.G.KummerTransportInverse PadicSections.G.DerivationChainRule₂ PadicSections.G.CartierInjectivityTransport PadicSections.G.ModelMapTransport PadicSections.G.KummerPowerTwist
  PadicSections.G.KummerPowerExponent

theorem divisorMap_symm_divisorMap {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
    (D : HDiv k F) : dm e.symm σ.symm (he_symm e σ he) (dm e σ he D) = D := by
  ext V; rw [divisorMap_apply, divisorMap_apply]
  congr 1
  apply Subtype.ext; rw [placeEquiv_symm_val, placeEquiv_symm_val]; ext x; simp [ValuationSubring.mem_comap]

variable {K k X₁ X₂ G : Type} [Field K] [Field k] [Algebra K k]

def OrG {X G : Type} [Field X] [Algebra k X] [Group G] (p l : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω]
    (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) : Prop :=
  ∀ (a : ℕ) (M : CurveModelData k Ω (fx k ρ N)) (Δ : CoordinateDerivation₂ M.C) (D : B.HDiv k (fx k ρ N)),
    ¬ l ∣ a → M.ok → IsKummerClass₂ l ρ N (χ ^ a) (QuotientAddGroup.mk D) →
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

variable [Field X₁] [Field X₂] [Algebra k X₁] [Algebra k X₂] [Group G]

theorem ordinary_iff_of_tower_transport (hMdE : MdE) (hGnB : GnB) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hEx2 : CurveMapExistence)
    (hTwA : FrobeniusTwistComposition₂) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hlp : l ≠ p) [CharP k p] [PerfectRing k p]
    (Ω : Type) [Field Ω] [Algebra k Ω] (hU : IsUniversalDomain p k k Ω)
    (φ : X₂ ≃+* X₁) (hφ : ∀ c, φ (algebraMap k X₂ c) = algebraMap k X₁ (frobeniusEquiv k p c))
    (ρ₁ : G →* RingAut X₁) (ρ₂ : G →* RingAut X₂) (hρ : ∀ g x, ρ₁ g (φ x) = φ (ρ₂ g x))
    (d : G →* (k ≃ₐ[K] k)) (h0 : ∀ g c, ρ₁ g (algebraMap k X₁ c) = algebraMap k X₁ (d g c))
    (N : Subgroup G) (hN : N ≤ d.ker) (χ : N →* kˣ) :
    OrG p l Ω ρ₂ N χ ↔ OrG p l Ω ρ₁ N χ := by
  have hp : p.Prime := Fact.out
  have hσp : ∀ c, frobeniusEquiv k p c = c ^ p := fun c => by rw [frobeniusEquiv_apply, frobenius_def]
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : PerfectRing Ω p := inferInstance
  haveI : CharP (fx k ρ₁ N) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hE := eF_algebraMap φ _ hφ ρ₁ ρ₂ hρ N
  have hcf : ∀ C : Cv k Ω, CharP C.F p := fun C =>
    charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have key : ∀ (M : CurveModelData k Ω (fx k ρ₁ N)) (M₁ : CurveModelData k Ω (fx k ρ₂ N)), M.ok → M₁.ok →
      ∀ (Δ : CoordinateDerivation₂ M.C) (Δ₁ : CoordinateDerivation₂ M₁.C) (D : B.HDiv k (fx k ρ₁ N)),
      Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F) ↔
        Set.InjOn (Δ₁.CartierOperator p) (Δ₁.FormsWithBoundedPoles (p • M₁.md (dm (eF φ _ hφ ρ₁ ρ₂ hρ N).symm _
          (he_symm _ _ hE) D)) : Set M₁.C.F) := by
    intro M M₁ hM hM₁ Δ Δ₁ D
    haveI := hcf M.C
    haveI := hcf M₁.C
    obtain ⟨Θ, hΘa, hΘj⟩ := model_map p (eF φ _ hφ ρ₁ ρ₂ hρ N) hE hEx2 hTwA hp hU M M₁ hM hM₁
    have hC := hM.2.1.1
    have hC₁ := hM₁.2.1.1
    obtain ⟨H1, H2, -⟩ := hDe2 p k k Ω hp hU M₁.C hC₁ Δ₁
    obtain ⟨-, ⟨hadd, -⟩, hker, -⟩ := hCa0 p k k Ω hp hU M.C hC Δ
    obtain ⟨-, ⟨hadd₁, -⟩, hker₁, -⟩ := hCa0 p k k Ω hp hU M₁.C hC₁ Δ₁
    have hn := hne p Θ Δ Δ₁ H1
    have hr := hdr p Θ Δ Δ₁ H2 hn
    rw [orT Θ _ hΘa Δ Δ₁ _ hn hr p hadd hker hadd₁ hker₁, divisorMap_nsmul,
      divisorMap_md_eq_md_divisorMap _ _ hE M M₁ _ Θ hΘa hΘj hM.2.2 hM₁.2.2]
  constructor
  · intro H a M Δ D hla hM hKu
    have hF₁ : IsFunField k (fx k ρ₂ N) := (isFun_iff _ _ hE).2 hM.1
    have hg := (genus_iff _ _ hE _).2 (hGnB p k Ω hp hU _ M hM)
    obtain ⟨M₁, hM₁⟩ := hMdE p k Ω hp hU _ hF₁ M.C.g hg hM.2.1.1.2.2.1
    obtain ⟨Δ₁⟩ := hDe p k k Ω hp hU M₁.C hM₁.2.1.1
    obtain ⟨n, hn⟩ := exists_pow_pow_eq_one_of_kummerClass d ρ₁ h0 N hN l _ _ hKu
    obtain ⟨a', hla', ha'⟩ := exp_choice p l hp hl hlp χ a n hla hn
    rw [← ha'] at hKu
    have hKu' := kummer_twisted_of_kummer_pow φ _ hφ ρ₁ ρ₂ hρ p hσp l N _ _ hKu
    rw [picardMap_mk] at hKu'
    exact (key M M₁ hM hM₁ Δ Δ₁ D).2 (H a' M₁ Δ₁ _ hla' hM₁ hKu')
  · intro H a M₁ Δ₁ D₁ hla hM₁ hKu
    have hF : IsFunField k (fx k ρ₁ N) := (isFun_iff _ _ hE).1 hM₁.1
    have hg := (genus_iff _ _ hE _).1 (hGnB p k Ω hp hU _ M₁ hM₁)
    obtain ⟨M, hM⟩ := hMdE p k Ω hp hU _ hF M₁.C.g hg hM₁.2.1.1.2.2.1
    obtain ⟨Δ⟩ := hDe p k k Ω hp hU M.C hM.2.1.1
    have hKu' := kummer_pow_of_kummer_twisted φ _ hφ ρ₁ ρ₂ hρ p hσp l N _ _ hKu
    rw [picardMap_mk, ← pow_mul] at hKu'
    have hla' : ¬ l ∣ a * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with h1 | h1
      · exact hla h1
      · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 h1)
    have := (key M M₁ hM hM₁ Δ Δ₁ _).1 (H (a * p) M Δ _ hla' hM hKu')
    rwa [divisorMap_symm_divisorMap] at this

end PadicSections.G.OrdinarityInvariance
