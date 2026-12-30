import Gln.AutomorphicForms.GeneralLinear.Background.ExactWeakTransfers
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.Defs
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ExactTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

section
variable {k : Type} [Field k] [NumberField k]
def Mx (g : Form k) : Prop := InCuspidalClass g g.φ ∧ (∀ τ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l) ∧ ∀ g' : Form k, Same g g' → (∀ v a, Sat v g'.φ a → Sat v g.φ a) ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ g'.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l
def HasIsobaricInfinitesimalCharacter₂ (γ : Sys k) (L : (k →+* ℂ) → Multiset ℂ) : Prop := ∃ Y : RealIsobaricSum k, (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) ∧ ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (L τ)
def IsUnramifiedCharacterData (κ : Pl k → ℂ) (s : (k →+* ℂ) → ℂ) : Prop := ∃ θ : Form k, θ.n = 1 ∧ (∀ v, Sat v θ.φ {κ v}) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ θ.φ {s τ}
def HasIwahoriParameters (Y : RealIsobaricSum k) (v : Pl k) (a : Multiset ℂ) : Prop := ∃ α : Fin Y.r → List ℂ, (∀ i, HasIwahoriExponents v (Y.f i) (α i)) ∧ ∑ i, (α i : Multiset ℂ) = a
end
def WeakInfinitesimalCharacterOfSmooth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (l : Multiset ℂ), IsBiInvariantHaarMeasure ν → SmoothAt j φ → WkI ν j l φ → InfAt j φ l
def ClassInfinitesimalCharacterUnique₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (f g : Form k) τ l l', Same f g → RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l' → l = l'
def St_max : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k), Eigen f → ∃ g : Form k, g.n = f.n ∧ Same f g ∧ Mx g
def St_rep : Prop := LastRep
def St_CS : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (f : Form k) (α : List ℂ), HasIwahoriExponents v f α → (∀ x ∈ α, ∀ y ∈ α, x ≠ (q v : ℝ) * y) → ∃ g : Form k, Same f g ∧ Sat v g.φ α
def UnramifiedCharactersWithExponents : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K], ∃ σ : (k →+* ℂ) → ℂ, Function.Injective σ ∧ ∀ N : ℕ, ∃ κ : Pl k → ℂ, IsUnramifiedCharacterData κ (fun τ => N * σ τ) ∧
  ∀ g : k →+* K, IsUnramifiedCharacterData (letI := g.toAlgebra; characterBaseChange K κ) fun τ => N * σ (τ.comp g)
def CharacterTwistParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (f θ : Form k), θ.n = 1 → ∃ g : Form k, g.n = f.n ∧ (∀ v a e, Sat v f.φ a → Sat v θ.φ {e} → Sat v g.φ (a.map (· * e))) ∧
  ∀ τ l s, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ θ.φ {s} → RamanujanSelberg.HasInfinitesimalCharacter τ g.φ (l.map (· + s))
def ConjugateInfinitesimalRealPartZero : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) f.φ l' → (l + l').sum.re = 0
def IsobaricParameterRules : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ (γ γ' : Sys k) L L', HasIsobaricInfinitesimalCharacter₂ γ L → HasIsobaricInfinitesimalCharacter₂ γ' L' → γ =ᶠ[cofinite] γ' → L = L') ∧ (∀ (γ γ' : Sys k) L, HasIsobaricInfinitesimalCharacter₂ γ L → γ =ᶠ[cofinite] γ' → HasIsobaricInfinitesimalCharacter₂ γ' L) ∧
  (∀ (Y : RealIsobaricSum k) (γ : Sys k), (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) → ∃ L, HasIsobaricInfinitesimalCharacter₂ γ L ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → l = L τ) ∧
  (∀ (f : Form k) (γ : Sys k), (∀ᶠ v in cofinite, Sat v f.φ (γ v)) → ∃ L, HasIsobaricInfinitesimalCharacter₂ γ L ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → l = L τ) ∧
  (∀ (ι : Type) [Fintype ι] (γ : ι → Sys k) (L : ι → (k →+* ℂ) → Multiset ℂ) (x : ι → ℝ), (∀ i, HasIsobaricInfinitesimalCharacter₂ (γ i) (L i)) →
    HasIsobaricInfinitesimalCharacter₂ (fun v => ∑ i, (γ i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) fun τ => ∑ i, (L i τ).map fun z : ℂ => z + x i) ∧
  ∀ (γ : Sys k) L κ s, HasIsobaricInfinitesimalCharacter₂ γ L → IsUnramifiedCharacterData κ s → HasIsobaricInfinitesimalCharacter₂ (SatakeSystemBackground.tw γ κ) fun τ => (L τ).map (· + s τ)
def InductionInfinitesimalCharacters : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K → ∀ (γ : Sys K) L, HasIsobaricInfinitesimalCharacter₂ γ L →
  HasIsobaricInfinitesimalCharacter₂ (WhittakerExponentBound.ind K γ : Sys k) fun τ => ∑ τ' with τ'.comp (algebraMap k K) = τ, L τ'
def St_hlP : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → ∀ (γ γ' : Sys k) L L', HasIsobaricInfinitesimalCharacter₂ γ L → HasIsobaricInfinitesimalCharacter₂ γ' L' → ∃ L'', HasIsobaricInfinitesimalCharacter₂ (ProductsFromTransfers.tn γ γ') L'' ∧ (InfinitesimalCharactersAdd k → ∀ τ, L'' τ = (L τ).bind fun z => (L' τ).map (z + ·))
def BaseChangeInfinitesimalCharacters : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakBaseChange k K → ∀ (γ : Sys k) L, HasIsobaricInfinitesimalCharacter₂ γ L → ∃ L', HasIsobaricInfinitesimalCharacter₂ (res K γ) L' ∧
  (WPr k → InfinitesimalCharactersAdd k → WeakInduction k K → ∀ τ, L' τ = L (τ.comp (algebraMap k K)))
def St_mk : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M], Nonempty (K →ₐ[F] M) →
  ∀ᶠ P : Pl M in cofinite, ∀ b : Sys K, res M (WhittakerExponentBound.ind K b : Sys F) P = ∑ g : K →ₐ[F] M, (letI := g.toRingHom.toAlgebra; res M b P)
def GaloisLiftInfinitesimalCharacters : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M], WPr F → InfinitesimalCharactersAdd F → WeakInduction F K → WeakInduction F M → WeakBaseChange F M →
  (∀ g : K →ₐ[F] M, @WeakBaseChange K M _ _ _ _ g.toRingHom.toAlgebra) → ∀ (g : K →ₐ[F] M) (γ : Sys K) L, HasIsobaricInfinitesimalCharacter₂ γ L → HasIsobaricInfinitesimalCharacter₂ (letI := g.toRingHom.toAlgebra; res M γ) fun τ => L (τ.comp g.toRingHom)
def St_addG : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M], WPr F → InfinitesimalCharactersAdd F → WeakInduction F M → WPr M → InfinitesimalCharactersAdd M
def InfinitesimalAdditivityDescent : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M], (∀ (γ : Sys K) L, HasIsobaricInfinitesimalCharacter₂ γ L → HasIsobaricInfinitesimalCharacter₂ (res M γ) fun τ => L (τ.comp (algebraMap K M))) → WPr M → InfinitesimalCharactersAdd M → InfinitesimalCharactersAdd K
def AdditivityOfAdditiveExponents : Prop := ∀ (k : Type) [Field k] [NumberField k], AdditiveExponentsAtInfinity k → InfinitesimalCharactersAdd k
def St_fin : Prop := ∀ (k : Type) [Field k] [NumberField k] (Y : RealIsobaricSum k) (γ : Sys k), Y.Unitary → (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) → ∃ S : RealIsobaricSum k, S.rank = Y.rank ∧ S.Unitary ∧
  (∀ v a, HasIwahoriParameters Y v a → (∀ z ∈ a, |ht v z| < 1 / 2) → S.HasIsobaricSatakeParameters v a) ∧ ∀ L, HasIsobaricInfinitesimalCharacter₂ γ L → ∀ τ, S.HasIsobaricInfinitesimalCharacter τ (L τ)
def WeakInductionLocalParameters : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form K) (Y : RealIsobaricSum k), WeakTransferTowers.IsWeakInduction f Y → Y.Unitary ∧ Y.rank = f.n * Module.finrank k K ∧
  ∀ (v : Pl k) (b : Sys K), (∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ Sat w f.φ (b w)) → HasIwahoriParameters Y v (WhittakerExponentBound.ind K b v)
def WeakLiftLocalParameters : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form k) (D : RealIsobaricSum K), WPr k → WeakInduction k K → Eigen f → WeakTransferTowers.WLf f D → D.Unitary ∧ D.rank = f.n ∧
  ∀ (w : Pl K) (α : List ℂ), HasIwahoriExponents (w.under (𝓞 k)) f α → HasIwahoriParameters D w ((α : Multiset ℂ).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def WeakTransfersAreExact : Prop := ExactnessOfWeakTransfers
def St_c2 : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → InfinitesimalCharactersAdd k → TemperedOfAlmostEverywhereTempered k → C2T k ∧ ((∀ n, TemperedAlmostEverywhereInRank k n) → C2 k)
def ExactTransferImplications : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → WhittakerExponentBound.T1F k → HalfIntegralAtInfinity k → TemperedOfOneFinitePlace₂ k ∧ Uns k ∧ (InfinitesimalCharactersAdd k → SinglePlaceTemperednessFacts k)
def SolubleTowerExactTransfer : Prop := ExactTransfersOverSolubleTowers
def AllFieldsExactTransfer : Prop := ExactTransfersOverAllFields

end GeneralLinearForms.ExactTransfers
