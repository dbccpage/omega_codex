import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
open NumberField IsDedekindDomain Polynomial Filter
open NumberField.InfinitePlace.Completion
noncomputable section
namespace UnitaryTraceFormula
variable {K : Type} [Field K] [NumberField K]
def RegAlgTw (f : RamanujanSelberg.Form K) (e : ℤ) : Prop := ∀ τ : K →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l ∧ l.Nodup ∧
  ∀ z ∈ l, ∃ m : ℤ, z + e / 2 = m + ((f.n : ℂ) - 1) / 2
def SignChar (χ : RamanujanSelberg.G K 1 → ℂ) : Prop := RamanujanSelberg.IsCuspForm χ ∧ ∃ s : ℂ, ∀ (w : InfinitePlace K) (hw : w.IsReal) g,
  χ (g * RamanujanSelberg.infinitePlaceEmbedding w (ringEquivRealOfIsReal hw) (-1)) = s * χ g
def Attached (f : RamanujanSelberg.Form K) (e : ℤ) {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ)
    (r : Gal(AlgebraicClosure K/K) →* GL (Fin f.n) (PadicAlgCl l)) : Prop :=
  Continuous r ∧ (rep r).IsSemisimpleRepresentation ∧
    ∀ (v : RamanujanSelberg.Pl K) (a : Multiset ℂ), (l : 𝓞 K) ∉ v.asIdeal → RamanujanSelberg.Sat v f.φ a → Unramified r v ∧
      ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, (r (Φ.σ : Gal(AlgebraicClosure K/K))⁻¹).val.charpoly.map (ι : PadicAlgCl l →+* ℂ) =
        (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ ((f.n : ℤ) - 1 - e) * α)).prod
def GaloisRepPolarisableTotallyReal : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (f : RamanujanSelberg.Form K) (e : ℤ) (χ : RamanujanSelberg.G K 1 → ℂ)
  (l : ℕ) [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ), RegAlgTw f e → SignChar χ →
  (∀ᶠ v in cofinite, ∃ a c, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.Sat v χ {c} ∧ a.map (fun z => c * z⁻¹) = a) → ∃ r, Attached f e ι r
def GaloisRepPolarisableCM : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (f : RamanujanSelberg.Form K) (e : ℤ)
  (χ : RamanujanSelberg.G (maximalRealSubfield K) 1 → ℂ) (l : ℕ) [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ), RegAlgTw f e → SignChar χ →
  (∀ᶠ v in cofinite, ∃ a c, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.Sat (v.under (𝓞 (maximalRealSubfield K))) χ {c} ∧ ∀ v', IsConjugatePlace v v' →
    RamanujanSelberg.Sat v' f.φ (a.map fun z => c ^ v.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield K)) * z⁻¹)) → ∃ r, Attached f e ι r
end UnitaryTraceFormula
