import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.CuspMultiplier
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Multiplier
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.WeilPairingMultiplier
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Places
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ZetaProduct
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ShapiroDeterminants
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Transfer
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Values
import Gln.AnabelianGeometry.ReciprocityLaw.EulerProducts
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Topology LObject CompletedGroupRing

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  (hX : X.IsHyperbolic) {P : Presentation X} {ε : GaloisGroup K →ₜ* ℤ_[p]ˣ}
include hX

theorem eventually_eq_cyclotomic (fillings : Weights.FillingsExist) (tate : DeRham.AxSenTate p)
    {B : DeRham.DeRhamRing p} (fontaineMazur : DeRham.FontaineMazur B) (pure : Step.AbelianPure)
    (hp : X.IsAdmissible p) (top : P.n = 0 → P.ActsOnTop p ε) (loops : P.n ≠ 0 → P.ActsOnCusps p ε) :
    ∀ᶠ σ in 𝓝 1, ε σ = cyclotomicCharacter _ p σ.toRingEquiv := by
  by_cases hP : P.n = 0
  · exact (isMultiplier_of_actsOnTop hP (top hP)).eventually_eq hP tate fontaineMazur pure hX
      hp.finitelyRamified hp.above
  obtain ⟨Y, X', -, ⟨F⟩, hX'⟩ := fillings K X hX ⊤
  obtain ⟨Q, hQ⟩ : ∃ Q : Presentation X', Q.n = 0 :=
    have ⟨g, _, a, b, c, h, hc⟩ := hX'
    ⟨⟨g, 0, a, b, c, by omega, h, hc⟩, rfl⟩
  have inherits := Weights.fillingsInherit K X hX Y X' F
  have h := IsMultiplier.eventually_eq (ε := ε.comp ⟨Y.restrict, Y.isOpenEmbedding_restrict.continuous⟩)
    hQ (isMultiplier_of_actsOnCusps F hX hP (loops hP) Q hQ) tate fontaineMazur pure hX'.isHyperbolic
    (inherits.finitelyRamified p hp.finitelyRamified)
    fun w hw => inherits.weights w ⟨w.under (𝓞 K), hp.above _ (by simpa using hw), ⟨rfl⟩⟩
  rw [← Y.restrict.map_one, ← Y.isOpenEmbedding_restrict.map_nhds_eq, eventually_map]
  exact h.mono fun σ hσ => hσ.trans (Weights.Embedding.cyclotomicCharacter_eq
    Y.τ.toRingEquiv.toRingHom fun y => (Y.restrict_apply σ y).symm)

variable [LinearOrder (Place K)] {φ : Place K → GaloisGroup K} (hφ : ∀ v, IsFrobenius v (φ v))
  {x : K₁ (MvPowerSeries (Place K) (CompletedGroupRing p X.E))} (hx : X.IsLObject φ x)
include hφ hx

theorem exists_value (top : P.n = 0 → P.ActsOnTop p ε) (loops : P.n ≠ 0 → P.ActsOnCusps p ε)
    (Y : X.Level) (V : Y.Layer p) : ∃ Z, HasValue x (permutation p Y.R) Z ∧ V.IsZetaFunction ε Z := by
  classical
  choose e he using X.surjective
  have F (σ) : P.Lift p (e σ) := (Join.nonempty_lift (foxResolution K X P p) _).some
  obtain ⟨y, hy, h⟩ := transferOfProduct _ _ _ (Place K) _ _ _ (foxResolution K X P p) _ fun v => F (φ v)
  simp only [CompletedGroupRing.map_of, he] at hy
  obtain rfl := transferUnique _ _ _ _ _ _ hy hx
  refine ⟨_, ?_, fun v => (F (φ v)).value (permutation p Y.R), rfl,
    fun v => Join.constantCoeff_value _ _, ?_⟩
  · let _ := Fintype.ofFinite (X.E ⧸ Y.R.toSubgroup)
    rw [← coe_permutationHom]
    exact h _ _ (permutationHom p Y.R).toRingHom
  filter_upwards [frobeniusCycles K X Y] with v ⟨finite, hv⟩
  obtain ⟨r, hr, hc⟩ := hv _ (hφ v)
  let _ := @Fintype.ofFinite _ finite
  refine ⟨r, hr, ?_⟩
  rw [finprod_eq_prod_of_fintype]
  exact Join.value_eq_prod P ε V (valueOnCocycles foxResolution) shapiro cuspSequence hX top loops _
    (by rwa [he])

theorem exists_character (fillings : Weights.FillingsExist) (tate : DeRham.AxSenTate p)
    {B : DeRham.DeRhamRing p} (fontaineMazur : DeRham.FontaineMazur B) (pure : Step.AbelianPure)
    (hp : X.IsAdmissible p) :
    ∃ ε : GaloisGroup K →ₜ* ℤ_[p]ˣ, (∀ᶠ σ in 𝓝 1, ε σ = cyclotomicCharacter _ p σ.toRingEquiv) ∧
      ∀ (Y : X.Level) (V : Y.Layer p), ∃ Z, HasValue x (permutation p Y.R) Z ∧ V.IsZetaFunction ε Z := by
  obtain ⟨P⟩ : Nonempty (Presentation X) :=
    have ⟨g, n, h, a, b, c, hP, hc⟩ := hX.type
    ⟨g, n, a, b, c, h, hP, hc⟩
  obtain ⟨ε, top, loops⟩ : ∃ ε, (P.n = 0 → P.ActsOnTop p ε) ∧ (P.n ≠ 0 → P.ActsOnCusps p ε) := by
    by_cases hn : P.n = 0
    · simpa [hn] using topCharacter K X P p hn
    · simpa [hn] using cuspCharacter K X hX P p hn
  exact ⟨ε, eventually_eq_cyclotomic hX fillings tate fontaineMazur pure hp top loops,
    exists_value hX hφ hx top loops⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
