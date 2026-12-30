import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.Defs
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions

set_option autoImplicit false

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.b1_rank2

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {p : ℕ} [Fact p.Prime]

def theta (l : CharactersWithLocalConditions.G → ℚ_[p]) (hadd : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, l (x * y) = l x + l y) :
    CharactersWithLocalConditions.Gal k →* Multiplicative ℚ_[p] :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (l g.1)) fun g h => by
    show Multiplicative.ofAdd (l (g.1 * h.1)) = _
    rw [hadd _ g.2 _ h.2]; rfl

theorem theta_cont (l : CharactersWithLocalConditions.G → ℚ_[p]) (hadd : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, l (x * y) = l x + l y)
    (hc : ContinuousOn l (CharactersWithLocalConditions.Gal k : Set CharactersWithLocalConditions.G)) : Continuous (theta l hadd) := by
  have : Continuous fun g : CharactersWithLocalConditions.Gal k => l g.1 := hc.comp_continuous continuous_subtype_val fun g => g.2
  exact continuous_ofAdd.comp this

theorem hecke_cont {θ : CharactersWithLocalConditions.Gal k →* Multiplicative ℚ_[p]} (h : Continuous θ) : Continuous (WeilDeligneTheory.hecke k θ) := by
  obtain ⟨F, hF, -, e⟩ := hecke_lift h
  exact (hF.comp (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).inv.congr fun a => (e a).symm

theorem continuous_finitePlaceMap (v : HeightOneSpectrum (𝓞 k)) : Continuous (WeilDeligneTheory.R.atF v) :=
  (ClassFieldsTheory.B.continuous_localIdele₄ v).congr fun b => WeilDeligneTheory.R.eq_of_isLocalIdeleAtFinitePlace (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b) (localIdele_spec v b)

def psi (v : HeightOneSpectrum (𝓞 k)) (θ : CharactersWithLocalConditions.Gal k →* Multiplicative ℚ_[p]) (x : (FinitePlaceCompletion v)ˣ) : ℚ_[p] :=
  Multiplicative.toAdd (WeilDeligneTheory.hecke k θ (WeilDeligneTheory.R.atF v x))

theorem psi_eq (v : HeightOneSpectrum (𝓞 k)) (x : (FinitePlaceCompletion v)ˣ) (hx : x ∈ CompletionUnits v) :
    ∃ g : CharactersWithLocalConditions.Gal k, ∀ (l : CharactersWithLocalConditions.G → ℚ_[p]) (hadd : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, l (x * y) = l x + l y),
      ContinuousOn l (CharactersWithLocalConditions.Gal k : Set CharactersWithLocalConditions.G) → psi v (theta l hadd) x = l g.1 := by
  obtain ⟨P, hP, ho⟩ := exists_over k v
  obtain ⟨g, hg, e⟩ := ArtinSoluble.CFT.inertiaReciprocity_surjective v P hP ho ⟨x, hx⟩
  refine ⟨g, fun l hadd hc => ?_⟩
  have := ArtinSoluble.CFT.hecke_inertiaReciprocity (theta_cont l hadd hc) v P hP ho g hg
  rw [e] at this
  unfold psi; rw [this]; rfl


theorem vanish (hoff : UnitsOff) {n : ℕ} {w : Fin n → HeightOneSpectrum (𝓞 k)} {u : ∀ j, ((w j).adicCompletion k)ˣ}
    (hat : ∀ f : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ → ℚ_[p],
      (∀ v x y, f v (x * y) = f v x + f v y) → (∀ v, Continuous (f v)) → (∀ j, f (w j) (u j) = 0) →
      ∀ v, (p : 𝓞 k) ∈ v.asIdeal → ∀ x : (v.adicCompletion k)ˣ, Valued.v (x : v.adicCompletion k) = 1 → f v x = 0)
    (l : CharactersWithLocalConditions.G → ℚ_[p]) (hadd : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, l (x * y) = l x + l y)
    (hc : ContinuousOn l (CharactersWithLocalConditions.Gal k : Set CharactersWithLocalConditions.G)) (h0 : ∀ j, psi (w j) (theta l hadd) (u j) = 0) :
    ∀ g ∈ CharactersWithLocalConditions.Gal k, l g = 0 := by
  have hθ := theta_cont l hadd hc
  have add_pow_frobenius : ∀ v x y, psi v (theta l hadd) (x * y) = psi v (theta l hadd) x + psi v (theta l hadd) y :=
    fun v x y => by unfold psi; rw [map_mul, map_mul]; rfl
  have fc : ∀ v, Continuous (psi v (theta l hadd)) := fun v =>
    continuous_toAdd.comp ((hecke_cont hθ).comp (continuous_finitePlaceMap v))
  have hall : ∀ v (x : (FinitePlaceCompletion v)ˣ), x ∈ CompletionUnits v → psi v (theta l hadd) x = 0 := fun v x hx => by
    by_cases hp : (p : 𝓞 k) ∈ v.asIdeal
    · exact hat (fun v => psi v (theta l hadd)) add_pow_frobenius fc h0 v hp x (mem_completionUnits_iff_valued.1 hx)
    · exact hoff k p v hp _ (add_pow_frobenius v) (fc v) x (mem_completionUnits_iff_valued.1 hx)
  have unr : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : CharactersWithLocalConditions.Gal k, g.1 ∈ Ine P → theta l hadd g = 1 := by
    intro P hP g hg
    let v := (ptP k inferInstance P hP).v
    have ho : P.under (𝓞 k) = v.asIdeal := rfl
    have e := ArtinSoluble.CFT.hecke_inertiaReciprocity hθ v P hP ho g hg
    rw [← e]
    have := hall v _ (ArtinSoluble.CFT.recI v P hP ho g hg).2
    unfold psi at this
    exact Multiplicative.toAdd.injective this
  intro g hg
  have := ArtinSoluble.CFT.pow_eq_one_of_unramified hθ unr ⟨g, hg⟩
  have h2 : ((ArtinSoluble.CFT.classNo k * 2 : ℕ) : ℚ_[p]) * l g = 0 := by
    have := congrArg Multiplicative.toAdd this
    simpa [theta, nsmul_eq_mul] using this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (Nat.cast_ne_zero.2 (mul_ne_zero ArtinSoluble.CFT.classNo_ne two_ne_zero))
  · exact h

end ArtinGaloisProofs.b1_rank2
