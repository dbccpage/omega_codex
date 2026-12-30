import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.UnitsSurjection
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.IdelicHilbertNinety
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
set_option autoImplicit false
open scoped NumberField Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
noncomputable section
namespace ArtinGaloisProofs.RationalGaloisHomLine

abbrev K0 : Fld := ⊥

theorem bot_rat : ∀ x : ↥K0, ∃ r : ℚ, (r : ↥K0) = x := fun x => by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 x.2
  exact ⟨r, Subtype.ext (by rw [← hr]; simp)⟩

theorem mem_gal (g : G) : g ∈ Gal K0 := by
  show g ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_bot]; trivial

variable {p : ℕ} [Fact p.Prime]

def localUnitComponent (θ : Gal K0 →* Multiplicative ℚ_[p]) (v : HeightOneSpectrum (𝓞 K0)) : CompletionUnits v →* Multiplicative ℚ_[p] :=
  (WeilDeligneTheory.hecke K0 θ).comp ((atF v).comp (CompletionUnits v).subtype)

theorem continuous_locv (θ : Gal K0 →* Multiplicative ℚ_[p]) (hθ : Continuous θ) (v : HeightOneSpectrum (𝓞 K0)) :
    Continuous (localUnitComponent θ v) := by
  obtain ⟨F, hF, -, e⟩ := hecke_lift hθ
  have c : Continuous (WeilDeligneTheory.hecke K0 θ) := (hF.comp (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K0).1).inv.congr fun a => (e a).symm
  have c1 : Continuous (atF v) := (ClassFieldsTheory.B.continuous_localIdele₄ v).congr fun b => R.eq_of_isLocalIdeleAtFinitePlace (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b) (localIdele_spec v b)
  exact c.comp (c1.comp continuous_subtype_val)

theorem locv_recI_eq_apply (θ : Gal K0 →* Multiplicative ℚ_[p]) (hθ : Continuous θ) (v : HeightOneSpectrum (𝓞 K0))
    (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K0) = v.asIdeal) (g : Gal K0) (hg : g.1 ∈ Ine P) :
    localUnitComponent θ v (ArtinSoluble.CFT.recI v P hP ho g hg) = θ g :=
  ArtinSoluble.CFT.hecke_inertiaReciprocity hθ v P hP ho g hg

theorem character_eq_one_on_inertia₂ (θ : Gal K0 →* Multiplicative ℚ_[p]) (hθ : Continuous θ) (P : Ideal Zb) (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) (g : Gal K0) (hg : g.1 ∈ Ine P) : θ g = 1 := by
  obtain ⟨q, hq, hqP⟩ := DworkFamily.M.MonodromyResidueSums.exists_prime P hP
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 K0), P.under (𝓞 K0) = v.asIdeal := ⟨(ptP K0 inferInstance P hP).v, rfl⟩
  have hqv := (WeilDeligneTheory.R.mem_over ho).1 hqP
  have hne : q ≠ p := fun e => hp (e ▸ hqP)
  obtain ⟨ψ, hψ, hs⟩ := units_onto bot_rat hqv
  obtain ⟨u, hu⟩ := hs (ArtinSoluble.CFT.recI v P hP ho g hg)
  rw [← locv_recI_eq_apply θ hθ v P hP ho g hg, ← hu]
  exact units_trivial hne ((localUnitComponent θ v).comp ψ) ((continuous_locv θ hθ v).comp hψ) u

theorem p_line (v : HeightOneSpectrum (𝓞 K0)) (hv : (p : 𝓞 K0) ∈ v.asIdeal) :
    ∃ b0 : CompletionUnits v, ∀ f : CompletionUnits v →* Multiplicative ℚ_[p], Continuous f → f b0 = 1 → ∀ b, f b = 1 := by
  obtain ⟨ψ, hψ, hs⟩ := units_onto bot_rat hv
  obtain ⟨u0, hu0⟩ := units_line (p := p)
  refine ⟨ψ u0, fun f hf h0 b => ?_⟩
  obtain ⟨u, rfl⟩ := hs b
  exact hu0 (f.comp ψ) (hf.comp hψ) h0 u

end ArtinGaloisProofs.RationalGaloisHomLine
