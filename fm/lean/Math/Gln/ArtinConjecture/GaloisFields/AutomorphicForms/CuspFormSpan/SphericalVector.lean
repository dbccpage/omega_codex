import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.F8B_vec
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

variable {K : Type} [Field K] [NumberField K]

theorem uniq {n : ℕ} (π π' : Cusp K (Fin n)) (n0 : 0 < n) (h : ∀ᶠ v in cofinite, satR π v = satR π' v) :
    π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0)
    (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u

theorem dn (f : Form K) (π : UC K) (h1 : f.n = π.1.1) (h2 : ∀ᶠ v in cofinite, Sat v f.φ (sat π v)) :
    ∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a := by
  obtain ⟨π', e, a, -⟩ := dnF K f
  have : π' = π := by
    obtain ⟨⟨n, ρ⟩, p, u⟩ := π
    obtain ⟨⟨n', ρ'⟩, p', u'⟩ := π'
    obtain rfl : n' = f.n := e
    obtain rfl : f.n = n := h1
    obtain rfl : ρ' = ρ := uniq _ _ p (by
      filter_upwards [h2] with v hv
      exact (a v _ hv).2)
    rfl
  subst this
  exact a

theorem vec_main {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ}
    (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (RamanujanSelberg.IsCuspForm ψ ∧ ArtinGalois.Aut.Sph ψ) ∧
      ∀ w a, (∃ χ ∈ ArtinGalois.Aut.SatakeSpan φ, χ ≠ 0 ∧ RamanujanSelberg.Sat w χ a) → RamanujanSelberg.Sat w ψ a := by
  obtain ⟨π, e, hA, -⟩ := RamanujanSelberg.dnF K ⟨n, hn, φ, hc⟩
  obtain ⟨⟨m, pos, φ', c'⟩, e', hU, -⟩ := RamanujanSelberg.up K π
  obtain rfl : m = n := e'.trans e
  have key : ∀ u a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a := fun u a h => by
    obtain ⟨h1, h2⟩ := hA u a h
    rw [← h2]
    exact hU u h1
  have hmem : φ' ∈ ArtinGalois.Aut.SatakeSpan φ :=
    Submodule.subset_span ⟨hs, c', Eventually.of_forall fun u a h => key u a h⟩
  refine ⟨φ', hmem, ⟨c', hs.mono fun u hu => hu.elim fun a ha => ⟨a, key u a ha⟩⟩, ?_⟩
  rintro w a ⟨ψ', hψ', hne, hsat⟩
  obtain ⟨⟨hc2, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main hc hs hψ' hne
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 hc.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem hc hs h0 hψ'
  have hOf : ∀ᶠ u in cofinite, RamanujanSelberg.Sat u ψ' (RamanujanSelberg.sat π u) := (hs.and G.sat).mono fun u hu => by
    obtain ⟨b, hb⟩ := hu.1
    obtain ⟨-, h2⟩ := hA u b hb
    rw [h2]
    exact hu.2 b hb
  obtain ⟨h1, h2⟩ := dn ⟨_, hn, ψ', hc2⟩ π e.symm hOf w a hsat
  rw [← h2]
  exact hU w h1

end ArtinGaloisProofs.F8B_vec

theorem ArtinGalois.Fam.sphericalVectorOfLocalParameters_holds₂ : ArtinGalois.Fam.SphericalVectorOfLocalParameters := by
  unfold ArtinGalois.Fam.SphericalVectorOfLocalParameters
  intro _ _ _
  unfold ArtinGalois.Fam.ExistsSphericalCuspVector ArtinGalois.Fam.ForAllSphericalCuspForms
  intro K _ n φ hn hφ
  exact ArtinGaloisProofs.F8B_vec.vec_main hn hφ.1 hφ.2
