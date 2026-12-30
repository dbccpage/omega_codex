import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.CuspFormFixedVector

section general
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem eq_of_ae (π π' : AutomorphicRepresentationsGL.Cusp K (Fin n)) (n0 : 0 < n)
    (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, RamanujanSelberg.satR π v = RamanujanSelberg.satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u

theorem inf_eq (f : RamanujanSelberg.Form K) (hs : ArtinGalois.Aut.Sph f.φ) (π : AutomorphicRepresentationsGL.Cusp K (Fin f.n)) (hL : RamanujanSelberg.Link f.φ π)
    {ψ : RamanujanSelberg.G K f.n → ℂ} (hψ : RamanujanSelberg.IsCuspForm ψ)
    (hae : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v ψ a) {τ : K →+* ℂ} {l : Multiset ℂ}
    (hI : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l) : π.inf τ = l := by
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp K (Fin f.n), π'.Unitary ∧ RamanujanSelberg.Link ψ π' := RamanujanSelberg.down K ⟨f.n, f.pos, ψ, hψ⟩
  have : π = π' := eq_of_ae π π' f.pos (by
    filter_upwards [hs, hae] with u hb h2
    obtain ⟨b, hb⟩ := hb
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K f.n f.φ π u hL).1 b hb).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K f.n ψ π' u hL').1 b (h2 b hb)).2.symm)
  subst this
  exact hL'.2 τ l hI

theorem good_vec (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) (hU : π.Unitary) :
    ∃ φ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ v, (π.loc v).Sph → RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v)) ∧
      (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (π.inf τ)) ∧
      ∀ w : RamanujanSelberg.Pl K, ∃ J : Subgroup (GL (Fin n) (w.adicCompletion K)), IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) ∧
        J ≤ RamanujanSelberg.KO w n ∧ ∀ k ∈ J, ∀ h, φ (h * RamanujanSelberg.finitePlaceEmbedding w k) = φ h := by
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV K n π
  have hcb := RamanujanSelberg.bdd K n π hn hU ψ hψ h0
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  refine ⟨fun g => ψ (e g), RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he hcb, fun v hs => ?_,
    fun τ => (RamanujanSelberg.infE RamanujanSelberg.isoB K n e ψ τ _ he).2 (RamanujanSelberg.fin_inf K n π ψ hψ τ), fun w => ?_⟩
  · obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K n v
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
    obtain ⟨α, hα⟩ := hsph.1 hs
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [hsat α hα]; simp
    · intro k hk' g
      show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k (hK ▸ hk')) (e g)
    · intro ϖ hϖ i hi g
      have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ (hk v hs) ϖ hϖ i hi (e g)
      rw [hsat α hα]
      simp only [RamanujanSelberg.hecke, map_mul, hjF]
      exact h
  · obtain ⟨U, hUo, hUK, hm⟩ := RamanujanSelberg.FiniteVectorLocalAveraging.fin_lev π w hψ
    refine ⟨U, hUo, (RamanujanSelberg.hkL K n w).1 ▸ hUK, fun k hk' g => ?_⟩
    show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding w k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (RamanujanSelberg.FiniteVectorLocalAveraging.tv_eq_self_of_mem_AL hm hk') (e g)

end general

theorem sph_of_unr (π : ArtinSoluble.Z.Form) (hs : ArtinGalois.Aut.Sph π.f.φ) (P : AutomorphicRepresentationsGL.Cusp π.K (Fin π.f.n)) (hL : RamanujanSelberg.Link π.f.φ P)
    {v : ArtinSoluble.QPlace} (hv : π.Unr v) : (P.loc (π.pl v)).Sph := by
  obtain ⟨V, ⟨a, ε, r, σ, hr, hσ, hiso⟩, hu⟩ := hv
  have hI := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds π.f.pos hs hσ P hL
  exact (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr hr σ P hI).1.1 (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.unr_of_iso (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_symm hiso) hu)

end ArtinGaloisProofs.CuspFormFixedVector

theorem ArtinGalois.GLnCohomologyOccurrence.formVecS_holds : ArtinGalois.GLnCohomologyOccurrence.FormVecS := by
  unfold ArtinGalois.GLnCohomologyOccurrence.FormVecS
  intro π _
  have hs : ArtinGalois.Aut.Sph π.f.φ := π.sph
  obtain ⟨P, hU, hL⟩ := RamanujanSelberg.down π.K π.f
  obtain ⟨φ, hc, hsat, hinf, hlev⟩ := ArtinGaloisProofs.CuspFormFixedVector.good_vec P π.f.pos hU
  have hloc : ∀ v a, RamanujanSelberg.Sat v π.f.φ a → RamanujanSelberg.Sat v φ a := fun v a ha => by
    obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ π.f.φ P v hL).1 a ha
    exact h2 ▸ hsat v h1
  have hsg : ArtinGalois.Aut.Sph φ := hs.mono fun v hv => hv.elim fun a ha => ⟨a, hloc v a ha⟩
  have hw : ∀ s : π.K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter s φ ((π.weights s).val.map fun k : ℤ => (k : ℂ) - π.x) := fun s => by
    obtain ⟨ψ, hψ, hae, hI⟩ := π.inf s
    exact ArtinGaloisProofs.CuspFormFixedVector.inf_eq π.f hs P hL hψ hae hI ▸ hinf s
  let g : RamanujanSelberg.Form π.K := ⟨π.f.n, π.f.pos, φ, hc⟩
  refine ⟨g, rfl, Eventually.of_forall hloc, hsg, fun s => ⟨_, hw s, ?_, fun z hz => ?_⟩, hw,
    fun v hv => ⟨_, hsat _ (ArtinGaloisProofs.CuspFormFixedVector.sph_of_unr π hs P hL hv)⟩, hlev, fun w => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex g hsg w⟩
  · exact (π.weights s).nodup.map fun i j h => by simpa using h
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨b, hb⟩ := π.odd
    refine ⟨k - b, ?_⟩
    show (k : ℂ) - π.x + π.x = ((k - b : ℤ) : ℂ) + ((π.f.n : ℂ) - 1) / 2
    rw [hb]
    push_cast
    ring
