import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

section sp
variable {K : Fld} [NumberField K] {n : ℕ} {φ ψ : RamanujanSelberg.G K n → ℂ}

theorem sat_iff_ae (hφ : IsAlmostSphericalCuspForm φ) (hψ : IsAlmostSphericalCuspForm ψ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a) :
    ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a ↔ RamanujanSelberg.Sat u ψ a := by
  filter_upwards [hφ.2] with u hu
  obtain ⟨b, hb⟩ := hu
  intro a
  have hat : ∀ {c}, RamanujanSelberg.Sat u φ c → SatAt u φ c := fun hc => ⟨φ, ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hφ.1 hφ.2, hφ.1.ne, hc⟩
  refine ⟨fun h => hh u a (hat h), fun h => ?_⟩
  have := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hh u b (hat hb)) h
  exact this ▸ hb

theorem space_eq_of_satake_eq (hφ : IsAlmostSphericalCuspForm φ) (hψ : IsAlmostSphericalCuspForm ψ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a) :
    ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ := by
  have hs := sat_iff_ae hφ hψ hh
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext x
  refine ⟨fun ⟨_, hc, hx⟩ => ⟨hψ.2, hc, ?_⟩, fun ⟨_, hc, hx⟩ => ⟨hφ.2, hc, ?_⟩⟩
  · filter_upwards [hx, hs] with u h1 h2 a ha using h1 a ((h2 a).2 ha)
  · filter_upwards [hx, hs] with u h1 h2 a ha using h1 a ((h2 a).1 ha)

theorem loc_trans (hφ : IsAlmostSphericalCuspForm φ) (hψ : IsAlmostSphericalCuspForm ψ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a) {w : RamanujanSelberg.Pl K}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (h : ArtinGalois.Aut.Loc w ψ σ) : ArtinGalois.Aut.Loc w φ σ := by
  obtain ⟨-, T, hT, he, hy⟩ := h
  refine ⟨hφ.2, T, hT, he, fun y hy0 => ⟨(hy y hy0).1, ?_⟩⟩
  filter_upwards [(hy y hy0).2, sat_iff_ae hφ hψ hh] with u h1 h2 a ha
  exact h1 a ((h2 a).1 ha)

theorem satAt_unique (hψ : IsAlmostSphericalCuspForm ψ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a) {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ}
    (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b :=
  ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hh w a ha) (hh w b hb)

theorem satAt_of_fix (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl K} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hl : ArtinGalois.Aut.Loc w φ σ)
    {y : σ.V} (h0 : y ≠ 0) (h : ∀ g ∈ RamanujanSelberg.KO w n, σ.π g y = y) : ∃ a, SatAt w φ a := by
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down K (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF hn φ hφ.1)
  obtain ⟨E, hE⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hn hl hL
  refine ⟨_, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.satakeAt_of_spherical_component hn hφ π hL w ⟨E y, fun e => h0 (E.injective (e.trans (map_zero E).symm)), fun k hk => ?_⟩⟩
  rw [← hE]
  exact congrArg E (h k ((RamanujanSelberg.hkL K n w).1 ▸ hk))

theorem fix_bot (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl K} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hl : ArtinGalois.Aut.Loc w φ σ)
    (hw : ¬ ∃ a, SatAt w φ a) : ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  by_contra h0
  exact hw (satAt_of_fix hn hφ hl h0 ((ArtinGaloisProofs.FlathLocalFixedLines.mem_fix σ _ y).1 hy))

end sp

section wt
variable {B : Base} {D : Datum B} {φ ψ : RamanujanSelberg.G D.K D.N → ℂ}

theorem hasWt_of_space_eq {lam : RegularWeightTuple D} (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ) (h : HasWt lam φ) : HasWt lam ψ := by
  intro w hwc τ
  have := h w hwc τ
  simp only [ArtinGalois.Aut.HasComplexLocalParameter, he] at this
  exact this

theorem lamOf_basic {χ : Arith D} (hm : ∀ τ, χ.m τ = 0) : lamOf χ = basic D := by
  unfold lamOf
  simp [hm]

theorem exists_form (hI : StrongMultiplicityOneHypothesis) (hN : 0 < D.N) (hφ : IsAlmostSphericalCuspForm φ) : ∃ (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N),
    ArtinGalois.Aut.Sph f.φ ∧ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ) = ArtinGalois.Aut.SatakeSpan φ ∧ (∀ lam, HasWt lam (hn ▸ f.φ) ↔ HasWt lam φ) ∧
    (∀ w a, SatAt w φ a → RamanujanSelberg.Sat w f.φ a) ∧
    (∀ w a b, SatAt w φ a → SatAt w φ b → a = b) ∧
    ∃ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N,
      (∀ w, ArtinGalois.Aut.Loc w (hn ▸ f.φ) (σw w)) ∧ ∀ w, ArtinGalois.Aut.Loc w φ (σw w) := by
  obtain ⟨-, -, ψ, -, hψ, hh⟩ := hI D.K D.N φ hN hφ
  have he := space_eq_of_satake_eq hφ hψ hh
  let f : RamanujanSelberg.Form D.K := ⟨D.N, hN, ψ, hψ.1⟩
  choose σw hσ using fun w => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' f (N := D.N) rfl hψ.2 w
  exact ⟨f, rfl, hψ.2, he.symm, fun lam => ⟨hasWt_of_space_eq he.symm, hasWt_of_space_eq he⟩, hh, fun w a b => satAt_unique hψ hh,
    σw, hσ, fun w => loc_trans hφ hψ hh (hσ w)⟩

end wt
end ArtinGaloisProofs.GenEigenspaceTensorSums
