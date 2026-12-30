import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.RegularAlgebraicWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
open NumberField Filter
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql)
noncomputable section
namespace ArtinGaloisProofs.RegularAlgebraicVector
open ArtinGalois.Fam

theorem inj_a {B : Base} {D : Datum B} (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) : Function.Injective (lam.a τ) := by
  intro i j h
  simp only [RegularWeightTuple.a] at h
  rcases lt_trichotomy i j with hl | hl | hl
  · have := lam.mono τ hl; have : i.val < j.val := hl; omega
  · exact hl
  · have := lam.mono τ hl; have : j.val < i.val := hl; omega

theorem pz_parOf_eq_map_weight {B : Base} {D : Datum B} (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) :
    AutomorphicRepresentationsGL.pz (parOf lam τ) = (Finset.univ : Finset (Fin D.N)).val.map fun i => (lam.a τ i : ℂ) := by
  simp only [AutomorphicRepresentationsGL.pz, parOf, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast
  ring

theorem qz_parOf_eq_map_neg_weight {B : Base} {D : Datum B} (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) :
    AutomorphicRepresentationsGL.antiholomorphicExponents (parOf lam τ) = (Finset.univ : Finset (Fin D.N)).val.map fun i => ((-lam.a τ i : ℤ) : ℂ) := by
  simp only [AutomorphicRepresentationsGL.antiholomorphicExponents, parOf, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast
  ring

theorem pz_map_neg_eq_qz (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.pz (P.map fun x => (-x.1, x.2)) = AutomorphicRepresentationsGL.antiholomorphicExponents P := by
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast
  ring

theorem qz_map_neg_eq_pz (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.antiholomorphicExponents (P.map fun x => (-x.1, x.2)) = AutomorphicRepresentationsGL.pz P := by
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast
  ring

theorem good {B : Base} {D : Datum B} (c : Fin D.N → ℤ) (hc : Function.Injective c) :
    ((Finset.univ : Finset (Fin D.N)).val.map fun i => (c i : ℂ)).Nodup ∧
    ∀ z ∈ (Finset.univ : Finset (Fin D.N)).val.map fun i => (c i : ℂ), ∃ m : ℤ, z = m + ((D.N : ℂ) - 1) / 2 := by
  refine ⟨Finset.univ.nodup.map fun i j h => hc (Int.cast_injective h), fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  refine ⟨c i - B.b, ?_⟩
  have hp : (D.N : ℂ) = 2 * (B.b : ℂ) + 1 := by rw [show D.N = 2 * B.b + 1 from B.hp]; push_cast; rfl
  rw [hp]; push_cast; ring

theorem inf_good {B : Base} {D : Datum B} (lam : RegularWeightTuple D) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hw : HasWt lam φ)
    (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (hE : RamanujanSelberg.IsAdelicModelComparison e) {π : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)}
    (hR : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1) (σ : D.K →+* ℂ) :
    (π.inf σ).Nodup ∧ ∀ z ∈ π.inf σ, ∃ m : ℤ, z = m + ((D.N : ℂ) - 1) / 2 := by
  have hTC : IsTotallyComplex D.K := by
    let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    exact NumberField.isTotallyComplex_of_algebra B.E D.K
  set w := InfinitePlace.mk σ with hwd
  have hc : w.IsComplex := IsTotallyComplex.isComplex w
  have key : ∃ τ, π.parC ⟨w, hc⟩ = parOf lam τ ∨
      π.parC ⟨w, hc⟩ = (parOf lam τ).map fun x => (-x.1, x.2) := by
    rcases ArtinGaloisProofs.DescentRationality.above_or (D := D) w.embedding with ⟨τ, h⟩ | ⟨τ, h⟩
    · exact ⟨τ, Or.inl (ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE hR w hc _ ((hw w hc τ).1 h)).symm⟩
    · exact ⟨τ, Or.inr (ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE hR w hc _ ((hw w hc τ).2 h)).symm⟩
  obtain ⟨τ, hτ⟩ := key
  have hn : Function.Injective fun i => -lam.a τ i := fun i j h => inj_a lam τ (neg_injective h)
  by_cases hs : σ = w.embedding
  · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb π w hc σ rfl hs]
    rcases hτ with h | h <;> rw [h]
    · rw [pz_parOf_eq_map_weight]; exact good _ (inj_a lam τ)
    · rw [pz_map_neg_eq_qz, qz_parOf_eq_map_neg_weight]; exact good _ hn
  · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj π w hc σ rfl hs]
    rcases hτ with h | h <;> rw [h]
    · rw [qz_parOf_eq_map_neg_weight]; exact good _ hn
    · rw [qz_map_neg_eq_pz, pz_parOf_eq_map_weight]; exact good _ (inj_a lam τ)

end ArtinGaloisProofs.RegularAlgebraicVector

theorem ArtinGalois.Fam.regularAlgebraicVectorSameSatake_holds : ArtinGalois.Fam.RegularAlgebraicVectorSameSatake := by
  unfold ArtinGalois.Fam.RegularAlgebraicVectorSameSatake
  intro B D lam f hn hsph hw
  obtain ⟨n, pos, φ, hc⟩ := f
  dsimp only at hn
  subst hn
  dsimp only at hsph hw ⊢
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison D.K D.N
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down D.K ⟨D.N, pos, φ, hc⟩
  have hloc : ∀ v a, RamanujanSelberg.Sat v φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N φ π v hl).1 a h
  have hR : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1 := by
    refine ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e hE pos π hu φ ?_
    filter_upwards [hsph] with v ⟨a, ha⟩
    rw [(hloc v a ha).2]
    exact ha
  obtain ⟨f', hn', hsat, hinf⟩ := RamanujanSelberg.up D.K ⟨⟨D.N, π⟩, pos, hu⟩
  obtain ⟨n', pos', φ', hc'⟩ := f'
  dsimp only at hn'
  subst hn'
  have hs : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v φ' a := fun v a h => by
    obtain ⟨h1, h2⟩ := hloc v a h
    exact h2 ▸ hsat v h1
  refine ⟨⟨D.N, pos', φ', hc'⟩, rfl, Submodule.subset_span ⟨hsph, hc', Eventually.of_forall hs⟩,
    hsph.mono fun v ⟨a, ha⟩ => ⟨a, hs v a ha⟩, hs, fun τ => ⟨π.inf τ, hinf τ, ?_⟩⟩
  exact ArtinGaloisProofs.RegularAlgebraicVector.inf_good lam hw e hE hR τ
