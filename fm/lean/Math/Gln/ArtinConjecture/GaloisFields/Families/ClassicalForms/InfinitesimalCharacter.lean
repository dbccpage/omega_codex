import Gln.ArtinConjecture.GaloisFields.Families.ClassicalForms.WeightAtInfinity
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.BasicWeightAtInfinity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem complexParameter_eq_basicWeight (hI : ArtinGalois.Fam.AutomorphicInputs) (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (n : ℕ) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hF : IsForm n χ φ) (hs : ArtinGalois.Aut.Sph φ) (w : InfinitePlace D.K) (hw : w.IsComplex) (Q : Multiset (ℤ × ℂ))
    (hQ : ArtinGalois.Aut.HasComplexLocalParameter w hw φ Q) : AutomorphicRepresentationsGL.pz Q = bw B.b B.κ D.N ∧ AutomorphicRepresentationsGL.antiholomorphicExponents Q = bw B.b B.κ D.N := by
  have hn : 0 < D.N := B.fp.out.pos
  have uq := (hI.smo D.K D.N φ hn ⟨hF.1, hs⟩).2.1 w hw
  have hW := hF.2.2.1
  rcases ArtinGaloisProofs.WeightsAbovePlaces.above_or_above_conjugate (D := D) w.embedding with h | h
  · have hX := (hW w hw _).1 h
    rw [uq.unique hQ hX]
    exact ⟨pz_parOf_eq_basicWeight χ hm _, qz_parOf_eq_basicWeight χ hm _⟩
  · have hX := (hW w hw _).2 h
    rw [uq.unique hQ hX, pz_map_neg_eq_qz₂, qz_map_neg_fst_eq_pz]
    exact ⟨qz_parOf_eq_basicWeight χ hm _, pz_parOf_eq_basicWeight χ hm _⟩

theorem infinitesimalCharacter_eq_basicWeight (hI : ArtinGalois.Fam.AutomorphicInputs) (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (n : ℕ) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hF : IsForm n χ φ) (hs : ArtinGalois.Aut.Sph φ) (P : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hU : P.Unitary) (hL : RamanujanSelberg.Link φ P)
    (σ : D.K →+* ℂ) : P.inf σ = bw B.b B.κ D.N := by
  have : IsTotallyComplex D.K := ArtinGaloisProofs.WeightsAbovePlaces.tc (D := D)
  have hn : 0 < D.N := B.fp.out.pos
  let w := InfinitePlace.mk σ
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  have hPC := ArtinGaloisProofs.WeightConventionPairing.complexParameter_of_linked hs P hn hU hL w hw
  obtain ⟨h1, h2⟩ := complexParameter_eq_basicWeight hI χ hm n hF hs w hw _ hPC
  by_cases he : σ = w.embedding
  · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb P w hw σ rfl he, h1]
  · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj P w hw σ rfl he, h2]

theorem fin_of (s : Finset ℤ) {N : ℕ} (f : Fin N → ℤ)
    (h : s.val.map (fun t : ℤ => (t : ℂ) - ((0 : ℝ) : ℂ)) = Finset.univ.val.map fun i => ((f i : ℤ) : ℂ)) :
    s = Finset.univ.image f := by
  ext t
  rw [Finset.mem_image]
  constructor
  · intro ht
    have : (t : ℂ) - ((0 : ℝ) : ℂ) ∈ s.val.map (fun t : ℤ => (t : ℂ) - ((0 : ℝ) : ℂ)) := Multiset.mem_map.2 ⟨t, ht, rfl⟩
    rw [h] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    exact ⟨i, Finset.mem_univ _, by simpa using hi⟩
  · rintro ⟨i, -, rfl⟩
    have : ((f i : ℤ) : ℂ) ∈ Finset.univ.val.map fun i => ((f i : ℤ) : ℂ) := Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
    rw [← h] at this
    obtain ⟨u, hu, hu'⟩ := Multiset.mem_map.1 this
    have : u = f i := by simpa using hu'
    exact this ▸ hu

end ArtinGaloisProofs.BasicWeightAtInfinity
