import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointMinimality.Minimal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Construction
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Torus
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Minimal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.LinkMinimal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.CoefficientExtensionMinimality
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Fibre
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

theorem Point.IsSeed.spans (ok : Ok n b S) (h : z.IsSeed) :
    z.pt.Spans ∧ z.coranks = n ∧ ∀ w ∈ S.primes, Deep w → z.pt.Sep w :=
  ⟨ArtinAllFieldsProofs.YSeeds.spans_of_seed ok h, ArtinAllFieldsProofs.YSeeds.coranks_eq ok h, fun _ hw hd => ArtinAllFieldsProofs.YSeeds.sep_deep h hw hd⟩

theorem Point.IsSeed.tangentDim_fibre (ok : Ok n b S) (h : z.IsSeed) :
    z.tangentDim (ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}) + (n + 1) * (F.d + tamePrimeCount S.primes + 1) ≤ expectedDimension n S + 2 * n := ArtinAllFieldsProofs.YSeeds.tangentDim_fibre_le ok h

variable (h : Seeded n b S)
include h

theorem Seeded.submersion (hz : z.IsSeed) : z.tangentDim (ts n b S) ≤ expectedDimension n S ∧
    let f := Ideal.Quotient.lift _ z.f hz.le
    ∀ d ∈ Der (f.comp (Y0.torus n b S)) (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _),
      ∃ d' ∈ Der f ∅, d = d' ∘ Y0.torus n b S := Sd.submersion h hz

theorem Seeded.minimal_link (hz : z.ker = I0 n b S) (j : Fin n) : Minimal S.IsLink (z.characterRatioPrimes j.castSucc j.succ) := by
  have ok := h.toClean.toOk
  have hk : (Point.ofPrime z.ker).ker = I0 n b S := (Point.ker_ofPrime z.ker).trans hz
  have sd := h.seed _ hk
  have e : z.characterRatioPrimes = (Point.ofPrime z.ker).characterRatioPrimes := by
    simp only [Point.characterRatioPrimes, Point.specialFibrePrime, Point.ker_ofPrime]
  rw [e]
  refine Sd.link_of_submersion ok sd hk (fun x => ?_) (h.submersion sd).2 j
  obtain ⟨a, c, c0, rfl⟩ := IsFractionRing.div_surjective (A := Y n b S ⧸ z.ker) (K := z.ker.ResidueField) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hc : algebraMap (Y n b S) z.ker.ResidueField c ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c0
    (Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [← Ideal.ker_algebraMap_residueField z.ker]))
  exact ⟨a, c, hc, div_mul_cancel₀ _ hc⟩

variable {O A k : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [Field k] (φ : Y n b S →+* A) [IsLocalHom φ] {ι : O →+* A}
  {f : A →+* k} {x : Pt O (S.Tor (n + 1)) k} (hx : ((upt n b S).map φ).ToTorus b S ι f x)
  (ho : ((upt n b S).map (f.comp φ)).InOrder S x.chr ⊥)
include hx ho

omit h in
theorem torus_ker (ok : Ok n b S) (h0 : I0 n b S ≤ (Point.mk (f.comp φ)).ker) : S.eis O _ ≤ RingHom.ker x ∧
    S.ratios (RingHom.ker x) = (Point.mk (f.comp φ)).characterRatioPrimes ∧
    ∀ I, S.IsFamily I ∧ S.famIdeal O I ≤ RingHom.ker x ↔ (Point.mk (f.comp φ)).Contributes I :=
  ArtinAllFieldsProofs.YSeeds.torus_ker' ok hx ho h0

theorem Seeded.minimal_seed [IsCoef p O] (hφ : φ.Flat) (hm : (maximalIdeal _).map φ = maximalIdeal A)
    (hι : Function.Surjective ((residue A).comp ι)) (hf : RingHom.ker f = (I0 n b S).map φ) : Minimal S.IsSeedPt (RingHom.ker x) := by
  have ok := h.toClean.toOk
  have gen : (Point.mk (f.comp φ)).ker = I0 n b S := by
    let _ := φ.toAlgebra
    have fl : Module.Flat (Y n b S) A := hφ
    have ff := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y n b S) (B := A)
    exact (RingHom.comap_ker f φ).symm.trans ((congrArg (Ideal.comap φ) hf).trans (Ideal.comap_map_eq_self_of_faithfullyFlat (B := A) (I0 n b S)))
  have sd := h.seed _ gen
  obtain ⟨eis, rat, -⟩ := torus_ker φ hx ho ok gen.ge
  have min := Sd.minimal_of_submersion ok sd gen (h.submersion sd).2
  have bot : (Point.mk (f.comp φ)).specialFibrePrime = ⊥ := by rw [Point.specialFibrePrime, gen, Ideal.map_quotient_self]
  rw [bot] at min
  exact ArtinAllFieldsProofs.YSeeds.minimal_seed_of_torus ok hφ hm hx ho hf ⟨RingHom.ker_isPrime _, eis, rat.symm ▸ sd.seed⟩ min

end ArtinAllFields.Gal
