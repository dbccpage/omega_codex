import Gln.ArtinConjecture.AllFields.GaloisPoints.JacobianCriterion
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.FacesNormal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.ResidueExtension
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {n e : ℕ} {t : Fin n → R}

def face (p : ℕ) (t : Fin n → R) (c : Finset (Option (Fin n))) : Ideal R := .span ((·.elim (p : R) t) '' (c : Set (Option (Fin n))))

omit [Fact p.Prime] in
@[simp] theorem face_empty : face p t ∅ = ⊥ := by simp [face]
omit [Fact p.Prime] in
@[simp] theorem face_univ : face p t .univ = fibre p t := by
  simp [face, fibre, Option.range_eq, Function.comp_def]

theorem IsCut.le_dim {d : ℕ} (h : IsCut p I d) (s : Finset R) {z : Point R} (hz : z.ker ∈ (I ⊔ .span s).minimalPrimes) :
    d + 1 ≤ z.dim + s.card := ArtinAllFieldsProofs.YNice.le_dim h s hz

variable (h : IsNice p I t e) (c : Finset (Option (Fin n)))
include h
theorem IsNice.isPrime : (I ⊔ face p t c).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).1 (ArtinAllFieldsProofs.YNice.normal h c).1
theorem IsNice.normal : IsIntegrallyClosed (R ⧸ I ⊔ face p t c) := (ArtinAllFieldsProofs.YNice.normal h c).2
theorem IsNice.notMem {a : Option (Fin n)} (ha : a ∉ c) : a.elim (p : R) t ∉ I ⊔ face p t c := by
  have := IsNice.isPrime h c
  have := ArtinAllFieldsProofs.YNice.notMem_minimal h ha (z := Point.ofPrime (I ⊔ face p t c))
    (by rw [Point.ker_ofPrime]; exact ⟨⟨this, le_rfl⟩, fun Q hQ _ => hQ.2⟩)
  rwa [Point.ker_ofPrime] at this
theorem IsNice.dim_eq {z : Point R} (hz : z.ker = I ⊔ face p t c) : z.dim + c.card = e + n + 1 :=
  ArtinAllFieldsProofs.YNice.dim_eq h (c := c) (by rw [hz]; exact ⟨⟨IsNice.isPrime h c, le_rfl⟩, fun Q hQ _ => hQ.2⟩)
theorem IsNice.height {z : Point R} (hz : I ⊔ face p t c ≤ z.ker) :
    (z.ker.map (Ideal.Quotient.mk (I ⊔ face p t c))).height + (z.dim + c.card : ℕ) = (e + n + 1 : ℕ) :=
  ArtinAllFieldsProofs.YNice.height h c (IsNice.isPrime h c) hz

theorem IsNice.of_flat [IsCNL R] (R' : Type) [CommRing R'] [IsCNL R'] [Algebra R R'] [Module.Flat R R']
    [PerfectField (ResidueField R')] (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    ((I ⊔ face p t c).map (algebraMap R R')).IsPrime ∧
      IsIntegrallyClosed (R' ⧸ (I ⊔ face p t c).map (algebraMap R R')) :=
  ⟨(Ideal.Quotient.isDomain_iff_prime _).1 (ArtinAllFieldsProofs.YNice.normal_flat h hm c).1, (ArtinAllFieldsProofs.YNice.normal_flat h hm c).2⟩

end ArtinAllFields.Gal
