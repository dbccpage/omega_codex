import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.TableBaseChange

noncomputable section

universe u

namespace PadicSections
namespace V

open B

open Classical in
def SubringPartialInverse {L : Type*} [CommRing L] (S : Subring L) (a : L) : S :=
  if h : a ∈ S then ⟨a, h⟩ else 0

theorem subringPartialInverse_zero {L : Type*} [CommRing L] (S : Subring L) : SubringPartialInverse S 0 = 0 := by
  unfold SubringPartialInverse
  rw [dif_pos S.zero_mem]
  rfl

theorem subringPartialInverse_coe {L : Type*} [CommRing L] (S : Subring L) {a : L} (h : a ∈ S) :
    ((SubringPartialInverse S a : S) : L) = a := by
  unfold SubringPartialInverse
  rw [dif_pos h]

def PolynomialToSubring {L : Type*} [CommRing L] (S : Subring L) (p : Polynomial L) : Polynomial S :=
  ∑ n ∈ p.support, Polynomial.monomial n (SubringPartialInverse S (p.coeff n))

theorem coeff_liftP {L : Type*} [CommRing L] (S : Subring L) (p : Polynomial L) (n : ℕ) :
    (PolynomialToSubring S p).coeff n = SubringPartialInverse S (p.coeff n) := by
  rw [PolynomialToSubring, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, subringPartialInverse_zero]

theorem polynomialToSubring_map {L : Type*} [CommRing L] (S : Subring L) (p : Polynomial L)
    (h : ∀ a ∈ p.coeffs, a ∈ S) : (PolynomialToSubring S p).map S.subtype = p := by
  ext n
  rw [Polynomial.coeff_map, coeff_liftP]
  change ((SubringPartialInverse S (p.coeff n) : S) : L) = p.coeff n
  by_cases h0 : p.coeff n = 0
  · rw [h0, subringPartialInverse_zero]; rfl
  · exact subringPartialInverse_coe S (h _ (Polynomial.coeff_mem_coeffs h0))

def FinsuppToSubring {L : Type*} [CommRing L] (S : Subring L) {ι : Type*} (f : ι →₀ L) : ι →₀ S :=
  f.mapRange (SubringPartialInverse S) (subringPartialInverse_zero S)

theorem finsuppToSubring_map {L : Type*} [CommRing L] (S : Subring L) {ι : Type*} (f : ι →₀ L)
    (h : ∀ a ∈ f.frange, a ∈ S) :
    (FinsuppToSubring S f).mapRange S.subtype S.subtype.map_zero = f := by
  ext i
  rw [Finsupp.mapRange_apply]
  change ((SubringPartialInverse S (f i) : S) : L) = f i
  by_cases h0 : f i = 0
  · rw [h0, subringPartialInverse_zero]; rfl
  · exact subringPartialInverse_coe S (h _ (Finsupp.mem_frange_of_mem (Finsupp.mem_support_iff.2 h0)))


def CertificateMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (C : NormalityCertificate R m) : NormalityCertificate S m where
  M := C.M
  r := C.r
  de := C.de.map f
  q := C.q.map f
  g i := (C.g i).mapRange f f.map_zero
  h i := (C.h i).mapRange f f.map_zero
  e i j := (C.e i j).mapRange f f.map_zero
  s i := (C.s i).mapRange f f.map_zero
  θ := C.θ.mapRange f f.map_zero
  φ := C.φ.map f
  a := C.a.map f
  b := C.b.map f
  t i := (C.t i).mapRange f f.map_zero
  α := C.α.map f
  u i := (C.u i).mapRange f f.map_zero
  β j := (C.β j).map f
  w j i := (C.w j i).mapRange f f.map_zero

def CertificateToSubring {L : Type*} [CommRing L] (S : Subring L) {m : ℕ} (C : NormalityCertificate L m) :
    NormalityCertificate S m where
  M := C.M
  r := C.r
  de := PolynomialToSubring S C.de
  q := PolynomialToSubring S C.q
  g i := FinsuppToSubring S (C.g i)
  h i := FinsuppToSubring S (C.h i)
  e i j := FinsuppToSubring S (C.e i j)
  s i := FinsuppToSubring S (C.s i)
  θ := FinsuppToSubring S C.θ
  φ := PolynomialToSubring S C.φ
  a := PolynomialToSubring S C.a
  b := PolynomialToSubring S C.b
  t i := FinsuppToSubring S (C.t i)
  α := PolynomialToSubring S C.α
  u i := FinsuppToSubring S (C.u i)
  β j := PolynomialToSubring S (C.β j)
  w j i := FinsuppToSubring S (C.w j i)

def CertificateCoeffs {L : Type*} [CommRing L] [DecidableEq L] {m : ℕ} (C : NormalityCertificate L m) :
    Finset L :=
  (C.de).coeffs ∪
    ((C.q).coeffs ∪
    ((C.φ).coeffs ∪
    ((C.a).coeffs ∪
    ((C.b).coeffs ∪
    ((C.α).coeffs ∪
    (Finset.univ.biUnion (fun i => (C.β i).coeffs) ∪
    (Finset.univ.biUnion (fun i => (C.g i).frange) ∪
    (Finset.univ.biUnion (fun i => (C.h i).frange) ∪
    (Finset.univ.biUnion (fun i => Finset.univ.biUnion fun j => (C.e i j).frange) ∪
    (Finset.univ.biUnion (fun i => (C.s i).frange) ∪
    ((C.θ).frange ∪
    (Finset.univ.biUnion (fun i => (C.t i).frange) ∪
    (Finset.univ.biUnion (fun i => (C.u i).frange) ∪
    (Finset.univ.biUnion (fun i => Finset.univ.biUnion fun j => (C.w i j).frange)))))))))))))))

theorem certificateToSubring_map {L : Type*} [CommRing L] [DecidableEq L] (S : Subring L) {m : ℕ}
    (C : NormalityCertificate L m) (hS : ∀ a ∈ CertificateCoeffs C, a ∈ S) :
    CertificateMap S.subtype (CertificateToSubring S C) = C := by
  obtain ⟨M, r, de, q, g, h, e, s, θ, φ, a, b, t, α, u, β, w⟩ := C
  simp only [CertificateMap, CertificateToSubring, NormalityCertificate.mk.injEq, true_and, heq_eq_eq]
  refine ⟨polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_left _ (hz))),
    polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_left _ (hz)))),
    funext fun i => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)))))))))),
    funext fun i => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))))))))),
    funext fun i => funext fun j => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩⟩)))))))))))),
    funext fun i => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))))))))))),
    finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hz)))))))))))))),
    polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hz))))),
    polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hz)))))),
    polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hz))))))),
    funext fun i => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))))))))))))),
    polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hz)))))))),
    funext fun i => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)))))))))))))))),
    funext fun i => polynomialToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))))))),
    funext fun i => funext fun j => finsuppToSubring_map _ _ (fun z hz => hS z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩⟩))))))))))))))))⟩


theorem certificateElementIdentities_map_iff {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S] (f : R →+* R')
    (g : R' →+* S) {m : ℕ} (x : S) (om : Fin (m + 1) → S) (C : NormalityCertificate R m) :
    CertificateElementIdentities g x om (CertificateMap f C) ↔ CertificateElementIdentities (g.comp f) x om C := by
  simp only [CertificateElementIdentities, CertificateMap, Polynomial.eval₂_map, ← mulTableEval_comp]
  exact Iff.rfl

theorem certificateElementIdentities_comp {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] (ψ : R →+* S)
    (h : S →+* S') {m : ℕ} {x : S} {om : Fin (m + 1) → S} {C : NormalityCertificate R m}
    (hC : CertificateElementIdentities ψ x om C) :
    CertificateElementIdentities (h.comp ψ) (h x) (fun i => h (om i)) C := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC
  refine ⟨?_, fun i j => ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
  · have := congrArg h h1
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using this
  · have := congrArg h (h2 i j)
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using this
  · have := congrArg h (h3 i)
    simpa only [map_sum, map_mul, map_pow, map_mulTableEval, Polynomial.hom_eval₂] using this
  · have := congrArg h h4
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using this
  · have := congrArg h h5
    simpa only [map_add, map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using this
  · have := congrArg h (h6 j)
    simpa only [map_add, map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using this

theorem certificateElementIdentities_of_comp {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] (ψ : R →+* S)
    (h : S →+* S') (hinj : Function.Injective h) {m : ℕ} {x : S} {om : Fin (m + 1) → S}
    {C : NormalityCertificate R m} (hC : CertificateElementIdentities (h.comp ψ) (h x) (fun i => h (om i)) C) :
    CertificateElementIdentities ψ x om C := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC
  refine ⟨?_, fun i j => ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
  · apply hinj
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using h1
  · apply hinj
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using h2 i j
  · apply hinj
    simpa only [map_sum, map_mul, map_pow, map_mulTableEval, Polynomial.hom_eval₂] using h3 i
  · apply hinj
    simpa only [map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using h4
  · apply hinj
    simpa only [map_add, map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using h5
  · apply hinj
    simpa only [map_add, map_sum, map_mul, map_mulTableEval, Polynomial.hom_eval₂] using h6 j

theorem tableDiscriminant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    TableDiscriminant (fun i j k => (c i j k).map f) = (TableDiscriminant c).map f := by
  unfold TableDiscriminant
  show Matrix.det (Matrix.of fun i j => ∑ l, (c i j l).map f * ∑ k, (c l k k).map f) =
    Polynomial.map f (Matrix.det (Matrix.of fun i j => ∑ l, c i j l * ∑ k, c l k k))
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Polynomial.map_sum, Polynomial.map_mul]

theorem certificatePolyIdentities_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S)
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {C : NormalityCertificate R m}
    (hC : CertificatePolyIdentities c C) :
    CertificatePolyIdentities (fun i j k => (c i j k).map f) (CertificateMap f C) := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨h1.map f, ?_, ?_⟩
  · simp only [CertificateMap, tableDiscriminant_map, ← Polynomial.map_pow, ← Polynomial.map_mul, h2]
  · simp only [CertificateMap, Polynomial.derivative_map, ← Polynomial.map_mul,
      ← Polynomial.map_add, h3, Polynomial.map_one]

theorem struct_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} (hc : TableStructureIdentities c) :
    TableStructureIdentities (fun i j k => (c i j k).map f) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun i j k => by simp only [h1 i j k], fun j k => ?_, fun i j l t => ?_⟩
  · simp only [h2 j k]
    split_ifs <;> simp
  · simp only [← Polynomial.map_mul, ← Polynomial.map_sum, h3 i j l t]

theorem struct_pull {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R}
    (hc : TableStructureIdentities (fun i j k => (c i j k).map f)) : TableStructureIdentities c := by
  obtain ⟨h1, h2, h3⟩ := hc
  dsimp only at h1 h2 h3
  have hinj := Polynomial.map_injective f hf
  refine ⟨fun i j k => hinj (h1 i j k), fun j k => hinj ?_, fun i j l t => hinj ?_⟩
  · rw [h2 j k]
    split_ifs <;> simp
  · simpa only [Polynomial.map_mul, Polynomial.map_sum] using h3 i j l t


theorem mvPolynomial_map_eval_X_none {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (p : Polynomial R) :
    MvPolynomial.map f (p.eval₂ MvPolynomial.C (MvPolynomial.X (none : MulTableVar m))) =
      (p.map f).eval₂ MvPolynomial.C (MvPolynomial.X none) := by
  rw [Polynomial.hom_eval₂, MvPolynomial.map_comp_C, MvPolynomial.map_X, Polynomial.eval₂_map]

theorem mulTableRelations_le_comap_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    MulTableRelations R m c ≤ (MulTableRelations S m fun i j k => (c i j k).map f).comap (MvPolynomial.map f) := by
  rw [MulTableRelations, Ideal.span_le]
  rintro p hp
  rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
  · apply Ideal.subset_span
    left
    simp
  · apply Ideal.subset_span
    right
    refine ⟨(i, j), ?_⟩
    simp only [map_sub, map_mul, MvPolynomial.map_X, map_sum, mvPolynomial_map_eval_X_none]

def TableRingCoeffMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    MulTableRing R m c →+* MulTableRing S m (fun i j k => (c i j k).map f) :=
  Ideal.Quotient.lift (MulTableRelations R m c)
    ((Ideal.Quotient.mk _).comp (MvPolynomial.map f)) (fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (mulTableRelations_le_comap_map f c ha))

theorem tableRingCoeffMap_X {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (v : MulTableVar m) :
    TableRingCoeffMap f c (Ideal.Quotient.mk _ (MvPolynomial.X v)) = Ideal.Quotient.mk _ (MvPolynomial.X v) := by
  simp [TableRingCoeffMap, Ideal.Quotient.lift_mk]

theorem tableRingCoeffMap_alg {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    (TableRingCoeffMap f c).comp (algebraMap R (MulTableRing R m c)) =
      (algebraMap S (MulTableRing S m fun i j k => (c i j k).map f)).comp f := by
  ext r
  show (TableRingCoeffMap f c) (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
    Ideal.Quotient.mk _ (MvPolynomial.C (f r))
  rw [TableRingCoeffMap, Ideal.Quotient.lift_mk]
  simp

def TableRingLiftHom {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ψ c x om) : MulTableRing R m c →+* S :=
  Ideal.Quotient.lift (MulTableRelations R m c) (MvPolynomial.eval₂Hom ψ fun v => Option.elim v x om)
    (fun a ha => by
      have : MulTableRelations R m c ≤ RingHom.ker (MvPolynomial.eval₂Hom ψ fun v => Option.elim v x om) := by
        rw [MulTableRelations, Ideal.span_le]
        rintro p hp
        rw [SetLike.mem_coe, RingHom.mem_ker]
        rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
        · simp [hr.1]
        · simp only [map_sub, map_mul, map_sum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
            Option.elim, Polynomial.hom_eval₂]
          rw [hr.2 i j, sub_eq_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [MvPolynomial.eval₂Hom_comp_C]
      exact RingHom.mem_ker.1 (this ha))

theorem tableRingLiftHom_X {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ψ c x om) (v : MulTableVar m) :
    TableRingLiftHom ψ hr (Ideal.Quotient.mk _ (MvPolynomial.X v)) = Option.elim v x om := by
  rw [TableRingLiftHom, Ideal.Quotient.lift_mk]
  simp

theorem tableRingLiftHom_alg {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ψ c x om) : (TableRingLiftHom ψ hr).comp (algebraMap R (MulTableRing R m c)) = ψ := by
  ext r
  show (TableRingLiftHom ψ hr) (Ideal.Quotient.mk _ (MvPolynomial.C r)) = ψ r
  rw [TableRingLiftHom, Ideal.Quotient.lift_mk]
  simp


theorem tableRingLiftHom_mono {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ψ c x om) (a : ℕ × Fin (m + 1)) :
    TableRingLiftHom ψ hr (MulTableMonomial R m c a) = x ^ a.1 * om a.2 := by
  rw [MulTableMonomial, map_mul, map_pow, map_mul, map_pow, tableRingLiftHom_X, tableRingLiftHom_X]
  rfl

theorem tableRingLiftHom_inj {R K S : Type*} [CommRing R] [Field K] [CommRing S] [Algebra K S]
    (f : R →+* K) (hf : Function.Injective f) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ((algebraMap K S).comp f) c x om)
    (hspan : Submodule.span R (Set.range (MulTableMonomial R m c)) = ⊤)
    (hind : LinearIndependent K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)) :
    Function.Injective (TableRingLiftHom _ hr) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy' : y ∈ Submodule.span R (Set.range (MulTableMonomial R m c)) := hspan ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
  have hev : TableRingLiftHom _ hr (r.sum fun a s => s • MulTableMonomial R m c a) =
      Finsupp.linearCombination K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)
        (r.mapRange f f.map_zero) := by
    rw [map_finsuppSum, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun i => zero_smul K (x ^ i.1 * om i.2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply (TableRingLiftHom _ hr), tableRingLiftHom_alg,
      tableRingLiftHom_mono, Algebra.smul_def, RingHom.comp_apply]
  rw [hev] at hy
  have h0 := linearIndependent_iff.1 hind _ hy
  have hr0 : r = 0 := by
    ext a
    have := congrArg (fun g => g a) h0
    simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    show r a = 0
    exact hf (by rw [this, map_zero])
  rw [hr0, Finsupp.sum_zero_index]

theorem certificate_identities_in_tableRing {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S} {om : Fin (m + 1) → S}
    (hr : SatisfiesMulTable ψ c x om) (hinj : Function.Injective (TableRingLiftHom ψ hr)) {C : NormalityCertificate R m}
    (hC : CertificateElementIdentities ψ x om C) :
    CertificateElementIdentities (algebraMap R (MulTableRing R m c)) (Ideal.Quotient.mk _ (MvPolynomial.X none))
      (fun i => Ideal.Quotient.mk _ (MvPolynomial.X (some i))) C := by
  apply certificateElementIdentities_of_comp _ _ hinj
  rw [tableRingLiftHom_alg, tableRingLiftHom_X]
  have : (fun i => TableRingLiftHom ψ hr (Ideal.Quotient.mk _ (MvPolynomial.X (some i)))) = om :=
    funext fun i => tableRingLiftHom_X ψ hr (some i)
  rw [this]
  exact hC

end V
end PadicSections
