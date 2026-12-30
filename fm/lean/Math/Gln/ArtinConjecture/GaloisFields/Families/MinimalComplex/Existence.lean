import Gln.ArtinConjecture.GaloisFields.Families.MinimalComplex.DifferentialSquareZero
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.EigenspaceDimensionSpreading
open ArtinGalois.Fam
open Classical

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem stage3 (ha : CoprimeFactorizationEtaleLift) (hm : LocalMinimalModelOfComplex) (hR : ExistsRankPatternAtPoint) (hP : PatternMatrixRingHom) (hE : ExistsIdempotentChainMap) (hF : IdempotentImageLocallyFree) (hM2 : ExistsMinimalModelOfSummand)
    (hBC : SummandDataBaseChange) (C : Cx D c H) (h0 : C.FamilyComplexHypotheses) {A : Type} [CommRing A] (s : bS D c →+* A) {K : Type} [Field K]
    (ρ0 : A →+* K) (hfr : ∀ z : K, ∃ a b : A, ρ0 b ≠ 0 ∧ z * ρ0 b = ρ0 a) (y : bT D c →+* K)
    (hys : y.comp (levelwiseAlgebraMap D c) = ρ0.comp s) :
    ∃ (N : PointedEtaleNeighborhood ρ0) (r : ℕ → ℕ) (e : List (bT D c × N.T)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) N.T)
      (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) N.T)
      (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) N.T) (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) N.T),
      C.IsIdempotentChainMapData ((algebraMap A N.T).comp s) r N.ρ y e Ep ∧
      C.IsMinimalModelOfSummand ((algebraMap A N.T).comp s) r N.ρ Ep rD dD f g := by
  obtain ⟨r, hr⟩ := hR B D c H C h0 K y
  set X : Set ℕ := {n | ∀ i, C.rk n i = r i} with hXdef
  have hX : ρ0 (s (levelIndicator (D := D) (c := c) X)) = 1 := by
    have := RingHom.congr_fun hys (levelIndicator X)
    rw [RingHom.comp_apply, levelwiseAlgebraMap_indicator₂] at this
    rw [← RingHom.comp_apply, ← this, hr]
  have hne : ∃ n, n ∈ X := by
    by_contra hn
    simp only [not_exists] at hn
    rw [levelIndicator_of_empty X hn, map_zero, map_zero] at hX
    exact zero_ne_one hX
  obtain ⟨n0, hn0⟩ := hne
  have hbnd : ∃ m, ∀ i, m < i → r i = 0 := by
    obtain ⟨m, hm'⟩ := C.bnd
    exact ⟨m, fun i hi => (hn0 i).symm.trans (hm' n0 i hi)⟩
  have hε : ρ0 (s (levelIndicator (D := D) (c := c) X)) ≠ 0 := by rw [hX]; exact one_ne_zero
  let N1 := PointedEtaleNeighborhood.away _ hε
  let σ1 := (algebraMap A N1.T).comp s
  have hpat1 : C.HasRankPattern σ1 r := by
    have hu := PointedEtaleNeighborhood.away_unit _ hε
    have hid : algebraMap A N1.T (s (levelIndicator X)) * algebraMap A N1.T (s (levelIndicator X)) =
        algebraMap A N1.T (s (levelIndicator X)) := by
      rw [← map_mul, ← map_mul, levelIndicator_idempotent]
    show algebraMap A N1.T (s (levelIndicator X)) = 1
    exact hu.mul_left_cancel (by rw [hid, mul_one])
  have e1 : ∀ x, N1.ρ (algebraMap A N1.T x) = ρ0 x := fun x => RingHom.congr_fun N1.hρ x
  have hfr1 : ∀ z : K, ∃ a b : N1.T, N1.ρ b ≠ 0 ∧ z * N1.ρ b = N1.ρ a := by
    intro z
    obtain ⟨a, b, hb, hab⟩ := hfr z
    exact ⟨algebraMap A N1.T a, algebraMap A N1.T b, by rw [e1]; exact hb, by rw [e1, e1]; exact hab⟩
  have hys1 : y.comp (levelwiseAlgebraMap D c) = N1.ρ.comp σ1 := by
    rw [hys]
    show ρ0.comp s = N1.ρ.comp ((algebraMap A N1.T).comp s)
    rw [← RingHom.comp_assoc, N1.hρ]
  obtain ⟨A2, i21, i22, i23, ρ2, h2, e, Ep, hSE⟩ := hE ha B D c H C h0 N1.T σ1 r K N1.ρ y hfr1 hys1 hpat1
  let N2' : PointedEtaleNeighborhood N1.ρ := { T := A2, ρ := ρ2, hρ := h2 }
  let N2 := N1.comp N2'
  have hSE2 : C.IsIdempotentChainMapData ((algebraMap A N2.T).comp s) r N2.ρ y e Ep := hSE
  obtain ⟨hp2, -, -, hch2, hid2, -⟩ := id hSE2
  obtain ⟨A3, i31, i32, i33, ρ3, h3, rD, dD, f, g, hdd, hb, hv, hdf, hgd, hgf, hfg⟩ :=
    hM2 hm hF N2.T K N2.ρ r (C.baseChangedDifferential ((algebraMap A N2.T).comp s) r) Ep (baseChangedDifferential_mul_self hP C _ r hp2) hbnd hch2 hid2
  let N3' : PointedEtaleNeighborhood N2.ρ := { T := A3, ρ := ρ3, hρ := h3 }
  let N3 := N2.comp N3'
  refine ⟨N3, r, e.map (fun p : bT D c × N2.T => (p.1, algebraMap N2.T A3 p.2)),
    fun i => (Ep i).map (algebraMap N2.T A3), rD, dD, f, g, ?_, ⟨hdd, hb, hv, hdf, hgd, hgf, hfg⟩⟩
  exact (hBC B D c H C N2.T A3 (algebraMap N2.T A3) ((algebraMap A N2.T).comp s) r K N2.ρ ρ3 h3 y e Ep (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0)).1 hSE2

end ArtinGaloisProofs.EigenspaceDimensionSpreading
