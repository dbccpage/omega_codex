import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
def LimIsoH : Prop := ∀ (B : Base) (A : Subring (Ql B.p)) (I : ℕ → Ideal A) (rankAtPoint rkZ : ℕ → ℕ)
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
  (ι κ τ : Type) (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) A) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (_htY : ∀ t, IsCM dY dY (tY t))
  (htZ : ∀ t, IsCM dZ dZ (tZ t)), Finite ι → Finite κ →
  (∀ i, dY (i + 1) * dY i = 0) → (∀ i, dZ (i + 1) * dZ i = 0) →
  (∃ m0, ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0) →
  (∀ a : A, ‖(a : Ql B.p)‖ ≤ 1) →
  (∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) → (∀ m, Finite (A ⧸ I m)) →
  (∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
  (∀ (x : ι ⊕ κ) (y : (ι ⊕ κ) ⊕ τ),
    ChainHomotopic dZ (fun i => Sum.elim uZ nZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
      (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim uZ nZ x i)) →
  (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) (A ⧸ I m))
      (hF : IsCM (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
    (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
      LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
        ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
    ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => F i * (tY t i).map (Ideal.Quotient.mk (I m))) (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) →
  ∀ i, ∃ g : (Fin (rankAtPoint i) → Ql B.p) →ₗ[Ql B.p] MatrixComplexCohomology (fun i => (dZ i).map A.subtype) i,
    (∀ x ∈ Cy (fun i => (dY i).map A.subtype) i, g x = 0 ↔ x ∈ Bd (fun i => (dY i).map A.subtype) i) ∧
    (Cy (fun i => (dY i).map A.subtype) i).map g =
      (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map A.subtype) i)) ⊓
        ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map A.subtype) i) ∧
    ∀ t, ∀ x ∈ Cy (fun i => (dY i).map A.subtype) i,
      g ((tY t i).map A.subtype *ᵥ x) = cohomologyMapOfChainMap ((htZ t).map A.subtype) i (g x)

theorem matrix_map_rangeRestrict_map_subtype {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) :
    (M.map φ.rangeRestrict).map φ.range.subtype = M.map φ := by
  ext; rfl

set_option maxHeartbeats 800000 in
theorem join (hL : LimIsoH) : PadicHeckeComparisonOfFiniteModel := by
  intro hA hM h1 h2 h3 h4 B D c W0 C hN hS hC n χ f hfin hm hlev hev
  obtain ⟨a1, a2, I, aI, aF, aC⟩ := hA B D c n χ f hfin hm hlev hev
  obtain ⟨πU, hπ, c0, hmod⟩ := hM h1 h2 h3 h4 B D c W0 C hN hS hC n χ f hfin hm hlev hev a1 a2 I aI aF aC
  refine ⟨πU, hπ, c0, fun cc hcc o i => ?_⟩
  obtain ⟨rkZ, dZ, ι, κ, uZ, nZ, tZ, huZ, hnZ, htZ, fι, fκ, hdd, ⟨m0, hb⟩, hcomm, hlev', e, he⟩ := hmod cc hcc o
  obtain ⟨m1, hb1⟩ := C.bnd
  let tY : (PlaceOutsideLevel D n × Fin D.N) ⊕ RamifiedHeckeFunction D c W0 → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (chS f).range := fun t i =>
    (Sum.elim (fun a : PlaceOutsideLevel D n × Fin D.N => C.opT n (T D c n a.1 (a.2.val + 1))) (C.opH n) t i).map (chS f).rangeRestrict
  have htY : ∀ t, IsCM (fun i => (C.d n i).map (chS f).rangeRestrict) (fun i => (C.d n i).map (chS f).rangeRestrict) (tY t) := by
    intro t
    cases t with
    | inl a => exact IsCM.map (C.opT_isChain n _) _
    | inr h => exact IsCM.map (C.opHc n h) _
  obtain ⟨g, hg0, hg1, hg2⟩ := hL B (chS f).range I (C.rk n) rkZ (fun i => (C.d n i).map (chS f).rangeRestrict) dZ ι κ _
    uZ nZ tY tZ huZ hnZ htY htZ fι fκ
    (fun i => by rw [← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero _)]) hdd
    ⟨max m0 m1, fun j hj => ⟨hb1 n j (lt_of_le_of_lt (le_max_right _ _) hj), hb j (lt_of_le_of_lt (le_max_left _ _) hj)⟩⟩
    a1 aI aF aC hcomm hlev' i
  have hcy : Cy (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangeCycles C n (chS f) i := by
    simp only [matrix_map_rangeRestrict_map_subtype]; rfl
  have hbd : Bd (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangedBoundaries C n (chS f) i := by
    simp only [matrix_map_rangeRestrict_map_subtype]; cases i <;> rfl
  rw [hcy] at hg0 hg1 hg2
  rw [hbd] at hg0
  obtain ⟨heP, heT, heH⟩ := he i
  refine ⟨(e i).toLinearMap ∘ₗ g, fun x hx => ?_, ?_, fun w j x hx => ?_, fun hh ψ hψ x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact hg0 x hx
  · rw [Submodule.map_comp, hg1, heP]
  · have h := hg2 (Sum.inl (w, j)) x hx
    simp only [tY, Sum.elim_inl, matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heT]
  · have h := hg2 (Sum.inr hh) x hx
    simp only [tY, Sum.elim_inr, matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heH hh ψ hψ]
end ArtinGaloisProofs.LimitComplexComparison
