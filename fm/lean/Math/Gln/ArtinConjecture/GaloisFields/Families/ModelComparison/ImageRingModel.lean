import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelCohomologyComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section mat
variable {R R' : Type} [CommRing R] [CommRing R'] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem chainHomotopic_symm₃ {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [← neg_sub, h0, Matrix.neg_mul]
  · rw [← neg_sub, hs i, neg_add, Matrix.mul_neg, Matrix.neg_mul]

theorem chainHomotopic_trans₃ {a b e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d a b) (h2 : ChainHomotopic d b e) :
    ChainHomotopic d a e := by
  obtain ⟨h, h0, hs⟩ := h1
  obtain ⟨k, k0, ks⟩ := h2
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · rw [show a 0 - e 0 = (a 0 - b 0) + (b 0 - e 0) by abel, h0, k0, Matrix.add_mul]
  · rw [show a (i + 1) - e (i + 1) = (a (i + 1) - b (i + 1)) + (b (i + 1) - e (i + 1)) by abel, hs i, ks i,
      Matrix.mul_add, Matrix.add_mul]
    abel

theorem map_sub' {m n : Type} (φ : R →+* R') (A A' : Matrix m n R) : (A - A').map φ = A.map φ - A'.map φ := by
  ext; simp

theorem map_add' {m n : Type} (φ : R →+* R') (A A' : Matrix m n R) : (A + A').map φ = A.map φ + A'.map φ := by
  ext; simp

theorem chainHomotopic_map₄ (φ : R →+* R') {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') :
    ChainHomotopic (fun i => (d i).map φ) (fun i => (t i).map φ) (fun i => (t' i).map φ) := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => (h i).map φ, ?_, fun i => ?_⟩
  · show (t 0).map φ - (t' 0).map φ = (h 0).map φ * (d 0).map φ
    rw [← map_sub', h0, Matrix.map_mul]
  · show (t (i + 1)).map φ - (t' (i + 1)).map φ = (d i).map φ * (h i).map φ + (h (i + 1)).map φ * (d (i + 1)).map φ
    rw [← map_sub', hs i, map_add', Matrix.map_mul, Matrix.map_mul]

theorem hmapF_one_eq_id (hF : IsCM d d (fun i => (1 : Matrix (Fin (rk i)) (Fin (rk i)) R))) (i : ℕ) :
    cohomologyMapOfChainMap hF i = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [cohomologyMapOfChainMap, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1
  exact Subtype.ext (Matrix.one_mulVec x)

theorem one_facts (hF : IsCM d d (fun i => (1 : Matrix (Fin (rk i)) (Fin (rk i)) R))) (i : ℕ) :
    Function.Injective (cohomologyMapOfChainMap hF i) ∧ LinearMap.range (cohomologyMapOfChainMap hF i) = ⊤ := by
  rw [hmapF_one_eq_id]
  exact ⟨fun a b h => h, LinearMap.range_id⟩
end mat

set_option maxHeartbeats 800000 in
theorem asm (hC : ProductLevelCohomologyEmbedding) : FinModel0cR := by
  unfold FinModel0cR
  intro h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hR hev hb hu I hI hfin hcpl
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, heq, hlev, E, hinj, hT⟩ :=
    hC h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hR hev hb hu I hI hfin hcpl
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, heq, hlev, ?_⟩
  obtain ⟨m0, hm0⟩ := C.bnd
  have htZ : ∀ t : PlaceOutsideLevel D 0 × Fin D.N, IsCM (fun i => (C.d 0 i).map f0.rangeRestrict)
      (fun i => (C.d 0 i).map f0.rangeRestrict)
      (fun i => (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict) := fun t i => by
    show (C.d 0 i).map f0.rangeRestrict * (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict =
      (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) (i + 1)).map f0.rangeRestrict * (C.d 0 i).map f0.rangeRestrict
    rw [← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain 0 _ i]
  refine ⟨C.rk 0, fun i => (C.d 0 i).map f0.rangeRestrict, Empty, Empty, inferInstance, inferInstance,
    fun j => j.elim, fun k => k.elim, fun t i => (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict,
    fun j => j.elim, fun k => k.elim, htZ, ?_, ⟨m0, fun i hi => hm0 0 i hi⟩, ?_, ?_, ?_⟩
  · intro i
    show (C.d 0 (i + 1)).map f0.rangeRestrict * (C.d 0 i).map f0.rangeRestrict = 0
    rw [← Matrix.map_mul, C.dd 0 i, Matrix.map_zero _ (map_zero _)]
  · rintro ((x | x) | x) ((y | y) | y)
    all_goals first | exact x.elim | exact y.elim | skip
    show ChainHomotopic (fun i => (C.d 0 i).map f0.rangeRestrict)
      (fun i => (C.opT 0 (T D c 0 x.1 (x.2.val + 1)) i).map f0.rangeRestrict *
        (C.opT 0 (T D c 0 y.1 (y.2.val + 1)) i).map f0.rangeRestrict)
      (fun i => (C.opT 0 (T D c 0 y.1 (y.2.val + 1)) i).map f0.rangeRestrict *
        (C.opT 0 (T D c 0 x.1 (x.2.val + 1)) i).map f0.rangeRestrict)
    have a := C.opT_mul 0 (T D c 0 x.1 (x.2.val + 1)) (T D c 0 y.1 (y.2.val + 1))
    have b := C.opT_mul 0 (T D c 0 y.1 (y.2.val + 1)) (T D c 0 x.1 (x.2.val + 1))
    rw [mul_comm] at b
    have hc := chainHomotopic_map₄ f0.rangeRestrict (chainHomotopic_trans₃ (chainHomotopic_symm₃ a) b)
    simp only [Matrix.map_mul] at hc
    exact hc
  · intro m
    refine ⟨fun i => 1, fun i => (Matrix.mul_one _).trans (Matrix.one_mul _).symm, fun i => ?_, fun t => ?_⟩
    · refine ⟨(one_facts _ i).1, (one_facts _ i).2.trans ?_⟩
      rw [iInf_of_empty, iInf_of_empty, top_inf_eq]
    · refine ⟨fun _ => 0, ?_, fun i => ?_⟩
      · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, sub_self]
      · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_self]
  · refine ⟨E, fun z _ hz => hinj (by rw [hz, map_zero]), fun w j ϖ hϖ t ht φp hφ z => hT w j ϖ hϖ t ht φp hφ _ z⟩

end ArtinGaloisProofs.ProductLevelCohomologyComparison
