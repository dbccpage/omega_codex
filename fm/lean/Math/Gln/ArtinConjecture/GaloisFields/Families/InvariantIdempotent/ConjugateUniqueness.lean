import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.OperatorFamilies
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

theorem galK_one {B : Base} (D : Datum B) : GalK D 1 :=
  ⟨(DworkFamily.St.Gal D.F).one_mem, fun x hx => by simpa using hx⟩

theorem galK_mul {B : Base} {D : Datum B} {g g' : AbsGaloisRat} (hg : GalK D g) (hg' : GalK D g') : GalK D (g * g') :=
  ⟨(DworkFamily.St.Gal D.F).mul_mem hg.1 hg'.1, fun x hx => by simpa using hg.2 _ (hg'.2 x hx)⟩

theorem galK_inv {B : Base} {D : Datum B} {g : AbsGaloisRat} (hg : GalK D g) : GalK D g⁻¹ := by
  refine ⟨(DworkFamily.St.Gal D.F).inv_mem hg.1, fun x hx => ?_⟩
  have := D.nK
  let φ : D.K →ₗ[ℚ] D.K :=
    { toFun := fun z => ⟨g z, hg.2 z z.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun a b => by ext; exact map_rat_smul g a (b : DworkFamily.St.Qb) }
  have hinj : Function.Injective φ := fun a b h => by
    apply Subtype.ext
    have : g a = g b := congrArg Subtype.val h
    exact g.injective this
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨x, hx⟩
  have hz' : g z = x := congrArg Subtype.val hz
  have : g⁻¹ x = z := by rw [← hz']; simp
  rw [this]; exact z.2

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ}

theorem chainHomotopic_congr₂ {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    {t t' u u' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') (e1 : t = u) (e2 : t' = u') :
    ChainHomotopic d u u' := e1 ▸ e2 ▸ h

theorem chainHomotopic_trF_mul (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (F G F' G' : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (h : ∀ n, ChainHomotopic (C.d n) (fun i => F n i * G n i) (fun i => F' n i * G' n i)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => trF σ C r F i * trF σ C r G i) (fun i => trF σ C r F' i * trF σ C r G' i) := by
  rw [← specializedFamily_mul hP hpat, ← specializedFamily_mul hP hpat]; exact chainHomotopic_trF hP hpat _ _ h

theorem tR_chain (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (t : bT D c) : IsChain (C.baseChangedDifferential σ r) (C.tR σ r t) :=
  isChain_specializedFamily hP hpat (fun n => C.opT n (t.at n)) fun n => C.opT_isChain n _

theorem isChain_hR₂ (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (h : H) : IsChain (C.baseChangedDifferential σ r) (C.hR σ r h) :=
  isChain_specializedFamily hP hpat (fun n => C.opH n h) fun n => C.opHc n h

theorem isChain_gR (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (g : AbsGaloisRat) : IsChain (C.baseChangedDifferential σ r) (C.gR σ r g) :=
  isChain_specializedFamily hP hpat (fun n => C.opG n g) fun n => C.opGc n g

theorem tR_mul (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r (s * t)) (fun i => C.tR σ r s i * C.tR σ r t i) := by
  show ChainHomotopic (C.baseChangedDifferential σ r) (trF σ C r (fun n => C.opT n ((s * t).at n)))
    (fun i => trF σ C r (fun n => C.opT n (s.at n)) i * trF σ C r (fun n => C.opT n (t.at n)) i)
  rw [← specializedFamily_mul hP hpat]; exact chainHomotopic_trF hP hpat _ _ fun n => C.opT_mul n (s.at n) (t.at n)

theorem tR_add (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r (s + t)) (fun i => C.tR σ r s i + C.tR σ r t i) := by
  show ChainHomotopic (C.baseChangedDifferential σ r) (trF σ C r (fun n => C.opT n ((s + t).at n)))
    (fun i => trF σ C r (fun n => C.opT n (s.at n)) i + trF σ C r (fun n => C.opT n (t.at n)) i)
  rw [← specializedFamily_add hP]; exact chainHomotopic_trF hP hpat _ _ fun n => C.opT_add n (s.at n) (t.at n)

theorem tR_one (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) : ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r 1) 1 := by
  have h := chainHomotopic_trF hP hpat (fun n => C.opT n ((1 : bT D c).at n)) (fun n i => 1) (fun n => C.opT1 n)
  rw [specializedFamily_one hP hpat] at h; exact h

theorem tR_comm (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.tR σ r s i * C.tR σ r t i) (fun i => C.tR σ r t i * C.tR σ r s i) :=
  chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_comm_imp _ (tR_mul hP hpat s t)) (by rw [mul_comm s t]; exact tR_mul hP hpat t s)

theorem chainHomotopic_tR_mul_hR_comm (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (h : H) (t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.tR σ r t i * C.hR σ r h i) (fun i => C.hR σ r h i * C.tR σ r t i) :=
  chainHomotopic_comm_imp _ (chainHomotopic_trF_mul hP hpat (fun n => C.opH n h) (fun n => C.opT n (t.at n)) (fun n => C.opT n (t.at n))
    (fun n => C.opH n h) fun n => C.operatorsCommuteHomotopic n h (t.at n))

theorem gR_mul_tR_homotopic_of_actRel (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : GalK D g) {t t' : bT D c}
    (ha : ActRel g t t') :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r g i * C.tR σ r t i) (fun i => C.tR σ r t' i * C.gR σ r g i) :=
  chainHomotopic_trF_mul hP hpat (fun n => C.opG n g) (fun n => C.opT n (t.at n)) (fun n => C.opT n (t'.at n))
    (fun n => C.opG n g) fun n => hyp.gT g hg t t' ha n

theorem gR_mul_homotopic (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g g' : AbsGaloisRat} (hg : GalK D g) (hg' : GalK D g') :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.gR σ r (g * g')) (fun i => C.gR σ r g i * C.gR σ r g' i) := by
  show ChainHomotopic (C.baseChangedDifferential σ r) (trF σ C r (fun n => C.opG n (g * g')))
    (fun i => trF σ C r (fun n => C.opG n g) i * trF σ C r (fun n => C.opG n g') i)
  rw [← specializedFamily_mul hP hpat]; exact chainHomotopic_trF hP hpat _ _ fun n => hyp.gmul g g' hg hg' n

theorem gR_homotopic_one_of_mem_gal (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.gR σ r g) 1 := by
  have h := chainHomotopic_trF hP hpat (fun n => C.opG n g) (fun n i => 1) (fun n => hyp.gK g hg n)
  rw [specializedFamily_one hP hpat] at h; exact h

theorem gR_mul_gR_inv_homotopic_one (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : GalK D g) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r g i * C.gR σ r g⁻¹ i) 1 := by
  refine chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_comm_imp _ (gR_mul_homotopic hP hpat hyp hg (galK_inv hg))) ?_
  rw [mul_inv_cancel]; exact gR_homotopic_one_of_mem_gal hP hpat hyp (DworkFamily.St.Gal D.K).one_mem

theorem conj_unique (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : GalK D g)
    {X Y Y' : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hY : IsChain (C.baseChangedDifferential σ r) Y) (hY' : IsChain (C.baseChangedDifferential σ r) Y')
    (h1 : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r g i * X i) (fun i => Y i * C.gR σ r g i))
    (h2 : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r g i * X i) (fun i => Y' i * C.gR σ r g i)) :
    ChainHomotopic (C.baseChangedDifferential σ r) Y Y' := by
  have hG := isChain_gR hP hpat g
  have hG' := isChain_gR hP hpat g⁻¹
  have hinv := gR_mul_gR_inv_homotopic_one hP hpat hyp hg
  have e : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Y i * C.gR σ r g i) (fun i => Y' i * C.gR σ r g i) := chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_comm_imp _ h1) h2
  have e2 := chainHomotopic_mul_right _ (C.gR σ r g⁻¹) hG' e
  have k1 : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Y i * (C.gR σ r g i * C.gR σ r g⁻¹ i)) (fun i => Y i * 1) :=
    chainHomotopic_mul_left _ Y hY hinv
  have k2 : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Y' i * (C.gR σ r g i * C.gR σ r g⁻¹ i)) (fun i => Y' i * 1) :=
    chainHomotopic_mul_left _ Y' hY' hinv
  simp only [Matrix.mul_one] at k1 k2
  refine chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_comm_imp _ k1) (chainHomotopic_of_homotopic_of_homotopic _ ?_ k2)
  simpa only [Matrix.mul_assoc] using e2

end ops
end ArtinGaloisProofs.IdempotentChainMapExistence
