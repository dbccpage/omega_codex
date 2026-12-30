import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EtaleComponentOfUnibranch
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B}

def levelwiseGaloisAction {a : AbsGaloisRat} (ha : GalK D a) : bT D c →+* bT D c :=
  RingHom.pi fun n => (ArtinGaloisProofs.f7_71.heckeGaloisAction n ha).comp (prT D c n)

theorem proj_levelwiseGaloisAction {a : AbsGaloisRat} (ha : GalK D a) (t : bT D c) (n : ℕ) :
    prT D c n (levelwiseGaloisAction ha t) = ArtinGaloisProofs.f7_71.heckeGaloisAction n ha (prT D c n t) := rfl

theorem actRel_levelwiseGaloisAction {a : AbsGaloisRat} (ha : GalK D a) (t : bT D c) : ActRel a t (levelwiseGaloisAction ha t) :=
  ArtinGaloisProofs.f7_71.actRel_heckeGaloisAction ha t

theorem eq_levelwiseGaloisAction_of_actRel {a : AbsGaloisRat} (ha : GalK D a) {t t' : bT D c} (h : ActRel a t t') : t' = levelwiseGaloisAction ha t :=
  funext fun n => ArtinGaloisProofs.f7_71.eq_heckeGaloisAction_of_actRel ha h n

theorem levelwiseGaloisAction_indicator {a : AbsGaloisRat} (ha : GalK D a) (X : Set ℕ) : levelwiseGaloisAction ha (ind X) = ind (D := D) (c := c) X := by
  refine ext_at fun n => ?_
  rw [proj_levelwiseGaloisAction, ind_at]
  split_ifs <;> simp

theorem levelwiseGaloisAction_levelwiseAlgebraMap {a : AbsGaloisRat} (ha : GalK D a) (s : bS D c) : levelwiseGaloisAction ha (levelwiseAlgebraMap D c s) = levelwiseAlgebraMap D c s :=
  ext_at fun n => ArtinGaloisProofs.f7_71.heckeGaloisAction_algebraMap ha ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)

theorem levelwiseGaloisAction_pad {a : AbsGaloisRat} (ha : GalK D a) {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (p q : ℕ) : levelwiseGaloisAction ha (pad M p q) = pad M p q := by
  refine ext_at fun n => ?_
  rw [proj_levelwiseGaloisAction, pad_at]
  split_ifs
  · exact ArtinGaloisProofs.f7_71.heckeGaloisAction_algebraMap ha _
  · exact map_zero _

variable {L : Type} [Field L]

theorem rankAtPoint_comp_levelwiseGaloisAction (z : bT D c →+* L) {a : AbsGaloisRat} (ha : GalK D a) (rk : ℕ → ℕ) :
    rankAtPoint (z.comp (levelwiseGaloisAction ha)) rk = rankAtPoint z rk := by
  simp only [rankAtPoint, RingHom.comp_apply, levelwiseGaloisAction_indicator]

theorem matrixAtPoint_comp_levelwiseGaloisAction (z : bT D c →+* L) {a : AbsGaloisRat} (ha : GalK D a) {rk rk' : ℕ → ℕ} (r r' : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    ArtinGaloisProofs.F8F_rec.matrixAtPointOfRanks (z.comp (levelwiseGaloisAction ha)) r r' M = ArtinGaloisProofs.F8F_rec.matrixAtPointOfRanks z r r' M := by
  funext p q
  exact congrArg z (levelwiseGaloisAction_pad ha M p q)

variable {H : Type} (C : Cx D c H)

theorem occurs_of_twisted_eigenvalues {i : ℕ} (z z' : bT D c →+* L) (hrk : ∀ rk, rankAtPoint z' rk = rankAtPoint z rk)
    (hmat : ∀ (r r' : ℕ) {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)),
      ArtinGaloisProofs.F8F_rec.matrixAtPointOfRanks z' r r' M = ArtinGaloisProofs.F8F_rec.matrixAtPointOfRanks z r r' M)
    (x : Fin (rankAtPoint z fun n => C.rk n i) → L) (hZ : x ∈ C.CyclesAtPoint z i)
    (hE : ∀ s, ∃ k, (matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - z' s • 1) ^ k *ᵥ x ∈ C.Bc z i)
    (hB : x ∉ C.Bc z i) : C.OccursInDegree i z' := by
  cases i with
  | zero =>
    rw [ArtinGaloisProofs.F8F_rec.occurs_zero_iff, hrk, hrk]
    simp only [ArtinGaloisProofs.F8F_rec.OccursInDegreeZero, ArtinGaloisProofs.F8F_rec.OccursInMatrixComplex, ArtinGaloisProofs.F8F_rec.opR, hmat, Matrix.mulVecLin_zero,
      LinearMap.range_zero]
    exact ⟨x, hZ, fun t => hE t, hB⟩
  | succ j =>
    rw [ArtinGaloisProofs.F8F_rec.occ_succ_iff_occursAtRanks, hrk, hrk, hrk]
    simp only [ArtinGaloisProofs.F8F_rec.OccursAtRanks, ArtinGaloisProofs.F8F_rec.OccursInMatrixComplex, ArtinGaloisProofs.F8F_rec.opR, hmat]
    exact ⟨x, hZ, fun t => hE t, hB⟩

variable (hC : C.FamilyComplexHypotheses) (z : bT D c →+* L)

include hC in
theorem pointCondition_of : RanksAttained z C := by
  obtain ⟨R, hR⟩ := hC.rankBounded
  exact fun i => ArtinGaloisProofs.CochainHomotopyLifting.rankAtPoint_spec z _ (fun n => hR n i)

variable (hR : RanksAttained z C)

include hC hR in
theorem galoisOp_mulVec_galoisOp_equiv_of_mul_eq_one {a b : AbsGaloisRat} (ha : GalK D a) (hb : GalK D b) (hab : a * b = 1) {i : ℕ}
    {x : Fin (rankAtPoint z fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint z i) :
    Eqv z C i (matrixFamilyAtPoint z (fun n => C.opG n a i) *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n b i) *ᵥ x)) x := by
  have e1 := eqv_matY_mulVec_of_chainHomotopic hR (T := fun n => C.opG n (a * b)) (T' := fun n i => C.opG n a i * C.opG n b i)
    (fun n => hC.gmul a b ha hb n) hx
  have e2 := eqv_matY_mulVec_of_chainHomotopic hR (T := fun n => C.opG n 1) (T' := fun n => 1) (fun n => hC.gK 1 (one_mem _) n) hx
  rw [hab] at e1
  simp only [Pi.one_apply] at e2
  rw [ArtinGaloisProofs.CochainHomotopyLifting.matrixAtPoint_one₂ z (hR i), one_mulVec] at e2
  rw [matY_mul z (hR i), ← mulVec_mulVec] at e1
  exact e1.symm.trans e2

include hC hR in
theorem galois_intertwines_hecke_operator {a : AbsGaloisRat} (ha : GalK D a) (s : bT D c) {i : ℕ}
    {w : Fin (rankAtPoint z fun n => C.rk n i) → L} (hw : w ∈ C.CyclesAtPoint z i) :
    Eqv z C i (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ (matrixFamilyAtPoint z (fun n => C.opT n ((levelwiseGaloisAction ha s).at n) i) *ᵥ w))
      (matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ w)) := by
  have hai := ArtinGaloisProofs.CochainHomotopyLifting.galK_inv ha
  have hGi : IsChainMapFamily (C := C) (fun n => C.opG n a⁻¹) := fun n => C.opGc n a⁻¹
  have hTs : IsChainMapFamily (C := C) (fun n => C.opT n (s.at n)) := fun n => C.opT_isChain n (s.at n)
  have hTu : IsChainMapFamily (C := C) (fun n => C.opT n ((levelwiseGaloisAction ha s).at n)) := fun n => C.opT_isChain n _
  have hw' := chainMap_mulVec_mem_cocycles hR hGi hw
  have e3 : Eqv z C i (matrixFamilyAtPoint z (fun n => C.opG n a i) *ᵥ
        (matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ w)))
      (matrixFamilyAtPoint z (fun n => C.opT n ((levelwiseGaloisAction ha s).at n) i) *ᵥ
        (matrixFamilyAtPoint z (fun n => C.opG n a i) *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ w))) := by
    have := eqv_matY_mulVec_of_chainHomotopic hR (fun n => hC.gT a ha s (levelwiseGaloisAction ha s) (actRel_levelwiseGaloisAction ha s) n) hw'
    rwa [matY_mul z (hR i), matY_mul z (hR i), ← mulVec_mulVec, ← mulVec_mulVec] at this
  have s1 := galoisOp_mulVec_galoisOp_equiv_of_mul_eq_one C hC z hR hai ha (inv_mul_cancel a) (chainMap_mulVec_mem_cocycles hR hTs hw')
  have s2 := chain_Eqv hR hGi e3
  have s3 := chain_Eqv hR hGi (chain_Eqv hR hTu (galoisOp_mulVec_galoisOp_equiv_of_mul_eq_one C hC z hR ha hai (mul_inv_cancel a) hw))
  exact (s3.symm.trans s2.symm).trans s1

theorem eqv_sub {i : ℕ} {p q : Fin (rankAtPoint z fun n => C.rk n i) → L} (r : Fin (rankAtPoint z fun n => C.rk n i) → L)
    (h : Eqv z C i p q) : Eqv z C i (p - r) (q - r) := by
  unfold Eqv at h ⊢
  rwa [sub_sub_sub_cancel_right]

include hR in
theorem sub_smul_pow_mulVec_mem_boundaries (s : bT D c) (l : L) {i : ℕ} (k : ℕ) {v : Fin (rankAtPoint z fun n => C.rk n i) → L}
    (hv : v ∈ C.Bc z i) : (matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - l • 1) ^ k *ᵥ v ∈ C.Bc z i := by
  have hTs : IsChainMapFamily (C := C) (fun n => C.opT n (s.at n)) := fun n => C.opT_isChain n (s.at n)
  induction k with
  | zero => rw [pow_zero, one_mulVec]; exact hv
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_mem (chainMap_mulVec_mem_coboundaries hR hTs ih) (Submodule.smul_mem _ l ih)

include hR in
theorem pow_eqv (s : bT D c) (l : L) {i : ℕ} (k : ℕ) {v v' : Fin (rankAtPoint z fun n => C.rk n i) → L}
    (h : Eqv z C i v v') :
    Eqv z C i ((matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - l • 1) ^ k *ᵥ v)
      ((matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - l • 1) ^ k *ᵥ v') := by
  unfold Eqv at h ⊢
  rw [← mulVec_sub]
  exact sub_smul_pow_mulVec_mem_boundaries C z hR s l k h

include hC hR in
theorem pow_intertw {a : AbsGaloisRat} (ha : GalK D a) (s : bT D c) (l : L) {i : ℕ} (k : ℕ) :
    ∀ {w : Fin (rankAtPoint z fun n => C.rk n i) → L}, w ∈ C.CyclesAtPoint z i →
    Eqv z C i ((matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - l • 1) ^ k *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ w))
      (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ ((matrixFamilyAtPoint z (fun n => C.opT n ((levelwiseGaloisAction ha s).at n) i) - l • 1) ^ k *ᵥ w)) := by
  have hTu : IsChainMapFamily (C := C) (fun n => C.opT n ((levelwiseGaloisAction ha s).at n)) := fun n => C.opT_isChain n _
  induction k with
  | zero => intro w hw; rw [pow_zero, pow_zero, one_mulVec, one_mulVec]; exact Eqv.refl _
  | succ k ih =>
    intro w hw
    have hw1 : (matrixFamilyAtPoint z (fun n => C.opT n ((levelwiseGaloisAction ha s).at n) i) - l • 1) *ᵥ w ∈ C.CyclesAtPoint z i := by
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      exact sub_mem (chainMap_mulVec_mem_cocycles hR hTu hw) (Submodule.smul_mem _ l hw)
    have a1 : Eqv z C i ((matrixFamilyAtPoint z (fun n => C.opT n (s.at n) i) - l • 1) *ᵥ (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ w))
        (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ ((matrixFamilyAtPoint z (fun n => C.opT n ((levelwiseGaloisAction ha s).at n) i) - l • 1) *ᵥ w)) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
      exact eqv_sub C z _ (galois_intertwines_hecke_operator C hC z hR ha s hw).symm
    have a2 := pow_eqv C z hR s l k a1
    rw [pow_succ, ← mulVec_mulVec, pow_succ, ← mulVec_mulVec]
    exact a2.trans (ih hw1)

include hC in
theorem occurs_comp_levelwiseGaloisAction {a : AbsGaloisRat} (ha : GalK D a) {i : ℕ} (h : C.OccursInDegree i z) : C.OccursInDegree i (z.comp (levelwiseGaloisAction ha)) := by
  have hR := pointCondition_of C hC z
  obtain ⟨x, hx, hxB⟩ := h
  have hxZ : x ∈ C.CyclesAtPoint z i := hx.1
  have hGi : IsChainMapFamily (C := C) (fun n => C.opG n a⁻¹) := fun n => C.opGc n a⁻¹
  have hGa : IsChainMapFamily (C := C) (fun n => C.opG n a) := fun n => C.opGc n a
  refine occurs_of_twisted_eigenvalues C z (z.comp (levelwiseGaloisAction ha)) (rankAtPoint_comp_levelwiseGaloisAction z ha) (fun r r' _ _ M => matrixAtPoint_comp_levelwiseGaloisAction z ha r r' M)
    (matrixFamilyAtPoint z (fun n => C.opG n a⁻¹ i) *ᵥ x) (chainMap_mulVec_mem_cocycles hR hGi hxZ) (fun s => ?_) (fun hb => hxB ?_)
  · obtain ⟨k, hk⟩ := hx.2 (levelwiseGaloisAction ha s)
    refine ⟨k, ?_⟩
    have e := pow_intertw C hC z hR ha s (z (levelwiseGaloisAction ha s)) k hxZ
    have hb := chainMap_mulVec_mem_coboundaries hR hGi hk
    unfold Eqv at e
    have := add_mem e hb
    rwa [sub_add_cancel] at this
  · have e := galoisOp_mulVec_galoisOp_equiv_of_mul_eq_one C hC z hR ha (ArtinGaloisProofs.CochainHomotopyLifting.galK_inv ha) (mul_inv_cancel a) hxZ
    have hb' := chainMap_mulVec_mem_coboundaries hR hGa hb
    unfold Eqv at e
    have := sub_mem hb' e
    rwa [sub_sub_cancel] at this

end ArtinGaloisProofs.EtaleComponentOfUnibranch
