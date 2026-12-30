import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroComparison
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.LimitIsomorphism
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Main
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralFiniteModelComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem map_range {S L : Type} [CommRing S] [CommRing L] (h : S →+* L) {a b : Type} (M : Matrix a b S) :
    (M.map h.rangeRestrict).map h.range.subtype = M.map h := by
  ext; rfl

section cx
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {L : Type} [Field L] (f0 : LevelWeightDiamondAlgebra D c 0 →+* L)

theorem dd0 (i : ℕ) : (C.d 0 (i + 1)).map f0 * (C.d 0 i).map f0 = 0 := by
  rw [← Matrix.map_mul, C.dd 0 i, Matrix.map_zero _ (map_zero _)]

theorem b0_le_z0 (i : ℕ) : B0 f0 C.rk C.d i ≤ Z0 f0 C.rk C.d i := by
  intro x hx
  simp only [Z0, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  cases i with
  | zero => simp [B0] at hx; simp [hx]
  | succ i =>
    obtain ⟨y, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, dd0, Matrix.zero_mulVec]

theorem z0_inv (t : AbstractLevelHeckeAlgebra D c 0) {i : ℕ} {x : Fin (C.rk 0 i) → L} (hx : x ∈ Z0 f0 C.rk C.d i) :
    (C.opT 0 t i).map f0 *ᵥ x ∈ Z0 f0 C.rk C.d i := by
  simp only [Z0, LinearMap.mem_ker, Matrix.mulVecLin_apply] at *
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, C.opT_isChain 0 t i, Matrix.map_mul, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero]
end cx

set_option maxHeartbeats 800000 in
theorem glue : LiftIn → AInt0c → FinModel0c → LevelZeroPadicComparison := by
  intro hL hAI hM
  obtain ⟨hOps, hGal, hF51, hOF⟩ := hL
  have hLI : LimIsoF := finiteFamilyLimitIsoReduction_holds core_holds
  unfold LevelZeroPadicComparison
  intro B D c W0 C hOK hSp χ f0 hδ hμ hEv
  obtain ⟨hA1, hAu, I, hI, hfin, hcomp⟩ := hAI B D c χ f0 hδ hμ hEv
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, he, hlev, rkZ, dZ, ι, κ, hι, hκ, uZ, nZ, tZ,
    huZ, hnZ, htZ, hdd, ⟨m0, hm0⟩, hcomm, hfl, E, hEinj, hEhk⟩ :=
    hM hOps hGal hF51 hOF B D c W0 C hOK hSp χ f0 hδ hμ hEv hA1 hAu I hI hfin hcomp
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, he, hlev, ?_⟩
  have htY : ∀ t : PlaceOutsideLevel D 0 × Fin D.N, IsCM (fun i => (C.d 0 i).map f0.rangeRestrict)
      (fun i => (C.d 0 i).map f0.rangeRestrict)
      (fun i => (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict) := fun t =>
    IsCM.map (d := C.d 0) (d' := C.d 0) (F := C.opT 0 (T D c 0 t.1 (t.2.val + 1)))
      (C.opT_isChain 0 _) f0.rangeRestrict
  have hddY : ∀ i, (C.d 0 (i + 1)).map f0.rangeRestrict * (C.d 0 i).map f0.rangeRestrict = 0 := by
    intro i; rw [← Matrix.map_mul, C.dd 0 i, Matrix.map_zero _ (map_zero _)]
  obtain ⟨mb, hmb⟩ := C.bnd
  have hbd : ∃ m0, ∀ i, m0 < i → C.rk 0 i = 0 ∧ rkZ i = 0 :=
    ⟨max mb m0, fun i hi => ⟨hmb 0 i (lt_of_le_of_lt (le_max_left _ _) hi),
      hm0 i (lt_of_le_of_lt (le_max_right _ _) hi)⟩⟩
  obtain ⟨g', hg1, hg2, hg3⟩ := hLI B f0.range I (C.rk 0) rkZ (fun i => (C.d 0 i).map f0.rangeRestrict) dZ
    ι κ (PlaceOutsideLevel D 0 × Fin D.N) uZ nZ
    (fun t i => (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict) tZ
    huZ hnZ htY htZ hddY hdd hbd hA1 hAu hI hfin hcomp hcomm hfl D.β
  have hcy : Z0 f0 C.rk C.d D.β = Cy (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype) D.β := by
    simp only [Z0, Cy, map_range]
  have hbdy : ∀ i, B0 f0 C.rk C.d i =
      Bd (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype) i := by
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [B0, Bd, map_range]
  refine ⟨E ∘ₗ g', ?_, ?_, ?_⟩
  · intro x hx h0
    rw [hcy] at hx
    have hmem : g' x ∈ (Cy (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype) D.β).map g' :=
      Submodule.mem_map_of_mem hx
    rw [hg2] at hmem
    have := hEinj (g' x) hmem h0
    rw [hbdy]
    exact (hg1 x hx).1 this
  · intro x hx
    have hx' := b0_le_z0 C f0 D.β hx
    rw [hcy] at hx'
    rw [hbdy] at hx
    rw [LinearMap.comp_apply, (hg1 x hx').2 hx, map_zero]
  · intro w j hj0 hjN ϖ hϖ t hloc φp hφ x hx
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨z0_inv C f0 _ hx, ?_⟩
    rw [hcy] at hx
    have h3 := hg3 (w, ⟨k, by omega⟩) x hx
    simp only [map_range] at h3
    simp only [LinearMap.comp_apply]
    rw [h3]
    exact hEhk w ⟨k, by omega⟩ ϖ hϖ t hloc φp hφ (g' x)

end ArtinGaloisProofs.IntegralFiniteModelComparison
