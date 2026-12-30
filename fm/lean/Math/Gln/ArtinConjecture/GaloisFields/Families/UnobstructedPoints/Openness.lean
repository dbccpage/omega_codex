import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.ElementOverBase
set_option autoImplicit false
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedNeighbours
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

theorem map_aeval {R L : Type} [CommRing R] [CommRing L] {n : ℕ} (ψ : R →+* L) (X : Matrix (Fin n) (Fin n) R)
    (Q : R[X]) : (aeval X Q).map ψ = aeval (X.map ψ) (Q.map ψ) := by
  show ψ.mapMatrix (aeval X Q) = aeval (ψ.mapMatrix X) (Q.map ψ)
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, ← map_pow]
    ext i j
    exact map_mul ψ _ _

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem inv_at {C : Cx D c H} (hC : C.FamilyComplexHypotheses) {R : Type} [CommRing R] {L : Type} [Field L] {yt : bT D c →+* L}
    {σ : bS D c →+* R} {ψ : R →+* L} {r : ℕ → ℕ} {e : List (bT D c × R)}
    {Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} {rD : ℕ → ℕ}
    {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R} {f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R}
    {g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R} (K : Chart C yt σ ψ r e Ep rD dD f g) {β : ℕ}
    (hB : ∀ j, j + 1 = β → (dD j).map ψ = 0)
    (hsc : ∀ t : bT D c, (g β * C.tR σ r t β * f β).map ψ = yt t • (1 : Matrix (Fin (rD β)) (Fin (rD β)) L))
    (hocc : C.OccursInDegree β yt) (γ : AbsGaloisRat) (hγ : GalK D γ) : InvAt γ yt := by
  intro t t' hrel
  obtain ⟨x, hx, hxn⟩ := hocc
  have gg : ∀ δ, GalK D δ → K.Good β (C.galoisMatrixAtPoint yt δ β) := fun δ hδ =>
    ⟨preservesCycles_of_chainMap K.hR (S := fun n i => C.opG n δ i) (fun n => C.opGc n δ) β, K.commuteOnCohomology_idempotent_galois δ hδ⟩
  have gt : ∀ s, K.Good β (tY C yt s β) := fun s => ⟨preservesCycles_heckeOperator K.hR s β, K.commuteOnCohomology_idempotent_heckeAlgebra s⟩
  have hTr : ∀ (s : bT D c) (w : Fin (rD β) → L), K.Tr β (tY C yt s β) *ᵥ w = yt s • w := fun s w => by
    rw [show tY C yt s β = K.P (C.tR σ r s β) from (K.toPoint_specializedMatrix_eq_matrixAtPoint _).symm, K.Tr_P, hsc, smul_mulVec, one_mulVec]
  have hGx : C.galoisMatrixAtPoint yt γ β *ᵥ x ∈ C.CyclesAtPoint yt β := (gg γ hγ).1.1 x hx.1
  have h1 : Eqv yt C β (C.galoisMatrixAtPoint yt γ β *ᵥ (tY C yt t β *ᵥ x)) (tY C yt t' β *ᵥ (C.galoisMatrixAtPoint yt γ β *ᵥ x)) := by
    rw [mulVec_mulVec, mulVec_mulVec, Cx.galoisMatrixAtPoint, tY, tY, ← matY_mul yt (K.hR β), ← matY_mul yt (K.hR β)]
    exact eqv_matY_mulVec_of_chainHomotopic K.hR (hC.gT γ hγ t t' hrel) hx.1
  have h2 := K.G_eqv hB h1
  rw [K.key hB (gg γ hγ) ((gt t).1.1 x hx.1), K.key hB (gt t) hx.1, hTr, mulVec_smul,
    ← K.key hB (gg γ hγ) hx.1, K.key hB (gt t') hGx, hTr] at h2
  have hne : K.G β *ᵥ (C.galoisMatrixAtPoint yt γ β *ᵥ x) ≠ 0 := by
    intro h0
    have hb := K.mem_boundaries_of_fixed_of_mulVec_eq_zero hGx (K.fix_map (gg γ hγ) hx.1 (K.fix hx)) h0
    have hb' := (gg γ⁻¹ (galK_inv hγ)).1.2 _ hb
    rw [mulVec_mulVec, Cx.galoisMatrixAtPoint, Cx.galoisMatrixAtPoint, ← matY_mul yt (K.hR β)] at hb'
    have e1 := eqv_matY_mulVec_of_chainHomotopic (y := yt) K.hR (fun n => hC.gmul γ⁻¹ γ (galK_inv hγ) hγ n) hx.1
    simp only [inv_mul_cancel] at e1
    have e2 := eqv_matY_mulVec_of_chainHomotopic (y := yt) K.hR (fun n => hC.gK 1 (one_mem _) n) hx.1
    simp only [Pi.one_apply] at e2
    rw [matrixAtPoint_one yt (K.hR β), one_mulVec] at e2
    have h := (C.Bc yt β).sub_mem ((C.Bc yt β).add_mem e1 hb') e2
    simp only [sub_add_cancel, sub_sub_cancel] at h
    exact hxn h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  exact (mul_right_cancel₀ hj (congrFun h2 j)).symm

end ArtinGaloisProofs.UnobstructedNeighbours

open ArtinGaloisProofs.UnobstructedNeighbours ArtinGaloisProofs.f7_74 ArtinGalois.Fam in
theorem ArtinGalois.Fam.summandFibresOfZeroDifferential_holds : ArtinGalois.Fam.SummandFibresOfZeroDifferential := by
  unfold ArtinGalois.Fam.SummandFibresOfZeroDifferential
  intro B D c H C hC R _ σ r K _ ρ y e Ep rD dD f g hE hD hU hd0
  obtain ⟨hpat, hσ, hsum, hch, hid, hhE, hhT, hhH, hhG, hlast⟩ := hE
  obtain ⟨-, -, hρd, hfd, hgd, hgf, hfg⟩ := hD
  have hG := hhG hU.2.1
  have K0 : Chart C y σ ρ r e Ep rD dD f g :=
    ⟨hσ, hpat, hfd, hgd, hgf, hfg, hch, hid, hhE, hhT, hhH, hG, by rw [hsum]; exact one_ne_zero⟩
  have hd : ∀ j, (dD j).map ρ = 0 := fun j => by ext a b; exact hρd j a b
  obtain ⟨b, a, hb, ha1, ha2⟩ := K0.element hd hlast hU
  set X := g D.β * FreeAlgebra.lift R (Chart.generatorMatricesOverBase C σ r D.β) a * f D.β with hX
  set X' := g (D.β + 1) * FreeAlgebra.lift R (Chart.generatorMatricesOverBase C σ r (D.β + 1)) a * f (D.β + 1) with hX'
  refine ⟨(Polynomial.aeval X X'.charpoly).det, ?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval, ← Matrix.charpoly_map, ha1, ha2, Matrix.charpoly_zero,
      map_pow, Polynomial.aeval_X, Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (pow_ne_zero _ hb)
  intro R' _ φ hu L _ yt yb hyt hne hsc hS
  have K1 : Chart C yt σ (yb.comp φ) r e Ep rD dD f g :=
    ⟨hyt, hpat, hfd, hgd, hgf, hfg, hch, hid, hhE, hhT, hhH, hG, hne⟩
  have hBβ : ∀ j, j + 1 = D.β → (dD j).map (yb.comp φ) = 0 := fun j hj => by
    have h0 : rD j = 0 := K0.low hd hlast (hU.1.1 j (by omega))
    ext p q
    exact absurd q.2 (by omega)
  have hBs : ∀ j, j + 1 = D.β + 1 → (dD j).map (yb.comp φ) = 0 := fun j hj => by
    obtain rfl : j = D.β := by omega
    rw [hd0, Matrix.map_zero _ (map_zero (yb.comp φ))]
  refine ⟨hS, fun γ hγ => inv_at hC K1 hBβ hsc hS.2.1 γ hγ, ?_⟩
  obtain ⟨Q, hQ⟩ := K1.exists_lift a
  have htr : ∀ i, K1.Tr i (FreeAlgebra.lift L (Chart.gen C yt i) Q) =
      (g i * FreeAlgebra.lift R (Chart.generatorMatricesOverBase C σ r i) a * f i).map (yb.comp φ) := fun i => by
    rw [← hQ, K1.Tr_P]
  refine ⟨Polynomial.aeval Q (X'.charpoly.map (yb.comp φ)), fun x hx hxn hb' => hxn ?_, fun x hx => ?_⟩
  · refine K1.mem_boundaries_of_fixed_of_mulVec_eq_zero hx.1 (K1.fix hx) ?_
    change FreeAlgebra.lift L (Chart.gen C yt D.β) (Polynomial.aeval Q (X'.charpoly.map (yb.comp φ))) *ᵥ x ∈
      C.Bc yt D.β at hb'
    rw [← Polynomial.aeval_algHom_apply] at hb'
    have h := K1.proj_boundary_eq_zero hBβ hb'
    rw [K1.key_poly hBβ (K1.good_lift Q) _ hx.1, htr, ← map_aeval] at h
    by_contra hz
    have hdet := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hz, h⟩
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    exact (hu.map yb).ne_zero hdet
  · refine K1.mem_boundaries_of_fixed_of_mulVec_eq_zero ((K1.good_lift _).1.1 x hx.1) (K1.fix_map (K1.good_lift _) hx.1 (K1.fix hx)) ?_
    show _ *ᵥ (FreeAlgebra.lift L (Chart.gen C yt (D.β + 1))
      (Polynomial.aeval Q (X'.charpoly.map (yb.comp φ))) *ᵥ x) = 0
    rw [← Polynomial.aeval_algHom_apply, K1.key_poly hBs (K1.good_lift Q) _ hx.1, htr, ← hX', ← Matrix.charpoly_map,
      Matrix.aeval_self_charpoly, zero_mulVec]
