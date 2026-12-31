import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PolydiscRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PlaneRestrictionMonomials

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) {L : LeafData s.S}
  (Y : leafFunctionData s.S L) {n : ℕ} (hn : L.n0 ≤ n)

theorem planeRestriction_monomial_zero_atEveryPrime (n : ℕ) (f : s.S.PS) : rhoAtEveryPrime s n (s.S.mono 0 f) = planeRestrictionSeriesAtEveryPrime s n f := by
  rw [rho_mono_atEveryPrime]
  simp [W4Base.be, ex_zero]
include hn

theorem planeRestriction_C_atEveryPrime (a : s.G.CC) : rhoAtEveryPrime s n (Y.jt n (MvPowerSeries.C a)) = kC a := by
  rw [Y.jt_C n hn, planeRestriction_monomial_zero_atEveryPrime, planeRestrictionSeriesAtEveryPrime, leafSeriesToPlane_C]

theorem planeRestriction_leafCoord_atEveryPrime : rhoAtEveryPrime s n (Y.jt n Y.sF) = kC (thetaZero₂AtEveryPrime s) * PowerSeries.X := by
  rw [Y.levelRestriction_leafCoord n hn, planeRestriction_monomial_zero_atEveryPrime, map_mul, planeRestrictionSeriesAtEveryPrime, leafSeriesToPlane_C, levelLeafSeriesToPlane_X0, ← mul_assoc, ← map_mul]
  congr 2
  show _ * ((p : s.G.CC) ^ n * thetaZero₂AtEveryPrime s) = _
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_mul]

theorem planeRestriction_euler_derivative_atEveryPrime {f : s.S.PS} (hf : f ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n)) :
    rhoAtEveryPrime s n (Y.jt n (Y.sF * Y.ds f)) = PlaneEulerOperator (rhoAtEveryPrime s n (Y.jt n f)) := by
  rw [Y.jt_mul n hn _ (Y.leafCoord_mem _ (Y.rho_mem n)) _ (ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf), map_mul, planeRestriction_leafCoord_atEveryPrime s Y hn,
    Y.levelRestriction_leafDeriv n hn f hf, euler_rho_eq_mul_rho_dA_atEveryPrime s Y n]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.UniformSenBounds.Core AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ti Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) {L : LeafData s.S}
  {Y : leafFunctionData s.S L} {n : ℕ} (hn : L.n0 ≤ n) {D : senModuleData s.S L Y}
  {C C' : Matrix (Fin D.R) (Fin D.R) s.S.PS} {N : leafBundle s.S L Y} {eqv : Fin N.B.n ≃ Fin (D.R + D.R)}
  (hRe : realizesInCoordinates D C C' N eqv) {T : Matrix (Fin D.R) (Fin D.R) (IteratedPowerSeries s.G.CC)}
  (hT : ∀ i j, rhoAtEveryPrime s n (Y.jt n (D.T i j)) = T i j)

include hRe in
theorem bundle_idempotent_apply_atEveryPrime (n : ℕ) (a b : Fin (D.R + D.R)) :
    N.B.e (Y.rho n) (eqv.symm a) (eqv.symm b) = senBlockIdempotent Y.sF D.T C a b := by
  rw [hRe.2.2.1 _ (Y.rho_mem n)]
  simp
include hn hRe hT

theorem exists_one_sub_mul_eq_X_smul_atEveryPrime : ∃ C0 : Matrix (Fin D.R) (Fin D.R) (IteratedPowerSeries s.G.CC),
    (1 - T) * T = (PowerSeries.X : IteratedPowerSeries s.G.CC) • C0 := by
  have hr := Y.rho_mem n
  have hee : senBlockIdempotent Y.sF D.T C * senBlockIdempotent Y.sF D.T C = senBlockIdempotent Y.sF D.T C := by
    have h := N.B.e_idem _ hr
    rw [hRe.2.2.1 _ hr, Matrix.submatrix_mul_equiv] at h
    ext1 a b
    simpa using congrFun (congrFun h (eqv.symm a)) (eqv.symm b)
  have hI := one_sub_mul_eq_smul_of_idempotent _ _ _ hee
  have hC : ∀ i j, C i j ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := fun i j => by
    rw [← senBlockIdempotent_natAdd_castAdd Y.sF D.T C, ← bundle_idempotent_apply_atEveryPrime s hRe n]
    exact N.B.e_mem _ hr _ _
  have h1 : ∀ i j, (1 : Matrix (Fin D.R) (Fin D.R) s.S.PS) i j ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) ∧
      rhoAtEveryPrime s n (Y.jt n ((1 : Matrix (Fin D.R) (Fin D.R) s.S.PS) i j)) =
        (1 : Matrix (Fin D.R) (Fin D.R) (IteratedPowerSeries s.G.CC)) i j := fun i j => by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact ⟨one_mem _, by rw [polydisc_jt_one Y hn, map_one]⟩
    · exact ⟨zero_mem _, by rw [polydisc_jt_zero Y hn, map_zero]⟩
  refine ⟨Matrix.of fun i j => kC (thetaZero₂AtEveryPrime s) * rhoAtEveryPrime s n (Y.jt n (C i j)), ?_⟩
  ext1 i j
  have h := congrArg (fun f => rhoAtEveryPrime s n (Y.jt n f)) (congrFun (congrFun hI i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.of_apply] at h ⊢
  rw [polydisc_jt_sum_mul Y hn _ _ (fun k => sub_mem (h1 i k).1 (D.T_mem _ hr i k)) (fun k => D.T_mem _ hr k j),
    Y.jt_mul n hn _ (Y.leafCoord_mem _ hr) _ (hC i j), map_sum, map_mul, planeRestriction_leafCoord_atEveryPrime s Y hn] at h
  rw [← mul_assoc, mul_comm PowerSeries.X, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, polydisc_jt_sub Y hn (h1 i k).1 (D.T_mem _ hr i k), map_sub, (h1 i k).2, hT, hT]

theorem planeRestriction_eigenvector_atEveryPrime {w : Fin N.B.n → s.S.PS} (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) {y : s.G.CC}
    (hna : N.B.na w = (MvPowerSeries.C y : s.S.PS) • w) :
    IsThetaEigenvector T (thetaZero₂AtEveryPrime s * y) (fun i => rhoAtEveryPrime s n (Y.jt n (w (eqv.symm (Fin.castAdd D.R i))))) := by
  have hr := Y.rho_mem n
  have he : (senBlockIdempotent Y.sF D.T C).mulVec (w ∘ eqv.symm) = w ∘ eqv.symm := by
    have h := hw.2
    rw [hRe.2.2.1 _ hr, Matrix.submatrix_mulVec_equiv] at h
    funext a
    simpa using congrFun h (eqv.symm a)
  have hn' : senBlockConnection (⇑Y.ds) Y.sF D.T C C' (w ∘ eqv.symm) = (MvPowerSeries.C y : s.S.PS) • (w ∘ eqv.symm) := by
    rw [hRe.2.2.2.1 _ hr w hw] at hna
    funext a
    simpa using congrFun hna (eqv.symm a)
  intro i
  have h := theta_eigenvector_of_connection_eigensection (⇑Y.ds) (map_zero _) (map_add _) (fun a b => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) Y.sF Y.leafDeriv_leafCoord D.T C C' _ _ he hn' i
  have hm : ∀ a, (w ∘ eqv.symm) a ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := fun a => hw.1 _
  have hCy : (MvPowerSeries.C y : s.S.PS) ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := MvPowerSeries.isRestricted_C _ _
  have hs := Y.leafCoord_mem _ hr
  have h2 := congrArg (fun f => rhoAtEveryPrime s n (Y.jt n f)) h
  simp only [Matrix.mulVec, dotProduct] at h2
  rw [Y.jt_add n hn _ (mul_mem hs (ds_mem_tateAlgebraEqualRadius (Y := Y) hr (hm _))) _
      (sum_mem fun k _ => mul_mem (D.T_mem _ hr i k) (hm _)), map_add, planeRestriction_euler_derivative_atEveryPrime s Y hn (hm _),
    polydisc_jt_sum_mul Y hn _ _ (fun k => D.T_mem _ hr i k) (fun k => hm _), map_sum,
    Y.jt_mul n hn _ (add_mem (one_mem _) (mul_mem hCy hs)) _ (hm _), Y.jt_add n hn _ (one_mem _) _ (mul_mem hCy hs),
    Y.jt_mul n hn _ hCy _ hs, map_mul, map_add, map_mul, polydisc_jt_one Y hn, map_one, planeRestriction_C_atEveryPrime s Y hn, planeRestriction_leafCoord_atEveryPrime s Y hn] at h2
  simp only [map_mul, hT] at h2
  simp only [ThP, Matrix.mulVec, dotProduct, map_mul]
  refine h2.trans ?_
  simp only [Function.comp]
  ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg

end
