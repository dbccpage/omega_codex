import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.AdelicIdempotents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ThetaMeasures.WeakApproximationDensity
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem exists_At_of (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hY : Y * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Yᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (l : E)
    (hl : l * star l = 1) (hl1 : l ≠ -1)
    (hdet : ∀ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • Y.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0) :
    ∃ At : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), unitaryLieProjection (finiteAdeleHalf E) At = At ∧ ∀ w ∈ S,
      (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧
      cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) = AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • Y.map (AutomorphicRepresentationsGL.ev w) := by
  set c := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star l) with hc
  set u := c • truncateMatrixToPlaces S Y with hu
  have hcs : c * star c = 1 := by
    rw [hc, star_algebraMap_finiteAdele, star_star, ← map_mul, mul_comm, hl, map_one]
  have hU : u * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * uᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    rw [hu, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcs, one_smul,
      truncateMatrixToPlaces_unitary S hS Y hY]
  set Dinv := finsetIdempotentAdele S • oneAddSmulInvOnPlaces S (star l) Y + (1 - finsetIdempotentAdele S) • (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹ •
    (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) with hDi
  have hDD : (1 + u) * Dinv = 1 := mat_ext_ev fun w => by
    have e1 : (1 + u).map (AutomorphicRepresentationsGL.ev w) = 1 + AutomorphicRepresentationsGL.ev w c • (truncateMatrixToPlaces S Y).map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 + c • truncateMatrixToPlaces S Y) = _
      rw [map_add, map_one]
      exact congrArg (1 + ·) (matrix_map_smul_ringHom₉ (AutomorphicRepresentationsGL.ev w) c (truncateMatrixToPlaces S Y))
    have e2 : Dinv.map (AutomorphicRepresentationsGL.ev w) = AutomorphicRepresentationsGL.ev w (finsetIdempotentAdele S) • (oneAddSmulInvOnPlaces S (star l) Y).map (AutomorphicRepresentationsGL.ev w) +
        AutomorphicRepresentationsGL.ev w (1 - finsetIdempotentAdele S) • (AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹) • 1) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix Dinv = _
      rw [hDi, map_add]
      refine congrArg₂ (· + ·) (matrix_map_smul_ringHom₉ (AutomorphicRepresentationsGL.ev w) _ _) ?_
      exact (matrix_map_smul_ringHom₉ (AutomorphicRepresentationsGL.ev w) _ _).trans (by rw [matrix_map_smul_ringHom₉, Matrix.map_one _ (map_zero _) (map_one _)])
    have e3 : (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev w) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul, e1, e2, e3, map_ev_truncateMatrixToPlaces, map_ev_oneAddSmulInvOnPlaces, map_sub, map_one, ev_finsetIdempotentAdele]
    split_ifs with h
    · simp only [one_smul, sub_self, zero_smul, add_zero]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet w h))
    · have hne : (1 : Fv E w) + AutomorphicRepresentationsGL.ev w c ≠ 0 := by
        rw [hc, AutomorphicRepresentationsGL.ev_alg, ← map_one (AdelicSymplecticBasics.toV w), ← map_add]
        refine (map_ne_zero _).2 fun h0 => hl1 ?_
        have : star l = -1 := by linear_combination h0
        simpa using congrArg star this
      have hk : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹) = (1 + AutomorphicRepresentationsGL.ev w c)⁻¹ := by
        rw [AutomorphicRepresentationsGL.ev_alg, map_inv₀, map_add, map_one, hc, AutomorphicRepresentationsGL.ev_alg]
      simp only [zero_smul, sub_zero, zero_add, hk, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [show (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv E w)) + AutomorphicRepresentationsGL.ev w c • 1 = (1 + AutomorphicRepresentationsGL.ev w c) • 1 by
        rw [add_smul, one_smul], smul_smul, one_mul, inv_mul_cancel₀ hne, one_smul]
  set Sa := HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) with hSa
  have s2 : Sa * Sa = 1 := hermitianFormMatrix_mul_self
  have hV : u * (Sa * uᴴ * Sa) = 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, s2]
  have hV' : (Sa * uᴴ * Sa) * u = 1 := mul_eq_one_comm.1 hV
  have hX1 : (Sa * Dinvᴴ * Sa) * (Sa * (1 + u)ᴴ * Sa) = 1 := by
    calc _ = Sa * (Dinvᴴ * (Sa * Sa) * (1 + u)ᴴ) * Sa := by noncomm_ring
      _ = 1 := by rw [s2, Matrix.mul_one, ← conjTranspose_mul, hDD, conjTranspose_one, Matrix.mul_one, s2]
  have hX2 : (Sa * (1 + u)ᴴ * Sa) * (u * Dinv) = 1 := by
    calc _ = ((Sa * Sa) * u + (Sa * uᴴ * Sa) * u) * Dinv := by
          rw [conjTranspose_add, conjTranspose_one]; noncomm_ring
      _ = (1 + u) * Dinv := by rw [s2, Matrix.one_mul, hV', add_comm]
      _ = 1 := hDD
  have hX : Sa * Dinvᴴ * Sa = 1 - Dinv := by
    calc Sa * Dinvᴴ * Sa = (Sa * Dinvᴴ * Sa) * ((Sa * (1 + u)ᴴ * Sa) * (u * Dinv)) := by rw [hX2, Matrix.mul_one]
      _ = u * Dinv := by rw [← Matrix.mul_assoc, hX1, Matrix.one_mul]
      _ = (1 + u) * Dinv - Dinv := by noncomm_ring
      _ = 1 - Dinv := by rw [hDD]
  refine ⟨1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv, ?_, fun w hw => ?_⟩
  · have h2 : star (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 2 := star_ofNat 2
    have hA : Sa * (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv)ᴴ * Sa = -(1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, h2]
      calc Sa * (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinvᴴ) * Sa = Sa * Sa - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • (Sa * Dinvᴴ * Sa) := by
            simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [s2, hX, smul_sub, two_smul, two_smul]; abel
    show finiteAdeleHalf E • (_ - Sa * _ * Sa) = _
    rw [hA, sub_neg_eq_add, ← two_smul (AutomorphicRepresentationsGL.FiniteAdeles₄ E), smul_smul, show finiteAdeleHalf E * 2 = 1 by
      rw [finiteAdeleHalf, ← map_ofNat (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one], one_smul]
  · have hw1 : (1 + u).map (AutomorphicRepresentationsGL.ev w) * Dinv.map (AutomorphicRepresentationsGL.ev w) = 1 := by
      rw [← Matrix.map_mul, hDD]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hw2 := mul_eq_one_comm.1 hw1
    have hAt : (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv).map (AutomorphicRepresentationsGL.ev w) = 1 - (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv) = _
      rw [map_sub, map_one]
      exact congrArg (1 - ·) ((matrix_map_smul_ringHom₉ (AutomorphicRepresentationsGL.ev w) _ _).trans (by rw [map_ofNat]))
    have h1A : 1 - (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv).map (AutomorphicRepresentationsGL.ev w) = (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) := by
      rw [hAt, sub_sub_cancel]
    have hr : (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) * ((2⁻¹ : Fv E w) • (1 + u).map (AutomorphicRepresentationsGL.ev w)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, hw2]
    refine ⟨by rw [h1A]; exact Matrix.det_ne_zero_of_right_inverse hr, ?_⟩
    have hD : (1 + u).map (AutomorphicRepresentationsGL.ev w) = 1 + AutomorphicRepresentationsGL.ev w c • Y.map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 + c • truncateMatrixToPlaces S Y) = _
      rw [map_add, map_one]
      exact congrArg (1 + ·) ((matrix_map_smul_ringHom₉ (AutomorphicRepresentationsGL.ev w) c (truncateMatrixToPlaces S Y)).trans (by rw [map_ev_truncateMatrixToPlaces, if_pos hw]))
    rw [cayleyParam, h1A, Matrix.inv_eq_right_inv hr, ← add_smul, show (2⁻¹ : Fv E w) + 2⁻¹ = 1 by
      rw [← two_mul, mul_inv_cancel₀ two_ne_zero], one_smul, hD, add_sub_cancel_left]
theorem exists_lam (S : Finset (Pl E)) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ l : E, l * star l = 1 ∧ l ≠ -1 ∧
    ∀ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • Y.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : E, star τ ≠ τ := by
    by_contra h
    push Not at h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x => h x)
  have hk1 : ∀ k : ℕ, (k : E) + τ ≠ 0 := fun k h => hτ (by
    have e : τ = -k := by linear_combination h
    rw [e, star_neg, star_natCast])
  have hk2 : ∀ k : ℕ, (k : E) + star τ ≠ 0 := fun k h => hτ (by
    have e : star τ = -k := by linear_combination h
    have e2 := congrArg star e
    rw [star_star, star_neg, star_natCast] at e2
    rw [e, e2])
  set lam : ℕ → E := fun k => ((k : E) + τ) / ((k : E) + star τ) with hlam
  have hst : ∀ k, star (lam k) = ((k : E) + star τ) / ((k : E) + τ) := fun k => by
    simp only [hlam, star_div₀, star_add, star_natCast, star_star]
  have hn : ∀ k, lam k * star (lam k) = 1 := fun k => by
    rw [hst, hlam]; field_simp [hk1 k, hk2 k]
  have hinj : Function.Injective lam := fun k m h => by
    simp only [hlam] at h
    rw [div_eq_div_iff (hk2 k) (hk2 m)] at h
    have e : ((k : E) - m) * (star τ - τ) = 0 := by linear_combination h
    rcases mul_eq_zero.1 e with e | e
    · exact_mod_cast sub_eq_zero.1 e
    · exact absurd (sub_eq_zero.1 e) hτ
  have hfin : ∀ w ∈ S, {k : ℕ | (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) •
      Y.map (AutomorphicRepresentationsGL.ev w)).det = 0}.Finite := by
    intro w _
    set Yw := Y.map (AutomorphicRepresentationsGL.ev w)
    have hp : (-Yw).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    refine ((((-Yw).charpoly.roots.toFinset).finite_toSet).preimage
      (f := fun k => AdelicSymplecticBasics.toV w (lam k)) ((AdelicSymplecticBasics.toV w).injective.comp hinj).injOn).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    show AdelicSymplecticBasics.toV w (lam k) ∈ (-Yw).charpoly.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot, Matrix.eval_charpoly]
    have e : Matrix.scalar _ (AdelicSymplecticBasics.toV w (lam k)) - -Yw =
        AdelicSymplecticBasics.toV w (lam k) • (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) • Yw) := by
      rw [sub_neg_eq_add, smul_add, smul_smul, AutomorphicRepresentationsGL.ev_alg, ← map_mul, hn, map_one, one_smul, Matrix.scalar_apply,
        Matrix.smul_one_eq_diagonal]
    rw [e, det_smul, hk, mul_zero]
  have hfin2 : {k : ℕ | lam k = -1 ∨ ∃ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) •
      Y.map (AutomorphicRepresentationsGL.ev w)).det = 0}.Finite := by
    have h1 : {k : ℕ | lam k = -1}.Finite := Set.Subsingleton.finite fun a ha b hb => hinj (ha.trans hb.symm)
    refine (h1.union (S.finite_toSet.biUnion hfin)).subset ?_
    rintro k (h | ⟨w, hw, h⟩)
    · exact .inl h
    · exact .inr (Set.mem_biUnion hw h)
  obtain ⟨k, hk⟩ := hfin2.infinite_compl.nonempty
  exact ⟨lam k, hn k, fun h => hk (.inl h), fun w hw h => hk (.inr ⟨w, hw, h⟩)⟩
theorem exists_At (S : Finset (Pl E)) (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hY : Y * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Yᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ∃ (l : E) (At : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)),
    l * star l = 1 ∧ unitaryLieProjection (finiteAdeleHalf E) At = At ∧ ∀ w ∈ S, (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧
      cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) = AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • Y.map (AutomorphicRepresentationsGL.ev w) := by
  set S' := S ∪ S.image UnitaryLift.cP
  have hS' : ∀ w, UnitaryLift.cP w ∈ S' ↔ w ∈ S' := fun w => by
    have hc : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
    simp only [S', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨v, hv, e⟩)
      · exact .inr ⟨_, h, hc⟩
      · rw [← e, show UnitaryLift.cP (UnitaryLift.cP v) = v from AutomorphyLiftingStatement.cPl_cPl v] at hc; exact .inl (hc ▸ hv)
    · rintro (h | ⟨v, hv, rfl⟩)
      · exact .inr ⟨w, h, rfl⟩
      · rw [show UnitaryLift.cP (UnitaryLift.cP v) = v from AutomorphyLiftingStatement.cPl_cPl v]; exact .inl hv
  obtain ⟨l, hl, hl1, hd⟩ := exists_lam S' Y
  obtain ⟨At, hfix, hA⟩ := exists_At_of S' hS' Y hY l hl hl1 hd
  exact ⟨l, At, hl, hfix, fun w hw => hA w (Finset.mem_union_left _ hw)⟩
end ThetaMeasures.WeakApproximationDensity
