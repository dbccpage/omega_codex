import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.RegularElements
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble Gal Function Polynomial LocalAtP.Smo
variable {n : ℕ} {κ J : Type} [CommRing κ] [Fintype J] {d : Exp J n} {t : Fin n → κ} {l : J → κ} {x y : Mat n κ} {η η' : Fin (n + 1) → κ} (ok : d.Ok)

theorem charpoly_dvd (s : y.charpoly.Separable) {G : κ[X]} (z : aeval y G = 0) : y.charpoly ∣ G := by
  obtain ⟨A, tr, e⟩ : ∃ A : Mat n κ[X], A.trace = y.charpoly.derivative ∧ A * y.map C = (X : κ[X]) • A - y.charpoly • 1 := by
    refine ⟨y.charmatrix.adjugate, ?_, ?_⟩
    · rw [Matrix.charpoly, ArtinSoluble.Newton.derivative_det, show y.charmatrix.map derivative = 1 by ext1 i j; by_cases h : i = j <;> simp [h, Matrix.one_apply], mul_one]
    · rw [Matrix.charpoly, ← Matrix.adjugate_mul]; generalize y.charmatrix.adjugate = A
      simp [Matrix.charmatrix, mul_sub, ← Matrix.smul_one_eq_diagonal]
  have key : ∀ G : κ[X], ∃ N : Mat n κ[X], A * (aeval y G).map C = G • A - y.charpoly • N := by
    refine horner (fun a => ⟨0, ?_⟩) (fun a b ⟨u, h⟩ ⟨v, k⟩ => ⟨u + v, ?_⟩) fun a ⟨u, h⟩ => ⟨a • 1 + u * y.map C, ?_⟩
    · ext1 i j; simp [Matrix.algebraMap_eq_diagonal, mul_comm]
    · rw [map_add, Matrix.map_add _ C.map_add, mul_add, h, k]; module
    · rw [map_mul, aeval_X, Matrix.map_mul, ← mul_assoc, h, sub_mul, Matrix.smul_mul, Matrix.smul_mul, e]; module
  obtain ⟨N, h⟩ := key G
  exact s.dvd_of_dvd_mul_right ⟨N.trace, by simpa [z, tr, sub_eq_zero] using congrArg Matrix.trace h.symm⟩

include ok

theorem chart_comm (e : x = 1 + ∑ i, η i • (scaledMul d t l (y - 1))^[i] 1) : scaledMul d t l y x = scaledMul d t l x y := by
  have (y : ScaledMatrixAlgebra ok t l) : _root_.Commute y (1 + ∑ i, η i • (y - 1) ^ i.1) :=
    .add_right (.one_right _) (.sum_right _ _ _ fun i _ => .smul_right (.pow_right (.sub_right rfl (.one_right _)) _) _)
  simpa only [underlyingMatrix_mul, mx_one_add_sum_smul_pow, underlyingMatrix_of, ← e] using congrArg mx (this (ScaledMatrixAlgebra.of ok t l y)).eq

variable [Nontrivial κ]

open TrivSqZeroExt in
theorem exists_eq_sum_pow_of_commute (y m : ScaledMatrixAlgebra ok t l) (s : (toMat t (scale d l (mx y))).charpoly.Separable) (c : y * m = m * y) : ∃ a : Fin (n + 1) → κ, m = ∑ i, a i • (y - 1) ^ i.1 := by
  obtain ⟨Q, eQ⟩ : ∃ Q, (toMat t (scale d l (mx y))).charpoly = Q := ⟨_, rfl⟩
  have ch : aeval y Q = 0 := eQ ▸ TwistedMatrixFreeness.cayley ok t l (mx y)
  obtain ⟨a, b, e⟩ := eQ ▸ s
  have inv (m) : aeval y b * (aeval y Q.derivative * m) = m := by simpa [ch, mul_assoc] using congrArg (aeval y · * m) e
  obtain ⟨P, rfl⟩ : ∃ P : κ[X], aeval y P = m := by
    let i := inlHom κ κ
    let f := (fstHom κ κ κ).toRingHom
    let F : ScaledMatrixAlgebra ok (i ∘ t) (i ∘ l) →+* ScaledMatrixAlgebra ok t l := TwistedMatrixFreeness.omap ok _ _ f
    let G : ScaledMatrixAlgebra ok (i ∘ t) (i ∘ l) →+ ScaledMatrixAlgebra ok t l := (sndHom κ κ).toAddMonoidHom.mapMatrix (m := Fin (n + 1)) (n := Fin (n + 1))
    have eG (x a b) : mx (G x) a b = (mx x a b).snd := rfl
    have eF (x a b) : mx (F x) a b = (mx x a b).fst := rfl
    have dc (a b c) : scaledStructureConst d (i ∘ t) (i ∘ l) a b c = inl (scaledStructureConst d t l a b c) := show _ = i _ by simp only [scaledStructureConst, map_mul, map_prod, map_pow, map_cst, comp_apply]
    have mul (x z) : G (x * z) = F x * G z + G x * F z := eq_of_mx_eq <| Matrix.ext fun a b => by
      show _ = mx (F x * G z) a b + mx (G x * F z) a b
      simp only [eG, eF, underlyingMatrix_mul, dmul_apply_eq_sum, dc, snd_sum, ← Finset.sum_add_distrib, DualNumber.snd_mul, fst_mul, fst_inl, snd_inl, zero_mul, add_zero]
    obtain ⟨z, z1, z2⟩ : ∃ z, F z = y ∧ G z = m := ⟨fun a b => (mx y a b, mx m a b), rfl, rfl⟩
    have key : ∀ P : (DualNumber κ)[X], ∃ W : κ[X], G (aeval z P) = aeval y (P.map f).derivative * m + aeval y W := by
      refine horner (fun a => ⟨C a.snd, ?_⟩) (fun a b ⟨u, h⟩ ⟨v, k⟩ => ⟨u + v, ?_⟩) fun a ⟨u, h⟩ => ⟨u * X, ?_⟩
      · simp only [aeval_C, map_C, derivative_C, map_zero, zero_mul, zero_add, Algebra.algebraMap_eq_smul_one]
        exact eq_of_mx_eq (Matrix.ext fun i k => by by_cases h : i = k <;> simp [eG, underlyingMatrix_smul, underlyingMatrix_one, h, Matrix.one_apply])
      · simp only [map_add, Polynomial.map_add, h, k, add_mul]; abel
      · have : F (aeval z a) = aeval y (a.map f) := z1 ▸ TwistedMatrixFreeness.orderMap_aeval ok _ _ f z a
        simp only [map_mul, aeval_X, mul, h, z1, z2, this, Polynomial.map_mul, map_X, derivative_mul, derivative_X, mul_one, map_add, add_mul, mul_assoc, c]; abel
    obtain ⟨W, h⟩ := key (toMat (i ∘ t) (scale d (i ∘ l) (mx z))).charpoly
    rw [show aeval z _ = 0 from TwistedMatrixFreeness.cayley ok _ _ (mx z), map_zero, (TwistedMatrixFreeness.map_charpoly _ _ f (mx z)).trans (c := Q) (by rw [← eQ, ← z1]; rfl)] at h
    exact ⟨b * -W, by rw [map_mul, map_neg, ← eq_neg_of_add_eq_zero_left h.symm, inv]⟩
  have deg : Q.natDegree = n + 1 := by simp [← eQ]
  refine ⟨fun i => (taylor 1 (P %ₘ Q)).coeff i, ?_⟩
  rw [← Finset.sum_range fun i => (taylor 1 (P %ₘ Q)).coeff i • (y - 1) ^ i, ← aeval_eq_sum_range', taylor_apply, aeval_comp]
  · simp [aeval_modByMonic_eq_self_of_root ch]
  rw [natDegree_taylor, ← deg]
  exact natDegree_modByMonic_lt _ (eQ ▸ Matrix.charpoly_monic _) (by rintro rfl; simp at deg)

theorem exists_chart (s : (toMat t (scale d l y)).charpoly.Separable) (c : scaledMul d t l y x = scaledMul d t l x y) :
    ∃ η : Fin (n + 1) → κ, x = 1 + ∑ i, η i • (scaledMul d t l (y - 1))^[i] 1 :=
  (exists_eq_sum_pow_of_commute ok (ScaledMatrixAlgebra.of ok t l y) (ScaledMatrixAlgebra.of ok t l x - 1) s (_root_.Commute.sub_right c (.one_right _))).imp fun η e => (congrArg mx (eq_add_of_sub_eq' e)).trans (mx_one_add_sum_smul_pow η)

theorem chart_inj (s : (toMat t (scale d l y)).charpoly.Separable)
    (e : 1 + ∑ i, η i • (scaledMul d t l (y - 1))^[i] 1 = 1 + ∑ i, η' i • (scaledMul d t l (y - 1))^[i] 1) : η = η' := by
  have : ∑ i, C ((η - η') i) * X ^ i.1 = 0 := (taylor_eq_zero (-1) _).1 (by_contra fun ne => (Matrix.charpoly_monic _).not_dvd_of_degree_lt ne
    (by rw [degree_taylor, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact degree_sum_fin_lt _) (charpoly_dvd s (by
      have := congrArg (fun x => Ot.mat t (ScaledMatrixAlgebra.toTwistedAlgebra ok t l (ScaledMatrixAlgebra.of ok t l x))) (add_left_cancel e)
      simp only [map_sum, map_smul, ScaledMatrixAlgebra.of_iterate, map_pow, map_sub, ScaledMatrixAlgebra.of_one, map_one, ScaledMatrixAlgebra.toOt_of_eq_of_scale, Ot.mat_of] at this
      simpa [Algebra.smul_def, sub_mul, sub_eq_zero, ← sub_eq_add_neg] using this)))
  refine sub_eq_zero.1 (funext fun i => ?_)
  generalize η - η' = a at this
  simpa [Fin.val_inj] using congrArg (coeff · i) this
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
