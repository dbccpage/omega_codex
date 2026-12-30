import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.NilpotentBases
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble Gal Function Polynomial
variable {n : ℕ} {R R' κ J 𝒜 ℬ : Type} [CommRing R] [CommRing R'] [Field κ] [Fintype J] {d : Exp J n} {ok : d.Ok} [Ring 𝒜] [Ring ℬ] [Algebra κ ℬ]

section
variable {t : Fin n → R} {l : J → R} {x y : ScaledMatrixAlgebra ok t l}
def mx (x : ScaledMatrixAlgebra ok t l) : Mat n R := x
theorem eq_of_mx_eq (h : mx x = mx y) : x = y := h
theorem underlyingMatrix_mul : mx (x * y) = scaledMul d t l (mx x) (mx y) := rfl
theorem underlyingMatrix_one : mx (1 : ScaledMatrixAlgebra ok t l) = 1 := rfl
theorem underlyingMatrix_smul (a : R) : mx (a • x) = a • mx x := rfl
theorem underlyingMatrix_of (m) : mx (ScaledMatrixAlgebra.of ok t l m) = m := rfl
theorem mx_one_add_sum_smul_pow (η : Fin (n + 1) → R) : mx (1 + ∑ i, η i • (y - 1) ^ i.1) = 1 + ∑ i, η i • (scaledMul d t l (mx y - 1))^[i] 1 :=
  (ScaledMatrixAlgebra.of ok t l).injective (by simp only [map_add, map_sum, map_smul, ScaledMatrixAlgebra.of_iterate]; rfl)

variable (ok) in
theorem exists_ringHom_mx_eq_map (f : R →+* R') {t' l'} (a : f ∘ t = t') (b : f ∘ l = l') : ∃ F : ScaledMatrixAlgebra ok t l →+* ScaledMatrixAlgebra ok t' l', ∀ x, mx (F x) = (mx x).map f := by
  subst a b; exact ⟨TwistedMatrixFreeness.omap ok t l f, fun _ => rfl⟩

variable (ok) in
theorem exists_unit {m} (h : IsScaledMulUnit d t l m) : ∃ x : (ScaledMatrixAlgebra ok t l)ˣ, mx x.1 = m := (isScaledMulUnit_iff ok).1 h
end

variable (n κ) in
structure Regular (y : ℬ) : Prop where
  centralizerPolynomial : ∀ m, y * m = m * y → ∃ a : Fin (n + 1) → κ, m = ∑ i, a i • (y - 1) ^ i.1
  ss : ∀ m, y * (y * m - m * y) = (y * m - m * y) * y → y * m = m * y

theorem horner {P : R[X] → Prop} (c : ∀ a, P (C a)) (add : ∀ a b, P a → P b → P (a + b)) (x : ∀ a, P a → P (a * X)) (a) : P a :=
  a.induction_on c add fun k a h => by rw [pow_succ, ← mul_assoc]; exact x _ h

open TrivSqZeroExt in
theorem regular {t : Fin n → κ} {l : J → κ} (y : ScaledMatrixAlgebra ok t l) (s : (toMat t (scale d l (mx y))).charpoly.Separable) : Regular n κ y := by
  obtain ⟨Q, eQ⟩ : ∃ Q, (toMat t (scale d l (mx y))).charpoly = Q := ⟨_, rfl⟩
  have ch : aeval y Q = 0 := eQ ▸ TwistedMatrixFreeness.cayley ok t l (mx y)
  obtain ⟨a, b, e⟩ := eQ ▸ s
  have inv (m) : aeval y b * (aeval y Q.derivative * m) = m := by simpa [ch, mul_assoc] using congrArg (aeval y · * m) e
  refine ⟨fun m c => ?_, fun m c => ?_⟩
  · obtain ⟨P, rfl⟩ : ∃ P : κ[X], aeval y P = m := by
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
  obtain ⟨z, ez⟩ : ∃ z, y * m = m * y + z := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [ez, add_sub_cancel_left] at c
  have key : ∀ P : κ[X], aeval y P * m = m * aeval y P + aeval y P.derivative * z := by
    refine horner (fun a => by simp [Algebra.commutes]) (fun a b h k => by simp only [map_add, add_mul, mul_add, h, k]; abel) fun a h => ?_
    rw [map_mul, aeval_X, mul_assoc, ez, mul_add, ← mul_assoc, h]
    simp [add_mul, mul_assoc, c, add_assoc]
  rw [ez, ← inv z, show aeval y Q.derivative * z = 0 by simpa [ch] using (key Q).symm, mul_zero, add_zero]

theorem Regular.remove [Module.Finite κ ℬ] {ρ : 𝒜 →+* ℬ} {E : ℬ →+ 𝒜} (inj : Injective E) (left : ∀ x m, x * E m = E (ρ x * m)) (right : ∀ x m, E m * x = E (m * ρ x))
    (zero : ∀ m, ρ (E m) = 0) {x y : 𝒜ˣ} (r : Regular n κ (ρ y)) (N : Submodule κ ℬ) (st : ∀ m ∈ N, ρ y * (m * ρ y⁻¹.1) ∈ N) {m w} (hw : w ∈ N)
    (e : y.1 * x = (1 + E w) * (x * y)) (c : (x - E m) * y = y * (x - E m)) : ∃ m ∈ N, (1 + E m) * x * y = y * ((1 + E m) * x) := by
  have i (y : 𝒜ˣ) : ρ y⁻¹.1 * ρ y = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  obtain ⟨T, TN, eT⟩ : ∃ T : Module.End κ ℬ, (∀ m ∈ N, T m ∈ N) ∧ ∀ m, T m * ρ y = ρ y * m - m * ρ y :=
    ⟨.mulLeft κ (ρ y) * .mulRight κ (ρ y⁻¹.1) - 1, fun m h => N.sub_mem (st m h) h, fun m => by simp [sub_mul, mul_assoc, i]⟩
  have cm : ρ y * ρ x = ρ x * ρ y := by simpa [zero] using congrArg ρ e
  have key (m) : (1 + E m) * x * y = y * ((1 + E m) * x) ↔ T m = -w := by
    rw [eq_comm, ← sub_eq_zero, eq_neg_iff_add_eq_zero, ← (y.isUnit.map ρ).mul_left_eq_zero, ← (x.isUnit.map ρ).mul_left_eq_zero, ← map_eq_zero_iff E inj, add_mul (T m), eT]
    apply Eq.congr_left
    simp only [add_mul, mul_add, sub_mul, one_mul, e, left, right, map_add, map_sub, map_mul, mul_assoc, cm]; abel
  have k (m) : T m = 0 ↔ ρ y * m = m * ρ y := by rw [← (y.isUnit.map ρ).mul_left_eq_zero, eT, sub_eq_zero]
  obtain ⟨z, h⟩ := LinearMap.surjective_of_injective (f := T.restrict (p := N ⊓ LinearMap.range T) (q := N ⊓ LinearMap.range T) fun m h => ⟨TN m h.1, m, rfl⟩)
    ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, _, m, rfl⟩ h
      exact Subtype.ext ((k m).2 (r.ss m (by rw [← eT, ← mul_assoc, (k (T m)).1 (congrArg Subtype.val h)])))))
    ⟨-w, N.neg_mem hw, -m * ρ x⁻¹.1, (key _).1 (by rwa [add_mul, one_mul, right, mul_assoc, i, mul_one, map_neg, ← sub_eq_add_neg])⟩
  exact ⟨z, z.2.1, (key _).2 (congrArg Subtype.val h)⟩

end ArtinAllFields.EF.LocalAtP.Smo
