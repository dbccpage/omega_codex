import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open Matrix

namespace PolarisedDeformation.kf
section
variable {R : Type} [CommRing R] {m N : ℕ}

theorem det_mul_rect (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    (A * B).det = ∑ J : Fin m → Fin N, (∏ i, A i (J i)) * (B.submatrix J id).det := by
  have h : A * B = Matrix.of fun i => ∑ j, A i j • B j := by
    ext i k; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h, Matrix.det]
  have := (detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_sum (fun i j => A i j • B j)
  simp only [AlternatingMap.coe_multilinearMap] at this
  erw [this]
  refine Finset.sum_congr rfl fun J _ => ?_
  erw [(detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_smul_univ]
  rfl

theorem binet (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    ∑ J : Fin m → Fin N, (A.submatrix id J).det * (B.submatrix J id).det =
      (m.factorial : R) * (A * B).det := by
  simp only [Matrix.det_apply, Finset.sum_mul, Matrix.submatrix_apply, id]
  rw [Finset.sum_comm]
  have : ∀ s : Equiv.Perm (Fin m), ∑ J : Fin m → Fin N, (Equiv.Perm.sign s • ∏ i, A (s i) (J i)) *
      ∑ t : Equiv.Perm (Fin m), Equiv.Perm.sign t • ∏ i, B (J (t i)) i = (A * B).det := fun s => by
    have e := det_mul_rect (A.submatrix s id) B
    rw [show A.submatrix s id * B = (A * B).submatrix s id by ext; simp [Matrix.mul_apply],
      Matrix.det_permute] at e
    simp only [Matrix.det_apply, Matrix.submatrix_apply, id] at e
    simp only [smul_mul_assoc, ← Finset.smul_sum, ← e]
    rw [Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, one_mul, Matrix.det_apply]
  rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Matrix.det_apply]
end

section
variable {k X : Type} [Field k] [Infinite k] [AddCommGroup X] [Module k X] {ι : Type} [Finite ι]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

theorem avoid : ∀ (m : ℕ) (Φ : ∀ i, (Fin m → X) → V i),
    (∀ i c j, IsLinearMap k fun x => Φ i (Function.update c j x)) → (∀ i, ∃ c, Φ i c ≠ 0) →
    ∃ c, ∀ i, Φ i c ≠ 0
  | 0, Φ, _, h => ⟨Fin.elim0, fun i => by
      obtain ⟨c, hc⟩ := h i
      rwa [Subsingleton.elim c Fin.elim0] at hc⟩
  | m + 1, Φ, hl, h => by
    let p : ι → Submodule k X := fun i =>
      { carrier := {x | ∀ r, Φ i (Fin.cons x r) = 0}
        zero_mem' := fun r => by
          have := (hl i (Fin.cons 0 r) 0).map_zero
          rwa [Fin.update_cons_zero] at this
        add_mem' := fun {x y} hx hy r => by
          have := (hl i (Fin.cons 0 r) 0).map_add x y
          simp only [Fin.update_cons_zero] at this
          rw [this, hx r, hy r, add_zero]
        smul_mem' := fun c x hx r => by
          have := (hl i (Fin.cons 0 r) 0).map_smul c x
          simp only [Fin.update_cons_zero] at this
          show Φ i (Fin.cons (c • x) r) = 0
          rw [this, hx r, smul_zero] }
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p fun i e => by
      obtain ⟨c, hc⟩ := h i
      have : c 0 ∈ p i := e ▸ Submodule.mem_top
      exact hc (by simpa [Fin.cons_self_tail] using this (Fin.tail c))
    obtain ⟨r, hr⟩ := avoid m (fun i r => Φ i (Fin.cons x r)) (fun i c j => by
      simpa only [Fin.cons_update] using hl i (Fin.cons x c) j.succ) fun i => by
        by_contra! e; exact hx i e
    exact ⟨Fin.cons x r, hr⟩
end
end PolarisedDeformation.kf
end
section

open scoped Matrix
open Matrix PadicHodge PadicHodge.W

namespace PolarisedDeformation.kf
noncomputable section
section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {m N : ℕ}

def matrixOfRows (R : Type) [CommRing R] [Algebra k R] (C : Fin m → Fin N → k) : Matrix (Fin m) (Fin N) R :=
  Matrix.of fun i a => algebraMap k R (C i a)

theorem matrixOfRows_update (C : Fin m → Fin N → k) (j : Fin m) (x : Fin N → k) :
    matrixOfRows R (Function.update C j x) = updateRow (matrixOfRows R C) j fun a => algebraMap k R (x a) := by
  ext i a; by_cases h : i = j
  · subst h; simp [matrixOfRows]
  · simp [matrixOfRows, h]

theorem lin_row (C : Fin m → Fin N → k) (j : Fin m) (M : Matrix (Fin N) (Fin m) R) :
    IsLinearMap k fun x : Fin N → k => (matrixOfRows R (Function.update C j x) * M).det := by
  simp only [matrixOfRows_update, updateRow_mul]
  refine ⟨fun x y => ?_, fun c x => ?_⟩
  · rw [← det_updateRow_add]; congr 2; ext b; simp [vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  · rw [Algebra.smul_def (c : k) (_ : R), ← det_updateRow_smul]; congr 2; ext b
    simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
theorem exists_unit [CharZero k] (Z : Matrix (Fin m) (Fin N) R) (Y : Matrix (Fin N) (Fin m) R)
    (hZY : Z * Y = 1) (hi : ∀ a b, IsIntegral k ((Y * Z) a b)) :
    ∃ C : Fin m → Fin N → k, IsUnit (Z * (matrixOfRows R C)ᵀ).det := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  set E := Y * Z
  let F := Algebra.adjoin k (Set.range fun z : Fin N × Fin N => E z.1 z.2)
  have : Module.Finite k F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (by rintro _ ⟨z, rfl⟩; exact hi _ _)
  have : IsArtinianRing F := IsArtinianRing.of_finite k F
  let E' : Matrix (Fin N) (Fin N) F := fun a b => ⟨E a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩
  let Ψ : (Fin m → Fin N → k) → (Fin m → Fin N → k) → F := fun C D =>
    (matrixOfRows F D * (E' * (matrixOfRows F C)ᵀ)).det
  have hΨ : ∀ C D, Ψ C D = (matrixOfRows F C * (matrixOfRows F D * E')ᵀ).det := fun C D => by
    rw [← det_transpose]; simp [Ψ, transpose_mul, Matrix.mul_assoc]
  have rv : ∀ C : Fin m → Fin N → k, (matrixOfRows F C).map F.val = matrixOfRows R C := fun C => by ext; rfl
  have val : ∀ C D, (Ψ C D : R) = (matrixOfRows R D * Y).det * (Z * (matrixOfRows R C)ᵀ).det := fun C D => by
    change F.val (Ψ C D) = _
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, transpose_map, rv, rv,
      show E'.map F.val = Y * Z from rfl, ← det_mul]
    congr 1; simp [Matrix.mul_assoc]
  let sJ : (Fin m → Fin N) → Fin m → Fin N → k := fun J i => Pi.single (J i) 1
  have s1 : ∀ J, matrixOfRows R (sJ J) * Y = Y.submatrix J id := fun J => by
    ext i b; simp [matrixOfRows, sJ, Matrix.mul_apply, Pi.single_apply, apply_ite (algebraMap k R)]
  have s2 : ∀ J, Z * (matrixOfRows R (sJ J))ᵀ = Z.submatrix id J := fun J => by
    ext i b; simp [matrixOfRows, sJ, Matrix.mul_apply, Pi.single_apply, apply_ite (algebraMap k R)]
  have fac : IsUnit (m.factorial : F) := by
    rw [← map_natCast (algebraMap k F)]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))).map _
  have sum : ∑ J, Ψ (sJ J) (sJ J) = (m.factorial : F) := by
    apply Subtype.ext
    refine (map_sum F.val (fun J => Ψ (sJ J) (sJ J)) Finset.univ).trans ?_
    simp only [Subalgebra.coe_val, val, s1, s2]
    rw [show ((m.factorial : F) : R) = m.factorial from map_natCast F.val _]
    rw [← mul_one (m.factorial : R), ← (det_one : (1 : Matrix (Fin m) (Fin m) R).det = 1), ← hZY, ← binet]
    exact Finset.sum_congr rfl fun J _ => mul_comm _ _
  have nz : ∀ 𝔪 : MaximalSpectrum F, ∃ J, Ψ (sJ J) (sJ J) ∉ 𝔪.asIdeal := fun 𝔪 => by
    by_contra! h
    exact 𝔪.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ (sum ▸ Ideal.sum_mem _ fun J _ => h J) fac)
  have q0 : ∀ (𝔪 : MaximalSpectrum F) x, Ideal.Quotient.mkₐ k 𝔪.asIdeal x = 0 ↔ x ∈ 𝔪.asIdeal :=
    fun 𝔪 x => by rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨C0, hC0⟩ := avoid (k := k) (X := Fin N → k) (ι := MaximalSpectrum F)
    (V := fun 𝔪 => (Fin m → Fin N → k) → F ⧸ 𝔪.asIdeal) m
    (fun 𝔪 C D => Ideal.Quotient.mkₐ k 𝔪.asIdeal (Ψ C D)) (fun 𝔪 C j => ⟨fun x y => funext fun D => by
      have := (lin_row (R := F) C j ((matrixOfRows F D * E')ᵀ)).map_add x y
      try simp only at this
      simp only [hΨ, this, map_add, Pi.add_apply], fun c x => funext fun D => by
      have := (lin_row (R := F) C j ((matrixOfRows F D * E')ᵀ)).map_smul c x
      try simp only at this
      simp only [hΨ, this, map_smul, Pi.smul_apply]⟩) fun 𝔪 => by
    obtain ⟨J, hJ⟩ := nz 𝔪
    exact ⟨sJ J, fun e => hJ ((q0 𝔪 _).1 (congrFun e (sJ J)))⟩
  obtain ⟨D0, hD0⟩ := avoid (k := k) (X := Fin N → k) (ι := MaximalSpectrum F)
    (V := fun 𝔪 => F ⧸ 𝔪.asIdeal) m (fun 𝔪 D => Ideal.Quotient.mkₐ k 𝔪.asIdeal (Ψ C0 D))
    (fun 𝔪 D j => ⟨fun x y => by
      have := (lin_row (R := F) D j (E' * (matrixOfRows F C0)ᵀ)).map_add x y
      try simp only at this
      simp only [Ψ, this, map_add], fun c x => by
      have := (lin_row (R := F) D j (E' * (matrixOfRows F C0)ᵀ)).map_smul c x
      try simp only at this
      simp only [Ψ, this, map_smul]⟩) fun 𝔪 => Function.ne_iff.1 (hC0 𝔪)
  have hu : IsUnit (Ψ C0 D0) := by
    by_contra hu
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {Ψ C0 D0})
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact hu)
    exact hD0 ⟨M, hM⟩ ((q0 ⟨M, hM⟩ _).2 (hle (Ideal.mem_span_singleton_self _)))
  have h2 : IsUnit (Ψ C0 D0 : R) := hu.map F.val
  rw [val] at h2
  exact ⟨C0, isUnit_of_mul_isUnit_right h2⟩
end

theorem admissible_of_invariant_matrices {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra (Qp p) T]
    {σ : Γ p → T →ₐ[Qp p] T} {H : Subgroup (Γ p)} {m N : ℕ} {ρ : LRep p m}
    (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x) (Z : Matrix (Fin m) (Fin N) T)
    (Y : Matrix (Fin N) (Fin m) T) (hZY : Z * Y = 1)
    (hZ : ∀ g ∈ H, (ρ g).val.map (algebraMap (Qp p) T) * Z.map (σ g) = Z)
    (hY : ∀ g ∈ H, Y.map (σ g) = Y * (ρ g).val.map (algebraMap (Qp p) T)) : IsAdmissibleOver σ H ρ := by
  obtain ⟨C, hC⟩ := exists_unit (k := Qp p) Z Y hZY fun a b => hi _ fun g hg => by
    have : (Y * Z).map (σ g) = Y * Z := by rw [Matrix.map_mul, hY g hg, Matrix.mul_assoc, hZ g hg]
    exact congrFun (congrFun this a) b
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).2 hC).unit, fun g hg => ?_⟩
  simp only [IsUnit.unit_spec, acT, Matrix.map_mul]
  rw [show ((matrixOfRows T C)ᵀ).map (σ g) = (matrixOfRows T C)ᵀ by ext; simp [matrixOfRows], ← Matrix.mul_assoc, hZ g hg]
end
end PolarisedDeformation.kf
end
section

open scoped Matrix Kronecker
open Matrix PadicHodge PadicHodge.W

namespace PolarisedDeformation.kf
noncomputable section
section
variable {T : Type} [CommRing T] {n n' : ℕ}

def rowSelectRight (T : Type) [CommRing T] (n : ℕ) (z : Fin n') : Matrix (Fin n) (Fin (n * n')) T :=
  Matrix.of fun i c => if c = finProdFinEquiv (i, z) then 1 else 0

theorem kronecker_finProdFinEquiv_apply (X : Matrix (Fin n) (Fin n) T) (Y : Matrix (Fin n') (Fin n') T) (i j a b) :
    kr X Y (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = X i j * Y a b := by
  simp [kr, Matrix.reindex_apply]

theorem mul_rowSelectRight (z : Fin n') (R : Matrix (Fin n) (Fin n) T) :
    R * rowSelectRight T n z = rowSelectRight T n z * kr R (1 : Matrix (Fin n') (Fin n') T) := by
  refine Matrix.ext fun i c => ?_
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.mul_apply, rowSelectRight, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, kronecker_finProdFinEquiv_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.one_apply]
  by_cases h : z = b
  · subst h; simp [kronecker_finProdFinEquiv_apply]
  · simp [h, Ne.symm h, kronecker_finProdFinEquiv_apply]

theorem kronecker_mul_rowSelectRight_transpose (z : Fin n') (R : Matrix (Fin n) (Fin n) T) :
    kr R (1 : Matrix (Fin n') (Fin n') T) * (rowSelectRight T n z)ᵀ = (rowSelectRight T n z)ᵀ * R := by
  refine Matrix.ext fun c i => ?_
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.mul_apply, rowSelectRight, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, kronecker_finProdFinEquiv_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply]
  by_cases h : z = b
  · subst h; simp [kronecker_finProdFinEquiv_apply]
  · simp [h, Ne.symm h, kronecker_finProdFinEquiv_apply]

theorem rowSelectRight_mul_transpose (z : Fin n') : rowSelectRight T n z * (rowSelectRight T n z)ᵀ = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, rowSelectRight, Matrix.one_apply, eq_comm]

theorem rowSelectRight_map {T' : Type} [CommRing T'] {F : Type} [FunLike F T T'] [RingHomClass F T T'] (f : F)
    (z : Fin n') : (rowSelectRight T n z).map f = rowSelectRight T' n z := by
  refine Matrix.ext fun i c => ?_; simp only [rowSelectRight, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
end

theorem admissible_left_of_kronecker {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra (Qp p) T]
    {σ : Γ p → T →ₐ[Qp p] T} {H : Subgroup (Γ p)} {n n' : ℕ} {ρ : LRep p n} {ρ' : LRep p n'}
    {τ : LRep p (n * n')} (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x) (z : Fin n')
    (e : ∀ g ∈ H, (τ g).val = kr (ρ g).val (ρ' g).val) (hτ : IsAdmissibleOver σ H τ) (h' : IsAdmissibleOver σ H ρ') :
    IsAdmissibleOver σ H ρ := by
  obtain ⟨P, hP⟩ := hτ
  obtain ⟨Q, hQ⟩ := h'
  let o : Matrix (Fin n) (Fin n) T := 1
  let o' : Matrix (Fin n') (Fin n') T := 1
  let A := kr o Q⁻¹.val * P.val
  let B := P⁻¹.val * kr o Q.val
  have hAB : A * B = 1 := by
    simp only [A, B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.val, Units.mul_inv, Matrix.one_mul, finKronecker_mul₃, Units.inv_mul, Matrix.mul_one, finKronecker_one₃]
  have hA : ∀ g ∈ H, kr ((ρ g).val.map (algebraMap (Qp p) T)) o' * A.map (σ g) = A := fun g hg => by
    have h1 := hP g hg
    have h2 := hQ g hg
    simp only [acT, e g hg, finKronecker_map] at h1 h2
    have h3 : Q⁻¹.val.map (σ g) = Q⁻¹.val * (ρ' g).val.map (algebraMap (Qp p) T) := by
      have := map_inv_mul (σ g) Q
      calc Q⁻¹.val.map (σ g) = Q⁻¹.val * ((ρ' g).val.map (algebraMap (Qp p) T) * Q.val.map (σ g)) *
            Q⁻¹.val.map (σ g) := by rw [h2, Units.inv_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, this, Matrix.mul_one]
    simp only [A, Matrix.map_mul, finKronecker_map, h3, o, Matrix.map_one (σ g) (map_zero _) (map_one _)]
    rw [← Matrix.mul_assoc, finKronecker_mul₃, Matrix.mul_one, Matrix.one_mul,
      show (ρ g).val.map (algebraMap (Qp p) T) = 1 * (ρ g).val.map (algebraMap (Qp p) T) by rw [Matrix.one_mul],
      ← finKronecker_mul₃, Matrix.mul_assoc, h1]
  have hB : ∀ g ∈ H, B.map (σ g) = B * kr ((ρ g).val.map (algebraMap (Qp p) T)) o' := fun g hg => by
    have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
    have hAB' : A.map (σ g) * B.map (σ g) = 1 := by
      rw [← Matrix.map_mul, hAB, Matrix.map_one (σ g) (map_zero _) (map_one _)]
    calc B.map (σ g) = B * (kr ((ρ g).val.map (algebraMap (Qp p) T)) o' * A.map (σ g)) * B.map (σ g) := by
          rw [hA g hg, hBA, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc B, Matrix.mul_assoc (B * _), hAB', Matrix.mul_one]
  refine admissible_of_invariant_matrices hi (rowSelectRight T n z * A) (B * (rowSelectRight T n z)ᵀ) ?_ (fun g hg => ?_) fun g hg => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, rowSelectRight_mul_transpose]
  · rw [Matrix.map_mul, rowSelectRight_map, ← Matrix.mul_assoc, mul_rowSelectRight, Matrix.mul_assoc, hA g hg]
  · rw [Matrix.map_mul, transpose_map, rowSelectRight_map, hB g hg, Matrix.mul_assoc B, kronecker_mul_rowSelectRight_transpose]
    simp only [B, Matrix.mul_assoc]
end
section
variable {T : Type} [CommRing T] {n n' : ℕ}
def rowSelectLeft (T : Type) [CommRing T] (n : ℕ) (z : Fin n') : Matrix (Fin n) (Fin (n' * n)) T :=
  Matrix.of fun i c => if c = finProdFinEquiv (z, i) then 1 else 0

theorem mul_rowSelectLeft (z : Fin n') (R : Matrix (Fin n) (Fin n) T) :
    R * rowSelectLeft T n z = rowSelectLeft T n z * kr (1 : Matrix (Fin n') (Fin n') T) R := by
  refine Matrix.ext fun i c => ?_
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.mul_apply, rowSelectLeft, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.one_apply]
  by_cases h : z = b
  · subst h; simp [kronecker_finProdFinEquiv_apply]
  · simp [h, Ne.symm h, kronecker_finProdFinEquiv_apply]

theorem kronecker_mul_rowSelectLeft_transpose (z : Fin n') (R : Matrix (Fin n) (Fin n) T) :
    kr (1 : Matrix (Fin n') (Fin n') T) R * (rowSelectLeft T n z)ᵀ = (rowSelectLeft T n z)ᵀ * R := by
  refine Matrix.ext fun c i => ?_
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.mul_apply, rowSelectLeft, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply]
  by_cases h : z = b
  · subst h; simp [kronecker_finProdFinEquiv_apply]
  · simp [h, Ne.symm h, kronecker_finProdFinEquiv_apply]

theorem rowSelectLeft_mul_transpose (z : Fin n') : rowSelectLeft T n z * (rowSelectLeft T n z)ᵀ = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, rowSelectLeft, Matrix.one_apply, eq_comm]

theorem rowSelectLeft_map {T' : Type} [CommRing T'] {F : Type} [FunLike F T T'] [RingHomClass F T T'] (f : F)
    (z : Fin n') : (rowSelectLeft T n z).map f = rowSelectLeft T' n z := by
  refine Matrix.ext fun i c => ?_; simp only [rowSelectLeft, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
end

theorem admissible_right_of_kronecker {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra (Qp p) T]
    {σ : Γ p → T →ₐ[Qp p] T} {H : Subgroup (Γ p)} {n n' : ℕ} {ρ : LRep p n} {ρ' : LRep p n'}
    {τ : LRep p (n' * n)} (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x) (z : Fin n')
    (e : ∀ g ∈ H, (τ g).val = kr (ρ' g).val (ρ g).val) (hτ : IsAdmissibleOver σ H τ) (h' : IsAdmissibleOver σ H ρ') :
    IsAdmissibleOver σ H ρ := by
  obtain ⟨P, hP⟩ := hτ
  obtain ⟨Q, hQ⟩ := h'
  let o : Matrix (Fin n) (Fin n) T := 1
  let o' : Matrix (Fin n') (Fin n') T := 1
  let A := kr Q⁻¹.val o * P.val
  let B := P⁻¹.val * kr Q.val o
  have hAB : A * B = 1 := by
    simp only [A, B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.val, Units.mul_inv, Matrix.one_mul, finKronecker_mul₃, Units.inv_mul, Matrix.mul_one, finKronecker_one₃]
  have hA : ∀ g ∈ H, kr o' ((ρ g).val.map (algebraMap (Qp p) T)) * A.map (σ g) = A := fun g hg => by
    have h1 := hP g hg
    have h2 := hQ g hg
    simp only [acT, e g hg, finKronecker_map] at h1 h2
    have h3 : Q⁻¹.val.map (σ g) = Q⁻¹.val * (ρ' g).val.map (algebraMap (Qp p) T) := by
      have := map_inv_mul (σ g) Q
      calc Q⁻¹.val.map (σ g) = Q⁻¹.val * ((ρ' g).val.map (algebraMap (Qp p) T) * Q.val.map (σ g)) *
            Q⁻¹.val.map (σ g) := by rw [h2, Units.inv_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, this, Matrix.mul_one]
    have h4 : kr o' ((ρ g).val.map (algebraMap (Qp p) T)) *
        kr (Q⁻¹.val * (ρ' g).val.map (algebraMap (Qp p) T)) o =
        kr Q⁻¹.val o * kr ((ρ' g).val.map (algebraMap (Qp p) T)) ((ρ g).val.map (algebraMap (Qp p) T)) := by
      rw [finKronecker_mul₃, finKronecker_mul₃]; simp [o, o']
    simp only [A, Matrix.map_mul, finKronecker_map, h3, o, Matrix.map_one (σ g) (map_zero _) (map_one _)]
    rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, h1]
  have hB : ∀ g ∈ H, B.map (σ g) = B * kr o' ((ρ g).val.map (algebraMap (Qp p) T)) := fun g hg => by
    have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
    have hAB' : A.map (σ g) * B.map (σ g) = 1 := by
      rw [← Matrix.map_mul, hAB, Matrix.map_one (σ g) (map_zero _) (map_one _)]
    calc B.map (σ g) = B * (kr o' ((ρ g).val.map (algebraMap (Qp p) T)) * A.map (σ g)) * B.map (σ g) := by
          rw [hA g hg, hBA, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc B, Matrix.mul_assoc (B * _), hAB', Matrix.mul_one]
  refine admissible_of_invariant_matrices hi (rowSelectLeft T n z * A) (B * (rowSelectLeft T n z)ᵀ) ?_ (fun g hg => ?_) fun g hg => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, rowSelectLeft_mul_transpose]
  · rw [Matrix.map_mul, rowSelectLeft_map, ← Matrix.mul_assoc, mul_rowSelectLeft, Matrix.mul_assoc, hA g hg]
  · rw [Matrix.map_mul, transpose_map, rowSelectLeft_map, hB g hg, Matrix.mul_assoc B, kronecker_mul_rowSelectLeft_transpose]
    simp only [B, Matrix.mul_assoc]
end PolarisedDeformation.kf
end
