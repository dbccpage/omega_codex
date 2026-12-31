import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open scoped Classical TensorProduct DirectSum
namespace ArtinAllFields.Ch
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [DifferentialGrading M] [DifferentialGrading N]

namespace KunnethModels

theorem exists_map (h : IsDifferentialGraded R M) (f : ℤ → M →ₗ[R] P) : ∃ F : M →ₗ[R] P, ∀ {n x}, x ∈ DifferentialGrading.X n → F x = f n x := by
  let S (n : ℤ) : Submodule R M := ⟨(DifferentialGrading.X n).toAddSubmonoid, fun r _ => h.smul_mem r⟩
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h.internal
  refine ⟨DirectSum.toModule R ℤ P (fun n => f n ∘ₗ (S n).subtype) ∘ₗ E.symm.toLinearMap, fun {n x} m => ?_⟩
  have : E.symm x = DirectSum.lof R ℤ (fun n => S n) n ⟨x, m⟩ := E.symm_apply_eq.2 (DirectSum.coeLinearMap_of S n ⟨x, m⟩).symm
  simp [this]

theorem ind (h : IsDifferentialGraded R M) {Q : M → Prop} (of : ∀ n : ℕ, ∀ x ∈ DifferentialGrading.X n, Q x) (add : ∀ x y, Q x → Q y → Q (x + y)) (x) : Q x := by
  obtain ⟨z, rfl⟩ := h.internal.2 x
  induction z using DirectSum.induction_on with
  | zero => exact of 0 _ (by simp)
  | add x y a b => rw [map_add]; exact add _ _ a b
  | of n x =>
    rw [DirectSum.coeAddMonoidHom_of]
    obtain n | n := n
    exacts [of n _ x.2, of 0 _ ((h.neg _ (Int.negSucc_lt_zero n)).le.trans bot_le x.2)]

theorem ind₂ (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {Q : M ⊗[R] N → Prop} (of : ∀ i j : ℕ, ∀ x ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, Q (x ⊗ₜ y))
    (add : ∀ x y, Q x → Q y → Q (x + y)) (z) : Q z := by
  induction z with
  | zero => simpa using of 0 0 0 (zero_mem _) 0 (zero_mem _)
  | add x y a b => exact add _ _ a b
  | tmul x y =>
    exact ind hM (Q := fun x => Q (x ⊗ₜ y)) (fun i x a => ind hN (Q := fun y => Q (x ⊗ₜ y)) (fun j => of i j x a)
      (fun _ _ => by rw [TensorProduct.tmul_add]; apply add) y) (fun _ _ => by rw [TensorProduct.add_tmul]; apply add) x

end KunnethModels

instance : DifferentialGrading (M ⊗[R] N) where
  d := Classical.epsilon fun f => ∀ (n : ℕ) (x : M) (y : N), x ∈ DifferentialGrading.X n → f (x ⊗ₜ y) = d x ⊗ₜ y + (-1 : ℤ) ^ n • (x ⊗ₜ[R] d y)
  X n := .closure {z | ∃ i, ∃ x ∈ DifferentialGrading.X (M := M) i, ∃ y ∈ DifferentialGrading.X (M := N) (n - i), x ⊗ₜ y = z}

theorem d_tmul (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {n : ℕ} {x : M} (hx : x ∈ DifferentialGrading.X n) (y : N) :
    d (x ⊗ₜ[R] y) = d x ⊗ₜ y + (-1 : ℤ) ^ n • (x ⊗ₜ[R] d y) := by
  obtain ⟨F, hF⟩ := KunnethModels.exists_map hM fun n => (-1 : ℤ) ^ n.toNat • LinearMap.id
  let a : M →ₗ[R] M := ⟨⟨d, map_add _⟩, hM.d_smul⟩
  let b : N →ₗ[R] N := ⟨⟨d, map_add _⟩, hN.d_smul⟩
  exact Classical.epsilon_spec (p := fun f : M ⊗[R] N →+ M ⊗[R] N => ∀ (n : ℕ) (x : M) (y : N), x ∈ DifferentialGrading.X n →
    f (x ⊗ₜ y) = d x ⊗ₜ y + (-1 : ℤ) ^ n • (x ⊗ₜ[R] d y)) ⟨(a.rTensor N + TensorProduct.map F b).toAddMonoidHom, fun n x y m => by
      change d x ⊗ₜ y + F x ⊗ₜ d y = _
      rw [hF m]
      rfl⟩ n x y hx

theorem KunnethModels.tmul_mem {i j n : ℤ} {x : M} {y : N} (a : x ∈ DifferentialGrading.X i) (b : y ∈ DifferentialGrading.X j) (e : i + j = n) : x ⊗ₜ[R] y ∈ DifferentialGrading.X n :=
  AddSubgroup.subset_closure ⟨i, x, a, y, by simpa [← e], rfl⟩

theorem KunnethModels.X_le (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {n : ℤ} (S : AddSubgroup (M ⊗[R] N))
    (h : ∀ i j : ℕ, i + j = n → ∀ x ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, x ⊗ₜ y ∈ S) : DifferentialGrading.X n ≤ S := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨i, x, a, y, b, rfl⟩
  generalize e : n - i = j at b
  obtain l | l := lt_or_ge i 0
  · simp [show x = 0 from (hM.neg i l).le a]
  obtain k | k := lt_or_ge j 0
  · simp [show y = 0 from (hN.neg j k).le b]
  lift i to ℕ using l
  lift j to ℕ using k
  exact h i j (by omega) x a y b

theorem IsDifferentialGraded.tensor (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) : IsDifferentialGraded R (M ⊗[R] N) := by
  refine ⟨fun r => KunnethModels.ind₂ hM hN (fun i j x a y _ => ?_) (by simp +contextual), fun r n z m => ?_,
    KunnethModels.ind₂ hM hN (fun i j x a y _ => ?_) (by simp +contextual), fun {n z} m => ?_, ⟨?_, KunnethModels.ind₂ hM hN (fun i j x a y b => ?_) ?_⟩,
    fun n l => eq_bot_iff.2 (KunnethModels.X_le hM hN _ fun i j e => by omega)⟩
  · rw [← TensorProduct.tmul_smul, d_tmul hM hN a, d_tmul hM hN a, hN.d_smul, smul_add, smul_comm r]
    simp
  · exact KunnethModels.X_le hM hN ((DifferentialGrading.X n).comap (DistribSMul.toAddMonoidHom _ r)) (fun i j e x a y b => KunnethModels.tmul_mem (hM.smul_mem r a) b e) m
  · rw [d_tmul hM hN a, map_add, map_zsmul, d_tmul hM hN a, hN.dd]
    cases i with
    | zero => simp [show d x = 0 from (hM.neg _ (by simp)).le (hM.d_mem a)]
    | succ i => rw [d_tmul hM hN (n := i) (by simpa using hM.d_mem a)]; simp [hM.dd, pow_succ]
  · refine KunnethModels.X_le hM hN ((DifferentialGrading.X (n - 1)).comap d) (fun i j e x a y b => ?_) m
    rw [AddSubgroup.mem_comap, d_tmul hM hN a]
    exact add_mem (KunnethModels.tmul_mem (hM.d_mem a) b (by omega)) (zsmul_mem (KunnethModels.tmul_mem a (hN.d_mem b) (by omega)) _)
  · refine fun x y e => DFinsupp.ext fun n => Subtype.ext ?_
    choose G hG using fun i : ℤ => KunnethModels.exists_map hN fun j => (if i + j = n then 1 else 0 : R) • LinearMap.id
    obtain ⟨F, hF⟩ := KunnethModels.exists_map hM fun i => (TensorProduct.mk R M N).compl₂ (G i)
    have k (z : DirectSum ℤ fun n => DifferentialGrading.X (M := M ⊗[R] N) n) :
        TensorProduct.lift F (DirectSum.coeAddMonoidHom (DifferentialGrading.X (M := M ⊗[R] N)) z) = z n := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add x y a b => simp [a, b]
      | of k z =>
        have : TensorProduct.lift F z = (if k = n then 1 else 0 : R) • z.1 :=
          KunnethModels.X_le hM hN ((TensorProduct.lift F).toAddMonoidHom.eqLocus (DistribSMul.toAddMonoidHom _ (if k = n then 1 else 0 : R)))
            (fun i j e x a y b => by
              change F x y = (if k = n then 1 else 0 : R) • x ⊗ₜ y
              rw [hF a, LinearMap.compl₂_apply, hG _ b, e, LinearMap.smul_apply, map_smul]
              rfl) z.2
        rw [DirectSum.coeAddMonoidHom_of, this, DirectSum.coe_of_apply]
        split_ifs <;> simp
    exact (k x).symm.trans (e ▸ k y)
  · exact ⟨_, DirectSum.coeAddMonoidHom_of (DifferentialGrading.X (M := M ⊗[R] N)) (i + j) ⟨_, KunnethModels.tmul_mem a b rfl⟩⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩

end ArtinAllFields.Ch
