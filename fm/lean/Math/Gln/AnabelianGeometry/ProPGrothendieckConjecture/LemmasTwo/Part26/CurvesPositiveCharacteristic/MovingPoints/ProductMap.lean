import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct Matrix
section
variable {k A Q : Type} [Field k] [CommRing A] [Algebra k A] [Field Q] [Algebra k Q]
def f1_mu (η : A →ₐ[k] Q) : A ⊗[k] Q →ₐ[k] Q := Algebra.TensorProduct.lift η (AlgHom.id k Q) fun _ _ => Commute.all _ _
theorem f1_mu_tmul (η : A →ₐ[k] Q) (a : A) (q : Q) : f1_mu η (a ⊗ₜ q) = η a * q := by simp [f1_mu]
theorem exists_specialization_tensor_ne_zero (δ : A ⊗[k] Q) (ι : A →ₐ[k] Q) (h : f1_mu ι δ ≠ 0) : ∃ f : A, f ≠ 0 ∧ ∀ χ : A →ₐ[k] k, χ f ≠ 0 → f1_mu ((Algebra.ofId k Q).comp χ) δ ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k Q
  let B := Algebra.TensorProduct.basis A b
  have ex : ∀ η : A →ₐ[k] Q, f1_mu η δ = (B.repr δ).sum fun j a => η a * b j := fun η => by
    conv_lhs => rw [← B.linearCombination_repr δ, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', f1_mu_tmul, smul_eq_mul, mul_one]
  have n : B.repr δ ≠ 0 := fun e => h (by rw [ex, e, Finsupp.sum_zero_index])
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.1 n
  refine ⟨B.repr δ j, hj, fun χ c e => c ?_⟩
  rw [ex] at e
  have t : Finsupp.linearCombination k b ((B.repr δ).mapRange χ (map_zero χ)) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simpa [Algebra.smul_def, Algebra.ofId_apply] using e
  simpa using DFunLike.congr_fun (linearIndependent_iff.1 b.linearIndependent _ t) j
theorem exists_leftInverse_of_mulVec_injective {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (M : Matrix J (Fin m) Q) (h : ∀ w, M *ᵥ w = 0 → w = 0) : ∃ L : Matrix (Fin m) J Q, L * M = 1 := by
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
theorem eq_zero_of_leftInverse_mulVec_eq_zero {J : Type} [Fintype J] {m : ℕ} {M : Matrix J (Fin m) Q} {L : Matrix (Fin m) J Q} (h : L * M = 1) (w : Fin m → Q) (e : M *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← h, ← mulVec_mulVec, e, mulVec_zero]
theorem f1_core {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (N : Matrix J (Fin m) (A ⊗[k] Q)) (ι : A →ₐ[k] Q) (h : ∀ w, (N.map (f1_mu ι)) *ᵥ w = 0 → w = 0) :
    ∃ f : A, f ≠ 0 ∧ ∀ χ : A →ₐ[k] k, χ f ≠ 0 → ∀ w, (N.map (f1_mu ((Algebra.ofId k Q).comp χ))) *ᵥ w = 0 → w = 0 := by
  obtain ⟨L, hL⟩ := exists_leftInverse_of_mulVec_injective _ h
  have key : ∀ η : A →ₐ[k] Q, f1_mu η ((L.map (Algebra.TensorProduct.includeRight : Q →ₐ[k] A ⊗[k] Q)) * N).det = (L * N.map (f1_mu η)).det := fun η => by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map]
    congr 2
    ext
    simp [f1_mu]
  obtain ⟨f, f0, hf⟩ := exists_specialization_tensor_ne_zero _ ι (by rw [key, hL, det_one]; exact one_ne_zero)
  refine ⟨f, f0, fun χ c w e => ?_⟩
  have := hf χ c
  rw [key] at this
  exact Matrix.eq_zero_of_mulVec_eq_zero this (by rw [← Matrix.mulVec_mulVec, e, mulVec_zero])
theorem f1_tr {B : Type} [CommRing B] [IsDomain B] (j : B →+* Q) (hj : Function.Injective j) {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (M : Matrix J (Fin m) B) (h : ∀ v, M *ᵥ v = 0 → v = 0)
    (w : Fin m → Q) (e : (M.map j) *ᵥ w = 0) : w = 0 := by
  have hK : ∀ w : Fin m → FractionRing B, (M.map (algebraMap B (FractionRing B))) *ᵥ w = 0 → w = 0 := fun w e => by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) w
    choose v hv using hb
    have z : v = 0 := h v (funext fun r => IsFractionRing.injective B (FractionRing B) (by
      have := congrArg ((b : B) • ·) (congrFun e r)
      simpa [mulVec, dotProduct, hv, Finset.smul_sum, mul_smul_comm] using this))
    funext a
    have := hv a
    rw [z, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by simp)
  obtain ⟨L, hL⟩ := exists_leftInverse_of_mulVec_injective _ hK
  refine eq_zero_of_leftInverse_mulVec_eq_zero (L := L.map (IsFractionRing.lift hj)) ?_ w e
  have := congrArg (·.map (IsFractionRing.lift hj)) hL
  simp only [Matrix.map_mul, Matrix.map_map] at this
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
  rw [← this]
  congr 2
  ext
  simp
end
section
variable {k F Q Z R : Type} [Field k] [Field F] [Algebra k F] [Field Q] [Algebra k Q] [Infinite Z] [Fintype R] [DecidableEq R] (O : Z → Subalgebra k F) (χ : ∀ z, O z →ₐ[k] k)
  (fin : ∀ f : F, f ≠ 0 → {z | ¬ ∃ h : f ∈ O z, χ z ⟨f, h⟩ ≠ 0}.Finite) {S : Set Z} (hS : S.Finite) {g m : ℕ}
include fin hS
theorem f1_step (ρ : Fin g → R → Fin m → Q) (j : Fin g) (φ : R → Fin m → F) (ι : F →ₐ[k] Q) (hj : ρ j = fun r a => ι (φ r a)) (h : ∀ w : Fin m → Q, (∀ i r, ∑ a, ρ i r a * w a = 0) → w = 0) :
    ∃ z, z ∉ S ∧ ∃ hm : ∀ r a, φ r a ∈ O z, ∀ w : Fin m → Q, (∀ i r, ∑ a, Function.update ρ j (fun r a => algebraMap k Q (χ z ⟨_, hm r a⟩)) i r a * w a = 0) → w = 0 := by
  let A := Algebra.adjoin k (Set.range fun x : R × Fin m => φ x.1 x.2)
  have mem : ∀ r a, φ r a ∈ A := fun r a => Algebra.subset_adjoin ⟨(r, a), rfl⟩
  let N : Matrix (Fin g × R) (Fin m) (A ⊗[k] Q) := fun x a => Function.update (fun i r a => (1 : A) ⊗ₜ[k] ρ i r a) j (fun r a => (⟨φ r a, mem r a⟩ : A) ⊗ₜ[k] (1 : Q)) x.1 x.2 a
  have hN : ∀ η : A →ₐ[k] Q, N.map (f1_mu η) = fun x a => Function.update ρ j (fun r a => η ⟨φ r a, mem r a⟩) x.1 x.2 a := fun η => by
    ext ⟨i, r⟩ a
    change f1_mu η (Function.update (fun i r a => (1 : A) ⊗ₜ[k] ρ i r a) j (fun r a => (⟨φ r a, mem r a⟩ : A) ⊗ₜ[k] (1 : Q)) i r a) = Function.update ρ j (fun r a => η ⟨φ r a, mem r a⟩) i r a
    by_cases e : i = j
    · subst e; simp only [Function.update_self, f1_mu_tmul, mul_one]
    · simp only [Function.update_of_ne e, f1_mu_tmul, map_one, one_mul]
  obtain ⟨f, f0, hf⟩ := f1_core N (ι.comp A.val) fun w e => h w fun i r => by
    rw [hN] at e
    have := congrFun e (i, r)
    have u : Function.update ρ j (fun r a => (ι.comp A.val) ⟨φ r a, mem r a⟩) = ρ := by
      change Function.update ρ j (fun r a => ι (φ r a)) = ρ
      rw [← hj, Function.update_eq_self]
    rw [u] at this
    exact this
  have fp : ∀ x : R × Fin m, {z | φ x.1 x.2 ∉ O z}.Finite := fun x => by
    by_cases e : φ x.1 x.2 = 0
    · simp [e, zero_mem]
    · exact (fin _ e).subset fun z n ⟨c, _⟩ => n c
  obtain ⟨z, n⟩ := ((hS.union (fin f.1 fun e => f0 (Subtype.ext e))).union (Set.finite_iUnion fp)).infinite_compl.nonempty
  have n2 : ∃ h : f.1 ∈ O z, χ z ⟨f.1, h⟩ ≠ 0 := by_contra fun c => n (.inl (.inr c))
  have n3 : ∀ x : R × Fin m, φ x.1 x.2 ∈ O z := fun x => by_contra fun c => n (.inr (Set.mem_iUnion.2 ⟨x, c⟩))
  have le : A ≤ O z := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact n3 x)
  refine ⟨z, fun c => n (.inl (.inl c)), fun r a => n3 (r, a), fun w e => hf ((χ z).comp (Subalgebra.inclusion le)) n2.choose_spec w ?_⟩
  rw [hN]
  exact funext fun x => e x.1 x.2
theorem f1_pts (φ : Fin g → R → Fin m → F) (ι : Fin g → F →ₐ[k] Q) (h : ∀ w : Fin m → Q, (∀ i r, ∑ a, ι i (φ i r a) * w a = 0) → w = 0) :
    ∃ z : Fin g → Z, (∀ i, z i ∉ S) ∧ ∃ hm : ∀ i r a, φ i r a ∈ O (z i), ∀ c : Fin m → k, (∀ i r, ∑ a, χ (z i) ⟨_, hm i r a⟩ * c a = 0) → c = 0 := by
  have cl : ∀ s : Finset (Fin g), ∃ ρ : Fin g → R → Fin m → Q, (∀ w : Fin m → Q, (∀ i r, ∑ a, ρ i r a * w a = 0) → w = 0) ∧
      (∀ i ∈ s, ∃ z, z ∉ S ∧ ∃ hm : ∀ r a, φ i r a ∈ O z, ρ i = fun r a => algebraMap k Q (χ z ⟨_, hm r a⟩)) ∧ ∀ i ∉ s, ρ i = fun r a => ι i (φ i r a) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i r a => ι i (φ i r a), h, by simp, fun _ _ => rfl⟩
    | insert j s nj ih =>
      obtain ⟨ρ, h1, h2, h3⟩ := ih
      obtain ⟨z, zS, hm, hz⟩ := f1_step O χ fin hS ρ j (φ j) (ι j) (h3 j nj) h1
      refine ⟨_, hz, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases e : i = j
        · subst e; exact ⟨z, zS, hm, Function.update_self ..⟩
        · rw [Function.update_of_ne e]; exact h2 i ((Finset.mem_insert.1 hi).resolve_left e)
      · rw [Finset.mem_insert, not_or] at hi
        rw [Function.update_of_ne hi.1]; exact h3 i hi.2
  obtain ⟨ρ, h1, h2, -⟩ := cl Finset.univ
  choose z zS hm hρ using fun i => h2 i (Finset.mem_univ i)
  refine ⟨z, zS, hm, fun c e => ?_⟩
  have := h1 (fun a => algebraMap k Q (c a)) fun i r => by
    rw [hρ]
    simpa using congrArg (algebraMap k Q) (e i r)
  exact funext fun a => (algebraMap k Q).injective (by simpa using congrFun this a)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
