import Mathlib
section
open Matrix Polynomial
noncomputable section
namespace DworkFamily.C.BrauerNesbittIrreducible₂
variable {K : Type} [Field K] {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing

lemma trace_aeval_mul_X (M : Matrix (Fin n) (Fin n) K) (ht : ∀ k : ℕ, 0 < k → (M ^ k).trace = 0) (p : K[X]) :
    (aeval M (p * X)).trace = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, Matrix.trace_add, hp, hq, add_zero]
  | monomial k c =>
    have : monomial k c * (X : K[X]) = C c * X ^ (k + 1) := by
      rw [← C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]
    rw [this, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.trace_smul, ht _ (Nat.succ_pos k), smul_zero]

lemma nil_of_tr (hc : ∀ k : ℕ, 0 < k → k ≤ n → (k : K) ≠ 0) (M : Matrix (Fin n) (Fin n) K)
    (ht : ∀ k : ℕ, 0 < k → (M ^ k).trace = 0) : IsNilpotent M := by
  obtain ⟨h, hh, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly
    M.charpoly_monic.ne_zero 0
  set a := rootMultiplicity 0 M.charpoly with ha
  have hnd' : ¬ (X : K[X]) ∣ h := by simpa using hnd
  have hk : aeval M ((X : K[X]) ^ a * h) = 0 := by
    have := Matrix.aeval_self_charpoly M
    rw [hh] at this
    simpa using this
  have cop : IsCoprime ((X : K[X]) ^ (a + 1)) h :=
    IsCoprime.pow_left ((Polynomial.irreducible_X).coprime_iff_not_dvd.2 hnd')
  obtain ⟨u, w, huw⟩ := cop
  set e : Matrix (Fin n) (Fin n) K := aeval M (u * X ^ (a + 1)) with he
  have h1 : e + aeval M (w * h) = 1 := by
    rw [he, ← map_add, huw, map_one]
  have h2 : e * aeval M (w * h) = 0 := by
    have : u * X ^ (a + 1) * (w * h) = (u * w * X) * (X ^ a * h) := by ring
    rw [he, ← map_mul, this, map_mul, hk, mul_zero]
  have idem : e * e = e := by
    have : e * (e + aeval M (w * h)) = e := by rw [h1, mul_one]
    rwa [mul_add, h2, add_zero] at this
  have tr0 : e.trace = 0 := by
    have : u * X ^ (a + 1) = (u * X ^ a) * X := by ring
    rw [he, this]; exact trace_aeval_mul_X M ht _
  have idem' : IsIdempotentElem (Matrix.toLin' e) := by
    show Matrix.toLin' e * Matrix.toLin' e = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, idem]
  have tr1 : LinearMap.trace K (Fin n → K) (Matrix.toLin' e) = (Module.finrank K (LinearMap.range (Matrix.toLin' e)) : K) :=
    (LinearMap.IsIdempotentElem.isProj_range _ idem').trace
  have tr2 : LinearMap.trace K (Fin n → K) (Matrix.toLin' e) = e.trace := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  have hr : Module.finrank K (LinearMap.range (Matrix.toLin' e)) = 0 := by
    by_contra hne
    have hle : Module.finrank K (LinearMap.range (Matrix.toLin' e)) ≤ n := by
      simpa using Submodule.finrank_le (LinearMap.range (Matrix.toLin' e))
    exact hc _ (Nat.pos_of_ne_zero hne) hle (by rw [← tr1, tr2, tr0])
  have e0 : e = 0 := by
    have : LinearMap.range (Matrix.toLin' e) = ⊥ := Submodule.finrank_eq_zero.1 hr
    have := LinearMap.range_eq_bot.1 this
    exact Matrix.toLin'.injective (by simpa using this)
  have h3 : aeval M (w * h) = 1 := by simpa [e0] using h1
  refine ⟨a, ?_⟩
  have h4 : M ^ a * aeval M (w * h) = 0 := by
    have : aeval M (w * ((X : K[X]) ^ a * h)) = 0 := by rw [map_mul, hk, mul_zero]
    have e2 : w * ((X : K[X]) ^ a * h) = X ^ a * (w * h) := by ring
    rw [e2, map_mul, map_pow, aeval_X] at this
    exact this
  simpa [h3] using h4

lemma common_ker (hn : 0 < n) (I : Submodule K (Matrix (Fin n) (Fin n) K)) (hmul : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I)
    (hnil : ∀ a ∈ I, IsNilpotent a) : ∃ v : Fin n → K, v ≠ 0 ∧ ∀ a ∈ I, a *ᵥ v = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  let L : LieSubalgebra K (Module.End K (Fin n → K)) :=
    { (I.map φ.toLinearMap) with
      lie_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a * b - b * a, I.sub_mem (hmul a ha b hb) (hmul b hb a ha), ?_⟩
        simp [LieRing.of_associative_ring_bracket] }
  have hL : ∀ x : L, ∃ a ∈ I, φ a = x.1 := fun x => by
    obtain ⟨a, ha, e⟩ := x.2
    exact ⟨a, ha, e⟩
  have : LieModule.IsNilpotent L (Fin n → K) := by
    refine (LieModule.isNilpotent_iff_forall (R := K)).2 fun x => ?_
    obtain ⟨a, ha, e⟩ := hL x
    have : LieModule.toEnd K L (Fin n → K) x = φ a := by
      rw [e]; ext v; rfl
    rw [this]
    exact (hnil a ha).map φ
  have := LieModule.nontrivial_max_triv_of_isNilpotent K L (Fin n → K)
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L (Fin n → K))
  refine ⟨v, fun h => hne (by simpa using h), fun a ha => ?_⟩
  have := (LieModule.mem_maxTrivSubmodule K L (Fin n → K) v).1 hv ⟨φ a, ⟨a, ha, rfl⟩⟩
  simpa [φ, Matrix.toLinAlgEquiv'_apply] using this

variable {H : Type} [Group H]

lemma schur [IsAlgClosed K] (hn : 0 < n) (ρ : H →* GL (Fin n) K)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ h, ∀ v ∈ V, (ρ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ h, M * (ρ h).val = (ρ h).val * M) : ∃ a : K, M = a • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨a, ?_⟩
  have st : ∀ h, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) a,
      (ρ h).val *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' M) a := fun h v hv => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hirr _ st with h0 | h1
  · exact absurd h0 ha
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have : v ∈ Module.End.eigenspace (Matrix.toLin' M) a := h1 ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at this
    rw [this]
    simp

end DworkFamily.C.BrauerNesbittIrreducible₂
end
end
section
namespace DworkFamily.C.ProjectiveNormaliserDeterminant
variable {G A : Type} [Group G] [CommGroup A]

def R (s : A →* G) (g : G) (e : A) (x : G) : Prop := g * x = s e * x * g

theorem R_mul {s : A →* G} (hs : ∀ a g, s a * g = g * s a) {g g' : G} {e e' : A} {x : G}
    (h : R s g e x) (h' : R s g' e' x) : R s (g * g') (e * e') x := by
  unfold R at *
  calc g * g' * x = g * (g' * x) := mul_assoc _ _ _
    _ = g * (s e' * x * g') := by rw [h']
    _ = (g * s e') * x * g' := by simp only [mul_assoc]
    _ = s e' * (g * x) * g' := by rw [← hs]; simp only [mul_assoc]
    _ = s e' * (s e * x * g) * g' := by rw [h]
    _ = s (e * e') * x * (g * g') := by rw [mul_comm e e', map_mul]; simp only [mul_assoc]

theorem R_inv {s : A →* G} (hs : ∀ a g, s a * g = g * s a) {g : G} {e : A} {x : G}
    (h : R s g e x) : R s g⁻¹ e⁻¹ x := by
  unfold R at *
  calc g⁻¹ * x = s e⁻¹ * (s e * (g⁻¹ * x)) := by rw [map_inv]; group
    _ = s e⁻¹ * (g⁻¹ * (s e * x * g) * g⁻¹) := by
        rw [← mul_assoc (s e) g⁻¹, hs e g⁻¹]; group
    _ = s e⁻¹ * (g⁻¹ * (g * x) * g⁻¹) := by rw [h]
    _ = s e⁻¹ * x * g⁻¹ := by group

theorem R_pow {s : A →* G} (hs : ∀ a g, s a * g = g * s a) {g : G} {e : A} {x : G}
    (h : R s g e x) (k : ℕ) : R s (g ^ k) (e ^ k) x := by
  induction k with
  | zero => simp [R]
  | succ k ih => rw [pow_succ, pow_succ]; exact R_mul hs ih h

theorem R_map {s : A →* G} {Φ : G →* G} {p : ℕ} (hΦ : ∀ a, Φ (s a) = s (a ^ p)) {g : G} {e : A} {x : G}
    (hx : Φ x = x) (h : R s g e x) : R s (Φ g) (e ^ p) x := by
  unfold R at *
  have := congrArg Φ h
  simpa only [map_mul, hΦ, hx] using this

theorem exists_k {n m : ℕ} (hn : 0 < n) (hc : Nat.Coprime n m) :
    ∃ k : ℕ, ∀ y : A, y ^ n = 1 → y ^ (k * m) = y := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm h1
    refine ⟨k, fun y hy => ?_⟩
    rw [pow_eq_pow_mod _ hy, mul_comm, hk, pow_one]
  · have : n = 1 := by omega
    subst this
    exact ⟨0, fun y hy => by simpa using (by simpa using hy : y = 1).symm⟩

theorem core {H : Type} (s : A →* G) (hs : ∀ a g, s a * g = g * s a) (Φ : G →* G) (p n : ℕ)
    (hΦ : ∀ a, Φ (s a) = s (a ^ p)) (d : G →* A) (hd : ∀ a, d (s a) = a ^ n) (P Q : H → G) (Z : G)
    (hp : 1 ≤ p) (hn : 0 < n) (hcop : Nat.Coprime n (p - 1)) (hP : ∀ h, Φ (P h) = P h)
    (hQ : ∀ h, ∃ b, Φ (Q h) = s b * Q h) (hC : ∀ V, (∀ h, V * P h = P h * V) → ∃ a, V = s a)
    (hZ : ∀ h, ∃ c, Q h = s c * (Z * P h * Z⁻¹)) (hroot : ∀ a : A, ∃ μ : A, μ ^ p * a = μ) :
    ∃ Z', Φ Z' = Z' ∧ ∀ h, ∃ c, Q h = s c * (Z' * P h * Z'⁻¹) := by
  obtain ⟨k, hk⟩ := exists_k (A := A) hn hcop
  obtain ⟨W, hWdef⟩ : ∃ W, W = Z⁻¹ * Φ Z := ⟨_, rfl⟩
  have hW : ∀ h, ∃ e, R s W e (P h) := by
    intro h
    obtain ⟨b, hb⟩ := hQ h
    obtain ⟨c, hc⟩ := hZ h
    have h1 : s b * (s c * (Z * P h * Z⁻¹)) = s (c ^ p) * (Φ Z * P h * (Φ Z)⁻¹) := by
      rw [← hc, ← hb, hc]; simp only [map_mul, hΦ, hP, map_inv]
    have h2 : Φ Z * P h * (Φ Z)⁻¹ = s (b * c * (c ^ p)⁻¹) * (Z * P h * Z⁻¹) := by
      calc Φ Z * P h * (Φ Z)⁻¹ = s (c ^ p)⁻¹ * (s (c ^ p) * (Φ Z * P h * (Φ Z)⁻¹)) := by
            rw [map_inv]; group
        _ = s (c ^ p)⁻¹ * (s b * (s c * (Z * P h * Z⁻¹))) := by rw [h1]
        _ = _ := by rw [mul_comm (b * c), map_mul, map_mul]; simp only [mul_assoc]
    refine ⟨b * c * (c ^ p)⁻¹, ?_⟩
    have h3 : Φ Z * P h = s (b * c * (c ^ p)⁻¹) * (Z * P h * Z⁻¹) * Φ Z := by rw [← h2]; group
    unfold R
    calc W * P h = Z⁻¹ * (Φ Z * P h) := by rw [hWdef, mul_assoc]
      _ = Z⁻¹ * (s (b * c * (c ^ p)⁻¹) * (Z * P h * Z⁻¹) * Φ Z) := by rw [h3]
      _ = (Z⁻¹ * s (b * c * (c ^ p)⁻¹)) * (Z * P h * Z⁻¹) * Φ Z := by simp only [mul_assoc]
      _ = s (b * c * (c ^ p)⁻¹) * Z⁻¹ * (Z * P h * Z⁻¹) * Φ Z := by rw [hs]
      _ = _ := by rw [hWdef]; group
  have hn1 : ∀ h e, R s W e (P h) → e ^ n = 1 := by
    intro h e hR
    have h4 := congrArg d hR
    simp only [map_mul, hd] at h4
    have h5 : e ^ n * (d W * d (P h)) = 1 * (d W * d (P h)) := by
      calc e ^ n * (d W * d (P h)) = e ^ n * d (P h) * d W := by ac_rfl
        _ = d W * d (P h) := h4.symm
        _ = _ := (one_mul _).symm
    exact mul_right_cancel h5
  obtain ⟨U, hUdef⟩ : ∃ U, U = W⁻¹ ^ k := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = U⁻¹ * W * Φ U := ⟨_, rfl⟩
  have hUR : ∀ h e, R s W e (P h) → R s U (e⁻¹ ^ k) (P h) := by
    intro h e he
    rw [hUdef]; exact R_pow hs (R_inv hs he) k
  have hV : ∀ h, V * P h = P h * V := by
    intro h
    obtain ⟨e, he⟩ := hW h
    have he1 := hn1 h e he
    have hU := hUR h e he
    have hΦU := R_map hΦ (hP h) hU
    have hV := R_mul hs (R_mul hs (R_inv hs hU) he) hΦU
    have hone : (e⁻¹ ^ k)⁻¹ * e * ((e⁻¹ ^ k) ^ p) = 1 := by
      have ht : (e⁻¹ ^ k) ^ (p - 1) = e⁻¹ := by
        rw [← pow_mul]; exact hk _ (by simp [he1])
      have h6 : (e⁻¹ ^ k) ^ p = (e⁻¹ ^ k) ^ (p - 1) * e⁻¹ ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      rw [h6, ht, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
    rw [hone, ← hVdef] at hV
    unfold R at hV
    simpa using hV
  obtain ⟨a, ha⟩ := hC V hV
  obtain ⟨μ, hμ⟩ := hroot a
  refine ⟨s μ * (Z * U), ?_, ?_⟩
  · have h1 : Φ Z * Φ U = Z * U * s a := by
      rw [← ha, hVdef, hWdef]; group
    rw [map_mul, map_mul, hΦ, h1]
    nth_rewrite 2 [← hμ]
    rw [map_mul, mul_assoc (s (μ ^ p)), hs a (Z * U) |>.symm]
  · intro h
    obtain ⟨c, hc⟩ := hZ h
    obtain ⟨e, he⟩ := hW h
    have hU := hUR h e he
    obtain ⟨t, ht⟩ : ∃ t, t = e⁻¹ ^ k := ⟨_, rfl⟩
    rw [← ht] at hU
    unfold R at hU
    have step : Z * U * P h * (Z * U)⁻¹ = s t * (Z * P h * Z⁻¹) := by
      calc Z * U * P h * (Z * U)⁻¹ = Z * (U * P h) * U⁻¹ * Z⁻¹ := by group
        _ = Z * (s t * P h * U) * U⁻¹ * Z⁻¹ := by rw [hU]
        _ = (Z * s t) * P h * Z⁻¹ := by group
        _ = _ := by rw [← hs]; group
    have step2 : s μ * (Z * U) * P h * (s μ * (Z * U))⁻¹ = Z * U * P h * (Z * U)⁻¹ := by
      calc s μ * (Z * U) * P h * (s μ * (Z * U))⁻¹
          = s μ * (Z * U * P h * (Z * U)⁻¹) * (s μ)⁻¹ := by group
        _ = _ := by rw [hs]; group
    refine ⟨c * t⁻¹, ?_⟩
    rw [step2, step, hc, map_mul, map_inv]; group
end DworkFamily.C.ProjectiveNormaliserDeterminant
end
section
namespace DworkFamily.R.B
open DworkFamily.C.ProjectiveNormaliserDeterminant
variable {M A Γ : Type} [Group M] [CommGroup A] [Group Γ]

structure Env (s : A →* M) (T Φ : M →* M) (d : M →* A) (p n : ℕ) : Prop where
  hs : ∀ a g, s a * g = g * s a
  inj : Function.Injective s
  hT : ∀ a, T (s a) = s a⁻¹
  TT : ∀ g, T (T g) = g
  hΦ : ∀ a, Φ (s a) = s (a ^ p)
  ΦT : ∀ g, Φ (T g) = T (Φ g)
  hd : ∀ a, d (s a) = a ^ n
  root : ∀ a : A, ∃ μ : A, μ ^ p * a = μ

variable {s : A →* M} {T Φ : M →* M} {d : M →* A} {p n : ℕ}

theorem cs (E : Env s T Φ d p n) (a : A) (x y : M) : x * (s a * y) = s a * (x * y) := by
  rw [← mul_assoc, ← E.hs, mul_assoc]

theorem tw (E : Env s T Φ d p n) {x y J : M} {u a a' : A} (hu : u ^ p = u)
    (hx : Φ x = s a * x) (hy : Φ y = s a' * y) (h : s u * y = J * T x * J⁻¹) :
    R s (J⁻¹ * Φ J) (a' * a) (T x) := by
  have h1 := congrArg Φ h
  simp only [map_mul, map_inv, E.hΦ, E.ΦT, hx, hy, hu, E.hT] at h1
  have h2 : s a' * (J * T x * J⁻¹) = Φ J * ((s a)⁻¹ * T x) * (Φ J)⁻¹ := by
    rw [← h1, ← h, cs E]
  unfold R
  calc J⁻¹ * Φ J * T x = J⁻¹ * (Φ J * (s a * ((s a)⁻¹ * T x))) := by group
    _ = s a * (J⁻¹ * (Φ J * ((s a)⁻¹ * T x) * (Φ J)⁻¹) * Φ J) := by
        rw [cs E, cs E]; group
    _ = s a * (J⁻¹ * (s a' * (J * T x * J⁻¹)) * Φ J) := by rw [h2]
    _ = _ := by rw [cs E a' J⁻¹, mul_comm a' a, map_mul]; group

theorem R_T (E : Env s T Φ d p n) {W x : M} {e : A} (h : R s W e (T x)) : R s (T W) e⁻¹ x := by
  unfold R at *
  have := congrArg T h
  simpa only [map_mul, E.hT, E.TT] using this

theorem R_n (E : Env s T Φ d p n) {W x : M} {e : A} (h : R s W e x) : e ^ n = 1 := by
  have h4 := congrArg d h
  simp only [map_mul, E.hd] at h4
  have h5 : e ^ n * (d W * d x) = 1 * (d W * d x) := by
    calc e ^ n * (d W * d x) = e ^ n * d x * d W := by ac_rfl
      _ = d W * d x := h4.symm
      _ = _ := (one_mul _).symm
  exact mul_right_cancel h5

theorem fin (E : Env s T Φ d p n) {ι : Type} (P : ι → Prop) (x y : ι → M) (u a a' : ι → A) (J : M)
    (hu : ∀ i, P i → u i ^ p = u i) (hx : ∀ i, P i → Φ (x i) = s (a i) * x i)
    (hy : ∀ i, P i → Φ (y i) = s (a' i) * y i) (h : ∀ i, P i → s (u i) * y i = J * T (x i) * J⁻¹)
    (h1 : ∀ i, P i → a' i * a i = 1) (hC : ∀ V, (∀ i, P i → V * x i = x i * V) → ∃ c, V = s c) :
    ∃ μ, Φ (s μ * J) = s μ * J := by
  obtain ⟨c, hc⟩ := hC (T (J⁻¹ * Φ J)) fun i hi => by
    have := R_T E (tw E (hu i hi) (hx i hi) (hy i hi) (h i hi))
    rw [h1 i hi] at this
    unfold R at this
    simpa only [inv_one, map_one, one_mul] using this
  have h2 : J⁻¹ * Φ J = s c⁻¹ := by rw [← E.hT, ← hc, E.TT]
  have h3 : Φ J = s c⁻¹ * J := by rw [E.hs, ← h2]; group
  obtain ⟨μ, hμ⟩ := E.root c⁻¹
  exact ⟨μ, by rw [map_mul, E.hΦ, h3, ← mul_assoc, ← map_mul, hμ]⟩

theorem nrm {F H : Subgroup Γ} (le : H ≤ F) (two : ∀ g ∈ F, ∀ h ∈ F, g ∉ H → h ∉ H → g * h ∈ H)
    {c g : Γ} (hc : c ∈ F) (hc' : c ∉ H) (hg : g ∈ H) : c * g * c⁻¹ ∈ H :=
  two _ (F.mul_mem hc (le hg)) _ (F.inv_mem hc)
    (fun h => hc' (by simpa using H.mul_mem h (H.inv_mem hg))) (fun h => hc' (by simpa using H.inv_mem h))

theorem twist_character_conj_invariant (E : Env s T Φ d p n) {H : Subgroup Γ} {ρ : Γ → M} {a : Γ → A}
    (hom : ∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) (ha : ∀ g ∈ H, Φ (ρ g) = s (a g) * ρ g)
    {h g : Γ} (hh : h ∈ H) (hg : g ∈ H) : a (h * g * h⁻¹) = a g := by
  have hm : h * g * h⁻¹ ∈ H := H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)
  have h1 : ρ (h * g * h⁻¹) * ρ h = ρ h * ρ g := by
    rw [← hom _ hm _ hh, ← hom _ hh _ hg]; congr 1; group
  have h2 := congrArg Φ h1
  generalize h * g * h⁻¹ = k at *
  rw [map_mul, map_mul, ha _ hm, ha _ hh, ha _ hg, mul_assoc, cs E (a h), h1, cs E (a g),
    mul_assoc (s (a h))] at h2
  exact E.inj (mul_right_cancel h2)

theorem main (E : Env s T Φ d p n) (hp : 1 ≤ p) (hn : 0 < n) (hcop : Nat.Coprime n (2 * (p - 1)))
    {F H : Subgroup Γ} (le : H ≤ F) (two : ∀ g ∈ F, ∀ h ∈ F, g ∉ H → h ∉ H → g * h ∈ H)
    (ρ : Γ → M) (a u : Γ → A) (hom : ∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h)
    (ha : ∀ g ∈ H, Φ (ρ g) = s (a g) * ρ g) (hu : ∀ g ∈ H, u g ^ p = u g)
    (pol : ∀ c ∈ F, c ∉ H → ∃ J : M, ∀ g ∈ H, s (u g) * ρ (c * g * c⁻¹) = J * T (ρ g) * J⁻¹) :
    ∃ (Z : M) (ν a' : Γ → A), (∀ g ∈ H, Z * ρ g * Z⁻¹ = s (ν g) * ρ g) ∧
      (∀ g ∈ H, Φ (Z * ρ g * Z⁻¹) = s (a' g) * (Z * ρ g * Z⁻¹)) ∧
      ∀ c ∈ F, c ∉ H → ∀ g ∈ H, a' (c * g * c⁻¹) * a' g = 1 := by
  by_cases hex : ∃ c ∈ F, c ∉ H
  swap
  · exact ⟨1, fun _ => 1, a, fun g _ => by simp, fun g hg => by simpa using ha g hg,
      fun c hc hc' => (hex ⟨c, hc, hc'⟩).elim⟩
  obtain ⟨c₀, h₀, h₀'⟩ := hex
  obtain ⟨J, hJ⟩ := pol c₀ h₀ h₀'
  obtain ⟨k, hk⟩ := exists_k (A := A) hn hcop
  obtain ⟨β, hβ⟩ : ∃ β : Γ → A, ∀ g, β g = a (c₀ * g * c₀⁻¹) * a g := ⟨_, fun _ => rfl⟩
  have hR : ∀ g ∈ H, R s (T (J⁻¹ * Φ J)) (β g)⁻¹ (ρ g) := fun g hg => by
    rw [hβ]
    exact R_T E (tw E (hu g hg) (ha g hg) (ha _ (nrm le two h₀ h₀' hg)) (hJ g hg))
  have hZ : ∀ g ∈ H, T (J⁻¹ * Φ J) ^ k * ρ g * (T (J⁻¹ * Φ J) ^ k)⁻¹ = s ((β g)⁻¹ ^ k) * ρ g := fun g hg => by
    have := R_pow E.hs (hR g hg) k
    unfold R at this
    rw [this, mul_inv_cancel_right]
  refine ⟨T (J⁻¹ * Φ J) ^ k, fun g => (β g)⁻¹ ^ k, fun g => ((β g)⁻¹ ^ k) ^ (p - 1) * a g, hZ, ?_, ?_⟩
  · intro g hg
    rw [hZ g hg, map_mul, E.hΦ, ha g hg, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]
  · intro c hc hc' g hg
    have e1 : a (c * g * c⁻¹) = a (c₀ * g * c₀⁻¹) := by
      have hm : c * c₀⁻¹ ∈ H := two _ hc _ (F.inv_mem h₀) hc' (fun h => h₀' (by simpa using H.inv_mem h))
      rw [← twist_character_conj_invariant E hom ha hm (nrm le two h₀ h₀' hg)]
      congr 1; group
    have e2 : a (c₀ * (c * g * c⁻¹) * c₀⁻¹) = a g := by
      rw [← twist_character_conj_invariant E hom ha (two _ h₀ _ hc h₀' hc') hg]
      congr 1; group
    have e3 : β (c * g * c⁻¹) = β g := by rw [hβ, hβ, e1, e2, mul_comm]
    have e4 := hk _ (R_n E (hR g hg))
    show ((β (c * g * c⁻¹))⁻¹ ^ k) ^ (p - 1) * a (c * g * c⁻¹) * (((β g)⁻¹ ^ k) ^ (p - 1) * a g) = 1
    rw [e3, e1, mul_mul_mul_comm, ← hβ, ← pow_add, ← pow_mul, ← two_mul, e4, inv_mul_cancel]
end DworkFamily.R.B
end
section
open Matrix
set_option linter.unusedSimpArgs false
noncomputable section
namespace DworkFamily.C.SymmetricFormCongruence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def MatrixCongruent₂ (A B : Matrix ι ι F) : Prop := ∃ Y : Matrix ι ι F, Y.det ≠ 0 ∧ Y * A * Yᵀ = B

theorem MatrixCongruent₂.trans {A B C : Matrix ι ι F} (h : MatrixCongruent₂ A B) (h' : MatrixCongruent₂ B C) : MatrixCongruent₂ A C := by
  obtain ⟨Y, hY, rfl⟩ := h
  obtain ⟨Z, hZ, rfl⟩ := h'
  refine ⟨Z * Y, by simp [det_mul, hY, hZ], ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

theorem MatrixCongruent₂.symm {A B : Matrix ι ι F} (h : MatrixCongruent₂ A B) : MatrixCongruent₂ B A := by
  obtain ⟨Y, hY, rfl⟩ := h
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  refine ⟨Y⁻¹, ?_, ?_⟩
  · simpa [det_nonsing_inv] using hY
  · have h1 : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hu
    have h2 : Yᵀ * (Y⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    calc Y⁻¹ * (Y * A * Yᵀ) * (Y⁻¹)ᵀ = (Y⁻¹ * Y) * A * (Yᵀ * (Y⁻¹)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, h2]; simp

theorem MatrixCongruent₂.det_eq {A B : Matrix ι ι F} {Y : Matrix ι ι F} (h : Y * A * Yᵀ = B) :
    B.det = Y.det ^ 2 * A.det := by
  rw [← h, det_mul, det_mul, det_transpose]; ring

theorem exists_xy [Fintype F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : F, a * x ^ 2 + b * y ^ 2 = 1 := by
  have hodd : Fintype.card F % 2 = 1 := by
    have : ringChar F ≠ 2 := by
      intro h
      apply h2
      have := ringChar.Nat.cast_ringChar (R := F)
      rw [h] at this
      exact_mod_cast this
    exact FiniteField.odd_card_of_char_ne_two this
  open Polynomial in
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := C a * X ^ 2 + C 0 * X + C 0) (g := C b * X ^ 2 + C 0 * X + C (-1))
    (degree_quadratic ha) (degree_quadratic hb) hodd
  refine ⟨x, y, ?_⟩
  simp at h
  linear_combination h

theorem sum_row {j i : ι} (hj : j ≠ i) (x y : F) (g : ι → F) :
    ∑ w, (if w = j then x else if w = i then y else 0) * g w = x * g j + y * g i := by
  have : ∀ w, (if w = j then x else if w = i then y else 0) * g w
      = (if w = j then x * g j else 0) + (if w = i then y * g i else 0) := by
    intro w
    by_cases h1 : w = j
    · subst h1; simp [hj]
    · by_cases h2 : w = i
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp [this, Finset.sum_add_distrib]

theorem sum_ite_eq_mul (u : ι) (g : ι → F) :
    ∑ w, (if w = u then (1 : F) else 0) * g w = g u := by simp

theorem step (a : ι → F) (ha : ∀ i, a i ≠ 0) {j i : ι} (hj : j ≠ i) {x y : F}
    (h : a j * x ^ 2 + a i * y ^ 2 = 1) :
    MatrixCongruent₂ (diagonal a) (diagonal (Function.update (Function.update a j 1) i (a j * a i))) := by
  set T : Matrix ι ι F := fun u w =>
    if u = j then (if w = j then x else if w = i then y else 0)
    else if u = i then (if w = j then -(a i * y) else if w = i then a j * x else 0)
    else if w = u then 1 else 0 with hT
  have key : T * diagonal a * Tᵀ
      = diagonal (Function.update (Function.update a j 1) i (a j * a i)) := by
    ext u v
    have e : (T * diagonal a * Tᵀ) u v = ∑ w, T v w * (T u w * a w) := by
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    by_cases hvj : v = j
    · subst hvj
      simp only [hT, if_true]
      rw [sum_row hj]
      by_cases huj : u = v
      · subst huj; simp [hj, hj.symm, diagonal, Function.update]; linear_combination h
      · by_cases hui : u = i
        · subst hui; simp [hj, hj.symm, diagonal, Function.update]; ring
        · simp [huj, hui, hj, hj.symm, diagonal, Function.update, Ne.symm huj, Ne.symm hui]
    · by_cases hvi : v = i
      · subst hvi
        simp only [hT, if_true, if_neg hvj]
        rw [sum_row hj]
        by_cases huj : u = j
        · subst huj; simp [hj, hj.symm, diagonal, Function.update]; ring
        · by_cases hui : u = v
          · subst hui; simp [hj, hj.symm, diagonal, Function.update]
            linear_combination (a j * a u) * h
          · simp [huj, hui, hj, hj.symm, diagonal, Function.update, Ne.symm huj, Ne.symm hui]
      · simp only [hT, if_neg hvj, if_neg hvi]
        rw [sum_ite_eq_mul]
        by_cases huj : u = j
        · subst huj; simp [hvj, hvi, hj, hj.symm, diagonal, Function.update, Ne.symm hvj, Ne.symm hvi]
        · by_cases hui : u = i
          · subst hui; simp [hvj, hvi, hj, hj.symm, diagonal, Function.update, Ne.symm hvj, Ne.symm hvi]
          · by_cases huv : u = v
            · subst huv; simp [huj, hui, diagonal, Function.update]
            · simp [huj, hui, hvj, hvi, huv, diagonal, Function.update, Ne.symm huv]
  refine ⟨T, ?_, key⟩
  intro h0
  have hd := MatrixCongruent₂.det_eq key
  rw [h0] at hd
  rw [det_diagonal] at hd
  have : ∏ w, Function.update (Function.update a j 1) i (a j * a i) w ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    by_cases h1 : w = i
    · subst h1; simp [ha]
    · by_cases h2 : w = j
      · subst h2; simp [h1]
      · simp [h1, h2, ha]
  apply this
  simpa using hd

end DworkFamily.C.SymmetricFormCongruence
end
end
section
open Matrix
set_option linter.unusedSimpArgs false
noncomputable section
namespace DworkFamily.C.SymmetricFormCongruence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def nd (i0 : ι) (d : F) : ι → F := Function.update (fun _ => 1) i0 d

theorem det_diagonal_single_entry (i0 : ι) (d : F) : (diagonal (nd i0 d)).det = d := by
  rw [det_diagonal, nd, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

theorem norm_diag [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (i0 : ι) :
    ∀ (m : ℕ) (a : ι → F), (∀ i, a i ≠ 0) →
      (Finset.univ.filter fun i => i ≠ i0 ∧ a i ≠ 1).card = m →
      ∃ d : F, MatrixCongruent₂ (diagonal a) (diagonal (nd i0 d)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a ha hm
    by_cases hS : (Finset.univ.filter fun i => i ≠ i0 ∧ a i ≠ 1).Nonempty
    · obtain ⟨j, hjS⟩ := hS
      have hj := (Finset.mem_filter.mp hjS).2
      obtain ⟨x, y, hxy⟩ := exists_xy h2 (ha j) (ha i0)
      have st := step a ha hj.1 hxy
      set a' := Function.update (Function.update a j 1) i0 (a j * a i0) with ha'
      have hne : ∀ i, a' i ≠ 0 := by
        intro i
        by_cases h1 : i = i0
        · subst h1; simp [ha', ha]
        · by_cases h3 : i = j
          · subst h3; simp [ha', h1]
          · simp [ha', h1, h3, ha]
      have hlt : (Finset.univ.filter fun i => i ≠ i0 ∧ a' i ≠ 1).card < m := by
        rw [← hm]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, ?_⟩
          have h3 : i ≠ j := by
            rintro rfl
            exact hi'.2 (by simp [ha', hi'.1])
          have := hi'.2
          simpa [ha', hi'.1, h3] using this
        · intro hsub
          have := (Finset.mem_filter.mp (hsub hjS)).2
          exact this.2 (by simp [ha', hj.1])
      obtain ⟨d, hd⟩ := ih _ hlt a' hne rfl
      exact ⟨d, st.trans hd⟩
    · refine ⟨a i0, ?_⟩
      have : a = nd i0 (a i0) := by
        funext i
        by_cases h1 : i = i0
        · subst h1; simp [nd]
        · have : ¬ (i ≠ i0 ∧ a i ≠ 1) := fun h =>
            hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          have h3 : a i = 1 := by
            by_contra h4
            exact this ⟨h1, h4⟩
          simp [nd, h1, h3]
      rw [← this]
      exact ⟨1, by simp, by simp⟩

theorem diag_exists {n : ℕ} (h2 : (2 : F) ≠ 0) (A : Matrix (Fin n) (Fin n) F) (hA : Aᵀ = A) :
    ∃ a : Fin n → F, MatrixCongruent₂ A (diagonal a) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hs : LinearMap.IsSymm (Matrix.toBilin' A) := by
    refine ⟨fun x y => ?_⟩
    simp only [Matrix.toBilin'_apply', RingHom.id_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hc : Module.finrank F (Fin n → F) = n := by simp
  let w := v.reindex (finCongr hc)
  have hw : ∀ i j, i ≠ j → Matrix.toBilin' A (w i) (w j) = 0 := by
    intro i j hij
    have := hv (i := (finCongr hc).symm i) (j := (finCongr hc).symm j)
      (fun h => hij ((finCongr hc).symm.injective h))
    simpa [w, LinearMap.BilinForm.IsOrtho, LinearMap.IsOrtho, Function.onFun] using this
  let Y : Matrix (Fin n) (Fin n) F := Matrix.of fun i => w i
  have hent : ∀ i j, (Y * A * Yᵀ) i j = Matrix.toBilin' A (w i) (w j) := by
    intro i j
    rw [Matrix.toBilin'_apply', Matrix.mul_assoc]
    rfl
  refine ⟨fun i => Matrix.toBilin' A (w i) (w i), Y, ?_, ?_⟩
  · have h1 : Yᵀ = (Pi.basisFun F (Fin n)).toMatrix w := by
      ext i j
      simp [Y, Module.Basis.toMatrix_apply]
    have h3 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun F (Fin n)) w
    rw [← h1] at h3
    have h4 := congrArg Matrix.det h3
    rw [det_mul, det_one, det_transpose] at h4
    intro h0
    rw [h0] at h4
    simp at h4
  · ext i j
    rw [hent]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hw i j hij]

theorem nf [Fintype F] {n : ℕ} (h2 : (2 : F) ≠ 0) (i0 : Fin n) (A : Matrix (Fin n) (Fin n) F)
    (hA : Aᵀ = A) (hd : A.det ≠ 0) :
    ∃ y d : F, y ≠ 0 ∧ d = y ^ 2 * A.det ∧ MatrixCongruent₂ A (diagonal (nd i0 d)) := by
  classical
  obtain ⟨a, Y, hY, hYa⟩ := diag_exists h2 A hA
  have hdet := MatrixCongruent₂.det_eq hYa
  have hne : ∀ i, a i ≠ 0 := by
    intro i h0
    have : (diagonal a).det = 0 := by
      rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [this] at hdet
    exact mul_ne_zero (pow_ne_zero 2 hY) hd hdet.symm
  obtain ⟨d, Z, hZ, hZd⟩ := norm_diag h2 i0 _ a hne rfl
  have hdd := MatrixCongruent₂.det_eq hZd
  rw [det_diagonal_single_entry, hdet] at hdd
  refine ⟨Z.det * Y.det, d, mul_ne_zero hZ hY, by rw [hdd]; ring, ?_⟩
  exact MatrixCongruent₂.trans ⟨Y, hY, hYa⟩ ⟨Z, hZ, hZd⟩

theorem scale (i0 : ι) {d t : F} (ht : t ≠ 0) :
    MatrixCongruent₂ (diagonal (nd i0 d)) (diagonal (nd i0 (t ^ 2 * d))) := by
  refine ⟨diagonal (nd i0 t), ?_, ?_⟩
  · rw [det_diagonal_single_entry]; exact ht
  · rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i = i0
    · subst h; simp [nd]; ring
    · simp [nd, h]

theorem sym_fin [Fintype F] {n : ℕ} (h2 : (2 : F) ≠ 0) (hn : Odd n)
    (J J' : Matrix (Fin n) (Fin n) F) (hJ : Jᵀ = J) (hJ' : J'ᵀ = J') (hd : J.det ≠ 0)
    (hd' : J'.det ≠ 0) :
    ∃ (Y : Matrix (Fin n) (Fin n) F) (μ : F), Y.det ≠ 0 ∧ μ ≠ 0 ∧ Y * J * Yᵀ = μ • J' := by
  obtain ⟨m, rfl⟩ := hn
  let i0 : Fin (2 * m + 1) := 0
  set μ : F := J.det / J'.det with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hd hd'
  have hdet : (μ • J').det = (μ ^ m) ^ 2 * J.det := by
    rw [det_smul, Fintype.card_fin, pow_succ, pow_mul']
    have : μ * J'.det = J.det := by rw [hμ]; field_simp
    rw [← this]; ring
  have hsym : (μ • J')ᵀ = μ • J' := by rw [transpose_smul, hJ']
  have hnz : (μ • J').det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hμ0)) hd
  obtain ⟨y₁, d₁, hy₁, e₁, c₁⟩ := nf h2 i0 J hJ hd
  obtain ⟨y₂, d₂, hy₂, e₂, c₂⟩ := nf h2 i0 (μ • J') hsym hnz
  have ht : y₂ * μ ^ m / y₁ ≠ 0 := div_ne_zero (mul_ne_zero hy₂ (pow_ne_zero _ hμ0)) hy₁
  have hd₂ : d₂ = (y₂ * μ ^ m / y₁) ^ 2 * d₁ := by
    rw [e₂, e₁, hdet]; field_simp
  have c₃ := scale i0 (d := d₁) ht
  rw [← hd₂] at c₃
  obtain ⟨Y, hY, hYe⟩ := (c₁.trans c₃).trans c₂.symm
  exact ⟨Y, μ, hY, hμ0, hYe⟩

end DworkFamily.C.SymmetricFormCongruence
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
variable {n : ℕ} {K : Type} [Field K]
def inn (A : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := A * M * A⁻¹
def out (J : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := -(J * Mᵀ * J⁻¹)
def Fix (q : ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, M i j ^ q = M i j

def AdjointExtensionIndexTwo : Prop := ∀ (n : ℕ) (K : Type) [Field K] (Γ : Type) [Group Γ] (Γ₀ : Subgroup Γ) (ρ : Γ → GL (Fin n) K)
  (lam : Γ → Kˣ) (J : Γ → GL (Fin n) K), (∀ a, a ∉ Γ₀ → ∀ b, b ∉ Γ₀ → a * b ∈ Γ₀) →
  (∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b) → (∀ a ∈ Γ₀, ∀ b ∈ Γ₀, lam (a * b) = lam a * lam b) →
  (∀ s g, g ∈ Γ₀ → lam (s * g * s⁻¹) = lam g) →
  (∀ M : Matrix (Fin n) (Fin n) K, (∀ g ∈ Γ₀, M * (ρ g).val = (ρ g).val * M) → ∃ c : K, M = c • 1) →
  (∀ s, s ∉ Γ₀ → ∀ g ∈ Γ₀, (ρ (s * g * s⁻¹)).val = (lam g : K) • ((J s).val * (ρ g)⁻¹.valᵀ * (J s)⁻¹.val)) →
  ∀ a b : Γ, (if a * b ∈ Γ₀ then inn (ρ (a * b)).val else out (J (a * b)).val) =
    (if a ∈ Γ₀ then inn (ρ a).val else out (J a).val) ∘ (if b ∈ Γ₀ then inn (ρ b).val else out (J b).val)
def InnerOuterActionScalars : Prop := ∀ (n : ℕ) (K : Type) [Field K] (A B J J' : GL (Fin n) K), 0 < n →
  (inn A.val = inn B.val → ∃ c : Kˣ, A.val = (c : K) • B.val) ∧
  (out J.val = out J'.val → ∃ c : Kˣ, J.val = (c : K) • J'.val) ∧
  ((2 : K) ≠ 0 → inn A.val ≠ out J.val) ∧
  ((2 : K) ≠ 0 → Odd n → out J.val ∘ out J.val = id → J.valᵀ = J.val)
def NormaliserOfSpecialLinear : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
  (Y : GL (Fin n) K), 0 < f → 2 ≤ n →
  (∀ A : GL (Fin n) K, Fix (p ^ f) A.val → A.val.det = 1 → Fix (p ^ f) (Y.val * A.val * Y⁻¹.val)) →
  ∃ μ : Kˣ, Fix (p ^ f) ((μ : K) • Y.val)
def ProjectiveNormaliserSL : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
  (Y : GL (Fin n) K), 0 < f → 2 ≤ n → ¬ p ∣ n →
  (∀ A : GL (Fin n) K, Fix (p ^ f) A.val → A.val.det = 1 →
    ∃ μ : Kˣ, Fix (p ^ f) ((μ : K) • (Y.val * A.val * Y⁻¹.val))) →
  ∃ μ : Kˣ, Fix (p ^ f) ((μ : K) • Y.val)
def PolarisationFormCongruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
  (J J' : Matrix (Fin n) (Fin n) K), p ≠ 2 → 0 < f → Odd n → Fix (p ^ f) J → Fix (p ^ f) J' → Jᵀ = J → J'ᵀ = J' →
  J.det ≠ 0 → J'.det ≠ 0 → ∃ (Y : Matrix (Fin n) (Fin n) K) (μ : K), Fix (p ^ f) Y ∧ Y.det ≠ 0 ∧ μ ≠ 0 ∧
    μ ^ (p ^ f) = μ ∧ Y * J * Yᵀ = μ • J'

def ProjectiveConjugacyRational : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ) (H : Type)
  [Group H] (π₁ π₂ : H →* GL (Fin n) K) (Z : GL (Fin n) K), 0 < n → Nat.Coprime n (p - 1) →
  (∀ h, Fix p (π₁ h).val) → (∀ h, ∃ μ : Kˣ, Fix p ((μ : K) • (π₂ h).val)) →
  (∀ M : Matrix (Fin n) (Fin n) K, (∀ h, M * (π₁ h).val = (π₁ h).val * M) → ∃ a : K, M = a • 1) →
  (∀ h, inn (π₂ h).val = inn (Z.val * (π₁ h).val * Z⁻¹.val)) →
  ∃ Z' : GL (Fin n) K, Fix p Z'.val ∧ ∀ h, inn (π₂ h).val = inn (Z'.val * (π₁ h).val * Z'⁻¹.val)

def BrauerNesbittIrreducibleCase : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (H : Type) [Group H] (ρ₁ ρ₂ : H →* GL (Fin n) K),
  (ringChar K = 0 ∨ n < ringChar K) → (∀ h, (ρ₁ h).val.trace = (ρ₂ h).val.trace) →
  (∀ V : Submodule K (Fin n → K), (∀ h, ∀ v ∈ V, (ρ₁ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∃ X : GL (Fin n) K, ∀ h, ρ₂ h = X * ρ₁ h * X⁻¹
end DworkFamily.C
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C.InnerOuterScalars
variable {n : ℕ} {K : Type} [Field K]

def T (A : GL (Fin n) K) : GL (Fin n) K :=
  ⟨(A⁻¹).valᵀ, A.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩

lemma T_val (A : GL (Fin n) K) : (T A).val = (A⁻¹).valᵀ := rfl
lemma T_inv_val (A : GL (Fin n) K) : ((T A)⁻¹).val = A.valᵀ := rfl
lemma T_mul (A B : GL (Fin n) K) : T (A * B) = T A * T B := by
  apply Units.ext
  simp only [T_val, Units.val_mul, _root_.mul_inv_rev, transpose_mul]
lemma T_inv (A : GL (Fin n) K) : T A⁻¹ = (T A)⁻¹ := by
  apply Units.ext
  rw [T_val, T_inv_val, inv_inv]
lemma T_T (A : GL (Fin n) K) : T (T A) = A := by
  apply Units.ext
  rw [T_val, T_inv_val, transpose_transpose]

lemma inn_val_eq_conj (A : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    inn A.val M = A.val * M * (A⁻¹).val := by rw [inn, Matrix.coe_units_inv]
lemma out_gl (J : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    out J.val M = -(J.val * Mᵀ * (J⁻¹).val) := by rw [out, Matrix.coe_units_inv]

lemma innerConj_mul_eq_comp (A B : GL (Fin n) K) : inn (A * B).val = inn A.val ∘ inn B.val := by
  funext M
  simp only [Function.comp, inn_val_eq_conj]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
lemma innerAut_comp_outerAut (A J : GL (Fin n) K) : inn A.val ∘ out J.val = out (A * J).val := by
  funext M
  simp only [Function.comp, inn_val_eq_conj, out_gl]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, mul_neg, neg_mul]
lemma out_comp_inn (J A : GL (Fin n) K) : out J.val ∘ inn A.val = out (J * T A).val := by
  funext M
  simp only [Function.comp, inn_val_eq_conj, out_gl]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, transpose_mul, T_val, T_inv_val]
lemma out_out (J J' : GL (Fin n) K) : out J.val ∘ out J'.val = inn (J * T J').val := by
  funext M
  simp only [Function.comp, inn_val_eq_conj, out_gl]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, transpose_mul, transpose_neg, transpose_transpose, T_val, T_inv_val, mul_neg, neg_mul, neg_neg]

lemma inv_scal (A B : GL (Fin n) K) (c : K) (h : A.val = c • B.val) :
    (B⁻¹).val = c • (A⁻¹).val := by
  calc (B⁻¹).val = (B⁻¹).val * (A.val * (A⁻¹).val) := by simp
    _ = c • (A⁻¹).val := by rw [h]; simp [← mul_assoc]

lemma innerAut_eq_of_eq_smul (A B : GL (Fin n) K) (c : K) (h : A.val = c • B.val) : inn A.val = inn B.val := by
  funext M
  rw [inn_val_eq_conj, inn_val_eq_conj, inv_scal A B c h, h]
  simp
lemma out_congr (A B : GL (Fin n) K) (c : K) (h : A.val = c • B.val) : out A.val = out B.val := by
  funext M
  rw [out_gl, out_gl, inv_scal A B c h, h]
  simp

lemma scal_all (N : Matrix (Fin n) (Fin n) K) (h : ∀ M, N * M = M * N) : ∃ c : K, N = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    (fun i j => ((h (Matrix.single i j 1)).symm : Commute _ N))
  refine ⟨c, ?_⟩
  rw [← hc]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

lemma comm_of_inv (u : GL (Fin n) K) (P : Matrix (Fin n) (Fin n) K)
    (e : (u⁻¹).val * P = P * (u⁻¹).val) : P * u.val = u.val * P := by
  calc P * u.val = u.val * ((u⁻¹).val * P) * u.val := by simp [← mul_assoc]
    _ = u.val * (P * (u⁻¹).val) * u.val := by rw [e]
    _ = u.val * P := by simp [mul_assoc]

lemma N_comm (J' L X : GL (Fin n) K) (h : J' * X * J'⁻¹ = L * X * L⁻¹) :
    (L⁻¹ * J') * X = X * (L⁻¹ * J') := by
  calc (L⁻¹ * J') * X = L⁻¹ * (J' * X * J'⁻¹) * J' := by group
    _ = L⁻¹ * (L * X * L⁻¹) * J' := by rw [h]
    _ = X * (L⁻¹ * J') := by group

lemma prop_of (J' L : GL (Fin n) K) (c : K) (h : (L⁻¹ * J').val = c • 1) :
    J'.val = c • L.val := by
  have e : J'.val = L.val * (L⁻¹ * J').val := by rw [← Units.val_mul]; simp
  rw [e, h]; simp

lemma smul_cancel (u : Kˣ) {X Y : Matrix (Fin n) (Fin n) K} (h : (u : K) • X = (u : K) • Y) :
    X = Y := by
  have := congrArg (fun Z => ((u⁻¹ : Kˣ) : K) • Z) h
  simpa [smul_smul] using this

lemma conj_smul (P X Y : GL (Fin n) K) (u : K) (h : X.val = u • Y.val) :
    (P * X * P⁻¹).val = u • (P * Y * P⁻¹).val := by
  simp only [Units.val_mul]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma T_scal (X Y : GL (Fin n) K) (u : Kˣ) (h : X.val = (u : K) • Y.val) :
    (T X).val = ((u⁻¹ : Kˣ) : K) • (T Y).val := by
  have e : Y.val = ((u⁻¹ : Kˣ) : K) • X.val := by rw [h, smul_smul]; simp
  rw [T_val, T_val, inv_scal Y X _ e, transpose_smul]

section AD
variable {Γ : Type} [Group Γ] {Γ₀ : Subgroup Γ} {ρ : Γ → GL (Fin n) K}

lemma rho_one (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b) : ρ 1 = 1 := by
  have := hρ 1 Γ₀.one_mem 1 Γ₀.one_mem
  simpa using this

lemma rho_inv (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b) {g : Γ} (hg : g ∈ Γ₀) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hρ _ (Γ₀.inv_mem hg) _ hg, inv_mul_cancel, rho_one hρ]

lemma rho_conj (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b) {g h : Γ} (hg : g ∈ Γ₀)
    (hh : h ∈ Γ₀) : ρ (g * h * g⁻¹) = ρ g * ρ h * (ρ g)⁻¹ := by
  rw [hρ _ (Γ₀.mul_mem hg hh) _ (Γ₀.inv_mem hg), hρ _ hg _ hh, rho_inv hρ hg]

lemma scalar_of_commute_invTranspose
    (hc : ∀ M : Matrix (Fin n) (Fin n) K, (∀ g ∈ Γ₀, M * (ρ g).val = (ρ g).val * M) → ∃ c : K, M = c • 1)
    (N : GL (Fin n) K) (h : ∀ g ∈ Γ₀, N * T (ρ g) = T (ρ g) * N) : ∃ c : K, N.val = c • 1 := by
  obtain ⟨c, hc'⟩ := hc N.valᵀ (fun g hg => by
    apply comm_of_inv
    have e := congrArg (fun x : GL (Fin n) K => (x.val)ᵀ) (h g hg)
    simpa only [Units.val_mul, transpose_mul, T_val, transpose_transpose] using e)
  refine ⟨c, ?_⟩
  have := congrArg transpose hc'
  simpa using this

lemma normal_mem (hA : ∀ a, a ∉ Γ₀ → ∀ b, b ∉ Γ₀ → a * b ∈ Γ₀) {s h : Γ} (hs : s ∉ Γ₀)
    (hh : h ∈ Γ₀) : s * h * s⁻¹ ∈ Γ₀ := by
  refine hA _ (fun H => hs ?_) _ (fun H => hs (by simpa using Γ₀.inv_mem H))
  simpa using Γ₀.mul_mem H (Γ₀.inv_mem hh)

variable {lam : Γ → Kˣ} {J : Γ → GL (Fin n) K}

lemma polarisation_mul_of_notMem_mem (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b)
    (hl : ∀ s g, g ∈ Γ₀ → lam (s * g * s⁻¹) = lam g)
    (hc : ∀ M : Matrix (Fin n) (Fin n) K, (∀ g ∈ Γ₀, M * (ρ g).val = (ρ g).val * M) → ∃ c : K, M = c • 1)
    (hp : ∀ s, s ∉ Γ₀ → ∀ g ∈ Γ₀, (ρ (s * g * s⁻¹)).val =
      (lam g : K) • (J s * T (ρ g) * (J s)⁻¹).val)
    {s g : Γ} (hs : s ∉ Γ₀) (hg : g ∈ Γ₀) : ∃ c : K, (J (s * g)).val = c • (J s * T (ρ g)).val := by
  have hsg : s * g ∉ Γ₀ := fun H => hs (by simpa using Γ₀.mul_mem H (Γ₀.inv_mem hg))
  obtain ⟨c, hc'⟩ := scalar_of_commute_invTranspose hc ((J s * T (ρ g))⁻¹ * J (s * g)) (fun h hh => by
    apply N_comm
    have e1 := hp (s * g) hsg h hh
    have e2 := hp s hs (g * h * g⁻¹) (Γ₀.mul_mem (Γ₀.mul_mem hg hh) (Γ₀.inv_mem hg))
    have e3 : s * g * h * (s * g)⁻¹ = s * (g * h * g⁻¹) * s⁻¹ := by group
    rw [e3, e2, hl g h hh, rho_conj hρ hg hh, T_mul, T_mul, T_inv] at e1
    apply Units.ext
    rw [← smul_cancel _ e1]
    congr 1
    group)
  exact ⟨c, prop_of _ _ c hc'⟩

lemma polarisation_mul_of_mem_notMem (hA : ∀ a, a ∉ Γ₀ → ∀ b, b ∉ Γ₀ → a * b ∈ Γ₀)
    (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b)
    (hc : ∀ M : Matrix (Fin n) (Fin n) K, (∀ g ∈ Γ₀, M * (ρ g).val = (ρ g).val * M) → ∃ c : K, M = c • 1)
    (hp : ∀ s, s ∉ Γ₀ → ∀ g ∈ Γ₀, (ρ (s * g * s⁻¹)).val =
      (lam g : K) • (J s * T (ρ g) * (J s)⁻¹).val)
    {s g : Γ} (hs : s ∉ Γ₀) (hg : g ∈ Γ₀) : ∃ c : K, (J (g * s)).val = c • (ρ g * J s).val := by
  have hgs : g * s ∉ Γ₀ := fun H => hs (by simpa using Γ₀.mul_mem (Γ₀.inv_mem hg) H)
  obtain ⟨c, hc'⟩ := scalar_of_commute_invTranspose hc ((ρ g * J s)⁻¹ * J (g * s)) (fun h hh => by
    apply N_comm
    have e1 := hp (g * s) hgs h hh
    have hn := normal_mem hA hs hh
    have e3 : g * s * h * (g * s)⁻¹ = g * (s * h * s⁻¹) * g⁻¹ := by group
    rw [e3, rho_conj hρ hg hn, conj_smul _ _ _ _ (hp s hs h hh)] at e1
    apply Units.ext
    rw [← smul_cancel _ e1]
    congr 1
    group)
  exact ⟨c, prop_of _ _ c hc'⟩

lemma rep_mul_of_notMem_notMem (hA : ∀ a, a ∉ Γ₀ → ∀ b, b ∉ Γ₀ → a * b ∈ Γ₀)
    (hρ : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, ρ (a * b) = ρ a * ρ b)
    (hl : ∀ s g, g ∈ Γ₀ → lam (s * g * s⁻¹) = lam g)
    (hc : ∀ M : Matrix (Fin n) (Fin n) K, (∀ g ∈ Γ₀, M * (ρ g).val = (ρ g).val * M) → ∃ c : K, M = c • 1)
    (hp : ∀ s, s ∉ Γ₀ → ∀ g ∈ Γ₀, (ρ (s * g * s⁻¹)).val =
      (lam g : K) • (J s * T (ρ g) * (J s)⁻¹).val)
    {s s' : Γ} (hs : s ∉ Γ₀) (hs' : s' ∉ Γ₀) :
    ∃ c : K, (ρ (s * s')).val = c • (J s * T (J s')).val := by
  have hss := hA s hs s' hs'
  obtain ⟨c, hc'⟩ := hc ((J s * T (J s'))⁻¹ * ρ (s * s')).val (fun h hh => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    apply N_comm
    have hk := normal_mem hA hs' hh
    have e0 := rho_conj hρ hss hh
    have e3 : s * s' * h * (s * s')⁻¹ = s * (s' * h * s'⁻¹) * s⁻¹ := by group
    have e1 := hp s hs _ hk
    have e4 := T_scal _ _ _ (hp s' hs' h hh)
    rw [T_mul, T_mul, T_inv, T_T] at e4
    have e5 := conj_smul (J s) _ _ _ e4
    rw [e5, hl s' h hh, smul_smul] at e1
    rw [← e0, e3]
    apply Units.ext
    rw [e1]
    simp only [Units.mul_inv, one_smul]
    congr 1
    group)
  exact ⟨c, prop_of _ _ c hc'⟩

end AD

lemma comm_of_conj (A B : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (h : A.val * M * (A⁻¹).val = B.val * M * (B⁻¹).val) :
    (B⁻¹ * A).val * M = M * (B⁻¹ * A).val := by
  calc (B⁻¹ * A).val * M = (B⁻¹).val * (A.val * M * (A⁻¹).val) * A.val := by
        simp [mul_assoc]
    _ = (B⁻¹).val * (B.val * M * (B⁻¹).val) * A.val := by rw [h]
    _ = M * (B⁻¹ * A).val := by simp [mul_assoc]

lemma unit_of (hn : 0 < n) (A B : GL (Fin n) K) (c : K) (h : A.val = c • B.val) :
    ∃ u : Kˣ, A.val = (u : K) • B.val := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h
  exact ⟨Units.mk0 c hc, h⟩

lemma sc1 (hn : 0 < n) (A B : GL (Fin n) K) (h : inn A.val = inn B.val) :
    ∃ c : Kˣ, A.val = (c : K) • B.val := by
  obtain ⟨c, hc⟩ := scal_all (B⁻¹ * A).val (fun M => comm_of_conj A B M (by
    have := congrFun h M
    rwa [inn_val_eq_conj, inn_val_eq_conj] at this))
  exact unit_of hn _ _ c (prop_of _ _ c hc)

lemma sc2 (hn : 0 < n) (A B : GL (Fin n) K) (h : out A.val = out B.val) :
    ∃ c : Kˣ, A.val = (c : K) • B.val := by
  obtain ⟨c, hc⟩ := scal_all (B⁻¹ * A).val (fun M => comm_of_conj A B M (by
    have := congrFun h Mᵀ
    rw [out_gl, out_gl, neg_inj, transpose_transpose] at this
    exact this))
  exact unit_of hn _ _ c (prop_of _ _ c hc)

lemma sc3 (hn : 0 < n) (h2 : (2 : K) ≠ 0) (A J : GL (Fin n) K) : inn A.val ≠ out J.val := by
  intro h
  have e := congrFun h 1
  rw [inn_val_eq_conj, out_gl] at e
  simp only [mul_one, transpose_one, Units.mul_inv] at e
  have e' := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.one_apply_eq, Matrix.neg_apply] at e'
  exact h2 (by linear_combination e')

lemma sc4 (hn : 0 < n) (h2 : (2 : K) ≠ 0) (ho : Odd n) (J : GL (Fin n) K)
    (h : out J.val ∘ out J.val = id) : J.valᵀ = J.val := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [out_out] at h
  have h1 : inn (J * T J).val = inn (1 : GL (Fin n) K).val := by
    rw [h]; funext M; simp [inn]
  obtain ⟨k, hk⟩ := sc1 hn _ _ h1
  have e : J.val = (k : K) • J.valᵀ := by
    have : J.val = (J * T J).val * ((T J)⁻¹).val := by rw [← Units.val_mul]; simp
    calc J.val = (J * T J).val * ((T J)⁻¹).val := this
      _ = (k : K) • J.valᵀ := by rw [hk, T_inv_val]; simp
  have et : J.valᵀ = (k : K) • J.val := by
    have := congrArg transpose e
    simpa using this
  have hk2 : (k : K) * k = 1 := by
    have e2 : (1 : K) • J.val = ((k : K) * k) • J.val := by
      rw [one_smul, ← smul_smul, ← et, ← e]
    by_contra hne
    have : (1 - (k : K) * k) • J.val = 0 := by rw [sub_smul, ← e2, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hne (by linear_combination -h0)
    · exact J.ne_zero h0
  have hdet : J.val.det ≠ 0 := by
    intro h0
    have := Matrix.det_mul J.val (J⁻¹).val
    rw [Units.mul_inv, det_one, h0, zero_mul] at this
    exact one_ne_zero this
  rcases mul_self_eq_one_iff.mp hk2 with h1 | h1
  · rw [et, h1]; simp
  · exfalso
    have e3 : J.val = -J.valᵀ := by rw [h1] at e; simpa using e
    have e4 := congrArg Matrix.det e3
    rw [Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin, ho.neg_one_pow] at e4
    have : (2 : K) * J.val.det = 0 := by linear_combination e4
    exact (mul_ne_zero h2 hdet) this

end DworkFamily.C.InnerOuterScalars

namespace DworkFamily.C
open DworkFamily.C.InnerOuterScalars

theorem ad : AdjointExtensionIndexTwo := by
  intro n K _ Γ _ Γ₀ ρ lam J hA hρ _ hl hc hp0 a b
  have hp : ∀ s, s ∉ Γ₀ → ∀ g ∈ Γ₀, (ρ (s * g * s⁻¹)).val =
      (lam g : K) • (J s * T (ρ g) * (J s)⁻¹).val := hp0
  by_cases ha : a ∈ Γ₀ <;> by_cases hb : b ∈ Γ₀
  · rw [if_pos (Γ₀.mul_mem ha hb), if_pos ha, if_pos hb, hρ a ha b hb, innerConj_mul_eq_comp]
  · have hab : a * b ∉ Γ₀ := fun H => hb (by simpa using Γ₀.mul_mem (Γ₀.inv_mem ha) H)
    rw [if_neg hab, if_pos ha, if_neg hb, innerAut_comp_outerAut]
    obtain ⟨c, h⟩ := polarisation_mul_of_mem_notMem hA hρ hc hp hb ha
    exact out_congr _ _ c h
  · have hab : a * b ∉ Γ₀ := fun H => ha (by simpa using Γ₀.mul_mem H (Γ₀.inv_mem hb))
    rw [if_neg hab, if_neg ha, if_pos hb, out_comp_inn]
    obtain ⟨c, h⟩ := polarisation_mul_of_notMem_mem hρ hl hc hp ha hb
    exact out_congr _ _ c h
  · rw [if_pos (hA a ha b hb), if_neg ha, if_neg hb, out_out]
    obtain ⟨c, h⟩ := rep_mul_of_notMem_notMem hA hρ hl hc hp ha hb
    exact innerAut_eq_of_eq_smul _ _ c h

theorem scale₃ : InnerOuterActionScalars := by
  intro n K _ A B J J' hn
  exact ⟨sc1 hn A B, sc2 hn J J', fun h2 => sc3 hn h2 A J, fun h2 ho h => sc4 hn h2 ho J h⟩

end DworkFamily.C
end
end
section
open Matrix
noncomputable section
namespace DworkFamily.C

theorem sym : PolarisationFormCongruence := by
  intro p _ K _ _ _ n f J J' hp hf hn sJ sJ' hJ hJ' dJ dJ'
  let k : Subfield K := (iterateFrobenius K p f).eqLocusField (RingHom.id K)
  have hk : ∀ x : K, x ∈ k ↔ x ^ p ^ f = x := fun x => Iff.rfl
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  have hfin : Finite k := by
    have h0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot h0).subset ?_)
    intro x hx
    have := (hk x).1 hx
    simp [Polynomial.IsRoot, this]
  let _ : Fintype k := Fintype.ofFinite k
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have h3 : (2 : K) = 0 := by
      have := congrArg k.subtype h
      rwa [map_ofNat, map_zero] at this
    have h4 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h3
    have h5 := (CharP.cast_eq_zero_iff K p 2).1 h4
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h5)
  let J₀ : Matrix (Fin n) (Fin n) k := fun i j => ⟨J i j, (hk _).2 (sJ i j)⟩
  let J₀' : Matrix (Fin n) (Fin n) k := fun i j => ⟨J' i j, (hk _).2 (sJ' i j)⟩
  have m₀ : k.subtype.mapMatrix J₀ = J := by ext i j; rfl
  have m₀' : k.subtype.mapMatrix J₀' = J' := by ext i j; rfl
  have t₀ : J₀ᵀ = J₀ := by
    ext i j
    exact congrFun (congrFun hJ i) j
  have t₀' : J₀'ᵀ = J₀' := by
    ext i j
    exact congrFun (congrFun hJ' i) j
  have d₀ : J₀.det ≠ 0 := by
    intro h
    apply dJ
    rw [← m₀, ← RingHom.map_det, h, map_zero]
  have d₀' : J₀'.det ≠ 0 := by
    intro h
    apply dJ'
    rw [← m₀', ← RingHom.map_det, h, map_zero]
  obtain ⟨Y, μ, hY, hμ, e⟩ := SymmetricFormCongruence.sym_fin h2 hn J₀ J₀' t₀ t₀' d₀ d₀'
  refine ⟨k.subtype.mapMatrix Y, (μ : K), fun i j => (hk _).1 (Y i j).2, ?_, ?_, (hk _).1 μ.2, ?_⟩
  · rw [← RingHom.map_det]
    simpa using hY
  · simpa using hμ
  · have e2 : k.subtype.mapMatrix Y * k.subtype.mapMatrix J₀ * k.subtype.mapMatrix Yᵀ
        = k.subtype.mapMatrix (μ • J₀') := by rw [← map_mul, ← map_mul, e]
    have e3 : k.subtype.mapMatrix (μ • J₀') = (μ : K) • J' := by
      rw [← m₀']
      ext i j
      simp
    rw [← e3, ← e2, m₀]
    rfl

end DworkFamily.C
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
namespace ProjectiveNormaliserDeterminant
variable {n : ℕ} {K : Type} [Field K]

abbrev sc (n : ℕ) (K : Type) [Field K] : Kˣ →* GL (Fin n) K := Matrix.GeneralLinearGroup.scalar (Fin n)

theorem sc_val (a : Kˣ) : (sc n K a).val = (a : K) • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply]

theorem sc_central (a : Kˣ) (g : GL (Fin n) K) : sc n K a * g = g * sc n K a := by
  have h : sc n K a ∈ Subgroup.center (GL (Fin n) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨a, rfl⟩
  exact (Subgroup.mem_center_iff.mp h g).symm

theorem innerAut_val_apply (g : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    inn g.val M = g.val * M * (g⁻¹).val := by
  simp [inn, Matrix.coe_units_inv]

theorem inn_sc_mul (c : Kˣ) (B : GL (Fin n) K) : inn (sc n K c * B).val = inn B.val := by
  funext M
  rw [innerAut_val_apply, innerAut_val_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, sc_val, ← map_inv, sc_val]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem exists_eq_sc_mul_of_inn_eq (A B : GL (Fin n) K) (h : inn A.val = inn B.val) :
    ∃ c : Kˣ, A = sc n K c * B := by
  have hc : B⁻¹ * A ∈ Subgroup.center (GL (Fin n) K) := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    have h1 : A * g * A⁻¹ = B * g * B⁻¹ := by
      apply Units.ext
      have := congrFun h g.val
      rw [innerAut_val_apply, innerAut_val_apply] at this
      simpa using this
    calc g * (B⁻¹ * A) = B⁻¹ * (B * g * B⁻¹) * A := by group
      _ = B⁻¹ * (A * g * A⁻¹) * A := by rw [h1]
      _ = _ := by group
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, ?_⟩
  rw [sc_central, show sc n K c = B⁻¹ * A from hc]
  group

theorem exists_sc_of_val (hn : 0 < n) (g : GL (Fin n) K) (a : K)
    (h : g.val = a • (1 : Matrix (Fin n) (Fin n) K)) : ∃ c : Kˣ, g = sc n K c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact g.ne_zero h
  refine ⟨Units.mk0 a ha, Units.ext ?_⟩
  rw [h, sc_val]; rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p]

def Phi (n : ℕ) (K : Type) [Field K] [CharP K p] : GL (Fin n) K →* GL (Fin n) K :=
  Units.map ((frobenius K p).mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K).toMonoidHom

theorem Phi_apply (g : GL (Fin n) K) (i j : Fin n) : (Phi p n K g).val i j = g.val i j ^ p := by
  simp [Phi, frobenius_def]

theorem fix_iff (g : GL (Fin n) K) : Fix p g.val ↔ Phi p n K g = g := by
  constructor
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [Phi_apply, h])
  · intro h i j
    rw [← Phi_apply, h]

theorem Phi_sc (a : Kˣ) : Phi p n K (sc n K a) = sc n K (a ^ p) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  apply Units.ext
  ext i j
  rw [Phi_apply, sc_val, sc_val]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, hp]

theorem det_sc (a : Kˣ) : Matrix.GeneralLinearGroup.det (sc n K a) = a ^ n := by
  apply Units.ext
  simp

theorem root [IsAlgClosed K] (a : Kˣ) : ∃ μ : Kˣ, μ ^ p * a = μ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a⁻¹ : Kˣ) : K) (n := p - 1) (by omega)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact (a⁻¹).ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  have h1 : (Units.mk0 z hz0) ^ (p - 1) = a⁻¹ := Units.ext (by simpa using hz)
  have h2 : (Units.mk0 z hz0) ^ p = (Units.mk0 z hz0) ^ (p - 1) * Units.mk0 z hz0 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h2, h1]
  simp [mul_comm]
end ProjectiveNormaliserDeterminant

open ProjectiveNormaliserDeterminant in
theorem prj : ProjectiveConjugacyRational := by
  intro p _ K _ _ _ n H _ π₁ π₂ Z hn hcop hP hQ hC hZ
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨Z', hZ', hfin⟩ := ProjectiveNormaliserDeterminant.core (sc n K) sc_central (Phi p n K) p n (Phi_sc p)
    Matrix.GeneralLinearGroup.det det_sc (fun h => π₁ h) (fun h => π₂ h) Z hp hn hcop
    (fun h => (fix_iff p _).mp (hP h))
    (fun h => by
      obtain ⟨μ, hμ⟩ := hQ h
      have h1 : Fix p (sc n K μ * π₂ h).val := by
        rw [Units.val_mul, sc_val]; simpa using hμ
      have h2 := (fix_iff p _).mp h1
      rw [map_mul, Phi_sc] at h2
      refine ⟨(μ ^ p)⁻¹ * μ, ?_⟩
      change Phi p n K (π₂ h) = sc n K ((μ ^ p)⁻¹ * μ) * π₂ h
      rw [map_mul, map_inv, mul_assoc, ← h2]
      group)
    (fun V hV => by
      obtain ⟨a, ha⟩ := hC V.val (fun h => by
        have := congrArg Units.val (hV h)
        simpa using this)
      exact exists_sc_of_val hn V a ha)
    (fun h => exists_eq_sc_mul_of_inn_eq _ _ (by simpa using hZ h))
    (root p)
  refine ⟨Z', (fix_iff p _).mpr hZ', fun h => ?_⟩
  obtain ⟨c, hc⟩ := hfin h
  have := inn_sc_mul c (Z' * π₁ h * Z'⁻¹)
  rw [← hc] at this
  simpa using this
end DworkFamily.C
end
end
section
open Matrix
noncomputable section
namespace DworkFamily.C.BrauerNesbittIrreducible₂
variable {K : Type} [Field K] {n : ℕ} {H : Type} [Group H]

lemma burnside_span_eq_top₂ [IsAlgClosed K] (hn : 0 < n) (ρ : H →* GL (Fin n) K)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ h, ∀ v ∈ V, (ρ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    Submodule.span K (Set.range fun g => (ρ g).val) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Subalgebra K (Module.End K (Fin n → K)) :=
    Algebra.adjoin K (Set.range fun g => Matrix.toLin' (ρ g).val)
  have hS : ∀ g, Matrix.toLin' (ρ g).val ∈ S := fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have : IsSimpleModule S (Fin n → K) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases hirr (V.restrictScalars K) (fun g v hv => V.smul_mem ⟨_, hS g⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin n → K)) (Fin n → K) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have key : ∀ f : Module.End K (Fin n → K), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin n → K)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := schur hn ρ hirr (LinearMap.toMatrix' (c.restrictScalars K)) fun g => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g, ∀ Y ∈ Submodule.span K (Set.range fun g => (ρ g).val),
      (ρ g).val * Y ∈ Submodule.span K (Set.range fun g => (ρ g).val) := fun g Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', rfl⟩ := hx
                  exact Submodule.subset_span ⟨g * g', by simp⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ Submodule.span K (Set.range fun g => (ρ g).val) :=
    Submodule.subset_span ⟨1, by simp⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span K (Set.range fun g => (ρ g).val),
      LinearMap.toMatrix' f * Y ∈ Submodule.span K (Set.range fun g => (ρ g).val) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; simpa using hmul g
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

lemma core {R : Type} [Ring R] [Algebra K R] (hn : 0 < n) (hc : ∀ k : ℕ, 0 < k → k ≤ n → (k : K) ≠ 0)
    (π₁ π₂ : R →ₐ[K] Matrix (Fin n) (Fin n) K) (hs : Function.Surjective π₁)
    (htr : ∀ x, (π₁ x).trace = (π₂ x).trace)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ x, ∀ v ∈ V, π₁ x *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ Y : GL (Fin n) K, ∀ x, Y.val * π₁ x = π₂ x * Y.val := by
  obtain ⟨v, hv0, hv⟩ := common_ker hn ((LinearMap.ker π₁.toLinearMap).map π₂.toLinearMap)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨x * y, ?_, by simp⟩
      have hx' : π₁ x = 0 := hx
      simp [hx'])
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : π₁ x = 0 := hx
      refine nil_of_tr hc _ fun k hk => ?_
      show ((π₂ x) ^ k).trace = 0
      rw [← map_pow, ← htr, map_pow, hx', zero_pow hk.ne', Matrix.trace_zero])
  have hv' : ∀ d, π₁ d = 0 → π₂ d *ᵥ v = 0 := fun d hd => hv _ ⟨d, hd, rfl⟩
  choose e he using fun ij : Fin n × Fin n => hs (Matrix.single ij.1 ij.2 (1 : K))
  obtain ⟨i₀, hi₀⟩ : ∃ i, π₂ (e (i, i)) *ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    have h0 := hv' (∑ i, e (i, i) - 1) (by
      simp only [map_sub, map_sum, he, map_one]
      rw [sub_eq_zero]
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a (fun c _ hc => by simp [Matrix.single_apply, hc]) (by simp)]
      simp [Matrix.single_apply, Matrix.one_apply])
    simpa [Matrix.sub_mulVec, Matrix.sum_mulVec, hall] using h0
  set y : Fin n → Fin n → K := fun j => π₂ (e (j, i₀)) *ᵥ v with hy
  set Y : Matrix (Fin n) (Fin n) K := Matrix.of fun a j => y j a with hY
  have col : ∀ w, Y *ᵥ w = ∑ k, w k • y k := fun w => by
    ext a
    simp [Matrix.mulVec, dotProduct, hY, Finset.sum_apply, mul_comm]
  have inter : ∀ x, Y * π₁ x = π₂ x * Y := fun x => by
    have h : ∀ j, ∑ k, π₁ x k j • y k = π₂ x *ᵥ y j := fun j => by
      have h0 := hv' (∑ k, π₁ x k j • e (k, i₀) - x * e (j, i₀)) (by
        simp only [map_sub, map_sum, map_smul, map_mul, he]
        rw [sub_eq_zero]
        ext a b
        by_cases hb : i₀ = b <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, hb])
      simp only [map_sub, map_sum, map_smul, map_mul, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec] at h0
      exact sub_eq_zero.1 h0
    ext a j
    have := congrFun (h j) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    have e2 : (π₂ x * Y) a j = (π₂ x *ᵥ y j) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hY]
    rw [e2, ← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hker := hirr (LinearMap.ker Y.mulVecLin) fun x w hw => by
    have hw' : Y *ᵥ w = 0 := hw
    show Y *ᵥ (π₁ x *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, inter, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
  have hy0 : y i₀ ≠ 0 := hi₀
  rcases hker with h0 | h1
  · have inj : Function.Injective Y.mulVec := by
      have := LinearMap.ker_eq_bot.1 h0
      exact this
    obtain ⟨U, hU⟩ := Matrix.mulVec_injective_iff_isUnit.1 inj
    exact ⟨U, fun x => by rw [hU]; exact inter x⟩
  · exfalso
    have : Pi.single i₀ (1 : K) ∈ LinearMap.ker Y.mulVecLin := h1 ▸ Submodule.mem_top
    have h2 : Y *ᵥ Pi.single i₀ (1 : K) = 0 := this
    rw [col] at h2
    apply hy0
    simpa [Pi.single_apply] using h2

end DworkFamily.C.BrauerNesbittIrreducible₂

namespace DworkFamily.C
open DworkFamily.C.BrauerNesbittIrreducible₂

theorem brauerNesbittIrreducibleCase_holds : BrauerNesbittIrreducibleCase := by
  intro K _ _ n H _ ρ₁ ρ₂ hch htr hirr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun h => ?_⟩
    ext i
    exact i.elim0
  have hc : ∀ k : ℕ, 0 < k → k ≤ n → (k : K) ≠ 0 := fun k hk hkn h0 => by
    have hd : ringChar K ∣ k := (CharP.cast_eq_zero_iff K (ringChar K) k).1 h0
    rcases hch with h | h
    · rw [h] at hd
      exact hk.ne' (Nat.eq_zero_of_zero_dvd hd)
    · exact absurd (Nat.le_of_dvd hk hd) (by omega)
  let F : (H →* GL (Fin n) K) → (MonoidAlgebra K H →ₐ[K] Matrix (Fin n) (Fin n) K) := fun ρ =>
    MonoidAlgebra.lift K (Matrix (Fin n) (Fin n) K) H ((Units.coeHom _).comp ρ)
  have hF : ∀ ρ h, F ρ (MonoidAlgebra.single h 1) = (ρ h).val := fun ρ h => by
    simp [F, MonoidAlgebra.lift_single]
  have hsurj : Function.Surjective (F ρ₁) := by
    have hspan := burnside_span_eq_top₂ hn ρ₁ hirr
    have hle : Submodule.span K (Set.range fun g => (ρ₁ g).val) ≤ LinearMap.range (F ρ₁).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, hF ρ₁ g⟩
    rw [hspan, top_le_iff] at hle
    exact LinearMap.range_eq_top.1 hle
  have htr' : ∀ x, (F ρ₁ x).trace = (F ρ₂ x).trace := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, ha, hb]
    | single h c =>
      have e : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : K) := by simp
      rw [e, map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hF, hF, htr]
  obtain ⟨Y, hY⟩ := core hn hc (F ρ₁) (F ρ₂) hsurj htr' fun V hV => hirr V fun h v hv => by
    have := hV (MonoidAlgebra.single h 1) v hv
    rwa [hF] at this
  refine ⟨Y, fun h => ?_⟩
  have := hY (MonoidAlgebra.single h 1)
  rw [hF, hF] at this
  have e : Y * ρ₁ h = ρ₂ h * Y := Units.ext this
  rw [e, mul_inv_cancel_right]

end DworkFamily.C
end
end
