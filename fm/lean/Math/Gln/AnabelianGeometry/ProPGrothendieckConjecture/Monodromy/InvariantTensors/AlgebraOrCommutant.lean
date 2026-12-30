import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.TriangleIdentity

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset
section
variable {R S m : Type} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m]
def pr : ((Fin 4 → m) → R) →ₗ[R] Matrix m m R →ₗ[R] Matrix m m R := .mk₂ R (fun D b => of fun i j => ∑ l, ∑ l', D ![i, j, l, l'] * b l' l) (fun _ _ _ => by ext; simp [add_mul, sum_add_distrib]) (fun _ _ _ => by ext; simp [mul_sum, mul_assoc])
  (fun _ _ _ => by ext; simp [mul_add, sum_add_distrib]) fun _ _ _ => by ext; simp [mul_sum, mul_left_comm]
theorem projector_single (D : (Fin 4 → m) → R) (i j l l') : pr D (single l' l 1) i j = D ![i, j, l, l'] := by simp [pr, single, ite_and]
theorem projector_map₂ (ε : R →+* S) (D : (Fin 4 → m) → R) (b) : (pr D b).map ε = pr (ε ∘ D) (b.map ε) := by ext; simp [pr]
theorem pr_tn_mulVec_eq_mul (A B C E : Matrix m m R) (D b) : pr (tn ![A, Bᵀ, C, Eᵀ] *ᵥ D) b = A * pr D (E * b * C) * B := by
  have h (τ : Fin 4 → m → R) (b) : pr (pu τ) b = (τ 3 ᵥ* b ⬝ᵥ τ 2) • vecMulVec (τ 0) (τ 1) := by
    ext; simp [pr, pu, Fin.prod_univ_four, vecMul, dotProduct, sum_mul, vecMulVec_apply]; ac_rfl
  refine DFunLike.congr_fun ((Pi.basisFun R _).ext (f₁ := pr.flip b ∘ₗ mulVecLin _) (f₂ := .mulRight R B ∘ₗ .mulLeft R A ∘ₗ pr.flip _) fun s => ?_) D
  rw [show Pi.basisFun R _ s = pu fun j => Pi.single (s j) 1 from funext fun s' => by simp [pu, Pi.single_apply, prod_ite_zero, funext_iff]]
  generalize (fun j => Pi.single (s j) (1 : R) : Fin 4 → m → R) = τ
  simp [tn_mulVec_pu, h, mul_vecMulVec, vecMulVec_mul, mulVec_transpose, dotProduct_mulVec]
def ca (D : (Fin 4 → m) → R) : Matrix m m R →ₗ[R] Matrix m m R := ∑ s : m × m, .mulRight R (single s.1 s.2 1) ∘ₗ .mulLeft R (pr D (single s.2 s.1 1))
theorem ca_single_apply (D : (Fin 4 → m) → R) (i j l l') : ca D (single l l' 1) i j = D ![i, l, l', j] := by
  simp [ca, Fintype.sum_prod_type, Matrix.sum_apply, mul_apply, projector_single, single_apply, ite_and]
def IsAlgebraProjector (ν μ : R) (D : (Fin 4 → m) → R) : Prop := (∀ i j l l', D ![i, j, l, l'] = D ![l, l', i, j]) ∧ ∀ b, (b = 1 ∨ ∃ i j l l', b = pr D (single i j 1) * pr D (single l l' 1)) → ν • pr D b = μ • b
theorem isAlgebraProjector_map (ε : R →+* S) {ν μ : R} {D : (Fin 4 → m) → R} : (IsAlgebraProjector ν μ D → IsAlgebraProjector (ε ν) (ε μ) (ε ∘ D)) ∧ (Function.Injective ε → IsAlgebraProjector (ε ν) (ε μ) (ε ∘ D) → IsAlgebraProjector ν μ D) := by
  have e (i j l l') : pr (ε ∘ D) (single i j 1) * pr (ε ∘ D) (single l l' 1) = (pr D (single i j 1) * pr D (single l l' 1)).map ε := by simp [Matrix.map_mul, projector_map₂]
  have f (b) : ε ν • pr (ε ∘ D) (b.map ε) = ε μ • b.map ε ↔ (ν • pr D b).map ε = (μ • b).map ε := by simp only [← projector_map₂, ← Matrix.ext_iff]; simp
  have o := (Matrix.map_one (n := m) ε ε.map_zero ε.map_one).symm
  refine ⟨fun h => ⟨fun _ _ _ _ => congrArg ε (h.1 ..), ?_⟩, fun i h => ⟨fun _ _ _ _ => i (h.1 ..), fun b q => map_injective i ((f b).1 (h.2 _ (q.imp (by rintro rfl; exact o.symm) (by rintro ⟨i, j, l, l', rfl⟩; exact ⟨_, _, _, _, (e ..).symm⟩))))⟩⟩
  rintro _ (rfl | ⟨i, j, l, l', rfl⟩)
  exacts [by rw [o, f, h.2 _ (.inl rfl)], by rw [e, f, h.2 _ (.inr ⟨_, _, _, _, rfl⟩)]]
end
variable {k m E : Type} [Field k] [Fintype m] [DecidableEq m] {D : (Fin 4 → m) → k}
theorem scaledAlgebra_isContinuousActionFixing {ν μ ν' μ' : k} (h : IsAlgebraProjector ν μ D) (c : k) (o : ν ≠ 0) (e : ν' * c * μ = ν * μ') : IsAlgebraProjector ν' μ' (c • D) := ⟨fun _ _ _ _ => congrArg (c * ·) (h.1 ..), fun b q => smul_right_injective _ o (by
  have : ν • pr D b = μ • b := by
    obtain rfl | ⟨i, j, l, l', rfl⟩ := q
    exacts [h.2 _ (.inl rfl), by simp only [map_smul, LinearMap.smul_apply, smul_mul_smul_comm]; rw [smul_comm, h.2 _ (.inr ⟨_, _, _, _, rfl⟩), smul_comm]]
  simp only [map_smul, LinearMap.smul_apply, smul_comm ν, this, smul_smul, ← mul_assoc, e, mul_comm])⟩
variable [CharZero k] [AddCommGroup E] [Module k E] {p q : E →ₗ[k] m → k} {u₀ v₀ : E}
theorem vecMulVec_mem_of_ne_zero {B : Submodule k (Matrix m m k)} {l : E →ₗ[k] k} (o : l v₀ ≠ 0) (h : ∀ u, l u ≠ 0 → vecMulVec (p u) (q u) ∈ B) (u) : vecMulVec (p u) (q u) ∈ B := by_contra fun z => by
  have e : l u = 0 := by_contra fun n => z (h u n)
  refine z ((B.smul_mem_iff (two_ne_zero' k)).1 (Set.mem_of_eq_of_mem ?_ (B.sub_mem (B.add_mem (h (v₀ + u) (by simpa [e])) (h (v₀ - u) (by simpa [e]))) (B.smul_mem 2 (h v₀ o)))))
  ext; simp [vecMulVec_apply]; ring
omit [CharZero k] [DecidableEq m] in
theorem vecMulVec_mem_of_mul_closed {B : Submodule k (Matrix m m k)} (c : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (o : q u₀ ⬝ᵥ p v₀ = 1) (h : ∀ u, vecMulVec (p u) (q u) ∈ B) (u v) : vecMulVec (p u) (q v) ∈ B := by
  have a (u v) (n : q u ⬝ᵥ p v ≠ 0) : vecMulVec (p u) (q v) ∈ B := (B.smul_mem_iff n).1 (by simpa [vecMulVec_mul_vecMulVec] using c _ (h u) _ (h v))
  have b (u v) (n : q u ⬝ᵥ p v₀ ≠ 0) : vecMulVec (p u) (q v) ∈ B := by_contra fun z => z (by simpa [vecMulVec_add] using B.sub_mem (a u (v₀ + v) (by simpa [not_not.1 (mt (a u v) z)])) (a u v₀ n))
  exact by_contra fun z => z (by simpa [add_vecMulVec] using B.sub_mem (b (u₀ + u) v (by simp [not_not.1 (mt (b u v) z), o])) (b u₀ v (by simp [o])))
theorem algebra_or_commutant_large (h : IsAlgebraProjector 1 1 D) (al : ∀ u v, q u ⬝ᵥ p v = -(q v ⬝ᵥ p u)) (o : q u₀ ⬝ᵥ p v₀ = 1) (t : ∀ v θ, θ = vecMulVec (p v) (q v) ∨ -θ = vecMulVec (p v) (q v) → tn ![1 + θ, (1 - θ)ᵀ, 1 + θ, (1 - θ)ᵀ] *ᵥ D = D) :
    ∃ f ∈ [pr D, ca D], ∀ u v, vecMulVec (p u) (q v) ∈ LinearMap.range f := by
  have sy (b c) : (pr D b * c).trace = (b * pr D c).trace := by
    simp only [trace, Matrix.diag, mul_apply, pr, LinearMap.mk₂_apply, of_apply, sum_mul, mul_sum, ← sum_product']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.2, x.2.2.1, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp [h.1 x.1]; ring
  have o1 : pr D 1 = 1 := by simpa using h.2 _ (.inl rfl)
  have mu (b c) : pr D (pr D b * pr D c) = pr D b * pr D c := DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.ext_basis (stdBasis k m m) (stdBasis k m m) (B := ((LinearMap.mul k _).compl₁₂ (pr D) (pr D)).compr₂ (pr D)) (B' := (LinearMap.mul k _).compl₁₂ (pr D) (pr D))
    fun ⟨_, _⟩ ⟨_, _⟩ => by simpa [stdBasis_eq_single] using h.2 _ (.inr ⟨_, _, _, _, rfl⟩)) b) c
  let A := LinearMap.range (pr D)
  have fx : ∀ a ∈ A, pr D a = a := by rintro _ ⟨a, rfl⟩; simpa [o1] using mu a 1
  have cl : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, mu a b⟩
  have nd (a) (i : a ∈ A) (z : ∀ b ∈ A, (a * b).trace = 0) : a = 0 := ext_iff_trace_mul_right.2 fun b => by rw [← fx a i, sy, z _ ⟨_, rfl⟩, zero_mul, trace_zero]
  have st (v θ) (e : θ = vecMulVec (p v) (q v)) (a) (i : a ∈ A) : θ * a * θ ∈ A ∧ θ * a - a * θ ∈ A := by
    have z : θ * θ = 0 := by simp [e, vecMulVec_mul_vecMulVec, CharZero.eq_neg_self_iff.1 (al v v)]
    have w (θ) (z : θ * θ = 0) (e) : (1 + θ) * a * (1 - θ) ∈ A := ⟨(1 + θ) * a * (1 - θ), by
      have : (1 - θ) * (1 + θ) = 1 := by simp [sub_mul, mul_add, z]
      conv_lhs => rw [← t v θ e, pr_tn_mulVec_eq_mul, ← mul_assoc, ← mul_assoc, this, one_mul, mul_assoc a, this, mul_one, fx a i]⟩
    have w1 := w θ z (.inl e)
    have w2 := w (-θ) (by simpa using z) (.inr (by simpa using e))
    exact ⟨(A.smul_mem_iff (two_ne_zero' k)).1 (Set.mem_of_eq_of_mem (by rw [two_smul]; noncomm_ring) (A.sub_mem (A.add_mem i i) (A.add_mem w1 w2))), (A.smul_mem_iff (two_ne_zero' k)).1 (Set.mem_of_eq_of_mem (by rw [two_smul]; noncomm_ring) (A.sub_mem w1 w2))⟩
  have tr (u v) (a : Matrix m m k) : (vecMulVec (p u) (q v) * a).trace = q v ᵥ* a ⬝ᵥ p u := by rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm]
  have s1 (v a) (i : a ∈ A) (n : q v ᵥ* a ⬝ᵥ p v ≠ 0) : vecMulVec (p v) (q v) ∈ A := (A.smul_mem_iff n).1 (by simpa only [vecMulVec_mul (p v) (q v) a, vecMulVec_mul_vecMulVec, vecMulVec_smul] using (st v _ rfl a i).1)
  by_cases c : ∃ a ∈ A, ∃ v, q u₀ ⬝ᵥ p v ≠ 0 ∧ q v ᵥ* a ⬝ᵥ p v ≠ 0
  · obtain ⟨a, i, v, n, n'⟩ := c
    exact ⟨_, .head _, vecMulVec_mem_of_mul_closed cl o (vecMulVec_mem_of_ne_zero (l := dotProductBilin k k (q v) ∘ₗ p) (v₀ := u₀) (by simpa [al v]) fun u z => s1 u _ (s1 v a i n') (by simpa [vecMul_vecMulVec, al u] using z))⟩
  have z (a) (i : a ∈ A) : ∀ v, (vecMulVec (p v) (q v) * a).trace = 0 := vecMulVec_mem_of_ne_zero (B := LinearMap.ker (traceLinearMap m k k ∘ₗ .mulRight k a)) (l := dotProductBilin k k (q u₀) ∘ₗ p) (v₀ := v₀) (by simp [o]) fun v n => (tr ..).trans (by_contra fun n' => c ⟨a, i, v, n, n'⟩)
  have cm := vecMulVec_mem_of_mul_closed (B := (Subalgebra.centralizer k (A : Set (Matrix m m k))).toSubmodule) (fun _ i _ j => Subalgebra.mul_mem _ i j) o fun v a i => (sub_eq_zero.1 (nd _ (st v _ rfl a i).2 fun b j => by
    rw [sub_mul, trace_sub, mul_assoc, z _ (cl _ i _ j), mul_assoc, trace_mul_comm, mul_assoc, z _ (cl _ j _ i), sub_self])).symm
  obtain ⟨e, he⟩ : ∃ e, e = vecMulVec (p v₀) (q u₀) := ⟨_, rfl⟩
  have sc (u v a) (i : a ∈ A) : vecMulVec (p u) (q v) * a = (e * a).trace • vecMulVec (p u) (q v) := by
    have := congrArg (q u₀ ᵥ* ·) (cm v₀ v a i)
    simp only [← vecMul_vecMul, vecMul_vecMulVec, o, one_smul] at this
    rw [vecMulVec_mul, ← this, he, tr, vecMulVec_smul]
  have n : (e * pr D e).trace ≠ 0 := fun n => by
    have := (isNilpotent_trace_of_isNilpotent ⟨2, (sq _).trans (nd _ (cl _ ⟨e, rfl⟩ _ ⟨e, rfl⟩) fun b j => by rw [mul_assoc, sy, fx _ (cl _ ⟨e, rfl⟩ _ j), ← mul_assoc, show e * pr D e = 0 by simpa [← he, n] using sc v₀ u₀ _ ⟨e, rfl⟩]; simp)⟩).eq_zero
    rw [← mul_one (pr D e), sy, o1, he, tr, vecMul_one, o] at this
    exact one_ne_zero this
  refine ⟨_, .tail _ (.head _), fun u v => (Submodule.smul_mem_iff _ n).1 ⟨vecMulVec (p u) (q v), ?_⟩⟩
  rw [← sc _ _ _ ⟨e, rfl⟩, matrix_eq_sum_single (pr D e), ← sum_product', mul_sum, ca, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => (congrArg (· * _) ((cm u v _ ⟨_, rfl⟩).trans (sc _ _ _ ⟨_, rfl⟩))).trans ?_
  rw [← sy, trace_mul_single, smul_mul_assoc, ← mul_smul_comm, smul_single]
  simp
end ProPGrothendieck.MonodromyTensorLemmas.K
