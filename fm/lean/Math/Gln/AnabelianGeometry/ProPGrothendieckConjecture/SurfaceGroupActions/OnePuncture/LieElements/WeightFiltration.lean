import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_one freeAlgebraDerivation_mul sum_smul_sum_smul_eq_matrix_mul symplectic_sum_invariant_symplecticGroup ndc diagonal_ndc_spec elim_id_ne_iff)
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] {G : A →ₗ[K] A}
variable (G) in
def weightGeFiltration (k : ℕ) : Submodule K A := .span K {x | ∃ j : ℕ, k ≤ j ∧ G x = (j : K) • x}
theorem exists_poly_aeval_eq_zero_of_weightGe [CharZero K] {k : ℕ} {r : A} (h : r ∈ weightGeFiltration G (k + 1)) : ∃ q : K[X], q.coeff 0 = 1 ∧ aeval (G - (k : K) • 1 : Module.End K A) q r = 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j, hj, h⟩ := h
    have : ((j : K) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
    refine ⟨1 - C ((j : K) - k)⁻¹ * X, by simp, ?_⟩
    simp [h, ← sub_smul, smul_smul, mul_inv_cancel₀ this]
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q, a, b⟩ := hx
    obtain ⟨q', a', b'⟩ := hy
    refine ⟨q * q', by simp [a, a'], ?_⟩
    rw [map_add, map_mul, Module.End.mul_apply _ _ y, b', ← map_mul, mul_comm, map_mul, Module.End.mul_apply, b]; simp
  | smul c x _ hx => obtain ⟨q, a, b⟩ := hx; exact ⟨q, a, by rw [map_smul, b, smul_zero]⟩
theorem aeval_apply_eq_coeff_zero_smul {W : Module.End K A} {t : A} (h : W t = 0) (q : K[X]) : aeval W q t = q.coeff 0 • t := by
  conv_lhs => rw [← divX_mul_X_add q]
  simp [h]
variable (hG : ∀ x y, G (x * y) = G x * y + x * G y)
include hG
theorem eigenvector_mul_weight_add {x y : A} {s t : K} (a : G x = s • x) (b : G y = t • y) : G (x * y) = (s + t) • (x * y) := by
  rw [hG, a, b, add_smul, smul_mul_assoc, mul_smul_comm]
theorem eigenvector_lie_weight_add {x y : A} {s t : K} (a : G x = s • x) (b : G y = t • y) : G ⁅x, y⁆ = (s + t) • ⁅x, y⁆ := by
  rw [Ring.lie_def, map_sub, eigenvector_mul_weight_add hG a b, eigenvector_mul_weight_add hG b a, add_comm t, smul_sub]
theorem eigenvector_ad_iterate_weight {x y : A} {s t : K} (a : G x = s • x) (b : G y = t • y) (n : ℕ) : G ((fun t => ⁅x, t⁆)^[n] y) = (n * s + t) • (fun t => ⁅x, t⁆)^[n] y := by
  induction n with
  | zero => simpa using b
  | succ n h => rw [Function.iterate_succ_apply', eigenvector_lie_weight_add hG a h]; congr 1; push_cast; ring
theorem mul_mem_weightGeFiltration {i j k : ℕ} (h : k ≤ i + j) {x y : A} (a : x ∈ weightGeFiltration G i) (b : y ∈ weightGeFiltration G j) : x * y ∈ weightGeFiltration G k := by
  refine (?_ : weightGeFiltration G i * weightGeFiltration G j ≤ weightGeFiltration G k) (Submodule.mul_mem_mul a b)
  rw [weightGeFiltration, weightGeFiltration, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, ⟨i', a, a'⟩, y, ⟨j', b, b'⟩, rfl⟩
  exact ⟨i' + j', by omega, by rw [Nat.cast_add]; exact eigenvector_mul_weight_add hG a' b'⟩
theorem mem_weightGeFiltration_of_mem_span (h0 : ∀ x, x ∈ weightGeFiltration G 0) {k : ℕ} {w r : A} (a : w ∈ weightGeFiltration G k) (h : r ∈ TwoSidedIdeal.span {w}) : r ∈ weightGeFiltration G k := by
  induction h using TwoSidedIdeal.span_induction with
  | mem x h => exact h ▸ a
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | left_absorb x y _ h => exact mul_mem_weightGeFiltration hG (by omega) (h0 x) h
  | right_absorb x y _ h => exact mul_mem_weightGeFiltration hG (by omega) h (h0 x)
theorem mem_sup_weightGeFiltration_of_mem_lieSpan (h0 : ∀ x, x ∈ weightGeFiltration G 0) {a v : A} {s : Set A} (hs : ∀ x ∈ s, x ∈ K ∙ a ⊔ weightGeFiltration G 1) (h : v ∈ LieSubalgebra.lieSpan K A s) : v ∈ K ∙ a ⊔ weightGeFiltration G 1 := by
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x h => exact hs x h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
  | lie x y _ _ hx hy =>
    obtain ⟨_, b1, x', a1, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨_, b2, y', a2, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 b1
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 b2
    refine Submodule.mem_sup_right ?_
    rw [add_lie, lie_add, show ⁅c • a, d • a⁆ = 0 by simp [Ring.lie_def, smul_smul, mul_comm], zero_add, Ring.lie_def, Ring.lie_def]
    exact add_mem (sub_mem (mul_mem_weightGeFiltration hG (by omega) (h0 _) a2) (mul_mem_weightGeFiltration hG (by omega) a2 (h0 _))) (sub_mem (mul_mem_weightGeFiltration hG (by omega) a1 (h0 _)) (mul_mem_weightGeFiltration hG (by omega) (h0 _) a1))
end
section
variable {K I : Type} [Field K]
theorem euler_derivation_eq_degree_smul {n : ℕ} {x : FreeAlgebra K I} (h : x ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ n) : dw (FreeAlgebra.ι K) x = (n : K) • x := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, freeAlgebraDerivation_one]; simp
  | add x y i _ _ a b => rw [map_add, a, b, smul_add]
  | mem_mul m hm i x _ a =>
    have : dw (FreeAlgebra.ι K) m = (1 : K) • m := by
      rw [one_smul]
      exact LinearMap.eqOn_span (g := .id) (by rintro _ ⟨k, rfl⟩; exact dw_generator _ k) hm
    rw [eigenvector_mul_weight_add (freeAlgebraDerivation_mul _) this a, add_comm]; simp
theorem algHom_dw_eq_of_mem_lieSpan (φ : FreeAlgebra K I →ₐ[K] K) {x : FreeAlgebra K I} (h : x ∈ LieSubalgebra.lieSpan K _ (Set.range (FreeAlgebra.ι K : I → _))) :
    φ (dw (FreeAlgebra.ι K) x) = φ x := by
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x h => obtain ⟨k, rfl⟩ := h; rw [dw_generator]
  | zero => rw [map_zero]
  | add x y _ _ a b => simp [a, b]
  | smul c x _ a => simp [a]
  | lie x y _ _ _ _ => simp only [Ring.lie_def, map_sub, freeAlgebraDerivation_mul, map_add, map_mul]; ring
theorem exists_inv_conj_mem_sp {g : ℕ} {S D : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) K} (hS : S ∈ symplecticGroup (Fin g) K) (hD : D ∈ LieAlgebra.Symplectic.sp (Fin g) K) :
    ∃ T, T * S = 1 ∧ S * T = 1 ∧ T * D * S ∈ LieAlgebra.Symplectic.sp (Fin g) K := by
  obtain ⟨T, hT, a, b⟩ : ∃ T ∈ symplecticGroup (Fin g) K, T * S = 1 ∧ S * T = 1 :=
    ⟨_, ((⟨S, hS⟩ : symplecticGroup (Fin g) K)⁻¹).2, congrArg Subtype.val (inv_mul_cancel (⟨S, hS⟩ : symplecticGroup (Fin g) K)), congrArg Subtype.val (mul_inv_cancel (⟨S, hS⟩ : symplecticGroup (Fin g) K))⟩
  refine ⟨T, a, b, ?_⟩
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hD ⊢
  rw [SymplecticGroup.mem_iff'] at hS hT
  have h1 : Tᵀ * J _ K = J _ K * S := by conv_rhs => rw [← hT, Matrix.mul_assoc, a, Matrix.mul_one]
  have h2 : Sᵀ * J _ K = J _ K * T := by conv_rhs => rw [← hS, Matrix.mul_assoc, b, Matrix.mul_one]
  change _ * _ = _ * _ at hD ⊢
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc Dᵀ, hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
  simp [Matrix.mul_assoc]
end
theorem weightFiltration_of_GC_FM_SK1_LI1 : LeadingTermLieRepresentative → GradedRingFree → LeadingTermCalculusVariant → LeadingTermsLift → N1 := by
  intro gc fm sk li p _ X M
  have gr := wordGrading_of an_holds₂ (li_of_an an_holds₂)
  obtain ⟨m, m1, me, o, η, hη, H⟩ := repDeformation_n1 an_holds₂ (rp_of_an an_holds₂) gr (ns_of_an_of_rp_of_gr an_holds₂ (rp_of_an an_holds₂) gr) p M.C
  refine ⟨m, m1, me, o, η, hη, fun S hS hn y hy l hl A hA hO => ?_⟩
  obtain ⟨δ₀, h0, h1, -⟩ := H S hS hn _ (fun _ => rfl) l hl A hA hO
  obtain ⟨δ, v, hδ, hv, h2⟩ := li p X M _ δ₀ h0
  obtain ⟨-, s0, s1, s2, -⟩ := sk p X M
  have hN : 2 ≤ m * l := le_trans (by obtain ⟨r, rfl⟩ := me; omega) (Nat.le_mul_of_pos_right m hl)
  clear H
  generalize m * l = N at *
  have N0 : (N : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega)
  have N1 : (N : ℚ_[p]) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
  suffices ∃ δ, IsHomogeneousLeadingTerm₂ N δ ∧ ∀ i ≠ .inr o, ∑ k, S i k • δ (M.e k) = (fun t => ⁅y (.inl o), t⁆)^[N] (∑ k, A i k • y k) by
    obtain ⟨δ, a, b⟩ := this
    refine ⟨δ, a, b, fun φ i => ?_⟩
    obtain ⟨δ', c, d, e⟩ := gc p X N δ a
    obtain rfl : δ = δ' := sub_eq_zero.1 (fm p X N _ (fun i => sub_mem (a.2 i) (c.2 i)) d)
    have := algHom_dw_eq_of_mem_lieSpan φ (e i)
    rw [euler_derivation_eq_degree_smul (a.2 i), map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this; linear_combination this)).resolve_left N0
  obtain ⟨T, ts, st, hB⟩ := exists_inv_conj_mem_sp hS (diagonal_ndc_spec (K := ℚ_[p]) o)
  set c : M.C.I → ℚ_[p] := ndc (.inl o) (.inr o) with hc
  let f (i : M.C.I) : ℕ := if i = .inl o then 0 else if i = .inr o then 2 else 1
  have fc i : (f i : ℚ_[p]) = 1 - c i := by simp only [f, hc, ndc]; split_ifs <;> norm_num
  let h (i : X.I) : GeneratorFreeAlgebra₂ X := ∑ k, (T * diagonal c * S) (M.e.symm i) k • M.ι k
  have hh : IsHomogeneousLeadingTerm₂ 0 h := s0 _ hB h fun i => by simp only [h, Equiv.symm_apply_apply]
  have dy (δ : X.I → GeneratorFreeAlgebra₂ X) i : dw δ (y i) = ∑ k, S i k • δ (M.e k) := by simp [hy, dw_generator]
  have hy1 i : dw h (y i) = c i • y i := by
    simp only [dy, h, Equiv.symm_apply_apply]
    rw [sum_smul_sum_smul_eq_matrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, st, Matrix.one_mul, hy, Finset.smul_sum]
    simp [smul_smul]
  have ey i : dw (FreeAlgebra.ι _) (y i) = (1 : ℚ_[p]) • y i := by rw [dy, hy, one_smul]; rfl
  have iy i : M.ι i = ∑ k, T i k • y k := by simp only [hy]; rw [sum_smul_sum_smul_eq_matrix_mul, ts]; simp [one_apply]
  obtain ⟨G, hG'⟩ : ∃ G : GeneratorFreeAlgebra₂ X →ₗ[ℚ_[p]] GeneratorFreeAlgebra₂ X, ∀ x, G x = dw (FreeAlgebra.ι _) x - dw h x := ⟨_ - _, fun _ => rfl⟩
  have hG x y : G (x * y) = G x * y + x * G y := by simp only [hG', freeAlgebraDerivation_mul]; noncomm_ring
  have gy i : G (y i) = (f i : ℚ_[p]) • y i := by rw [hG', ey, hy1, fc, sub_smul]
  have yF i k (h : k ≤ f i) : y i ∈ weightGeFiltration G k := Submodule.subset_span ⟨_, h, gy i⟩
  have F0 x : x ∈ weightGeFiltration G 0 := by
    induction x using FreeAlgebra.induction with
    | grade0 r => exact Submodule.subset_span ⟨0, le_rfl, by rw [Algebra.algebraMap_eq_smul_one, map_smul, hG', freeAlgebraDerivation_one, freeAlgebraDerivation_one]; simp⟩
    | grade1 i =>
      obtain ⟨i, rfl⟩ := M.e.surjective i
      change M.ι i ∈ _
      rw [iy]
      exact sum_mem fun k _ => Submodule.smul_mem _ _ (yF _ _ (Nat.zero_le _))
    | mul a b x y => exact mul_mem_weightGeFiltration hG (by omega) x y
    | add a b x y => exact add_mem x y
  have om : mu M.ι M.ι ∈ weightGeFiltration G 2 := by
    rw [← symplectic_sum_invariant_symplecticGroup hS, ← funext hy]
    have (i : Fin M.C.g) : 2 ≤ f (.inl i) + f (.inr i) := by by_cases e : i = o <;> simp [f, e]
    exact sum_mem fun i _ => sub_mem (mul_mem_weightGeFiltration hG (this i) (yF _ _ le_rfl) (yF _ _ le_rfl)) (mul_mem_weightGeFiltration hG (add_comm (f _) _ ▸ this i) (yF _ _ le_rfl) (yF _ _ le_rfl))
  obtain ⟨_, hx, x, x1, rfl⟩ := Submodule.mem_sup.1 (mem_sup_weightGeFiltration_of_mem_lieSpan hG F0 (a := y (.inl o)) (by
    rintro _ ⟨i, rfl⟩
    rw [iy]
    refine sum_mem fun k _ => Submodule.smul_mem _ _ ?_
    by_cases e : k = .inl o
    · exact e ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (yF _ _ (by simp only [f, if_neg e]; split_ifs <;> omega))) hv)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have ga : G (y (.inl o)) = (0 : ℚ_[p]) • y (.inl o) := by simp [gy, f]
  have pol (q : ℚ_[p][X]) : ∃ δ', IsHomogeneousLeadingTerm₂ N δ' ∧ ∀ i, dw δ' (y i) = aeval (G - (f i : ℚ_[p]) • 1 : Module.End _ _) q (dw δ (y i)) := by
    induction q using Polynomial.induction_on with
    | C a => exact ⟨_, s1 _ _ _ (a - 1) hδ hδ, fun i => by simp [dy, Finset.smul_sum, sub_smul, smul_comm a]⟩
    | add q q' a b =>
      obtain ⟨d, a, a'⟩ := a
      obtain ⟨d', b, b'⟩ := b
      exact ⟨_, s1 _ _ _ 1 a b, fun i => by rw [map_add, LinearMap.add_apply, ← a', ← b']; simp [dy, Finset.sum_add_distrib]⟩
    | monomial n a b =>
      obtain ⟨d, a, a'⟩ := b
      refine ⟨_, s1 _ _ _ (-1) (s1 _ _ _ (N - 1) a a) (zero_add N ▸ s2 _ _ _ _ hh a), fun i => ?_⟩
      have e1 : dw d (y i) ∈ _ := dy d i ▸ sum_mem fun k _ => Submodule.smul_mem _ (S i k) (a.2 (M.e k))
      have e2 : ∑ k, S i k • dw d (h (M.e k)) = c i • dw d (y i) := by rw [← map_smul, ← hy1, dy h]; simp
      rw [pow_succ, ← mul_assoc, mul_comm, map_mul, Module.End.mul_apply, ← a', aeval_X, LinearMap.sub_apply, hG', euler_derivation_eq_degree_smul e1, LinearMap.smul_apply, fc,
        Module.End.one_apply, sub_smul 1, ← e2, dy, dy, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, map_smul]
      push_cast; module
  have rem (i : {i : M.C.I // i ≠ Sum.inr o}) : dw δ (y i) - ((fun t => ⁅y (.inl o), t⁆)^[N] (∑ k, A i k • y k) + s • ⁅y (.inl o), y i⁆) ∈ weightGeFiltration G (f i + 1) := by
    have ly k : FreeAlgebra.lift ℚ_[p] M.ι (∑ j, S k j • FreeAlgebra.ι ℚ_[p] j) = y k := by simp [hy]
    have e := congrArg (FreeAlgebra.lift ℚ_[p] M.ι) (h1 i i.2)
    replace e := e.trans (Function.Semiconj.iterate_right (f := FreeAlgebra.lift ℚ_[p] M.ι) (gb := fun t => ⁅y (.inl o), t⁆) (fun t => by simp only [Ring.lie_def, map_sub, map_mul, ly]) N _)
    rw [map_sum, map_sum] at e
    simp only [map_smul, ly] at e
    have e1 : f i + 1 ≤ 0 + 2 := by simp only [f, if_neg i.2]; split_ifs <;> omega
    convert add_mem (sum_mem fun k (_ : k ∈ Finset.univ) => Submodule.smul_mem _ (S i k) (mul_mem_weightGeFiltration hG e1 (F0 1) (mem_weightGeFiltration_of_mem_span hG F0 om (h2 k))))
      (sub_mem (mul_mem_weightGeFiltration hG (by omega) x1 (yF i _ le_rfl)) (mul_mem_weightGeFiltration hG (by omega) (yF i _ le_rfl) x1)) using 1
    have e2 : ∑ k, S i k • ⁅s • y (.inl o) + x, M.ι k⁆ = ⁅s • y (.inl o) + x, y i⁆ := by rw [hy i, lie_sum]; simp only [lie_smul]
    simp only [one_mul, smul_sub, Finset.sum_sub_distrib]
    rw [e2, e, dy, add_lie, smul_lie, Ring.lie_def x]; abel
  choose q q0 q1 using fun i => exists_poly_aeval_eq_zero_of_weightGe (rem i)
  obtain ⟨d, a, b⟩ := pol (∏ i, q i)
  refine ⟨d, a, fun i hi => ?_⟩
  have e1 : dw d (y i) ∈ _ := dy d i ▸ sum_mem fun k _ => Submodule.smul_mem _ (S i k) (a.2 (M.e k))
  have u1 : G (∑ k, A i k • y k) = (f i : ℚ_[p]) • ∑ k, A i k • y k := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : A i k = 0
    · simp [e]
    · have := hO i k e
      rw [elim_id_ne_iff, elim_id_ne_iff] at this
      simp [gy, f, this]
  have u2 : dw (FreeAlgebra.ι _) (∑ k, A i k • y k) = (1 : ℚ_[p]) • ∑ k, A i k • y k := by simp [ey]
  have e : dw d (y i) = (fun t => ⁅y (.inl o), t⁆)^[N] (∑ k, A i k • y k) + s • ⁅y (.inl o), y i⁆ := by
    have z := congrArg (aeval (G - (f i : ℚ_[p]) • 1 : Module.End _ _) (∏ j ∈ Finset.univ.erase ⟨i, hi⟩, q j)) (q1 ⟨i, hi⟩)
    rw [← Module.End.mul_apply, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ _), map_zero, map_sub, sub_eq_zero] at z
    rw [b, z, aeval_apply_eq_coeff_zero_smul, coeff_zero_prod, Finset.prod_eq_one fun j _ => q0 j, one_smul]
    rw [LinearMap.sub_apply, map_add, map_smul, eigenvector_ad_iterate_weight hG ga u1, eigenvector_lie_weight_add hG ga (gy i), LinearMap.smul_apply, Module.End.one_apply]; module
  have z := euler_derivation_eq_degree_smul e1
  rw [e, map_add, map_smul, eigenvector_ad_iterate_weight (freeAlgebraDerivation_mul _) (ey _) u2, eigenvector_lie_weight_add (freeAlgebraDerivation_mul _) (ey _) (ey i)] at z
  rw [← dy, e, add_eq_left]
  refine (smul_eq_zero_iff_right N1).1 ?_
  push_cast at z
  linear_combination (norm := module) -z
end ProPGrothendieck.SurfaceGroupOuterActions.K
