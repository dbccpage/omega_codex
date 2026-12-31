import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.WeightFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_one freeAlgebraDerivation_mul ndc diagonal_ndc_spec)
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {G D : A →ₗ[K] A} (hG : ∀ x y, G (x * y) = G x * y + x * G y)
  {a b x : A} (ga : G a = (0 : K) • a) (gb : G b = (1 : K) • b) {s : Set A} (hs : ∀ y ∈ s, y = a ∨ y = b) (hx : x ∈ LieSubalgebra.lieSpan K A s)
include hG ga gb hs hx
theorem exists_decomposition_iterated_bracket_span : ∃ c : K, ∃ t ∈ Submodule.span K (Set.range fun k => (fun t => ⁅a, t⁆)^[k] b), ∃ r ∈ weightGeFiltration G 2, G t = t ∧ c • a + (t + r) = x := by
  set U := Submodule.span K (Set.range fun k => (fun t => ⁅a, t⁆)^[k] b)
  have gU : ∀ t ∈ U, G t = t := fun t ht => LinearMap.eqOn_span (g := .id) (by rintro _ ⟨k, rfl⟩; simpa using eigenvector_ad_iterate_weight hG ga gb k) ht
  have a0 : a ∈ weightGeFiltration G 0 := Submodule.subset_span ⟨0, le_rfl, by simpa using ga⟩
  have U1 : U ⊔ weightGeFiltration G 2 ≤ weightGeFiltration G 1 := sup_le (fun t ht => Submodule.subset_span ⟨1, le_rfl, by simpa using gU t ht⟩)
    (Submodule.span_mono fun y ⟨j, h, h'⟩ => ⟨j, by omega, h'⟩)
  have ad (y) (hy : y ∈ U ⊔ weightGeFiltration G 2) : ⁅a, y⁆ ∈ U ⊔ weightGeFiltration G 2 := by
    obtain ⟨t, ht, r, hr, rfl⟩ := Submodule.mem_sup.1 hy
    rw [lie_add, Ring.lie_def a r]
    refine Submodule.add_mem_sup ?_ (sub_mem (mul_mem_weightGeFiltration hG (by omega) a0 hr) (mul_mem_weightGeFiltration hG (by omega) hr a0))
    clear hy
    induction ht using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact Submodule.subset_span ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
    | zero => simp
    | add _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
    | smul _ _ _ h => rw [lie_smul]; exact U.smul_mem _ h
  have h1 : x ∈ K ∙ a ⊔ (U ⊔ weightGeFiltration G 2) := by
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y h =>
      rcases hs y h with e | e <;> rw [e]
      exacts [Submodule.mem_sup_left (Submodule.mem_span_singleton_self _), Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩))]
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
    | lie x y _ _ hx hy =>
      obtain ⟨_, b1, x', a1, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨_, b2, y', a2, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 b1
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 b2
      refine Submodule.mem_sup_right ?_
      rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_self, smul_zero, smul_zero, zero_add, ← lie_skew x' a, Ring.lie_def x']
      exact add_mem (Submodule.smul_mem _ _ (ad _ a2)) (add_mem (Submodule.smul_mem _ _ (neg_mem (ad _ a1)))
        (Submodule.mem_sup_right (sub_mem (mul_mem_weightGeFiltration hG (by omega) (U1 a1) (U1 a2)) (mul_mem_weightGeFiltration hG (by omega) (U1 a2) (U1 a1)))))
  obtain ⟨_, b1, _, a1, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 b1
  obtain ⟨t, ht, r, hr, rfl⟩ := Submodule.mem_sup.1 a1
  exact ⟨c, t, ht, r, hr, gU t ht, rfl⟩
theorem iterate_bracket_mem_of_ne_zero (hD : ∀ x y, D (x * y) = D x * y + x * D y) (da : D a = (1 : K) • a) (db : D b = (1 : K) • b) (P : Submodule K A) (m : ℕ)
    (hP : ∀ y ∈ P, G y ∈ P ∧ D y = ((m + 1 : ℕ) : K) • y) (xP : x ∈ P) (l : A →ₗ[K] K) (hl : ∀ y, l (G y) = l y) (lx : l x ≠ 0) : (fun t => ⁅a, t⁆)^[m] b ∈ P := by
  obtain ⟨c, t, ht, r, hr, gt, rfl⟩ := exists_decomposition_iterated_bracket_span hG ga gb hs hx
  have hv (k) := eigenvector_ad_iterate_weight hD da db k
  generalize hv' : (fun k => (fun t => ⁅a, t⁆)^[k] b) = v at ht
  simp only [congrFun hv'] at hv ⊢
  have lr : l r = 0 := LinearMap.eqOn_span (g := 0) (by
    rintro y ⟨j, h, h'⟩
    have := hl y
    rw [h', map_smul, smul_eq_mul] at this
    have j1 : (j : K) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
    exact (mul_eq_zero.1 (by linear_combination this)).resolve_left j1) hr
  have t0 : t ≠ 0 := by
    rintro rfl
    exact lx (by simp [lr, ← hl a, ga])
  obtain ⟨q, q0, q1⟩ := exists_poly_aeval_eq_zero_of_weightGe (k := 1) hr
  have tP : t ∈ P := by
    have e := aeval_apply_smul_mem_of_le_comap xP (q * (X + 1)) (G - ((1 : ℕ) : K) • 1 : Module.End K A)
      fun y hy => sub_mem (hP y hy).1 (P.smul_mem _ hy)
    have e1 : aeval (G - ((1 : ℕ) : K) • 1 : Module.End K A) (q * (X + 1)) r = 0 := by rw [mul_comm, map_mul, Module.End.mul_apply, q1, map_zero]
    rw [map_add, map_add, e1, aeval_apply_eq_coeff_zero_smul (t := t) (by simp [gt])] at e
    simpa [ga, q0] using e
  have h2 : Submodule.span K (Set.range v) ≤ K ∙ v m ⊔ ⨆ j ≠ ((m + 1 : ℕ) : K), Module.End.eigenspace D j := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    by_cases e : k = m
    · exact e ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (k * 1 + 1 : K) (Submodule.mem_iSup_of_mem (by simpa using e) ?_))
      exact Module.End.mem_eigenspace_iff.2 (hv k))
  obtain ⟨_, b1, z, hz, rfl⟩ := Submodule.mem_sup.1 (h2 ht)
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 b1
  obtain rfl : z = 0 := by
    refine Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep D ((m + 1 : ℕ) : K)) z (Module.End.mem_eigenspace_iff.2 ?_) hz
    have := (hP _ tP).2
    rw [map_add, map_smul, hv] at this
    push_cast at this ⊢
    linear_combination (norm := module) this
  rw [add_zero] at tP t0
  exact (P.smul_mem_iff (left_ne_zero_of_smul t0)).1 tP
end
theorem le_N1 : LeadingTermCalculus → N0 → N1 := by
  intro sk n0 p _ X M
  obtain ⟨-, s0, s1, s2, s3, -⟩ := sk p X M
  refine ((n0 p X M).sdiff (Set.finite_singleton 0)).mono ?_
  rintro m ⟨⟨δ, hδ, h0⟩, m0⟩
  have N0 : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast m0
  have li (δ) (a : IsHomogeneousLeadingTerm₂ m δ) (i) : δ i ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p])) := by
    obtain ⟨δ', c, d, e⟩ := unipotent_gc_holds p X m δ a
    obtain rfl : δ = δ' := sub_eq_zero.1 (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds p X m _ (fun i => sub_mem (a.2 i) (c.2 i)) d)
    exact e i
  have hI (i : X.I) : i = M.e (.inl 0) ∨ i = M.e (.inr 0) := by
    obtain ⟨i | i, rfl⟩ := M.e.surjective i <;> simp [Subsingleton.elim i 0]
  let h (i : X.I) : GeneratorFreeAlgebra₂ X := ndc (K := ℚ_[p]) (.inl 0) (.inr 0) (M.e.symm i) • FreeAlgebra.ι ℚ_[p] i
  have hh : IsHomogeneousLeadingTerm₂ 0 h := s0 _ (diagonal_ndc_spec 0) h fun i => by simp [h, diagonal_apply]
  have ha : h (M.e (.inl 0)) = M.ι (.inl 0) := by simp [h, ndc]
  have hb : h (M.e (.inr 0)) = -M.ι (.inr 0) := by simp [h, ndc]
  obtain ⟨G, hG'⟩ : ∃ G : GeneratorFreeAlgebra₂ X →ₗ[ℚ_[p]] GeneratorFreeAlgebra₂ X, ∀ x, G x = (2⁻¹ : ℚ_[p]) • (dw (FreeAlgebra.ι _) x - dw h x) := ⟨(2⁻¹ : ℚ_[p]) • (dw _ - dw h), fun _ => rfl⟩
  have hG x y : G (x * y) = G x * y + x * G y := by simp only [hG', freeAlgebraDerivation_mul, smul_mul_assoc, mul_smul_comm, ← smul_add]; congr 1; noncomm_ring
  have ga : G (M.ι (.inl 0)) = (0 : ℚ_[p]) • M.ι (.inl 0) := by simp [hG', dw_generator, ha]
  have gb : G (M.ι (.inr 0)) = (1 : ℚ_[p]) • M.ι (.inr 0) := by simp only [hG', dw_generator, hb, Function.comp]; module
  let P : Submodule ℚ_[p] (GeneratorFreeAlgebra₂ X) :=
    { carrier := {y | ∃ d, IsHomogeneousLeadingTerm₂ m d ∧ d (M.e (.inl 0)) = y}
      add_mem' := by rintro _ _ ⟨d, a, rfl⟩ ⟨d', b, rfl⟩; exact ⟨_, s1 _ _ _ 1 a b, by simp⟩
      zero_mem' := ⟨_, s1 _ _ _ (-1) hδ hδ, by simp⟩
      smul_mem' := by rintro c _ ⟨d, a, rfl⟩; exact ⟨_, s1 _ _ _ (c - 1) a a, by simp [sub_smul]⟩ }
  set φ := FreeAlgebra.lift ℚ_[p] (fun j => if j = M.e (.inl 0) then !![1, 0; 0, 0] else !![0, (1 : ℚ_[p]); 0, 0]) with hφ
  have hl (y) : φ y 1 0 = 0 ∧ φ (G y) = !![0, φ y 0 1; 0, 0] := by
    induction y using FreeAlgebra.induction with
    | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul G, hG', freeAlgebraDerivation_one, freeAlgebraDerivation_one]; simp [← Matrix.ext_iff]
    | grade1 i =>
      rcases hI i with rfl | rfl
      · erw [ga]; simp [hφ, ← Matrix.ext_iff]
      · erw [gb]; simp [hφ]
    | mul a b x y =>
      rw [hG, map_add, map_mul, map_mul, map_mul, x.2, y.2]
      refine ⟨by simp [mul_apply, x.1, y.1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, x.1, y.1, -cons_mul]
      ring
    | add a b x y => simp [x, y]
  obtain ⟨d, a, b⟩ := iterate_bracket_mem_of_ne_zero hG ga gb (by rintro _ ⟨i, rfl⟩; rcases hI i with rfl | rfl <;> simp) (li δ hδ (M.e (.inl 0)))
    (freeAlgebraDerivation_mul (FreeAlgebra.ι ℚ_[p])) (by simp [dw_generator]) (by simp [dw_generator]) P m (by
      rintro _ ⟨d, a, rfl⟩
      refine ⟨?_, euler_derivation_eq_degree_smul (a.2 _)⟩
      have e : d (M.e (.inl 0)) ∈ P := ⟨d, a, rfl⟩
      have e' : dw h (d (M.e (.inl 0))) - d (M.e (.inl 0)) ∈ P := ⟨_, zero_add m ▸ s2 _ _ _ _ hh a, by simp [ha, dw_generator]⟩
      rw [hG', euler_derivation_eq_degree_smul (a.2 _)]
      exact P.smul_mem _ (sub_mem (P.smul_mem _ e) (by simpa using add_mem e' e)))
    ⟨δ, hδ, rfl⟩ (entryLinearMap ℚ_[p] ℚ_[p] 0 1 ∘ₗ φ.toLinearMap) (fun y => by simp [(hl y).2]) h0
  refine ⟨?_, d, a, b, fun φ i => ?_⟩
  · let ψ := FreeAlgebra.lift ℚ_[p] (fun j => if j = M.e (.inl 0) then !![1, 0; 0, 0] else !![0, (1 : ℚ_[p]); 1, 0])
    have pa : ψ (M.ι (.inl 0)) = !![1, 0; 0, 0] := by simp [ψ]
    have pb : ψ (M.ι (.inr 0)) = !![0, 1; 1, 0] := by simp [ψ]
    have pv (k : ℕ) : ψ ((fun t => ⁅M.ι (.inl 0), t⁆)^[k] (M.ι (.inr 0))) = !![0, 1; (-1) ^ k, 0] := by
      induction k with
      | zero => simpa using pb
      | succ k ih => rw [Function.iterate_succ_apply', Ring.lie_def, map_sub, map_mul, map_mul, ih, pa]; simp [pow_succ]
    have := congrArg (ψ · 0 0) (s3 m d a)
    simp only [mu, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, map_add, map_sub, map_mul, pa, pb, Function.comp_apply (f := d), b, pv] at this
    simp [mul_apply, -cons_mul] at this
    by_contra ho
    rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow] at this
    norm_num at this
  · have := algHom_dw_eq_of_mem_lieSpan φ (li d a i)
    rw [euler_derivation_eq_degree_smul (a.2 i), map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this; linear_combination this)).resolve_left N0
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
