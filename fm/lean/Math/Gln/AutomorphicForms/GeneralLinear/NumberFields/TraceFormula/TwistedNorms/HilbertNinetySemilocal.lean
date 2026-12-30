import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.NoTransfers
namespace TwistedTraceAlgebra

theorem nrm_map {M M' F : Type} [Monoid M] [Monoid M'] [FunLike F M M'] [MonoidHomClass F M M'] (f : F) (σ : M → M) (σ' : M' → M')
    (h : ∀ x, f (σ x) = σ' (f x)) (y : M) (r : ℕ) : f (nrm σ y r) = nrm σ' (f y) r := by
  induction r with
  | zero => simp [nrm]
  | succ r ih => simp [nrm, h, ih]

section
variable {M F : Type} [Monoid M] [FunLike F M M] [MonoidHomClass F M M] (σ : F)
theorem nrm_succ' (y : M) (r : ℕ) : nrm σ y (r + 1) = nrm σ y r * σ^[r] y := by
  induction r with
  | zero => simp [nrm]
  | succ r ih => rw [nrm, Function.iterate_succ_apply']; nth_rw 1 [ih]; rw [map_mul, nrm, mul_assoc]
theorem nrm_conj (g g' y : M) (h : g * g' = 1) (h' : g' * g = 1) (r : ℕ) : nrm σ (g' * y * σ g) r = g' * nrm σ y r * σ^[r] g := by
  induction r with
  | zero => simp [nrm, h']
  | succ r ih =>
    rw [nrm, ih, map_mul, map_mul, nrm, Function.iterate_succ_apply']
    simp only [mul_assoc]
    rw [← mul_assoc (σ g), ← map_mul, h, map_one, one_mul]
theorem nrm_one (r : ℕ) : nrm σ (1 : M) r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [nrm, ih]
theorem nrm_mem {S : Type} [SetLike S M] [SubmonoidClass S M] (A : S) (h : ∀ x ∈ A, σ x ∈ A) {y : M} (hy : y ∈ A) (r : ℕ) : nrm σ y r ∈ A := by
  induction r with
  | zero => exact one_mem _
  | succ r ih => exact mul_mem hy (h _ ih)
end

theorem nrm_mul {M F : Type} [CommMonoid M] [FunLike F M M] [MonoidHomClass F M M] (σ : F) (x y : M) (r : ℕ) :
    nrm σ (x * y) r = nrm σ x r * nrm σ y r := by
  induction r with
  | zero => simp [nrm]
  | succ r ih => simp only [nrm, ih, map_mul]; ac_rfl

theorem iter_mapMatrix {R : Type} [CommRing R] (σ : R →+* R) {m : ℕ} (r : ℕ) (y : Matrix (Fin m) (Fin m) R) :
    σ.mapMatrix^[r] y = (σ ^ r).mapMatrix y := by
  induction r with
  | zero => ext; simp
  | succ r ih => rw [Function.iterate_succ_apply', ih]; ext; simp [pow_succ']

theorem avoid {R : Type} [CommRing R] (D : R[X]) (J n : ℕ) (θ : R) (hn : D.natDegree ≤ n) (hθ : IsUnit (D.eval θ))
    (hJ : {I : Ideal R | I.IsMaximal}.encard ≤ J) (hf : IsUnit ((J * n).factorial : R)) : ∃ t : ℕ, IsUnit (D.eval (t : R)) := by
  have hfin := Set.finite_of_encard_le_coe hJ
  have hc : hfin.toFinset.card ≤ J := by rw [hfin.encard_eq_coe_toFinset_card] at hJ; exact_mod_cast hJ
  have bad : ∀ I ∈ hfin.toFinset, ((Finset.range (J * n + 1)).filter fun t : ℕ => D.eval (t : R) ∈ I).card ≤ n := by
    intro I hI
    have hI : I.IsMaximal := by simpa using hI
    have hD : D.map (Ideal.Quotient.mk I) ≠ 0 := fun h => by
      have := hθ.map (Ideal.Quotient.mk I)
      rw [← eval₂_at_apply, ← eval_map, h, eval_zero] at this
      exact not_isUnit_zero this
    have key : ∀ a b : ℕ, a < b → b < J * n + 1 → (a : R ⧸ I) ≠ b := fun a b hab hb h => by
      have h1 : ((b - a : ℕ) : R ⧸ I) = 0 := by rw [Nat.cast_sub hab.le, h, sub_self]
      have h2 := hf.map (Ideal.Quotient.mk I)
      obtain ⟨c, hc⟩ : (b - a) ∣ (J * n).factorial := Nat.dvd_factorial (by omega) (by omega)
      rw [map_natCast, hc, Nat.cast_mul, h1, zero_mul] at h2
      exact not_isUnit_zero h2
    refine le_trans (Finset.card_le_card_of_injOn (t := (D.map (Ideal.Quotient.mk I)).roots.toFinset) (fun t : ℕ => (t : R ⧸ I)) ?_ ?_)
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hn)))
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hD, IsRoot.def]
      rw [← map_natCast (Ideal.Quotient.mk I), eval_map, eval₂_at_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 ht.2
    · intro a ha b hb h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with c | c | c
      exacts [absurd h (key _ _ c hb.1), c, absurd h.symm (key _ _ c ha.1)]
  by_contra hno
  push Not at hno
  have := Finset.card_biUnion_le_card_mul _ _ _ bad
  have h2 : Finset.range (J * n + 1) ⊆ hfin.toFinset.biUnion fun I => (Finset.range (J * n + 1)).filter fun t : ℕ => D.eval (t : R) ∈ I := by
    intro t ht
    obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits (hno t)
    exact Finset.mem_biUnion.2 ⟨I, by simpa using hI, Finset.mem_filter.2 ⟨ht, h⟩⟩
  have h3 := Finset.card_le_card h2
  have h4 := Nat.mul_le_mul_right n hc
  rw [Finset.card_range] at h3
  omega

theorem herbrand {T : Type} [CommGroup T] [Finite T] (N d : T →* T) (h : N.range ≤ d.ker) (h' : N.ker ≤ d.range) : d.ker ≤ N.range := by
  have a := N.ker.card_mul_index
  have b := d.ker.card_mul_index
  rw [Subgroup.index_ker] at a b
  have c := Subgroup.card_le_of_le h'
  refine (Subgroup.eq_of_le_of_card_ge h ?_).ge
  have p : 0 < Nat.card d.range := Nat.card_pos
  nlinarith
end TwistedTraceAlgebra
open GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra

theorem matrix_hilbert_ninety : MatrixHilbertNinety := by
  rintro R _ σ m r s ⟨hr, hσ, J, θ, hJ, hf, hθ⟩ hs
  let P : ℕ → R[X] := fun i => ∏ j ∈ Finset.Ico 1 r, (X - C ((σ ^ (i + j)) θ))
  let Y : Matrix (Fin m) (Fin m) R[X] := ∑ i ∈ Finset.range r, P i • (nrm σ.mapMatrix s i).map C
  have ev : ∀ t, Y.det.eval t = (∑ i ∈ Finset.range r, (P i).eval t • nrm σ.mapMatrix s i).det := fun t => by
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext a b
    simp [Y, Matrix.sum_apply]
  have dP : ∀ i, (P i).natDegree ≤ r := fun i => (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => natDegree_X_sub_C_le _).trans (by simp)
  have dY : ∀ a b, (Y a b).natDegree ≤ r := fun a b => by
    simp only [Y, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_mul_C_le _ _).trans (dP i)
  have dD : Y.det.natDegree ≤ m * r := by
    rw [det_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun π _ => (natDegree_smul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ r fun j _ => dY _ _).trans (by simp)
  have hu : IsUnit (Y.det.eval θ) := by
    rw [ev, Finset.sum_eq_single 0]
    · rw [nrm, det_smul, det_one, mul_one]
      refine IsUnit.pow _ ?_
      simp only [P, eval_prod]
      exact IsUnit.prod_iff.2 fun j hj => by simpa using hθ j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    · intro i hi h0
      rw [Finset.mem_range] at hi
      simp only [P, eval_prod]
      rw [Finset.prod_eq_zero (i := r - i) (Finset.mem_Ico.2 (by omega)), zero_smul]
      rw [show i + (r - i) = r by omega, hσ]; simp
    · simp [hr]
  obtain ⟨t, ht⟩ := avoid Y.det J (m * r) θ dD hu hJ (by rwa [← mul_assoc])
  rw [ev] at ht
  refine ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (isUnit_iff_isUnit_det _).2 ht, ?_⟩
  have st : ∀ i, s * σ.mapMatrix ((P i).eval (t : R) • nrm σ.mapMatrix s i) = (P (i + 1)).eval (t : R) • nrm σ.mapMatrix s (i + 1) := fun i => by
    rw [nrm, ← Matrix.mul_smul]; congr 1; ext a b
    simp only [P, eval_prod, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_prod, eval_sub, eval_X, eval_C, map_sub, map_natCast]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [show i + 1 + j = i + j + 1 by omega, pow_succ']; rfl
  rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => st i]
  have e1 := Finset.sum_range_succ' (fun i => (P i).eval (t : R) • nrm σ.mapMatrix s i) r
  rw [Finset.sum_range_succ, hs, show P r = P 0 by simp only [P, pow_add, hσ, pow_zero]] at e1
  exact (add_right_cancel e1).symm

theorem s_units : St_units := by
  intro R _ _ σ m r γ hc hγ hs
  let A := Algebra.adjoin R {γ}
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := fun a b => mul_comm' a b }
  have hA : ∀ x ∈ A, σ.mapMatrix x ∈ A := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := hx; rw [hs]; exact Algebra.self_mem_adjoin_singleton _ _
    | algebraMap c =>
      convert A.algebraMap_mem (σ c) using 1
      ext a b; simp [algebraMap_matrix_apply, apply_ite σ]
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  have un : ∀ x : A, IsUnit x.1 → IsUnit x := fun x hx => by
    have : Function.Injective fun y : A => x * y := fun a b h => Subtype.ext (hx.mul_left_cancel (congrArg Subtype.val h))
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective this 1
    exact IsUnit.of_mul_eq_one y hy
  let τ : Aˣ →* Aˣ := Units.map (σ.mapMatrix.restrict A A hA).toMonoidHom
  let f : Aˣ →* Matrix (Fin m) (Fin m) R := A.val.toMonoidHom.comp (Units.coeHom A)
  have fi : Function.Injective f := Subtype.val_injective.comp Units.val_injective
  have fτ : ∀ x, f (τ x) = σ.mapMatrix (f x) := fun _ => rfl
  let N : Aˣ →* Aˣ := ⟨⟨fun y => nrm τ y r, nrm_one τ r⟩, fun x y => nrm_mul τ x y r⟩
  have fN : ∀ x, f (N x) = nrm σ.mapMatrix (f x) r := fun x => nrm_map f _ _ fτ x r
  have := herbrand N (MonoidHom.id _ / τ) ?_ ?_ (x := (un ⟨γ, Algebra.self_mem_adjoin_singleton _ _⟩ hγ).unit) ?_
  · obtain ⟨p, hp⟩ := this
    exact ⟨f p, p.1.2, by rw [← fN, hp]; rfl⟩
  · rintro _ ⟨y, rfl⟩
    have : y * τ (N y) = N y * y := fi <| by
      rw [map_mul, map_mul, fτ, fN, ← nrm, nrm_succ', iter_mapMatrix, hc.2.1]; congr 1
    rw [mul_comm, mul_left_inj] at this
    simp [this]
  · intro x hx
    obtain ⟨y, hy, hu, e⟩ := matrix_hilbert_ninety R σ m r (f x) hc (by rw [← fN, MonoidHom.mem_ker.1 hx, map_one])
    have hy : y ∈ A := (Submodule.span_le (p := A.toSubmodule)).2 (by rintro _ ⟨i, rfl⟩; exact nrm_mem _ A hA x.1.2 i) hy
    refine ⟨(un ⟨y, hy⟩ hu).unit, ?_⟩
    simp only [MonoidHom.div_apply, MonoidHom.id_apply, div_eq_iff_eq_mul]
    exact fi (by rw [map_mul, fτ]; exact e.symm)
  · simp only [MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.id_apply, div_eq_one]
    exact fi (by rw [fτ]; exact hs.symm)

end GeneralLinearForms.TwistedTrace
