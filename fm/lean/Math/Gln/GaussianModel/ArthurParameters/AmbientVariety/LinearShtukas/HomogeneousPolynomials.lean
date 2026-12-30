import Gln.GaussianModel.Ramanujan.Variety.Smooth.EtaleCoordinates

noncomputable section

namespace ArthurParameters.Ambient.Poly

open MvPolynomial Matrix Finset

variable {k K A B V τ : Type} [Field k] [Field K] [CommRing A] [CommRing B] [Fintype V] [DecidableEq V] {D : ℕ} {P : MvPolynomial V A}

variable (V D) in
abbrev Mon : Type := (univ : Finset V).finsuppAntidiag D

theorem mem_mon {α : V →₀ ℕ} : α ∈ (univ : Finset V).finsuppAntidiag D ↔ α.degree = D := by simp [Finsupp.degree_eq_sum]

theorem sum_monomial (h : P.IsHomogeneous D) : ∑ α : Mon V D, monomial α.1 (P.coeff α.1) = P := by
  rw [sum_coe_sort _ fun α => monomial α (P.coeff α)]; ext α
  simp only [coeff_sum, coeff_monomial, sum_ite_eq', mem_mon, ite_eq_left_iff]; exact fun n => (h.coeff_eq_zero n).symm

theorem eval₂_sum (h : P.IsHomogeneous D) (f : A →+* B) (v) : eval₂ f v P = ∑ α : Mon V D, f (P.coeff α.1) * ∏ i, v i ^ α.1 i := by
  conv_lhs => rw [← sum_monomial h, MvPolynomial.eval₂_sum]
  simp only [eval₂_monomial, Finsupp.prod_pow]

theorem eval₂_smul (h : P.IsHomogeneous D) (f : A →+* B) (c : B) (v : V → B) : eval₂ f (c • v) P = c ^ D * eval₂ f v P := by
  simp only [eval₂_sum h, mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact sum_congr rfl fun α _ => by rw [← Finsupp.degree_eq_sum, mem_mon.1 α.2, mul_left_comm]

theorem coeff_scale (c : V → A) (P : MvPolynomial V A) (d) : (aeval (fun i => C (c i) * X i) P).coeff d = (∏ i, c i ^ d i) * P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ p q => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, p, q, mul_add]
  | monomial α a =>
    have : aeval (fun i => C (c i) * X i) (monomial α a) = C (∏ i, c i ^ α i) * monomial α a := by
      simp [monomial_eq, mul_pow, prod_mul_distrib, mul_left_comm]
    rw [this, coeff_C_mul, coeff_monomial]; split_ifs with h <;> simp [h]

variable (k) in
theorem exists_pow_ne [Infinite k] {a b : ℕ} (n : a ≠ b) : ∃ c : k, c ≠ 0 ∧ c ^ a ≠ c ^ b := by
  contrapose! n
  have : (Polynomial.X ^ (a + 1) : Polynomial k) = .X ^ (b + 1) := Polynomial.funext fun c => by by_cases z : c = 0 <;> simp [pow_succ, z, n c]
  simpa using congr(($this).natDegree)

def compose (g : Matrix V V A) : MvPolynomial V A →ₐ[A] MvPolynomial V A := aeval fun j => ∑ i, X i * C (g i j)

theorem eval_compose (g : Matrix V V A) (v P) : eval v (compose g P) = eval (v ᵥ* g) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [compose, vecMul, dotProduct]

theorem map_compose (f : A →+* B) (g : Matrix V V A) (P) : map f (compose g P) = compose (g.map f) (map f P) := by
  induction P using MvPolynomial.induction_on <;> simp_all [compose]

@[simp] theorem compose_one : compose (1 : Matrix V V A) = .id _ _ := by ext1; simp [compose, one_apply, apply_ite C]

theorem compose_mul (g h : Matrix V V A) : compose (g * h) = (compose g).comp (compose h) := by
  ext1; simpa [compose, mul_apply, mul_sum, sum_mul, mul_assoc] using sum_comm

theorem homog_compose (h : P.IsHomogeneous D) (g) : (compose g P).IsHomogeneous D :=
  one_mul D ▸ h.aeval _ fun _ => .sum _ _ _ fun i _ => (isHomogeneous_X _ i).mul (isHomogeneous_C _ _)

theorem compose_smul (h : P.IsHomogeneous D) (c : A) (g) : compose (c • g) P = C (c ^ D) * compose g P := by
  rw [map_pow]; refine .trans (congrArg (eval₂ C · P) (funext fun _ => ?_)) (eval₂_smul h C (C c) _)
  simp [mul_sum, mul_left_comm]

theorem coeff_compose_mem (h : P.IsHomogeneous D) {I : Ideal A} {g : Matrix V V A} (m : ∀ i j, g i j ∈ I) (α) : (compose g P).coeff α ∈ I ^ D := by
  refine mem_map_C_iff.1 ?_ α
  rw [compose, aeval_def, eval₂_sum h, Ideal.map_pow]
  refine sum_mem fun α _ => Ideal.mul_mem_left _ _ ?_
  convert Ideal.prod_mem_prod (s := univ) (I := fun j => I.map (C (σ := V)) ^ α.1 j) fun j _ =>
    Ideal.pow_mem_pow (sum_mem (t := univ) fun i _ => Ideal.mul_mem_left _ (X i) (Ideal.mem_map_of_mem C (m i j))) _
  rw [prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mem_mon.1 α.2]

theorem exists_det (u : τ → V → K) (h : ∀ c, (∀ t, u t ⬝ᵥ c = 0) → c = 0) : ∃ f : V → τ, (Matrix.of fun i => u (f i)).det ≠ 0 := by
  have top : Submodule.span K (.range u) = ⊤ := Submodule.dualAnnihilator_eq_bot_iff.1 <| (Submodule.eq_bot_iff _).2 <|
    (dotProductEquiv K V).surjective.forall.2 fun c m => by
      rw [h c fun t => (dotProduct_comm ..).trans ((Submodule.mem_dualAnnihilator _).1 m _ (Submodule.subset_span ⟨t, rfl⟩)), map_zero]
  obtain ⟨σ, f, -, s, i⟩ := exists_linearIndependent' K u
  let e := (Pi.basisFun K V).indexEquiv (.mk i (s.trans top).ge)
  exact ⟨f ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (i.comp e e.injective))).ne_zero⟩

variable (k V D) in
structure Interpolation where
  point : Mon V D → V → k
  form : Mon V D → MvPolynomial V k
  ne (s) : point s ≠ 0
  homog (s) : (form s).IsHomogeneous D
  eq {A : Type} [CommRing A] (f : k →+* A) {P : MvPolynomial V A} : P.IsHomogeneous D → ∑ s, C (eval (f ∘ point s) P) * map f (form s) = P

theorem nonempty_interpolation [Infinite k] (pos : 0 < D) : Nonempty (Interpolation k V D) := by
  obtain ⟨v, n⟩ := exists_det (fun (v : V → k) (α : Mon V D) => ∏ i, v i ^ α.1 i) fun c z => funext fun α => by
    have : ∑ α : Mon V D, monomial α.1 (c α) = 0 := MvPolynomial.funext fun v => by simpa [eval_monomial, dotProduct, mul_comm] using z v
    simpa [coeff_sum, ← Subtype.ext_iff] using congr(($this).coeff α.1)
  set M : Matrix (Mon V D) (Mon V D) k := .of fun s α => ∏ i, v s i ^ α.1 i
  refine ⟨v, fun s => ∑ α, monomial α.1 (M⁻¹ α s), fun s z => n (det_eq_zero_of_row_eq_zero s fun α => ?_),
    fun s => .sum _ _ _ fun α _ => isHomogeneous_monomial _ (mem_mon.1 α.2), fun f P h => .trans ?_ (sum_monomial h)⟩
  · simp only [M, of_apply, z, Pi.zero_apply, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mem_mon.1 α.2, zero_pow pos.ne']
  simp only [map_sum, map_monomial, mul_sum, C_mul_monomial]
  refine sum_comm.trans (sum_congr rfl fun α _ => (map_sum ..).symm.trans (congrArg _ ?_))
  have : M⁻¹.map f *ᵥ M.map f *ᵥ (P.coeff ·.1) = (P.coeff ·.1) := by rw [mulVec_mulVec, ← Matrix.map_mul, M.nonsing_inv_mul n.isUnit]; simp
  refine .trans (sum_congr rfl fun s _ => ?_) (congrFun this α)
  rw [← eval₂_id, eval₂_sum h]; simp [M, mulVec, dotProduct, mul_comm]

def HasZero (G : τ → MvPolynomial V K) : Prop := ∃ v ≠ 0, ∀ t, eval v (G t) = 0

variable [IsAlgClosed K] {G : τ → MvPolynomial V K}

theorem le_radical (h : ¬HasZero G) : vanishingIdeal K {(0 : V → K)} ≤ (Ideal.span (.range G)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  exact vanishingIdeal_anti_mono fun v z => by_contra fun n => h ⟨v, n, fun t => z _ (Ideal.subset_span ⟨t, rfl⟩)⟩

theorem exists_eliminant {G : τ → MvPolynomial V A} (h : ∀ t, (G t).IsHomogeneous D) (f : A →+* K) (n : ¬HasZero fun t => map f (G t)) :
    ∃ a, f a ≠ 0 ∧ ∀ (L : Type) [Field L] (g : A →+* L), (HasZero fun t => map g (G t)) → g a = 0 := by
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_radical n) (IsNoetherian.noetherian _)
  obtain ⟨s, ne⟩ := exists_det (fun (p : τ × (V →₀ ℕ)) (α : Mon V e) => (map f (monomial p.2 1 * G p.1)).coeff α.1) fun c z => funext fun α => by
    let φ : MvPolynomial V K →ₗ[K] K := ∑ α, c α • lcoeff K α.1
    have (t : τ) : φ ∘ₗ .mulRight K (map f (G t)) = 0 := (basisMonomials V K).ext fun β => by simpa [φ, dotProduct, mul_comm] using z (t, β)
    have m : monomial α.1 (1 : K) ∈ Ideal.span _ := le <| by
      have := Ideal.prod_mem_prod (s := univ) (I := (vanishingIdeal K {(0 : V → K)} ^ α.1 ·)) fun i _ => Ideal.pow_mem_pow (x := X i) (by simp) _
      rw [prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mem_mon.1 α.2] at this
      rwa [monomial_eq, C_1, one_mul, Finsupp.prod_pow]
    obtain ⟨u, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
    replace : φ (monomial α.1 1) = 0 := by rw [← e, map_finsuppSum]; exact sum_eq_zero fun t _ => congr($(this t) (u t))
    simpa [φ, ← Subtype.ext_iff] using this
  refine ⟨det (.of fun i (α : Mon V e) => (monomial (s i).2 1 * G (s i).1).coeff α.1), ?_, fun L _ g ⟨v, n, z⟩ => ?_⟩
  · simp only [coeff_map] at ne; rwa [f.map_det]
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  rw [g.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨fun α => ∏ i, v i ^ α.1 i, Function.ne_iff.2 ⟨⟨.single j e, by simp⟩, ?_⟩, funext fun i => ?_⟩
  · simpa only [Finsupp.single_apply, pow_ite, pow_zero, Fintype.prod_ite_eq] using! pow_ne_zero e n
  have k := (isHomogeneous_monomial (d := (s i).2) (1 : A) rfl).mul (h (s i).1)
  by_cases d : (s i).2.degree + D = e
  · exact (eval₂_sum ((congrArg _ d).mp k) g v).symm.trans (by rw [eval₂_mul, eval₂_eq_eval_map _ _ (G _), z, mul_zero]; rfl)
  · exact sum_eq_zero fun α _ => mul_eq_zero_of_left ((congrArg g (k.coeff_eq_zero (by rw [mem_mon.1 α.2]; exact Ne.symm d))).trans g.map_zero) _

theorem hasZero [Fintype τ] (pos : 0 < D) (h : ∀ t, (G t).IsHomogeneous D) (l : Fintype.card τ < Fintype.card V) : HasZero G := by
  classical
  by_contra n
  have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := vanishingIdeal K {(0 : V → K)}) (s := univ.image G) <| by
    rw [coe_image, coe_univ, Set.image_univ]
    exact ⟨⟨inferInstance, Ideal.span_le.2 (Set.range_subset_iff.2 fun t => by simpa using! (h t).coeff_eq_zero (d := 0) (by simpa using pos.ne))⟩,
      fun Q q _ => (le_radical n).trans (q.1.radical_le_iff.2 q.2)⟩
  rw [← (renameEquiv K (Fintype.equivFin V)).toRingEquiv.height_map, RamanujanBound.Smoothness.height_polynomial, Nat.cast_le] at this
  exact l.not_ge (this.trans card_image_le)

theorem exists_combination [Infinite k] [Algebra k K] [Fintype τ] (h : ∀ t, (G t).IsHomogeneous D) (n : ¬HasZero G) {Q : MvPolynomial V K}
    (hQ : Q.IsHomogeneous D) (ne : Q ≠ 0) (o : V) : ∃ c : V → τ → k, ¬HasZero fun i => if i = o then Q else ∑ t, c i t • G t := by
  classical
  have (s : Finset V) : ∃ c : V → τ → k, ∀ I : Ideal (MvPolynomial V K), I.IsPrime → Q ∈ I → (∀ i ∈ s, ∑ t, c i t • G t ∈ I) →
      (∃ t, G t ∉ I) → #s + 1 ≤ I.height := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, fun I _ m _ _ => by simpa using Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥) (J := I) (bot_le.lt_of_not_ge fun l => ne (l m))⟩
    | cons j s out ih =>
      obtain ⟨c, ih⟩ := ih
      let J := Ideal.span (insert Q ((fun i => ∑ t, c i t • G t) '' s))
      have le {I} : J ≤ I ↔ Q ∈ I ∧ ∀ i ∈ s, ∑ t, c i t • G t ∈ I := by simp [J, Ideal.span_le, Set.subset_def]
      have := (J.finite_minimalPrimes_of_isNoetherianRing.sep fun I => ∃ t, G t ∉ I).to_subtype
      obtain ⟨d, avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (ι := {I ∈ J.minimalPrimes | ∃ t, G t ∉ I})
        (fun I => (I.1.restrictScalars k).comap (Fintype.linearCombination k G)) fun ⟨I, _, t, n⟩ e => n (by simpa using e.ge (x := Pi.single t 1) trivial)
      refine ⟨Function.update c j d, fun I _ q m e => ?_⟩
      rw [forall_mem_cons, Function.update_self] at m
      obtain ⟨P, p, l⟩ := Ideal.exists_minimalPrimes_le (le.2 ⟨q, fun i h => by simpa [ne_of_mem_of_not_mem h out] using m.2 i h⟩)
      have := p.1.1
      replace e := e.imp fun t => mt (@l (G t))
      grw [card_cons, Nat.cast_succ, ih P this (le.1 p.1.2).1 (le.1 p.1.2).2 e]
      exact Ideal.height_add_one_le_of_lt_of_isPrime (l.lt_of_not_ge fun l => avoid ⟨P, p, e⟩ (l m.1))
  refine (this {o}ᶜ).imp fun c height ⟨v, nv, z⟩ => ?_
  let I := RingHom.ker (eval₂Hom Polynomial.C ((Polynomial.X : Polynomial K) • (Polynomial.C ∘ v)))
  have mem {P : MvPolynomial V K} {D} (h : P.IsHomogeneous D) : P ∈ I ↔ eval v P = 0 := by simp [I, eval₂_smul h, ← eval₂_comp]
  have p : I.IsPrime := RingHom.ker_isPrime _
  replace height := height I p ((mem hQ).2 (by simpa using z o))
    (fun i m => (mem (Submodule.sum_mem (homogeneousSubmodule V K D) fun t _ => Submodule.smul_of_tower_mem _ _ (h t))).2
      (by simpa only [show i ≠ o by simpa using m, reduceIte] using z i)) (not_forall.1 fun m => n ⟨v, nv, fun t => (mem (h t)).1 (m t)⟩)
  have lt : I < vanishingIdeal K {(0 : V → K)} := lt_of_le_not_ge
    (fun P m => by simpa [Function.comp_def] using (hom_eval₂ ..).symm.trans congr(Polynomial.evalRingHom 0 $(RingHom.mem_ker.1 m)))
    fun l => nv (funext fun i => by simpa using (mem (isHomogeneous_X K i)).1 (l (by simp)))
  have := Ideal.height_add_one_le_of_lt_of_isPrime lt
  rw [← (renameEquiv K (Fintype.equivFin V)).toRingEquiv.height_map (vanishingIdeal ..), RamanujanBound.Smoothness.height_polynomial] at this
  grw [← height, card_compl, card_singleton] at this
  norm_cast at this; omega

end ArthurParameters.Ambient.Poly
