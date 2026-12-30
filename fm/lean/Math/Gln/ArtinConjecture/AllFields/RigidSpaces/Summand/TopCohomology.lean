import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.BaseChange
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Rank
noncomputable section
namespace ArtinAllFields.OperatorCalculus.OperatorSummand
open CategoryTheory HomologicalComplex IsLocalRing ArtinSoluble.CA Polynomial

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S] {x : A →+* R} {Y : Cx A} {P : Cx R} {z w f : End Y} {i j : ℤ} {n r : ℕ}

theorem exactAt_iff_exact : P.ExactAt i ↔ Function.Exact (P.d (i - 1) i).hom (P.d i (i + 1)).hom :=
  (P.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).trans (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

theorem exactAt_tens {g : R →+* S} (fl : g.Flat) (h : P.ExactAt i) : ((tens g).cx.obj P).ExactAt i :=
  let _ := g.toAlgebra
  have : Module.Flat R S := fl
  exactAt_iff_exact.2 (Module.Flat.lTensor_exact S (exactAt_iff_exact.1 h))

theorem H_eq_smul (F G : P ⟶ P) (c : R) :
    (∀ y, (P.d j (j + 1)).hom y = 0 → (F.f j).hom y - c • (G.f j).hom y ∈ LinearMap.range (P.d (j - 1) j).hom) ↔ H F j = c • H G j := by
  refine ⟨fun h => LinearMap.ext fun u => ?_, fun h y d => ?_⟩
  · obtain ⟨y, hy⟩ := exists_cls u
    obtain ⟨b, e⟩ := h y (hy.d _)
    exact sub_eq_zero.1 (((hy.map F).sub ((hy.map G).smul c)).unique (cls_d _ _ b) e.symm)
  · obtain ⟨u, hy⟩ := cls_of_d d
    have := (hy.map F).sub ((hy.map G).smul c)
    rw [h, LinearMap.smul_apply, sub_self] at this
    exact this.exists_d (sub_add_cancel j 1)

theorem val_of_equiv (h : homotopyEquivalences _ _ z) (c : R) : Val x z j f c ↔ rep j (tens x) f = c • 1 := by
  have u : IsUnit (rep j (tens x) z) := (Module.End.isUnit_iff _).2 (HC_bijective _ h)
  have : Val x z j f c ↔ ∃ n : ℕ, rep j (tens x) (z ^ n * f * z ^ n) = c • rep j (tens x) (z ^ n * z ^ n) :=
    exists_congr fun n => H_eq_smul ((tens x).cx.map (z ^ n * f * z ^ n : End Y)) ((tens x).cx.map (z ^ n * z ^ n : End Y)) c
  refine this.trans ((exists_congr fun n => ?_).trans (exists_const ℕ))
  simp only [map_mul, map_pow]
  rw [← smul_mul_assoc, (u.pow n).mul_left_inj, ← mul_smul_one, (u.pow n).mul_right_inj]

theorem tens_quot {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (K : Ideal R) (d : N →ₗ[R] M) (F : M →ₗ[R] M) (c : R)
    [Algebra R S] (e : (R ⧸ K) ≃ₐ[R] S) :
    (∀ y, F.baseChange S y - algebraMap R S c • y ∈ LinearMap.range (d.baseChange S)) ↔ ∀ y, F y - c • y ∈ LinearMap.range d ⊔ K • ⊤ := by
  have s : Function.Surjective (algebraMap R S) := e.surjective.forall.2 (Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨a, (e.commutes a).symm⟩)
  have k : LinearMap.ker (TensorProduct.mk R S M 1) = K • ⊤ := by
    rw [← LinearMap.ker_tensorProductMk, ← LinearEquiv.ker_comp (e.toLinearEquiv.rTensor M)]
    congr 1
    ext
    simp
  refine (TensorProduct.mk_surjective R M S s).forall.trans (forall_congr' fun y => ?_)
  rw [← k, ← Submodule.comap_map_eq, LinearMap.mem_range, (TensorProduct.mk_surjective R N S s).exists]
  simp [TensorProduct.tmul_sub]

theorem val_top (h : homotopyEquivalences _ _ z) [Subsingleton (Y.X (j + 1))] (K : Ideal A) (e : A ⧸ K ≃+* R) (he : ∀ a : A, e a = x a) (c : A) :
    Val x z j f (x c) ↔ ∀ y, (f.f j).hom y - c • y ∈ LinearMap.range (Y.d (j - 1) j).hom ⊔ K • ⊤ := by
  let _ := x.toAlgebra
  have := H_eq_smul (j := j) ((tens x).cx.map f) (𝟙 _) (x c)
  rw [show H (𝟙 ((tens x).cx.obj Y)) j = 1 from LinearMap.ext H_id] at this
  exact (val_of_equiv h _).trans (this.symm.trans (.trans
    (forall_congr' fun y => imp_iff_right (Subsingleton.elim (α := TensorProduct A R (Y.X (j + 1))) _ _))
    (tens_quot K (Y.d (j - 1) j).hom (f.f j).hom c (.ofRingEquiv (f := e) he))))

theorem le_of_injective {K : Type} [Field K] (g : R →+* K) (t : Fin r → P.X i)
    (ht : ∀ y, ∃ (u : Fin r → R) (b : P.X (i - 1)), y = ∑ k, u k • t k + (P.d _ _).hom b)
    (c : (Fin n → K) →ₗ[K] ((tens g).cx.obj P).homology i) (inj : Function.Injective c) : n ≤ r := by
  let _ := g.toAlgebra
  obtain ⟨V, p, c, s, inj, d⟩ : ∃ (V : ModuleCat K) (p : TensorProduct R K (P.X i) →ₗ[K] V) (c : (Fin n → K) →ₗ[K] V),
      Function.Surjective p ∧ Function.Injective c ∧ ∀ a b, p (a ⊗ₜ (P.d (i - 1) i).hom b) = 0 :=
    ⟨_, (((tens g).cx.obj P).pOpcycles i).hom, (((tens g).cx.obj P).homologyι i).hom ∘ₗ c,
      (ModuleCat.epi_iff_surjective (((tens g).cx.obj P).pOpcycles i)).1 inferInstance,
      ((ModuleCat.mono_iff_injective (((tens g).cx.obj P).homologyι i)).1 inferInstance).comp inj,
      fun a b => congr($(((tens g).cx.obj P).d_pOpcycles (i - 1) i).hom (a ⊗ₜ b))⟩
  have q : Function.Surjective (Fintype.linearCombination K fun k => p (1 ⊗ₜ t k)) := s.forall.2 fun y => by
    rw [← LinearMap.mem_range]
    induction y with
    | zero => simp
    | tmul a y =>
      obtain ⟨u, b, rfl⟩ := ht y
      refine ⟨fun k => u k • a, ?_⟩
      rw [TensorProduct.tmul_add, map_add, d, add_zero, TensorProduct.tmul_sum, map_sum, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    | add _ _ a b => rw [map_add]; exact add_mem a b
  simpa using (c.rank_le_of_injective inj).trans (LinearMap.rank_le_of_surjective _ q)

theorem finrank_le [IsLocalRing R] [Module.Finite R (P.X i)] (min : Minimal P) (h : RankAt (residue R) (𝟙 P) i r) : Module.finrank R (P.X i) ≤ r := by
  obtain ⟨h, u, s, t, a, b, e⟩ := (rankAt_iff_triv (f := (1 : End P))).1 h
  rw [ker_residue] at e
  refine (finrank_le_of_span_eq_top (v := t) (top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) fun y _ => ?_))).trans (by simp)
  rw [← Submodule.smul_mem_iff_of_isUnit _ (u.of_map _ _)]
  refine Submodule.mem_sup.2 ⟨∑ k, s k y • t k, (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩, _,
    add_mem (add_mem (mem_of e (LinearMap.applyₗ y) rfl) (mem_of (min i _ ⟨y, rfl⟩) b rfl)) (min _ i ⟨a y, rfl⟩), ?_⟩
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply, sub_add_cancel, LinearMap.sum_apply,
    LinearMap.smulRight_apply, add_sub_cancel]
  rfl

theorem bezout {E : Type} [Ring E] [Algebra A E] (z : E) (Q : A[X]) (n N : ℕ) :
    ∃ q G : A[X], Q.coeff 0 ^ n • z ^ N = z ^ n * aeval z q + aeval z G * (z ^ N * aeval z Q) := by
  obtain ⟨G, h⟩ := sub_dvd_pow_sub_pow (C (Q.coeff 0)) (Polynomial.X * -Q.divX) n
  rw [mul_pow] at h
  have : Q.coeff 0 ^ n • Polynomial.X ^ N = Polynomial.X ^ n * ((-Q.divX) ^ n * Polynomial.X ^ N) + G * (Polynomial.X ^ N * Q) := by
    rw [smul_eq_C_mul, map_pow]
    linear_combination Polynomial.X ^ N * h + G * Polynomial.X ^ N * X_mul_divX_add Q
  generalize (-Q.divX) ^ n * Polynomial.X ^ N = q at this
  exact ⟨q, G, by simpa using congrArg (aeval z) this⟩

theorem commute_aeval {E : Type} [Ring E] [Algebra A E] (z : E) (q : A[X]) : Commute z (aeval z q) := by
  simpa using (Commute.all Polynomial.X q).map (aeval z)

theorem semiconj_aeval {E : Type} [Ring E] [Algebra A E] {w a b : E} (h : SemiconjBy w a b) (p : A[X]) : w * aeval a p = aeval b p * w := by
  simp only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, (h.pow_right _).eq]

theorem sharp_div (s : SplitAt x z i 1) (n : ℕ) : ∃ (c : A) (q : End Y), IsUnit (x c) ∧ Commute z q ∧ nq x i (c • z) = nq x i (z ^ n * q) := by
  obtain ⟨Q, u, h⟩ := s.2
  obtain ⟨q, G, e⟩ := bezout z Q n 1
  rw [← nq_eq_zero_iff_rankAt_zero] at h
  rw [pow_one] at e h
  exact ⟨_, _, map_pow x _ n ▸ u.pow n, commute_aeval z q, by rw [e, map_add, map_mul _ (aeval z G), h, mul_zero, add_zero]⟩

theorem sharp_of [IsLocalRing R] (s : Sharp x z) (e : w = f * z) (D : Coeff ((residue R).comp x))
    (h : ∀ i c, (∃ n : ℕ, (rep i D w ^ n) c = 0) → ∃ n : ℕ, (rep i D z ^ n) c = 0) : Sharp x w := by
  have fin (a b : End Y) (i : ℤ) : ∃ r, RankAt x ((a * z * b) ^ 1 : End Y) i r := (s i).1.imp fun r k => by
    rw [pow_one] at k ⊢
    exact (k.postcomp a).precomp b
  have ri (a b : End Y) : Riesz ((residue R).comp x) (a * z * b) :=
    riesz_of_rank fun i => ⟨1, (fin a b i).imp fun _ k => k.of_ker (fun a e => by simp [e]) fun _ u => u.map (residue R)⟩
  have e₁ : f * z * 1 = w := by rw [e, mul_one]
  refine fun i => ⟨e₁ ▸ fin f 1 i, ?_⟩
  have nul {g : End Y} (k : RankAt ((residue R).comp x) g i 0) (c) : rep i D g c = 0 := HC_null D k c
  obtain ⟨n, -, Q, uQ, hQ⟩ := (e₁ ▸ ri f 1) i
  have zQ (c : (D.cx.obj Y).homology i) : rep i D z (rep i D (aeval w Q) c) = 0 := by
    obtain ⟨N, k⟩ := h i (rep i D (aeval w Q) c) ⟨n, by simpa only [map_mul, map_pow, Module.End.mul_apply] using nul hQ c⟩
    obtain ⟨a, q, u, co, eq⟩ := sharp_div (s i) N
    have := nul ((nullQuotient_eq_iff_rankAt.1 eq).of_ker (fun a e => by simp [e]) fun _ u => u.map (residue R)) (rep i D (aeval w Q) c)
    rw [(co.pow_left N).eq, map_sub, LinearMap.sub_apply, map_mul, map_pow, Module.End.mul_apply, k, map_zero, sub_zero] at this
    have sm : D.cx.map (a • z : End Y) = residue R (x a) • D.cx.map z := HomologicalComplex.hom_ext _ _ fun i => D.smul a (z.f i)
    exact (u.map (residue R)).smul_eq_zero.1 ((H_smul _ (D.cx.map z) _).symm.trans (congr(H $sm i _).symm.trans this))
  obtain ⟨a, q, u, co, eq⟩ := sharp_div (s i) 2
  obtain ⟨r, ⟨N, hN⟩, c, inj⟩ := exists_classes (ri q (aeval w Q)) D i
  obtain rfl : r = 0 := by
    have : rep i D (q * z * aeval w Q) (c 1) = 0 := by simp only [map_mul, Module.End.mul_apply, zQ, map_zero]
    by_contra ne
    exact one_ne_zero (congrFun (inj 1 1 this) ⟨0, by omega⟩)
  obtain ⟨r, hr⟩ := fin q (aeval w Q) i
  rw [pow_one] at hr
  obtain ⟨p, hp, root⟩ := exists_poly hr hN
  refine ⟨p.comp (a • Q), ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, Polynomial.eval_comp, ← coeff_zero_eq_eval_zero, ← residue_ne_zero_iff_isUnit]
    exact root _ (by rw [coeff_smul, smul_eq_mul, map_mul]; exact ((u.map (residue R)).mul uQ).ne_zero) fun _ u => (u.map (residue R)).ne_zero
  · have sc : nq x i (w * (q * z * aeval w Q)) = nq x i (aeval w (a • Q) * w) := by
      rw [← (commute_aeval w _).eq, map_smul (aeval w)]
      generalize aeval w Q = b
      rw [show w * (q * z * b) = f * (z ^ 2 * q) * b by simp only [e, ← co.eq, sq, mul_assoc],
        show w * a • b = f * (a • z) * b by simp only [e, mul_smul_comm, smul_mul_assoc], map_mul, map_mul, ← eq, ← map_mul, ← map_mul]
    rw [map_mul, map_mul _ _ w] at sc
    rw [← nq_eq_zero_iff_rankAt_zero, pow_one, (commute_aeval w _).eq, aeval_comp, map_mul, ← aeval_algHom_apply, ← semiconj_aeval sc, aeval_algHom_apply,
      nq_eq_zero_iff_rankAt_zero.2 hp, mul_zero]

theorem sharp_of_serves [IsLocalRing R] (s : Sharp x z) (e : w = f * z) (C : Coeff x) (m : Model (maximalIdeal R) (C.cx.map z))
    (h : m.Serves (C.cx.map w)) : Sharp x w := by
  have T : Coeff (residue R) := tens _
  exact sharp_of s e (C.comp T) fun i c k => (π_eq_zero m T (i := i) (c := c)).1 ((π_eq_zero h.model T (i := i) (c := c)).2 k)

theorem val_model {J : Ideal A} {z : Y ⟶ Y} (m : Model J z) (h : Cuts x (End.of (m.ι ≫ z ≫ m.π)) j) (n : Nil x (End.of (z - z ≫ m.π ≫ m.ι)))
    (f : Y ⟶ Y) (c : R) : Val x (End.of z) j f c ↔ Val x (End.of (m.ι ≫ z ≫ m.π)) j (m.ι ≫ f ≫ m.π) c := by
  have n' : Nil x (End.of z * (1 - proj m)) := Nil.congr (z := End.of z - proj m * End.of z) n fun i => by
    rw [← nullQuotient_eq_iff_rankAt, mul_one_sub, map_sub, map_sub, map_mul, map_mul, (commute_nq_of_htpy (f := proj m) (g := End.of z) m.comm).eq]
  have a : Htpy (z ≫ m.π) (m.π ≫ m.ι ≫ z ≫ m.π) := ⟨by simpa [m.ι_π] using m.comm.some.compRight m.π⟩
  have b : Htpy ((m.ι ≫ z ≫ m.π) ≫ m.ι) (m.ι ≫ z) := ⟨by simpa [reassoc_of% m.ι_π] using m.comm.some.compLeft m.ι⟩
  exact (h.transport (z := End.of z) (a := m.π) (b := m.ι) (Htpy.null _ ⟨.ofEq m.ι_π⟩) n' (a.null _) (b.null _)).2.2 f c

variable [IsCNL R] {I I' : Ideal R} {v v' : End Y → R}

theorem krull {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] (B : Submodule R M) (y : M) :
    y ∈ B ↔ ∀ n : ℕ, y ∈ B ⊔ maximalIdeal R ^ n • ⊤ := by
  refine ⟨fun h _ => Submodule.mem_sup_left h, fun h => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot R,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
  exact mem_of hb B.mkQ (by simpa using ha)

theorem krull_ideal (c : R) : c ∈ I ↔ ∀ n : ℕ, Ideal.Quotient.mk (maximalIdeal R ^ n) c ∈ I.map (Ideal.Quotient.mk _) := by
  simp only [Ideal.mem_quotient_iff_mem_sup, krull I c, smul_eq_mul, Ideal.mul_top]

theorem nilp (n : ℕ) : IsNilpotent ((maximalIdeal R).map (Ideal.Quotient.mk (maximalIdeal R ^ n))) :=
  ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩

theorem nilp_residue : IsNilpotent ((maximalIdeal R).map (residue R)) := ⟨1, (pow_one _).trans (Ideal.map_quotient_self _)⟩

theorem defines_congr (d : Defines x (maximalIdeal R) z j I v) (d' : Defines x (maximalIdeal R) w j I' v')
    (e : Null ((residue R).comp x) (z - w : End Y)) (e' : Null ((residue R).comp x) (w - z : End Y))
    (a : Null x (f * z - z * f : End Y)) (b : Null x (f * w - w * f : End Y)) {c : R} (h : v' f - c ∈ I') : v f - c ∈ I := by
  by_cases ne : I = ⊤
  · simp [ne]
  have u (N : ℕ) : IsUnit (v (w ^ N)) := by
    obtain ⟨-, hI, hv⟩ := d _ _ nilp_residue
    have self (g : End Y) : Null ((residue R).comp x) (g - g : End Y) := fun _ => nullQuotient_eq_iff_rankAt.1 rfl
    refine (residue_ne_zero_iff_isUnit _).1 fun k => ?_
    have p := (hv (w ^ N)).congr e (self _)
    rw [k] at p
    obtain ⟨n, p⟩ := p.mul p (.inl fun _ => nullQuotient_eq_iff_rankAt.1 (by rw [pow_mul_comm']))
    rw [show w ^ n * (w ^ N * w ^ N) * w ^ n = w ^ (n + N) * 1 * w ^ (n + N) by simp only [mul_one, ← pow_add]; congr 1; omega] at p
    have q : Val ((residue R).comp x) w j 1 0 := ⟨n + N, by simpa only [mul_zero, zero_smul] using p⟩
    have := (Val.iff val_one).1 (q.congr e' (self _))
    rw [hI, (Ideal.map_eq_bot_iff_le_ker _).2 (ker_residue (R := R) ▸ le_maximalIdeal ne)] at this
    simp at this
  refine (krull_ideal _).2 fun n => ?_
  obtain ⟨cz, hI, hv⟩ := d _ _ (nilp n)
  obtain ⟨cw, hI', hv'⟩ := d' _ _ (nilp n)
  generalize Ideal.Quotient.mk (maximalIdeal R ^ n) = g at cz hI hv cw hI' hv'
  obtain ⟨N, s⟩ := cw.riesz j
  have nul {f : End Y} (k : Null x f) : Null (g.comp x) f := fun i => (k i).of_ker (fun a e => by simp [e]) fun _ u => u.map g
  have := cz.compare (a := 𝟙 Y) (b := 𝟙 Y) (f := f) (f₁ := f) (r' := g c) s (hv (w ^ N)) (.inl (Htpy.null _ ⟨.refl f⟩)) (nul a) (nul b) (hv f)
    ((hv' f).iff.2 (by rw [hI', ← map_sub]; exact Ideal.mem_map_of_mem g h))
  rwa [Ideal.unit_mul_mem_iff_mem _ ((u N).map g), hI, ← map_sub] at this

variable (m : Summand x z)

theorem rankAt_id (h : ∃ n : ℕ, RankAt ((residue R).comp x) (z ^ n : End Y) i r) : RankAt (residue R) (𝟙 m.P) i r := by
  have := complete x Y
  obtain ⟨n, h⟩ := h
  have k := ((hat x).lift Y).rankAt (z := z ^ (n + 1)) (x := residue R) (by rw [pow_succ]; exact h.precomp z)
  rw [map_pow] at k
  obtain ⟨e, he⟩ := (m.serves (w := (((hat x).lift Y).map z ^ (n + 1) : End _)) isUnit_one n.succ_ne_zero ⟨.ofEq (one_smul _ _).symm⟩).2.1
  have k : RankAt (residue R) e.hom i r := he ▸ (k.postcomp m.π).precomp m.ι
  simpa using (k.postcomp e.inv).add (Htpy.null (residue R) ⟨e.homotopyHomInvId.symm⟩ i)

theorem subsingleton (min : Minimal m.P) (h : Cuts ((residue R).comp x) z j) (i) (l : j < i) : Subsingleton (m.P.X i) :=
  (Module.finrank_eq_zero_iff_of_free R _).1 (Nat.le_zero.1 (finrank_le min (rankAt_id m (h.above i l))))

theorem rankAt_of_span (h : Riesz ((residue R).comp x) z) (t : Fin r → m.P.X i)
    (ht : ∀ y, ∃ (u : Fin r → R) (b : m.P.X (i - 1)), y = ∑ k, u k • t k + (m.P.d _ _).hom b) :
    ∃ n : ℕ, RankAt ((residue R).comp x) (z ^ n : End Y) i r := by
  have (C : Coeff x) (T : Coeff (residue R)) : ∃ r, (∃ n : ℕ, RankAt ((residue R).comp x) (z ^ n : End Y) i r) ∧
    ∃ c : (Fin r → ResidueField R) →ₗ[ResidueField R] (T.cx.obj (C.cx.obj Y)).homology i, ∀ (n : ℕ) u, (CoefficientHomologyMap T i (C.cx.map z) ^ n) (c u) = 0 → u = 0 :=
    exists_classes h (C.comp T) i
  obtain ⟨r', ⟨n, k⟩, c, inj⟩ := this (hat x) (tens _)
  exact ⟨n, k.mono (le_of_injective (residue R) t ht (CoefficientHomologyMap (tens (residue R)) i m.π ∘ₗ c) ((injective_iff_map_eq_zero _).2 fun u e =>
    ((π_eq_zero m (tens (residue R)) (c := c u)).1 e).elim fun n => inj n u))⟩

theorem act_iff (d : Defines x (maximalIdeal R) z j I v) (s : Subsingleton (m.P.X (j + 1))) (f : End Y) (c : R) :
    (∀ y, ((act m f).f j).hom y - c • y ∈ LinearMap.range (m.P.d (j - 1) j).hom) ↔ v f - c ∈ I := by
  have c₀ := (d _ _ nilp_residue).1
  have cP : Cuts (residue R) (End.of (act m z)) j :=
    ⟨riesz_of_rank fun i => ⟨0, exists_rankAt _ _ _⟩, fun i l => ⟨0, rankAt_id m (c₀.above i l)⟩, 0, rankAt_id m c₀.one⟩
  rw [krull_ideal, forall_congr' fun y => krull _ _, forall_comm]
  refine forall_congr' fun n => ?_
  obtain ⟨cz, hI, hv⟩ := d _ _ (nilp n)
  refine (val_top (z := End.of (act m z)) (f := End.of (act m f)) (x := Ideal.Quotient.mk _) m.inv _ (.refl _) (fun _ => rfl) c).symm.trans ?_
  rw [map_sub, ← hI, ← (hv f).iff, ← cz.val_lift ((hat x).lift Y)]
  have hk (a : R) (e : residue R a = 0) : IsNilpotent (Ideal.Quotient.mk (maximalIdeal R ^ n) a) :=
    ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow ((residue_eq_zero_iff _).1 e) n)⟩
  have hu (a : R) (u : IsUnit (residue R a)) : IsUnit (Ideal.Quotient.mk (maximalIdeal R ^ n) a) := (u.of_map _ _).map _
  exact (val_model m (cP.of_ker hk hu) (m.nil.of_ker hk hu) ((hat x).cx.map f) _).symm

theorem act_equiv (d : Defines x (maximalIdeal R) z j I v) (s : ∀ i > j, Subsingleton (m.P.X i)) (e : ∀ i ≠ j, m.P.ExactAt i) (u : IsUnit (v f)) :
    homotopyEquivalences _ _ (act m f) := by
  have : m.P.IsStrictlyLE j := (CochainComplex.isStrictlyLE_iff _ _).2 fun i l => have := s i l; ModuleCat.isZero_of_subsingleton _
  have := CochainComplex.isKProjective_of_projective m.P j
  refine (CochainComplex.IsKProjective.quasiIso_iff _).1 ⟨fun i => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  · refine quasiIsoAt_of ?_
    rw [(H_eq_smul (act m f) (𝟙 _) (v f)).1 fun y _ => (act_iff m d (s _ (by omega)) f _).2 (by simp) y,
      show H (𝟙 m.P) i = 1 from LinearMap.ext H_id]
    exact u.smul_bijective
  · exact (quasiIsoAt_iff_exactAt _ _ (e i ne)).2 (e i ne)

theorem exactAt_congr (m' : Summand x w) (e : Null ((residue R).comp x) (z - w : End Y)) (h : m.P.ExactAt i) : m'.P.ExactAt i := by
  have := complete x Y
  obtain ⟨k, -⟩ := Model.equiv m m' (maximalIdeal.isMaximal R).ne_top fun i =>
    (congrArg (RankAt (residue R) · i 0) ((hat x).cx.map_sub (f := z) (g := w))).mp ((hat x).rankAt (e i))
  exact exactAt_of_equiv k h

end ArtinAllFields.OperatorCalculus.OperatorSummand
