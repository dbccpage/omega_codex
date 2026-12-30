import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Depth.CechExactness
noncomputable section
namespace ArtinSoluble.Z.K.Depth
variable {O R B J : Type} [CommRing O] [CommRing R] [CommRing B]

theorem exists_point [Algebra ℂ R] [Algebra.FiniteType ℂ R] (Q : Ideal R) [Q.IsMaximal] : ∃ ε : R →ₐ[ℂ] ℂ, ∀ g, g ∈ Q ↔ ε g = 0 := by
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ ℂ Q), fun g => by simp [Ideal.Quotient.eq_zero_iff_mem]⟩

variable (O) in
theorem isMaximal_of_finite [Algebra O R] [Algebra.FiniteType O R] (P : Ideal R) [hP : P.IsPrime] (m : (P.under O).IsMaximal)
    (s : Finset J) (F : J → Set R) (h : ∀ Q : Ideal R, Q.IsMaximal → P ≤ Q → ∃ x ∈ s, F x = Q) : P.IsMaximal := by
  let _ := Ideal.Quotient.field (P.under O)
  have : Algebra.FiniteType (O ⧸ P.under O) (R ⧸ P) := .of_restrictScalars_finiteType O _ _
  have : IsJacobsonRing (R ⧸ P) := isJacobsonRing_of_finiteType (A := O ⧸ P.under O)
  have e : P.jacobson = P := Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot.2 (this.out Ideal.isPrime_bot.isRadical)
  obtain ⟨T, hT⟩ := (((s.finite_toSet.image F).preimage SetLike.coe_injective.injOn).subset
    (t := {Q : Ideal R | P ≤ Q ∧ Q.IsMaximal}) fun Q k => h Q k.2 k.1).exists_finset_coe
  rw [Ideal.jacobson, ← hT, ← Finset.inf_id_eq_sInf] at e
  obtain ⟨Q, k, le⟩ := hP.inf_le'.1 e.le
  exact (hT.le k).1.antisymm le ▸ (hT.le k).2

theorem reg_of_der [IsNoetherianRing R] (ε : R →+* ℂ) (D : R → R) (mul : ∀ a b, D (a * b) = a * D b + b * D a) {I : Ideal R}
    (st : ∀ a ∈ I, D a ∈ I) {t} (ht : ε (D t) ≠ 0) : ∀ g, t * g ∈ I → ∃ u, ε u ≠ 0 ∧ u * g ∈ I := by
  obtain ⟨n, h⟩ : ∃ n : ℕ, ∀ g, t ^ (n + 1) * g ∈ I → ∃ u, ε u ≠ 0 ∧ u * (t ^ n * g) ∈ I := by
    obtain ⟨n, h⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R› ⟨fun n => Submodule.comap (LinearMap.mulLeft R (t ^ n)) I,
      monotone_nat_of_le_succ fun n g (k : t ^ n * g ∈ I) => show t ^ (n + 1) * g ∈ I by rw [pow_succ', mul_assoc]; exact I.mul_mem_left _ k⟩
    exact ⟨n, fun g k => ⟨1, by simp, I.mul_mem_left _ ((h _ n.le_succ).ge k)⟩⟩
  have pow (n : ℕ) : D (t ^ (n + 1)) = (n + 1) * t ^ n * D t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul, ih]; push_cast; ring
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih fun g k => ?_
    have d := st _ k
    rw [mul, pow] at d
    obtain ⟨u, hu, l⟩ := h (D g) (by convert sub_mem (I.mul_mem_left t d) (I.mul_mem_left ((n + 1) * D t) k) using 1; ring)
    exact ⟨u * (n + 1) * D t, by simp [hu, ht, Nat.cast_add_one_ne_zero], by convert sub_mem (I.mul_mem_left u d) l using 1; ring⟩

theorem dep_of_der [IsNoetherianRing R] [Fintype J] [DecidableEq J] (ε : R →+* ℂ) (D : J → R → R)
    (add : ∀ i a b, D i (a + b) = D i a + D i b) (mul : ∀ i a b, D i (a * b) = a * D i b + b * D i a) (t : J → R)
    (t0 : ∀ i, ε (t i) = 0) (dt : ∀ i j, ε (D i (t j)) = if i = j then 1 else 0) : Dep (RingHom.ker ε) (Fintype.card J) ⊥ := by
  refine .of_family t t0 fun s i n => ?_
  let M : Matrix J J R := .of fun i j => D i (t j)
  obtain ⟨E, m, e⟩ : ∃ E : R →+ R, (∀ a b, E (a * b) = a * E b + b * E a) ∧ ∀ j, E (t j) = (M.adjugate * M) i j :=
    ⟨.mk' (fun g => ∑ j, M.adjugate i j * D j g) (by simp [add, mul_add, Finset.sum_add_distrib]),
      by simp [mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm], fun _ => rfl⟩
  rw [Matrix.adjugate_mul] at e
  rw [sup_bot_eq]
  refine reg_of_der ε E m (fun a h => ?_) (by simp [e, RingHom.map_det, show M.map ε = 1 from Matrix.ext dt])
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, k, rfl⟩ := h; simp [e, (ne_of_mem_of_not_mem k n).symm]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ a b => rw [smul_eq_mul, m]; exact add_mem (Ideal.mul_mem_left _ _ b) (Ideal.mul_mem_right _ _ a)

theorem reg_flat [Algebra R B] [Module.Flat R B] {I : Ideal R} {t} (h : ∀ g, t * g ∈ I → g ∈ I) (g) :
    algebraMap R B t * g ∈ I.map (algebraMap R B) → g ∈ I.map (algebraMap R B) := by
  have := (((TensorProduct.tensorQuotEquivQuotSMul B I).isSMulRegular_congr t).1
    (((isSMulRegular_quotient_iff_mem_of_smul_mem I t).2 h).lTensor B))
  have := (isSMulRegular_quotient_iff_mem_of_smul_mem _ t).1 this g
  rwa [Ideal.smul_top_eq_map, Algebra.smul_def] at this

open MvPolynomial in
theorem reg_poly (𝔞 : Ideal O) (c : J → O) {s : Set J} {i} (n : i ∉ s) {I : Ideal (MvPolynomial J O)}
    (hI : I = .span ((fun i => X i - C (c i)) '' s) ⊔ 𝔞.map (algebraMap _ _)) (g) (h : (X i - C (c i)) * g ∈ I) : g ∈ I := by
  classical
  let σ : MvPolynomial J O →+* MvPolynomial J (O ⧸ 𝔞) :=
    eval₂Hom (C.comp (Ideal.Quotient.mk 𝔞)) fun j => (if j ∈ s then 0 else X j) + C (Ideal.Quotient.mk 𝔞 (c j))
  let τ := eval₂Hom (Ideal.quotientMap (I := 𝔞) I C (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hI.ge)))
    fun j => Ideal.Quotient.mk I (X j - C (c j))
  have e : τ.comp σ = Ideal.Quotient.mk I := ringHom_ext (by simp [σ, τ]) fun j => by
    by_cases m : j ∈ s
    · simpa [σ, τ, m] using (Ideal.Quotient.eq.2 (hI.ge (Ideal.mem_sup_left (Ideal.subset_span ⟨j, m, rfl⟩)))).symm
    · simp [σ, τ, m]
  have k : I ≤ RingHom.ker σ := hI.trans_le (sup_le (Ideal.span_le.2 (Set.image_subset_iff.2 fun j m => by simp [σ, m]))
    (Ideal.map_le_iff_le_comap.2 fun a m => by simp [σ, Ideal.Quotient.eq_zero_iff_mem.2 m]))
  have := k h
  rw [RingHom.mem_ker, map_mul, show σ (X i - C (c i)) = X i by simp [σ, n], isRegular_X.1.mul_left_eq_zero_iff] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← e, RingHom.comp_apply, this, map_zero]

theorem unram_ext [Algebra R B] [Algebra.FormallyUnramified R B] (f g : B →+* DualNumber ℂ)
    (e : g.comp (algebraMap R B) = f.comp (algebraMap R B)) (h : ∀ b, (f b).fst = (g b).fst) (b) : f b = g b :=
  let _ : Algebra R (DualNumber ℂ) := (f.comp (algebraMap R B)).toAlgebra
  DFunLike.congr_fun (Algebra.FormallyUnramified.ext' (R := R) (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    ⟨2, TrivSqZeroExt.kerIdeal_sq ℂ ℂ⟩ ⟨f, fun _ => rfl⟩ ⟨g, RingHom.congr_fun e⟩ h) b

theorem dep_of_smooth [Algebra O R] [Algebra.Smooth O R] (ε : R →ₐ[O] O) (P : Ideal R) [hP : P.IsPrime] (unit : ∀ g ∉ P, IsUnit (ε g))
    (j : O →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] (D : R → Module.Dual ℂ V) (add : ∀ a b v, D (a + b) v = D a v + D b v)
    (mul : ∀ a b v, D (a * b) v = j (ε a) * D b v + j (ε b) * D a v) (const : ∀ a v, D (algebraMap O R a) v = 0)
    (inj : ∀ v, (∀ a, D a v = 0) → v = 0) (𝔞 : Ideal O) : ∃ n ≥ Module.finrank ℂ V, Dep P n (𝔞.map (algebraMap O R)) := by
  have := j.domain_nontrivial
  obtain ⟨B, _, _, _, _, u, hu, _, n, _, _, _⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : Algebra R B) (_ : IsScalarTower O R B),
      ∃ u ∉ P, IsLocalization.Away u B ∧ ∃ (n : ℕ) (_ : Algebra (MvPolynomial (Fin n) O) B),
        IsScalarTower O (MvPolynomial (Fin n) O) B ∧ Algebra.IsStandardEtale (MvPolynomial (Fin n) O) B :=
    let ⟨u, hu, h⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := O) (p := P)
    ⟨Localization.Away u, inferInstance, inferInstance, inferInstance, inferInstance, u, hu, inferInstance, h⟩
  have lift {C : Type} [CommRing C] (f : R →+* C) (h : IsUnit (f u)) : ∃ F : B →+* C, ∀ a, F (algebraMap R B a) = f a :=
    ⟨_, IsLocalization.Away.lift_eq u h⟩
  have eC (a : O) : algebraMap (MvPolynomial (Fin n) O) B (.C a) = algebraMap R B (algebraMap O R a) :=
    (IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n) O) B a).symm.trans (IsScalarTower.algebraMap_apply ..)
  refine ⟨n, ?_, ?_⟩
  · choose N t ht using fun i : Fin n => IsLocalization.Away.surj u (algebraMap (MvPolynomial (Fin n) O) B (.X i))
    have (v : V) : ∃ F : B →+* DualNumber ℂ, ∀ a, F (algebraMap R B a) = TrivSqZeroExt.inl (M := ℂ) (j (ε a)) + TrivSqZeroExt.inr (R := ℂ) (D a v) :=
      lift (RingHom.mk' ⟨⟨fun a => (TrivSqZeroExt.inl (M := ℂ) (j (ε a)) + TrivSqZeroExt.inr (R := ℂ) (D a v) : DualNumber ℂ), by simp [show D 1 v = 0 by simpa using const 1 v]⟩,
        fun a b => by ext <;> simp [mul, mul_comm]⟩ fun a b => by ext <;> simp [add])
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by change IsUnit (j (ε u) + 0); rw [add_zero]; exact (unit u hu).map j))
    choose F hF using this
    have fst (v b) : (F v b).fst = (F 0 b).fst := RingHom.congr_fun (IsLocalization.ringHom_ext (.powers u)
      (j := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp (F v)) (k := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp (F 0))
      (by ext; simp [hF])) b
    refine (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => j (ε (u ^ N i)) • D (t i) - j (ε (t i)) • D (u ^ N i))
      ((injective_iff_map_eq_zero _).2 fun v h => inj v fun a => ?_)).trans_eq (by simp)
    have snd (v i) (h : j (ε (u ^ N i)) * D (t i) v - j (ε (t i)) * D (u ^ N i) v = 0) :
        (F v (algebraMap (MvPolynomial (Fin n) O) B (.X i))).snd = 0 := by
      have e := congrArg (F v) (ht i)
      have n0 : j (ε (u ^ N i)) ≠ 0 := by rw [map_pow]; exact (((unit u hu).pow _).map j).ne_zero
      rw [← map_pow, map_mul, hF, hF, TrivSqZeroExt.ext_iff] at e
      simp [-map_pow] at e
      exact mul_left_cancel₀ (mul_ne_zero n0 n0) (by rw [← e.1, ← e.2] at h; linear_combination h)
    simpa [hF] using congrArg TrivSqZeroExt.snd (unram_ext (R := MvPolynomial (Fin n) O) (F v) (F 0)
      (MvPolynomial.ringHom_ext (by simp [eC, hF, const]) fun i =>
        TrivSqZeroExt.ext (fst v _).symm ((snd 0 i (by simp)).trans (snd v i (congrFun h i)).symm)) (fst v) (algebraMap R B a))
  obtain ⟨E, hE⟩ := lift ε.toRingHom (unit u hu)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → O, ∀ i, E (algebraMap (MvPolynomial (Fin n) O) B (.X i)) = c i := ⟨_, fun _ => rfl⟩
  choose N t ht using fun i : Fin n => IsLocalization.Away.surj u (algebraMap (MvPolynomial (Fin n) O) B (.X i - .C (c i)))
  have un (i) := (IsLocalization.Away.algebraMap_isUnit (S := B) u).pow (N i)
  rw [← Fintype.card_fin n]
  refine .of_family t (fun i => by_contra fun k => (unit _ k).ne_zero (by simpa [hc, eC, hE] using (congrArg E (ht i)).symm))
    fun s i ni g h => ?_
  have e : (Ideal.span (t '' s) ⊔ 𝔞.map (algebraMap O R)).map (algebraMap R B) = Ideal.map (algebraMap (MvPolynomial (Fin n) O) B)
      (.span ((fun i => .X i - .C (c i)) '' s) ⊔ 𝔞.map (algebraMap O _)) := by
    simp only [Ideal.map_sup, Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_span, Set.image_image, ← ht]
    simp only [Set.image_eq_iUnion, Ideal.span_iUnion, Ideal.span_singleton_mul_right_unit (un _)]
  have k := Ideal.mem_map_of_mem (algebraMap R B) h
  rw [map_mul, ← ht, mul_right_comm, Ideal.mul_unit_mem_iff_mem _ (un i), e] at k
  obtain ⟨_, ⟨m, rfl⟩, l⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers u) B _ _).1 (e.ge (reg_flat (reg_poly 𝔞 c ni rfl) _ k))
  exact ⟨_, mt (hP.mem_of_pow_mem m) hu, l⟩

end ArtinSoluble.Z.K.Depth
