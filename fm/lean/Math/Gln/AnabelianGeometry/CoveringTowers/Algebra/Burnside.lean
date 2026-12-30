import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Burnside

open Matrix Module Submodule

variable {R S K V G ι κ n : Type*} [CommRing R] [CommRing S] [Field K]
  [AddCommGroup V] [Module K V] [Monoid G] [Fintype n] [DecidableEq n]

theorem adjoin_range_toSubmodule {A : Type*} [Ring A] [Algebra R A] (r : G →* A) :
    (Algebra.adjoin R (Set.range r)).toSubmodule = span R (Set.range r) := by
  rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem span_linearEquiv_eq_top_iff {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (e : A ≃ₗ[R] B) (x : ι → A) :
    span R (Set.range fun i => e (x i)) = ⊤ ↔ span R (Set.range x) = ⊤ := by
  rw [← Submodule.map_eq_top_iff (e := e), map_span, ← Set.range_comp]
  rfl

theorem eq_bot_or_eq_top_end {x : ι → End K V} (h : span K (Set.range x) = ⊤) {U : Submodule K V}
    (hU : ∀ i, ∀ v ∈ U, x i v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => top_unique fun w _ => ?_
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.1 hne
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K hv0
  have : span K (Set.range x) ≤ U.comap (LinearMap.applyₗ (R := K) (M₂ := V) v) :=
    span_le.2 (Set.range_subset_iff.2 (hU · v hv))
  have : φ v • w ∈ U := this (eq_top_iff'.1 h (φ.smulRight w))
  rwa [hφ, one_smul] at this

theorem eq_bot_or_eq_top {x : ι → Matrix n n K} (h : span K (Set.range x) = ⊤)
    {U : Submodule K (n → K)} (hU : ∀ i, ∀ v ∈ U, x i *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  eq_bot_or_eq_top_end ((span_linearEquiv_eq_top_iff toLin' x).2 h) hU

theorem exists_eq_smul_one {A : Type*} [Ring A] [Algebra R A] [Algebra.IsCentral R A] {s : Set A}
    (h : span R s = ⊤) {a : A} (ha : ∀ x ∈ s, x * a = a * x) : ∃ c : R, a = c • 1 := by
  have : LinearMap.mulRight R a = LinearMap.mulLeft R a := LinearMap.ext_on h ha
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (Algebra.IsCentral.mem_center_iff R).1 (Subalgebra.mem_center_iff.2 (LinearMap.congr_fun this))

theorem exists_eq_smul_of_intertwines {A : Type*} [Ring A] [Algebra R A] [Algebra.IsCentral R A]
    {x y : ι → A} (h : span R (Set.range x) = ⊤) {u a : A} (hu : IsUnit u)
    (hux : ∀ i, u * x i = y i * u) (ha : ∀ i, a * x i = y i * a) : ∃ c : R, a = c • u := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨c, hc⟩ := exists_eq_smul_one h (a := u⁻¹.val * a) (Set.forall_mem_range.2 fun i =>
    ((SemiconjBy.units_inv_symm_left (hux i)).mul_left (ha i)).symm)
  exact ⟨c, by simpa using congr(u.val * $hc)⟩

theorem exists_twist {E : Type*} [Group E] (N : Subgroup E) [N.Normal] (r r' : E →* Matrix n n R)
    (h : span R (r '' N) = ⊤) (hN : ∀ x ∈ N, r' x = r x) :
    ∃ ψ : E →* R, (∀ x ∈ N, ψ x = 1) ∧ ∀ e, r' e = ψ e • r e := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => rfl, fun _ => Subsingleton.elim _ _⟩
  rw [Set.image_eq_range] at h
  have (e : E) : ∃ c : R, r' e = c • r e := by
    refine exists_eq_smul_of_intertwines h (y := fun x => r (e * x.1 * e⁻¹)) ((Group.isUnit e).map r)
      (fun x => ?_) fun x => ?_
    · rw [← r.map_mul, ← r.map_mul, inv_mul_cancel_right]
    · rw [← hN x x.2, ← hN _ (‹N.Normal›.conj_mem _ x.2 e), ← r'.map_mul, ← r'.map_mul,
        inv_mul_cancel_right]
  choose c hc using this
  have key : ∀ e a, r' e = a • r e → c e = a := fun e a ha => by
    have : c e • (1 : Matrix n n R) = a • 1 := ((Group.isUnit e).map r).mul_right_cancel (by
      rw [smul_one_mul, smul_one_mul, ← hc, ha])
    simpa using congr_fun₂ this i i
  exact ⟨⟨⟨c, key 1 1 (by simp)⟩, fun a b => key _ _ (by
    rw [map_mul, map_mul, hc a, hc b, smul_mul_smul_comm])⟩, fun x hx => key x 1 (by simp [hN x hx]), hc⟩

theorem eq_of_trace_mul_eq {x : ι → Matrix n n R} (h : span R (Set.range x) = ⊤) {a b : Matrix n n R}
    (hab : ∀ i, (a * x i).trace = (b * x i).trace) : a = b :=
  ext_iff_trace_mul_right.2 <| LinearMap.congr_fun <| LinearMap.ext_on_range h
    (f := traceLinearMap n R R ∘ₗ .mulLeft R a) (g := traceLinearMap n R R ∘ₗ .mulLeft R b) hab

def discriminant [Fintype κ] [DecidableEq κ] (x : κ → Matrix n n R) : R :=
  (Matrix.of fun i j => (x i * x j).trace).det

section

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq n]

theorem discriminant_map (f : R →+* S) (x : κ → Matrix n n R) :
    discriminant (fun i => (x i).map f) = f (discriminant x) := by
  rw [discriminant, discriminant, f.map_det]
  congr 1
  ext i j
  simp [Matrix.trace, Matrix.mul_apply]

theorem exists_discriminant_eq (hκ : Fintype.card κ = Fintype.card n ^ 2) :
    ∃ (b : Basis κ R (Matrix n n R)) (u : R), IsUnit u ∧ ∀ x, discriminant x = u * b.det x ^ 2 := by
  let e : n × n ≃ κ := Fintype.equivOfCardEq (by simp [hκ, sq])
  let b := (stdBasis R n n).reindex e
  let σ := e.permCongr (Equiv.prodComm n n)
  refine ⟨b, (σ.sign : ℤ), σ.sign.isUnit.map (Int.castRingHom R), fun x => ?_⟩
  have : (Matrix.of fun i j => (x i * x j).trace) = (b.toMatrix x)ᵀ * (b.toMatrix x).submatrix σ id := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    simp [b, σ, Basis.toMatrix_apply, stdBasis, Matrix.trace, Matrix.mul_apply]
  rw [discriminant, this, det_mul, det_transpose, det_permute, b.det_apply]
  ring

theorem discriminant_smul_mem_span (hκ : Fintype.card κ = Fintype.card n ^ 2) (x : κ → Matrix n n R)
    (a : Matrix n n R) : discriminant x • a ∈ span R (Set.range x) := by
  obtain ⟨b, u, -, hb⟩ := exists_discriminant_eq (R := R) hκ
  rw [hb, sq, ← mul_assoc, mul_smul]
  refine smul_mem _ _ ((mem_span_range_iff_exists_fun R).2
    ⟨(b.toMatrix x).cramer (b.repr a), b.ext_elem fun i => ?_⟩)
  simpa [b.det_apply, mulVec, dotProduct, b.toMatrix_apply, mul_comm] using
    congr_fun (mulVec_cramer (b.toMatrix x) (b.repr a)) i

theorem isUnit_discriminant_iff (hκ : Fintype.card κ = Fintype.card n ^ 2) (x : κ → Matrix n n R) :
    IsUnit (discriminant x) ↔ span R (Set.range x) = ⊤ := by
  obtain ⟨b, u, hu, hb⟩ := exists_discriminant_eq (R := R) hκ
  rw [hb, IsUnit.mul_iff, and_iff_right hu, isUnit_pow_iff two_ne_zero, ← b.is_basis_iff_det]
  refine and_iff_right_of_imp fun h => ?_
  nontriviality R
  exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (finrank_eq_card_basis b).symm

end

theorem span_eq_top_iff_isUnit_discriminant [IsLocalRing R] (x : ι → Matrix n n R) :
    span R (Set.range x) = ⊤ ↔ ∃ c : n × n → ι, IsUnit (discriminant fun i => x (c i)) := by
  have hκ : Fintype.card (n × n) = Fintype.card n ^ 2 := by simp [sq]
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ =>
    eq_top_mono (span_mono (Set.range_comp_subset_range c x)) ((isUnit_discriminant_iff hκ _).1 hc)⟩
  obtain ⟨b, u, hu, hb⟩ := exists_discriminant_eq (R := R) hκ
  by_contra! hc
  have : (IsLocalRing.maximalIdeal R).mkQ.compMultilinearMap b.det.toMultilinearMap = 0 :=
    MultilinearMap.ext_of_span_eq_top (g := fun _ => x) (fun _ => h) fun c =>
      (Quotient.mk_eq_zero _).2 fun hd => hc c (hb _ ▸ hu.mul (hd.pow 2))
  exact (Quotient.mk_eq_zero _).1 (DFunLike.congr_fun this ⇑b) (b.isUnit_det b)

theorem span_eq_top_iff_discriminant_ne_zero (x : ι → Matrix n n K) :
    span K (Set.range x) = ⊤ ↔ ∃ c : n × n → ι, (discriminant fun i => x (c i)) ≠ 0 := by
  simp only [span_eq_top_iff_isUnit_discriminant, isUnit_iff_ne_zero]

theorem span_map_eq_top (f : R →+* S) {x : ι → Matrix n n R} (h : span R (Set.range x) = ⊤) :
    span S (Set.range fun i => (x i).map f) = ⊤ := by
  have key : ∀ a ∈ span R (Set.range x), a.map f ∈ span S (Set.range fun i => (x i).map f) := by
    intro a ha
    induction ha using span_induction with
    | mem a ha => exact subset_span (ha.imp fun i hi => by simp [hi])
    | zero => simp
    | add a b _ _ ha hb => exact Matrix.map_add f f.map_add a b ▸ add_mem ha hb
    | smul c a _ ha => exact Matrix.map_smul' f c a f.map_mul ▸ smul_mem _ _ ha
  refine eq_top_mono (span_le.2 (Set.range_subset_iff.2 fun ⟨i, j⟩ => ?_)) (stdBasis S n n).span_eq
  simpa [stdBasis_eq_single] using key (single i j 1) (h ▸ mem_top)

theorem span_map_eq_top_iff [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (x : ι → Matrix n n R) :
    span S (Set.range fun i => (x i).map f) = ⊤ ↔ span R (Set.range x) = ⊤ := by
  have := f.domain_isLocalRing
  simp only [span_eq_top_iff_isUnit_discriminant, discriminant_map, isUnit_map_iff]

theorem skolemNoether [IsLocalRing R] (f : Matrix n n R →ₐ[R] Matrix n n R) :
    ∃ u : (Matrix n n R)ˣ, ∀ a, f a = u.val * a * u⁻¹.val := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
  · exact ⟨1, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (f := fun i => f (single i i 1) k k) (by simp [← Matrix.sum_apply, ← map_sum, sum_single_one])
  let u : Matrix n n R := .of fun l j => f (single j i 1) l k
  have hmul : ∀ a l j, (f a * u) l j = f (a * single j i 1) l k := fun a l j => by rw [map_mul]; rfl
  have hv : Matrix.of (fun j l => f (single i j 1) k l) * u = f (single i i 1) k k • 1 := by
    ext j j'
    refine (hmul (single i j 1) k j').trans ?_
    by_cases h : j = j' <;> simp [-map_mul, h]
  have hu : IsUnit u := isUnit_of_mul_isUnit_right
    (hv ▸ Algebra.algebraMap_eq_smul_one (R := R) (A := Matrix n n R) _ ▸ hi.map _)
  refine ⟨hu.unit, fun a => (Units.eq_mul_inv_iff_mul_eq _).2 ?_⟩
  ext l j
  have : a * single j i 1 = ∑ m, a m j • single m i (1 : R) := by
    ext l' j'
    simp [Matrix.mul_apply, Matrix.sum_apply, single_apply, ite_and]
  rw [hu.unit_spec, hmul, this, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, mul_comm]; rfl

theorem exists_algEquiv_of_surjective {A : Type*} [Ring A] [Algebra R A] {φ ψ : A →ₐ[R] Matrix n n R}
    (hφ : Function.Surjective φ) (ht : ∀ a, (ψ a).trace = (φ a).trace) :
    ∃ f : Matrix n n R ≃ₐ[R] Matrix n n R, ∀ a, f (φ a) = ψ a := by
  have hκ : Fintype.card (n × n) = Fintype.card n ^ 2 := by simp [sq]
  obtain ⟨a, ha⟩ := hφ.comp_left (stdBasis R n n)
  have hd := (isUnit_discriminant_iff hκ _).2 (ha ▸ (stdBasis R n n).span_eq)
  have hs := (isUnit_discriminant_iff hκ (ψ ∘ a)).1 (by simpa [discriminant, ← map_mul, ht] using hd)
  have hψ : Function.Surjective ψ := (LinearMap.range_eq_top (f := ψ.toLinearMap)).1
    (eq_top_mono (span_le.2 (Set.range_comp_subset_range a ψ)) hs)
  have hker : RingHom.ker φ = RingHom.ker ψ := by
    ext c
    rw [RingHom.mem_ker, RingHom.mem_ker, ext_iff_trace_mul_right, hφ.forall, ext_iff_trace_mul_right,
      hψ.forall]
    simp [← map_mul, ht]
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective hφ).symm.trans
    ((Ideal.quotientEquivAlgOfEq R hker).trans (Ideal.quotientKerAlgEquivOfSurjective hψ)), by simp⟩

theorem exists_algEquiv_of_trace_eq (r r' : G →* Matrix n n R) (h : span R (Set.range r) = ⊤)
    (ht : ∀ g, (r' g).trace = (r g).trace) :
    ∃ f : Matrix n n R ≃ₐ[R] Matrix n n R, ∀ g, f (r g) = r' g := by
  obtain ⟨f, hf⟩ := exists_algEquiv_of_surjective (φ := MonoidAlgebra.lift R _ G r)
    (ψ := MonoidAlgebra.lift R _ G r')
    ((LinearMap.range_eq_top (f := (MonoidAlgebra.lift R _ G r).toLinearMap)).1
      (eq_top_mono (span_le.2 (Set.range_subset_iff.2 fun g => ⟨.of R G g, by simp⟩)) h))
    fun a => by simp [MonoidAlgebra.lift_apply, Finsupp.sum, ht]
  exact ⟨f, fun g => by simpa using hf (.of R G g)⟩

theorem span_eq_top_of_trace_eq (r r' : G →* Matrix n n R) (h : span R (Set.range r) = ⊤)
    (ht : ∀ g, (r' g).trace = (r g).trace) : span R (Set.range r') = ⊤ := by
  obtain ⟨f, hf⟩ := exists_algEquiv_of_trace_eq r r' h ht
  simpa [hf] using (span_linearEquiv_eq_top_iff f.toLinearEquiv r).2 h

theorem exists_conj_of_trace_eq [IsLocalRing R] (r r' : G →* Matrix n n R)
    (h : span R (Set.range r) = ⊤) (ht : ∀ g, (r' g).trace = (r g).trace) :
    ∃ u : (Matrix n n R)ˣ, ∀ g, r' g = u.val * r g * u⁻¹.val := by
  obtain ⟨f, hf⟩ := exists_algEquiv_of_trace_eq r r' h ht
  exact (skolemNoether f.toAlgHom).imp fun u hu g => (hf g).symm.trans (hu _)

theorem exists_linearEquiv_of_trace_eq [IsLocalRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] (r : G →* End R M) (r' : G →* End R N) (h : span R (Set.range r) = ⊤)
    (hd : finrank R N = finrank R M) (ht : ∀ g, LinearMap.trace R N (r' g) = LinearMap.trace R M (r g)) :
    ∃ e : M ≃ₗ[R] N, ∀ g v, e (r g v) = r' g (e v) := by
  let b := finBasis R M
  let b' := finBasisOfFinrankEq R N hd
  obtain ⟨u, hu⟩ := exists_conj_of_trace_eq ((LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp r)
    ((LinearMap.toMatrixAlgEquiv b').toMulEquiv.toMonoidHom.comp r')
    ((span_linearEquiv_eq_top_iff (LinearMap.toMatrix b b) r).2 h) fun g =>
      (LinearMap.trace_eq_matrix_trace R b' _).symm.trans
        ((ht g).trans (LinearMap.trace_eq_matrix_trace R b _))
  refine ⟨toLinOfInv b b' u.mul_inv u.inv_mul, fun g v => ?_⟩
  have : LinearMap.toMatrix b' b' (r' g) * u.val = u.val * LinearMap.toMatrix b b (r g) :=
    (Units.eq_mul_inv_iff_mul_eq _).1 (hu g)
  have := congr(toLin b b' $this v)
  rwa [toLin_mul b b' b', toLin_mul b b b', toLin_toMatrix, toLin_toMatrix, eq_comm] at this

end MainClauses.AnabelianReciprocity.Tower.Burnside
