import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.CrystallineConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.IntegralModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.TwistedCocycleResidueSpan

section res
variable {E A : Type} [Field E] [CommRing A] [IsLocalRing A] [Algebra E A]

theorem res_exists (h : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ maximalIdeal A) :
    ∃ res : A →+* E, (∀ a, a - algebraMap E A (res a) ∈ maximalIdeal A) ∧ ∀ e, res (algebraMap E A e) = e := by
  choose f hf using h
  have u : ∀ a e, a - algebraMap E A e ∈ maximalIdeal A → f a = e :=
    fun a e he => ArtinGaloisProofs.SquareZeroLineRigidity.res_unique (hf a) he
  have hm : ∀ a b, f (a * b) = f a * f b := fun a b => by
    refine u _ _ ?_
    have e : a * b - algebraMap E A (f a * f b) = (a - algebraMap E A (f a)) * b +
        algebraMap E A (f a) * (b - algebraMap E A (f b)) := by rw [map_mul]; ring
    rw [e]; exact add_mem (Ideal.mul_mem_right _ _ (hf a)) (Ideal.mul_mem_left _ _ (hf b))
  have ha : ∀ a b, f (a + b) = f a + f b := fun a b => by
    refine u _ _ ?_
    have e : a + b - algebraMap E A (f a + f b) = (a - algebraMap E A (f a)) + (b - algebraMap E A (f b)) := by
      rw [map_add]; ring
    rw [e]; exact add_mem (hf a) (hf b)
  exact ⟨RingHom.mk ⟨⟨f, u _ _ (by simp)⟩, hm⟩ (u _ _ (by simp)) ha, hf, fun e => u _ _ (by simp)⟩

theorem ell_exists {η : A} (hη : η ≠ 0) : ∃ ℓ : A →ₗ[E] E, ∀ e, ℓ (η * algebraMap E A e) = e := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[E] E, φ η ≠ 0 := by
    by_contra h
    push_neg at h
    exact hη ((Module.forall_dual_apply_eq_zero_iff E η).1 h)
  refine ⟨(φ η)⁻¹ • φ, fun e => ?_⟩
  rw [mul_comm η, ← Algebra.smul_def, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp

end res

section model
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

abbrev oE (E : Cf p) : OE E →+* E := ArtinGaloisProofs.SquareZeroLineRigidity.toE E

theorem norm_oE_le_one (o : OE E) : ‖((oE E o : E) : Ql p)‖ ≤ 1 := ArtinGaloisProofs.SquareZeroLineRigidity.norm_coe_integer_le_one₁₁ o

theorem exists_oE_eq_of_norm_le_one {x : E} (hx : ‖(x : Ql p)‖ ≤ 1) : ∃ o : OE E, oE E o = x :=
  ⟨⟨x, ArtinGaloisProofs.SquareZeroLineRigidity.mem_integers_iff_norm_le_one₃.2 ⟨x.2, hx⟩⟩, rfl⟩

theorem mk_eq (N : ℕ) {x y : OE E} (h : ‖((oE E x - oE E y : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N) :
    Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N}) x = Ideal.Quotient.mk _ y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine LocalLiftingRing.dvd_of_norm ?_ ?_
  · simpa using pow_ne_zero N (LocalLiftingRing.l_ne (l := p))
  · rw [← map_sub] at h
    have e : ((oE E (x - y) : E) : Ql p) = ((x - y : OE E) : Ql p) := rfl
    rw [e] at h
    simpa [norm_pow] using h

theorem norm_of_mk (N : ℕ) {x y : OE E}
    (h : Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N}) x = Ideal.Quotient.mk _ y) :
    ‖((oE E x - oE E y : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨o, ho⟩ := h
  rw [← map_sub, ← ho]
  have e : ((oE E (o * (p : OE E) ^ N) : E) : Ql p) = (o : Ql p) * (p : Ql p) ^ N := by
    show ((o * (p : OE E) ^ N : OE E) : Ql p) = _
    push_cast; rfl
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (ArtinGaloisProofs.SquareZeroLineRigidity.norm_coe_integer_le_one₁₁ o)

variable {A : Type} [CommRing A] [Algebra E A] {A₀ : CompleteNoetherianLocalAlgebra E} (f : A₀.R →+* A)
  (hfo : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A (oE E o))
  (hfin : Module.Finite (OE E) (A₀.R ⧸ RingHom.ker f))

include hfo hfin in
theorem gens : ∃ (n : ℕ) (b : Fin n → A₀.R), ∀ r, ∃ c : Fin n → OE E,
    r - ∑ i, algebraMap (OE E) A₀.R (c i) * b i ∈ RingHom.ker f := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := OE E) (M := A₀.R ⧸ RingHom.ker f)
  choose b hb using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨n, b, fun r => ?_⟩
  have hm : Ideal.Quotient.mk (RingHom.ker f) r ∈ Submodule.span (OE E) (Set.range v) := hv ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hb, Algebra.smul_def]; rfl

include hfo hfin in
theorem bound1 (φ : A →ₗ[E] E) : ∃ C : ℝ, ∀ r, ‖((φ (f r) : E) : Ql p)‖ ≤ C := by
  obtain ⟨n, b, hb⟩ := gens f hfo hfin
  refine ⟨∑ i, ‖((φ (f (b i)) : E) : Ql p)‖, fun r => ?_⟩
  obtain ⟨c, hc⟩ := hb r
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_sum] at hc
  have e : φ (f r) = ∑ i, oE E (c i) * φ (f (b i)) := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfo, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [e]
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_oE_le_one _)

include hfo hfin in
theorem deep (hfd : FiniteDimensional ℚ_[p] E) (k : ℕ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ r ∈ Ring.jacobson A₀.R ^ l, ∃ r', f r = algebraMap E A ((p : E) ^ k) * f r' := by
  obtain ⟨n, b, hb⟩ := gens f hfo hfin
  let I : Ideal A₀.R := Ideal.span {(p : A₀.R) ^ k} ⊔ RingHom.ker f
  have := ArtinGaloisProofs.JetCocycleConstruction.finite_integers_quotient_prime_pow₂ hfd k
  have hI : Finite (A₀.R ⧸ I) := by
    refine Finite.of_surjective (fun v : Fin n → OE E ⧸ Ideal.span {(p : OE E) ^ k} =>
      Ideal.Quotient.mk I (∑ i, algebraMap (OE E) A₀.R (v i).out * b i)) fun x => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hb r
    refine ⟨fun i => Ideal.Quotient.mk _ (c i), ?_⟩
    rw [Ideal.Quotient.eq]
    have h1 : ∑ i, algebraMap (OE E) A₀.R (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) (c i)).out * b i
        - ∑ i, algebraMap (OE E) A₀.R (c i) * b i ∈ I := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [← sub_mul, ← map_sub]
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
        (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) (c i))))
      rw [← ht, map_mul, map_pow, map_natCast]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    have h2 := sub_mem h1 (Ideal.mem_sup_right (S := Ideal.span {(p : A₀.R) ^ k}) hc)
    convert h2 using 1
    abel
  obtain ⟨l, hl1, hl⟩ := ArtinGaloisProofs.JetCocycleConstruction.max_pow_le I hI
  refine ⟨l, hl1, fun r hr => ?_⟩
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hr
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hl hr)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨t, ?_⟩
  rw [← e, map_add, RingHom.mem_ker.1 hz, add_zero, ← ht, map_mul, map_pow, map_natCast, map_pow, map_natCast, mul_comm]

include hfo hfin in
theorem bound2 {m : ℕ} (φ : Matrix (Fin m) (Fin m) A →ₗ[E] E) :
    ∃ C : ℝ, ∀ M : Matrix (Fin m) (Fin m) A₀.R, ‖((φ (M.map f) : E) : Ql p)‖ ≤ C := by
  choose C hC using fun c : Fin m × Fin m =>
    bound1 f hfo hfin (φ.comp (Matrix.singleLinearMap E c.1 c.2))
  refine ⟨∑ c, C c, fun M => ?_⟩
  have e : M.map f = ∑ c : Fin m × Fin m, Matrix.single c.1 c.2 (f (M c.1 c.2)) := by
    rw [Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  rw [e, map_sum]
  push_cast
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hC c _)

include hfo hfin in
theorem close (hfd : FiniteDimensional ℚ_[p] E) {m : ℕ} (k : ℕ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ M M' : Matrix (Fin m) (Fin m) A₀.R,
      M.map (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ l)) = M'.map (Ideal.Quotient.mk _) →
      ∃ D : Matrix (Fin m) (Fin m) A₀.R, M.map f - M'.map f = ((p : E) ^ k) • D.map f := by
  obtain ⟨l, hl, h⟩ := deep f hfo hfin hfd k
  refine ⟨l, hl, fun M M' e => ?_⟩
  choose D hD using fun i j => h (M i j - M' i j) (Ideal.Quotient.eq.1 (congrFun (congrFun e i) j))
  refine ⟨D, Matrix.ext fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, Algebra.smul_def]
  show f (M i j) - f (M' i j) = _
  rw [← map_sub, hD]
  rfl

end model

section alg
variable {R R' : Type} [CommRing R] [CommRing R'] {m : ℕ}

def LieAlgebraInvolution (u : ℤˣ) (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R := if u = 1 then M else -Mᵀ

def InvolutionDerivative (u : ℤˣ) (ri U : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R := if u = 1 then U else -(ri * U * ri)ᵀ

theorem Th_zero (u : ℤˣ) : LieAlgebraInvolution u (0 : Matrix (Fin m) (Fin m) R) = 0 := by
  unfold LieAlgebraInvolution; split_ifs <;> simp

def Cid (u : ℤˣ) (ra rb : GL (Fin m) R) (wa wb wab : Matrix (Fin m) (Fin m) R) : Prop :=
  wab = wa * (th u rb).val + ra.val * InvolutionDerivative u (rb⁻¹).val wb

theorem twistedCocycleIdentity_map (φ : R →+* R') {u : ℤˣ} {ra rb : GL (Fin m) R} {wa wb wab : Matrix (Fin m) (Fin m) R}
    (h : Cid u ra rb wa wb wab) : Cid u (Matrix.GeneralLinearGroup.map φ ra) (Matrix.GeneralLinearGroup.map φ rb)
      (wa.map φ) (wb.map φ) (wab.map φ) := by
  have hD : (InvolutionDerivative u (rb⁻¹).val wb).map φ = InvolutionDerivative u (Matrix.GeneralLinearGroup.map φ rb)⁻¹.val (wb.map φ) := by
    rw [← map_inv]
    change φ.mapMatrix (InvolutionDerivative u (rb⁻¹).val wb) = _
    unfold InvolutionDerivative
    split_ifs
    · rfl
    · rw [map_neg]
      show -((rb⁻¹).val * wb * (rb⁻¹).val)ᵀ.map φ = _
      rw [Matrix.transpose_map, Matrix.map_mul, Matrix.map_mul]
      rfl
  unfold Cid at h ⊢
  rw [← ArtinGaloisProofs.SquareZeroLineRigidity.map_th, ← hD, h]
  change φ.mapMatrix _ = φ.mapMatrix wa * φ.mapMatrix (th u rb).val + φ.mapMatrix ra.val * φ.mapMatrix _
  simp only [map_add, map_mul]

theorem twistedCocycleIdentity_of_map_injective (φ : R →+* R') (hφ : Function.Injective φ) {u : ℤˣ} {ra rb : GL (Fin m) R}
    {wa wb wab : Matrix (Fin m) (Fin m) R} (h : Cid u (Matrix.GeneralLinearGroup.map φ ra)
      (Matrix.GeneralLinearGroup.map φ rb) (wa.map φ) (wb.map φ) (wab.map φ)) : Cid u ra rb wa wb wab := by
  have h2 := twistedCocycleIdentity_map φ (u := u) (ra := ra) (rb := rb) (wa := wa) (wb := wb)
    (wab := wa * (th u rb).val + ra.val * InvolutionDerivative u (rb⁻¹).val wb) rfl
  exact Matrix.map_injective hφ (h.trans h2.symm)

theorem twisted_cocycle_of_Cid {u : ℤˣ} {ra rb : GL (Fin m) R} {wa wb wab : Matrix (Fin m) (Fin m) R}
    (h : Cid u ra rb wa wb wab) :
    wab * (ra * th u rb)⁻¹.val = wa * (ra⁻¹).val + ra.val * LieAlgebraInvolution u (wb * (rb⁻¹).val) * (ra⁻¹).val := by
  have key : InvolutionDerivative u (rb⁻¹).val wb * ((th u rb)⁻¹).val = LieAlgebraInvolution u (wb * (rb⁻¹).val) := by
    unfold InvolutionDerivative LieAlgebraInvolution th
    split_ifs
    · rfl
    · show -((rb⁻¹).val * wb * (rb⁻¹).val)ᵀ * (rb.val)ᵀ = _
      rw [Matrix.neg_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul]
  rw [h, mul_inv_rev, Units.val_mul, Matrix.add_mul, ← key]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (th u rb).val, Units.mul_inv, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]

end alg
end ArtinGaloisProofs.TwistedCocycleResidueSpan
