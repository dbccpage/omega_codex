import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.ActingAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FlatnessAndPoints
section
open Matrix IsLocalRing
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
variable {A B : Type} [CommRing A] [Ring B] [Algebra A B]
lemma mulL {I : Ideal A} {x : B} (h : x ∈ I • (⊤ : Submodule A B)) (y : B) : y * x ∈ I • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial)
    fun a b c d => by rw [mul_add]; exact add_mem c d
lemma mulR {I : Ideal A} {x : B} (h : x ∈ I • (⊤ : Submodule A B)) (y : B) : x * y ∈ I • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial)
    fun a b c d => by rw [add_mul]; exact add_mem c d
lemma mulM {I J : Ideal A} {x y : B} (h : x ∈ I • (⊤ : Submodule A B)) (h' : y ∈ J • (⊤ : Submodule A B)) :
    x * y ∈ (I * J) • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by
      rw [smul_mul_assoc, Submodule.mul_smul]; exact Submodule.smul_mem_smul hr (mulL h' n))
    fun a b c d => by rw [add_mul]; exact add_mem c d
lemma prec (I : Ideal A) [IsPrecomplete I A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 fun y => ?_
  obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction z with
  | zero => exact ⟨0, by simp⟩
  | add a b c d =>
    obtain ⟨u, hu⟩ := c
    obtain ⟨v, hv⟩ := d
    exact ⟨u + v, by simp [hu, hv]⟩
  | tmul r x =>
    obtain ⟨s, rfl⟩ := AdicCompletion.of_surjective I A r
    refine ⟨s • x, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion I A) s _).symm
lemma idem (I : Ideal A) [h1 : IsPrecomplete I B] [h2 : IsHausdorff I B] (x : B)
    (hx : x * x - x ∈ I • (⊤ : Submodule A B)) : ∃ e : B, e * e = e ∧ e - x ∈ I • (⊤ : Submodule A B) := by
  let f : B → B := fun x => 3 * (x * x) - 2 * (x * x * x)
  have mono : ∀ {m n : ℕ}, m ≤ n → I ^ n • (⊤ : Submodule A B) ≤ I ^ m • ⊤ := fun h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have a : ∀ n, f^[n] x * f^[n] x - f^[n] x ∈ I ^ (n + 1) • (⊤ : Submodule A B) := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize f^[n] x = y at *
      have : f y * f y - f y = (y * y - y) * (y * y - y) * (4 * (y * y) - 4 * y - 3) := by
        simp only [f]; noncomm_ring
      rw [this]
      have := mulM ih ih
      rw [← pow_add] at this
      exact mulR (mono (by omega) this) _
  have b : ∀ n, f^[n + 1] x - f^[n] x ∈ I ^ (n + 1) • (⊤ : Submodule A B) := fun n => by
    have := a n
    rw [Function.iterate_succ_apply']
    generalize f^[n] x = y at *
    rw [show f y - y = (y * y - y) * (1 - 2 * y) by simp only [f]; noncomm_ring]
    exact mulR this _
  obtain ⟨L, hL⟩ := h1.prec (f := fun n => f^[n] x) fun {m n} h => by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (SModEq.sub_mem.2 (mono (by omega) (b n))).symm
  simp only [SModEq.sub_mem] at hL
  refine ⟨L, sub_eq_zero.1 (h2.haus _ fun n => SModEq.zero.2 ?_), ?_⟩
  · have := hL n
    have a := mono n.le_succ (a n)
    generalize f^[n] x = y at *
    rw [show L * L - L = (y * y - y) + (y - L) - (y - L) * L - y * (y - L) by noncomm_ring]
    exact sub_mem (sub_mem (add_mem a this) (mulR this _)) (mulL this _)
  · have := sub_mem (b 0) (hL 1)
    simpa using this
variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Module.Finite A B]
theorem units {n : Type} [Fintype n] [DecidableEq n] (o : n) (π : B →ₐ[A] Matrix n n (ResidueField A))
    (sj : Function.Surjective π) (hk : ∀ x, π x = 0 → x ∈ maximalIdeal A • (⊤ : Submodule A B)) :
    ∃ (e : B) (v w : n → B) (R : B → Matrix n n A), π e = single o o 1 ∧
      (∀ x i k, w i * x * v k = R x i k • e) ∧ ∀ x, (R x).map (residue A) = π x := by
  have := prec (maximalIdeal A) B
  have k0 : ∀ x ∈ maximalIdeal A • (⊤ : Submodule A B), π x = 0 := fun x hx =>
    Submodule.smul_induction_on hx (fun r hr n _ => by
      rw [map_smul, ← algebraMap_smul (ResidueField A), ResidueField.algebraMap_eq,
        (residue_eq_zero_iff r).2 hr, zero_smul]) fun a b c d => by rw [map_add, c, d, add_zero]
  obtain ⟨x, hx⟩ := sj (single o o 1)
  obtain ⟨e, he, h⟩ := idem (maximalIdeal A) x (hk _ (by simp [hx]))
  have pe : π e = single o o 1 := by
    have := k0 _ h
    rwa [map_sub, sub_eq_zero, hx] at this
  have sm : ∀ a : A, π (a • e) = single o o (residue A a) := fun a => by
    rw [map_smul, pe, smul_single, Algebra.smul_def, mul_one]; rfl
  let c : B →ₗ[A] B := LinearMap.mulLeftRight A (e, e)
  have hc : ∀ x, c x = e * x * e := fun _ => rfl
  have : LinearMap.range c ≤ Submodule.span A {e} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨a, ha⟩ := residue_surjective (π x o o)
      have : c x - a • e ∈ maximalIdeal A • (⊤ : Submodule A B) := hk _ (by
        rw [map_sub, sm, hc, map_mul, map_mul, pe, single_mul_mul_single, ha]; simp)
      have := Submodule.mem_map_of_mem (f := c) this
      rw [Submodule.map_smul'', Submodule.map_top, map_sub, map_smul, hc e, he, he, hc, hc, ← mul_assoc,
        ← mul_assoc, he, mul_assoc _ e e, he] at this
      rw [hc, ← add_sub_cancel (a • e) (e * x * e)]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) this)
  choose r hr using fun x => Submodule.mem_span_singleton.1 (this (LinearMap.mem_range_self c x))
  choose b hb using fun k => sj (single k o 1)
  choose d hd using fun k => sj (single o k 1)
  refine ⟨e, fun k => b k * e, fun i => e * d i, fun x => of fun i k => r (d i * x * b k), pe,
    fun x i k => by simp only [of_apply, hr, hc, mul_assoc], fun x => ?_⟩
  ext i k
  have := congrArg π (hr (d i * x * b k))
  rw [sm, hc] at this
  simp only [map_mul, pe, hb, hd, single_mul_mul_single] at this
  simpa using congrFun (congrFun this o) o
omit [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Module.Finite A B] in
theorem conj {n C : Type} [Fintype n] [DecidableEq n] [CommRing C] [IsLocalRing C] [Algebra A C]
    (φ : B →ₐ[A] Matrix n n C) {e : B} {v w : n → B} {R : B → Matrix n n A}
    (h : ∀ x i k, w i * x * v k = R x i k • e) (he : IsUnit (φ e).trace) (hU : IsUnit (R 1).det) :
    ∃ Y : GL n C, ∀ x, (R x * (R 1)⁻¹).map (algebraMap A C) = Y * φ x * (Y⁻¹).val := by
  obtain ⟨a, -, u, hu⟩ := IsLocalRing.exists_of_isUnit_sum he
  let X : Matrix n n C := of fun p k => φ (v k) p a
  let Y : Matrix n n C := of fun i p => u⁻¹.val * φ (w i) a p
  have k : ∀ x, Y * φ x * X = (R x).map (algebraMap A C) := fun x => by
    ext i k
    have := congrFun (congrFun (congrArg φ (h x i k)) a) a
    rw [map_mul, map_mul, map_smul, Matrix.smul_apply, show φ e a a = u from hu.symm, Algebra.smul_def] at this
    rw [Matrix.map_apply, ← Units.mul_inv_cancel_right (algebraMap A C _) u, ← this, mul_comm]
    simp only [mul_apply, X, Y, of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have k1 := k 1
  rw [map_one, mul_one] at k1
  have k2 : Y * (X * ((R 1)⁻¹).map (algebraMap A C)) = 1 := by
    rw [← mul_assoc, k1, ← Matrix.map_mul, mul_nonsing_inv _ hU, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨Y, _, k2, mul_eq_one_comm.1 k2⟩, fun x => ?_⟩
  rw [Matrix.map_mul, ← k, mul_assoc]; rfl
end UnitarySimilitudeShimura.IdempotentLifting₂
end
end
section
open Matrix IsLocalRing
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
lemma eq_zero_of_trace_mul_of_span_top {K n Γ : Type} [Field K] [Fintype n] [DecidableEq n] {f : Γ → Matrix n n K}
    (h : Submodule.span K (Set.range f) = ⊤) {Z : Matrix n n K} (hZ : ∀ g, (f g * Z).trace = 0) : Z = 0 := by
  have : traceLinearMap n K K ∘ₗ LinearMap.mulRight K Z = 0 := LinearMap.ext_on_range h hZ
  exact ext_iff_trace_mul_left.2 fun x => by simpa using LinearMap.congr_fun this x
lemma ex_gram {K n Γ : Type} [Field K] [Fintype n] [DecidableEq n] {f : Γ → Matrix n n K}
    (h : Submodule.span K (Set.range f) = ⊤) :
    ∃ g : n × n → Γ, (of fun a b => (f (g a) * f (g b)).trace).det ≠ 0 := by
  obtain ⟨s, g, -, h1, h2⟩ := exists_linearIndependent' K f
  have : Finite s := h2.finite
  have := Fintype.ofFinite s
  have c : Fintype.card (n × n) = Fintype.card s := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk h2 (h1.trans h).ge)]; simp [Module.finrank_matrix]
  let ε := Fintype.equivOfCardEq c
  refine ⟨g ∘ ε, fun e => ?_⟩
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 e
  refine x0 (funext (Fintype.linearIndependent_iff.1 (h2.comp ε ε.injective) x (eq_zero_of_trace_mul_of_span_top (h1.trans h) fun a => ?_)))
  obtain ⟨a, rfl⟩ := ε.surjective a
  have := congrFun hx a
  simpa [mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm] using this
lemma eq_zero_of_trace_mul_of_gram_isUnit {C n : Type} [CommRing C] [Fintype n] [DecidableEq n] {f : n × n → Matrix n n C}
    (h : IsUnit (of fun a b => (f a * f b).trace).det) {Z : Matrix n n C} (hZ : ∀ g, (f g * Z).trace = 0) :
    Z = 0 := by
  let P : Matrix (n × n) (n × n) C := of fun a p => f a p.1 p.2
  have : (of fun a b => (f a * f b).trace) = P * of fun p b => f b p.2 p.1 := by
    ext a b; simp [P, mul_apply, trace, Fintype.sum_prod_type]
  rw [this, det_mul] at h
  have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det P).2 (isUnit_of_mul_isUnit_left h))
    (a₁ := fun p => Z p.2 p.1) (a₂ := 0) (by
      ext a
      simpa [P, mul_apply, trace, Fintype.sum_prod_type, mulVec, dotProduct] using hZ a)
  ext i j; exact congrFun this (j, i)
end UnitarySimilitudeShimura.IdempotentLifting₂
namespace UnitarySimilitudeShimura
open IdempotentLifting₂
theorem carayol : Carayol := by
  intro A _ _ _ _ J _ A' _ _ i _ Γ _ N r t ρ inj hr hs hρ
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨1, fun g => by rw [inj (t g) fun j => by simp [hr]]; simp, fun _ => Subsingleton.elim _ _,
      fun j => ⟨1, fun _ => Subsingleton.elim _ _⟩⟩
  let _ : ∀ j, Algebra A (A' j) := fun j => (i j).toAlgebra
  have ia : ∀ j, algebraMap A (A' j) = i j := fun _ => rfl
  let o := MonoidAlgebra.of A Γ
  let r' := fun j => MonoidAlgebra.lift A _ Γ ((Units.coeHom _).comp (r j))
  let ρ' := MonoidAlgebra.lift A _ Γ ((Units.coeHom _).comp ρ)
  have ro : ∀ j g, r' j (o g) = (r j g).val := fun j g => MonoidAlgebra.lift_of _ _
  have ρo : ∀ g, ρ' (o g) = (ρ g).val := fun g => MonoidAlgebra.lift_of _ _
  let τ := lin A t
  have τo : ∀ g, τ (o g) = t g := lin_of t
  have h1 : ∀ j x, i j (τ x) = (r' j x).trace := fun j x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact (congrArg _ (τo g)).trans ((hr j g).trans (congrArg _ (ro j g).symm))
    | add x y a b => simp only [map_add, a, b, trace_add]
    | smul c x a => rw [map_smul τ, map_smul _ c x, trace_smul, smul_eq_mul, map_mul, a, Algebra.smul_def, ia]
  have h2 : ∀ x, residue A (τ x) = (ρ' x).trace := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact (congrArg _ (τo g)).trans ((hρ g).trans (congrArg _ (ρo g).symm))
    | add x y a b => simp only [map_add, a, b, trace_add]
    | smul c x a => rw [map_smul τ, map_smul _ c x, trace_smul, smul_eq_mul, map_mul, a, Algebra.smul_def]; rfl
  let I : Ideal (MonoidAlgebra A Γ) :=
    { carrier := {x | ∀ j, r' j x = 0}
      add_mem' := fun a b j => by rw [map_add, a, b, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x a j => by rw [smul_eq_mul, map_mul, a, mul_zero] }
  have : I.IsTwoSided := ⟨fun b a j => by rw [map_mul, a, zero_mul]⟩
  let q := Ideal.Quotient.mkₐ A I
  have sj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective A I
  let φ := fun j => Ideal.Quotient.liftₐ I (r' j) fun x h => h j
  let π := Ideal.Quotient.liftₐ I ρ' fun x h => eq_zero_of_trace_mul_of_span_top hs fun g => by
    rw [← ρo, ← map_mul, ← h2, inj (τ _) fun j => by rw [h1, map_mul, h j, mul_zero, trace_zero], map_zero]
  have φq : ∀ j x, φ j (q x) = r' j x := fun _ _ => rfl
  have πq : ∀ x, π (q x) = ρ' x := fun _ => rfl
  have un : ∀ a : A, residue A a ≠ 0 → IsUnit a := fun a h => (residue_ne_zero_iff_isUnit a).1 h
  obtain ⟨g, hg⟩ := ex_gram hs
  let M : Matrix (Fin N × Fin N) (Fin N × Fin N) A := of fun a b => t (g a * g b)
  have hM : IsUnit M.det := un _ (by
    rwa [RingHom.map_det, show (residue A).mapMatrix M = of fun a b => ((ρ (g a)).val * (ρ (g b)).val).trace by
      ext a b; simp [M, hρ]])
  have dec : ∀ x, q x = ∑ b, (M⁻¹ *ᵥ fun a => τ (o (g a) * x)) b • q (o (g b)) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine Ideal.Quotient.eq.2 fun j => eq_zero_of_trace_mul_of_gram_isUnit (f := fun a => (r j (g a)).val) ?_ fun a => ?_
    · have := hM.map (i j)
      rw [RingHom.map_det] at this
      convert this using 2; ext a b; simp [M, hr]
    · rw [← ro, ← map_mul, ← h1, mul_sub, map_sub, Finset.mul_sum, map_sum]
      have := congrFun (mulVec_mulVec (fun a => τ (o (g a) * x)) M M⁻¹) a
      rw [mul_nonsing_inv _ hM, one_mulVec] at this
      simp only [mul_smul_comm, map_smul, ← map_mul, τo, smul_eq_mul]
      rw [← this, show ∀ y, (M *ᵥ y) a = ∑ b, y b * t (g a * g b) from fun y =>
        Finset.sum_congr rfl fun b _ => mul_comm _ _, sub_self, map_zero]
  have : Module.Finite A (MonoidAlgebra A Γ ⧸ I) := ⟨Submodule.fg_iff_exists_finite_generating_family.2
    ⟨_, inferInstance, fun b => q (o (g b)), eq_top_iff.2 fun x _ => by
      obtain ⟨x, rfl⟩ := sj x
      rw [dec]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)⟩⟩
  obtain ⟨e, v, w, R, he, hR, hπ⟩ := units ⟨0, hN⟩ π (fun Z => by
      have : Z ∈ Submodule.span _ _ := hs ▸ Submodule.mem_top
      induction this using Submodule.span_induction with
      | mem x h => obtain ⟨g, rfl⟩ := h; exact ⟨q (o g), ρo g⟩
      | zero => exact ⟨0, map_zero _⟩
      | add x y _ _ a b => obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; exact ⟨x + y, map_add _ _ _⟩
      | smul c x _ a =>
        obtain ⟨x, rfl⟩ := a
        obtain ⟨c, rfl⟩ := residue_surjective c
        exact ⟨c • x, (map_smul _ _ _).trans (algebraMap_smul (ResidueField A) c _).symm⟩)
    (sj.forall.2 fun x hx => by
      rw [dec]
      refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem_smul
        (Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ ((residue_eq_zero_iff _).1 ?_)) trivial
      rw [h2, map_mul, ← πq x, hx, mul_zero, trace_zero])
  have hU : IsUnit (R 1).det := un _ (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hπ, map_one, det_one]; exact one_ne_zero)
  choose Y hY using fun j => conj (φ j) hR (by
    obtain ⟨x, rfl⟩ := sj e
    rw [φq, ← h1]
    refine (un _ ?_).map _
    rw [h2, ← πq, he]; simp) hU
  simp only [ia] at hY
  have injM : ∀ P Q : Matrix (Fin N) (Fin N) A, (∀ j, P.map (i j) = Q.map (i j)) → P = Q := fun P Q h =>
    Matrix.ext fun a b => sub_eq_zero.1 (inj _ fun j => by
      rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h j) a) b)
  let S : Γ →* Matrix (Fin N) (Fin N) A :=
    { toFun := fun x => R (q (o x)) * (R 1)⁻¹
      map_one' := by rw [map_one, map_one, mul_nonsing_inv _ hU]
      map_mul' := fun x y => injM _ _ fun j => by
        rw [Matrix.map_mul (L := R (q (o x)) * _), hY, hY, hY, map_mul, map_mul, map_mul]
        simp [mul_assoc] }
  have hS : ∀ j x, (S x).map (i j) = Y j * (r j x).val * (Y j)⁻¹.val := fun j x => by
    rw [← ro, ← φq]; exact hY j _
  refine ⟨S.toHomUnits, fun x => sub_eq_zero.1 (inj _ fun j => ?_), fun x => Units.ext ?_,
    fun j => ⟨(Y j)⁻¹, fun x => Units.ext ?_⟩⟩
  · rw [map_sub, hr, sub_eq_zero, ← trace_units_conj (Y j), ← hS]
    exact AddMonoidHom.map_trace (i j) (S x)
  · change (R (q (o x)) * (R 1)⁻¹).map (residue A) = _
    have := congrArg (·.map (residue A)) (mul_nonsing_inv _ hU)
    simp only [Matrix.map_mul, hπ, map_one, one_mul] at this
    rw [Matrix.map_mul, hπ, this, πq, ρo, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · change _ = _ * (S x).map (i j) * _
    rw [hS]; simp [mul_assoc]
end UnitarySimilitudeShimura
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

instance isLocalHom_completeLocal (C : CompleteNoetherianLocalAlgebra E) : IsLocalHom (rr C) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ RingHom.ker (rr C) := by
    rw [ker_residueMap]; exact h
  exact hx.ne_zero h1⟩

def kap (C : CompleteNoetherianLocalAlgebra E) : ResidueField C.R →+* kl l := ResidueField.lift (rr C)

theorem kap_res (C : CompleteNoetherianLocalAlgebra E) (x : C.R) : kap C (residue C.R x) = rr C x :=
  ResidueField.lift_residue_apply _ _

theorem kap_inj (C : CompleteNoetherianLocalAlgebra E) : Function.Injective (kap C) := (kap C).injective

theorem gl_mem (C : CompleteNoetherianLocalAlgebra E) (u : GL (Fin a) (kl l)) (h : ∀ i j, u.val i j ∈ (rs E).range) :
    ∃ v : GL (Fin a) (ResidueField C.R), Matrix.GeneralLinearGroup.map (kap C) v = u := by
  have h1 : ∀ i j, ∃ y, kap C y = u.val i j := fun i j => by
    obtain ⟨o, ho⟩ := h i j
    exact ⟨residue C.R (algebraMap _ _ o), by rw [kap_res, residueMap_algebraMap₃, ho]⟩
  choose M hM using h1
  have h2 : (kap C).mapMatrix (Matrix.of M) = u.val := by
    ext i j; exact hM i j
  have h3 : (Matrix.of M).det ≠ 0 := fun e => by
    have : u.val.det = 0 := by rw [← h2, ← RingHom.map_det, e, map_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero this
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ h3, Units.ext ?_⟩
  exact h2

theorem map_kap_inj (C : CompleteNoetherianLocalAlgebra E) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin a) (kap C)) := fun x y e => by
  refine Units.ext (Matrix.ext fun i j => kap_inj C ?_)
  exact congrArg (fun u : GL (Fin a) (kl l) => u.val i j) e

theorem ex_rho (C : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} {ρb : Rep a (kl l)} (hO : Over E H ρb) :
    ∃ ρ : H →* GL (Fin a) (ResidueField C.R),
      ∀ g, Matrix.GeneralLinearGroup.map (kap C) (ρ g) = ρb g := by
  let f : H →* GL (Fin a) (kl l) := MonoidHom.mk' (fun g => ρb g) fun x y => hO.1 _ x.2 _ y.2
  let φ := Matrix.GeneralLinearGroup.map (n := Fin a) (kap C)
  have hφ : Function.Injective φ := map_kap_inj C
  have hm : ∀ g, f g ∈ φ.range := fun g => gl_mem C _ (hO.2.2 g g.2)
  refine ⟨(MonoidHom.ofInjective hφ).symm.toMonoidHom.comp (f.codRestrict φ.range hm), fun g => ?_⟩
  exact MonoidHom.apply_ofInjective_symm hφ (f.codRestrict φ.range hm g) |>.trans rfl

theorem span_rho (C : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} {ρb : Rep a (kl l)} (ha : 0 < a) (hO : Over E H ρb)
    (hI : Irr H ρb) (ρ : H →* GL (Fin a) (ResidueField C.R))
    (hρ : ∀ g, Matrix.GeneralLinearGroup.map (kap C) (ρ g) = ρb g) :
    Submodule.span (ResidueField C.R) (Set.range fun g => (ρ g).val) = ⊤ := by
  obtain ⟨g, hg, hu⟩ := PolarisedDeformation.df1.bas_b ha hO.1 hI
  let M : Matrix (Fin a × Fin a) (Fin a × Fin a) (ResidueField C.R) :=
    Matrix.of fun p q => (ρ ⟨g q, hg q⟩).val p.1 p.2
  have hM : (kap C).mapMatrix M = Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2 := by
    ext p q
    exact congrArg (fun u : GL (Fin a) (kl l) => u.val p.1 p.2) (hρ ⟨g q, hg q⟩)
  have hdet : IsUnit M.det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [← hM, ← RingHom.map_det, e, map_zero] at this
    exact not_isUnit_zero this
  refine eq_top_iff.2 fun X _ => ?_
  have h1 : M *ᵥ (M⁻¹ *ᵥ (fun p => X p.1 p.2)) = fun p => X p.1 p.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 : X = ∑ q, (M⁻¹ *ᵥ (fun p => X p.1 p.2)) q • (ρ ⟨g q, hg q⟩).val := by
    ext j k
    have := congrFun h1 (j, k)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [h2]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem desc {Pt : Type} [Finite Pt] (C : CompleteNoetherianLocalAlgebra E) (i : Pt → (C.R →+* Ol l))
    (hloc : ∀ p, IsLocalHom (i p)) (inj : ∀ x, (∀ p, i p x = 0) → x = 0) {H : Subgroup G}
    {ρb : Rep a (kl l)} (ha : 0 < a) (hO : Over E H ρb) (hI : Irr H ρb) (r : Pt → Rep a (Ol l))
    (hr : ∀ p, IsHom H (r p)) (t : G → C.R) (ht : ∀ p, ∀ g ∈ H, i p (t g) = (r p g).val.trace)
    (hres : ∀ g ∈ H, rr C (t g) = (ρb g).val.trace) :
    ∃ R : H →* GL (Fin a) C.R, ∀ p, ∃ X : GL (Fin a) (Ol l), ∀ g : H,
      r p g = X * Matrix.GeneralLinearGroup.map (i p) (R g) * X⁻¹ := by
  have := Fintype.ofFinite Pt
  obtain ⟨ρ, hρ⟩ := ex_rho C hO
  have := C.complete
  obtain ⟨R, -, -, h⟩ := UnitarySimilitudeShimura.carayol C.R Pt (fun _ => Ol l) i H a
    (fun p => MonoidHom.mk' (fun g => r p g) fun x y => hr p _ x.2 _ y.2) (fun g => t g) ρ inj
    (fun p g => ht p g g.2) (span_rho C ha hO hI ρ hρ) fun g => kap_inj C (by
      rw [kap_res, hres g g.2, ← hρ g]
      exact (AddMonoidHom.map_trace (kap C).toAddMonoidHom _).symm)
  exact ⟨R, h⟩

end
end TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Pt : Type}

def coord {C : CompleteNoetherianLocalAlgebra E} (j : C.R →ₐ[OE E] (Pt → Ql l)) (h : ∀ x p, ‖j x p‖ ≤ 1) (p : Pt) : C.R →+* Ol l where
  toFun x := ⟨j x p, UnitarySimilitudeShimura.Cl.mem_Ol.2 (h x p)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coord_coe {C : CompleteNoetherianLocalAlgebra E} (j : C.R →ₐ[OE E] (Pt → Ql l)) (h : ∀ x p, ‖j x p‖ ≤ 1) (p : Pt) (x : C.R) :
    ((coord j h p x : Ol l) : Ql l) = j x p := rfl

theorem coord_local {C : CompleteNoetherianLocalAlgebra E} (j : C.R →ₐ[OE E] (Pt → Ql l)) (h : ∀ x p, ‖j x p‖ ≤ 1)
    (hm : ∀ x p, x ∈ maximalIdeal C.R ↔ ‖j x p‖ < 1) (p : Pt) : IsLocalHom (coord j h p) :=
  ⟨fun x hx => by
    by_contra hn
    have h2 : residue (Ol l) (coord j h p x) = 0 := res_iff.2 ((hm x p).1 hn)
    exact (hx.map (residue (Ol l))).ne_zero h2⟩

theorem res_eq {x : Ol l} {o : OE E} (h : ‖(x : Ql l) - o‖ < 1) : residue (Ol l) x = rs E o := by
  have : residue (Ol l) (x - Subring.inclusion (T := (Ol l).toSubring) inf_le_right o) = 0 := res_iff.2 h
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem res_eq' {x : Ol l} {o : OE E} (h : residue (Ol l) x = rs E o) : ‖(x : Ql l) - o‖ < 1 := by
  have : residue (Ol l) (x - Subring.inclusion (T := (Ol l).toSubring) inf_le_right o) = 0 := by
    rw [map_sub, sub_eq_zero]; exact h
  have h2 := res_iff.1 this
  rwa [show ((x - Subring.inclusion (T := (Ol l).toSubring) inf_le_right o : Ol l) : Ql l) = (x : Ql l) - o from
    rfl] at h2

theorem coord_res {C : CompleteNoetherianLocalAlgebra E} (j : C.R →ₐ[OE E] (Pt → Ql l)) (h : ∀ x p, ‖j x p‖ ≤ 1)
    (hm : ∀ x p, x ∈ maximalIdeal C.R ↔ ‖j x p‖ < 1) (p : Pt) (x : C.R) :
    residue (Ol l) (coord j h p x) = rr C x := by
  obtain ⟨o, ho⟩ := C.res x
  rw [(residueMap_eq_iff_sub_mem_maximalIdeal C).2 ho]
  refine res_eq ?_
  have := (hm _ p).1 ho
  rwa [map_sub, AlgHom.commutes] at this

theorem typeIdeal_eq_map {a s : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (n : Fin s → ℕ) (c : Fin s → A)
    (M : GL (Fin a) A) (X u : GL (Fin a) B)
    (hu : u = X * Matrix.GeneralLinearGroup.map φ M * X⁻¹) (c' : Fin s → B) (hc : ∀ k, φ (c k) = c' k) :
    tyI n c' u.val = Ideal.map φ (tyI n c M.val) := by
  rw [TypeIdealGenerators.map_typeIdeal_eq, show (fun k => φ (c k)) = c' from funext hc]
  have e1 : M.val.map φ = (Matrix.GeneralLinearGroup.map φ M).val := rfl
  rw [e1]
  refine le_antisymm ?_ ?_
  · rw [hu]
    exact TypeIdealGenerators.typeIdeal_conj_le n c' X _
  · have : Matrix.GeneralLinearGroup.map φ M = X⁻¹ * u * X := by rw [hu]; group
    rw [this]
    exact TypeIdealGenerators.typeIdeal_conj_le n c' X⁻¹ u.val

theorem mem_span_l {x : Ol l} {m : ℕ} (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l) ^ m‖) :
    x ∈ Ideal.span {(l : Ol l) ^ m} := by
  have hl : (l : Ql l) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  refine Ideal.mem_span_singleton'.2 ⟨⟨x / (l : Ql l) ^ m, UnitarySimilitudeShimura.Cl.mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  · simp [hl]

theorem gen_tr {a : ℕ} (ρ : Rep a (Ol l)) (g : G) :
    (gen ρ g).val.trace = (((ρ g).val.trace : Ol l) : Ql l) :=
  (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom _).symm.trans rfl

theorem res_tr {a : ℕ} (ρ : Rep a (Ol l)) (g : G) :
    residue (Ol l) (ρ g).val.trace = (red ρ g).val.trace :=
  AddMonoidHom.map_trace (residue (Ol l)).toAddMonoidHom _

end
end TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace TameTaylorWilesSystems.ParahoricCharacters
open HeckeActingAlgebra
noncomputable section

theorem famTy : InertialTypeInFamily := by
  intro l a _ E L K c d ρb t Pt _ ζ r P p₀ σ g₀ n e fd ha hcK hal hO hI hζ hsp hne hrep htr hact hty hp₀
    hσ hiso hg₀
  let T : G → Pt → Ql l := fun g p => (gen (r p) g).val.trace
  have hres : ∀ g ∈ Gal L, ∃ o : OE E, ∀ p, ‖T g p - o‖ < 1 := fun g hg => by
    have hm : (ρb g).val.trace ∈ (rs E).range :=
      sum_mem fun i _ => hO.2.2 g hg i i
    obtain ⟨o, ho⟩ := hm
    refine ⟨o, fun p => ?_⟩
    simp only [T, gen_tr]
    exact res_eq' ((res_tr _ _).trans ((htr p g hg).trans ho.symm))
  obtain ⟨B, hBf, hBev, hBT, hBY, hBres⟩ := exB fd hζ P hne (Gal L) t T
    (fun g hg p v hv => hact p g hg v hv) hres
  have : Nonempty Pt := ⟨p₀⟩
  obtain ⟨C, j, jinj, hj, hle, hm⟩ := exists_completeNoetherianLocal_subring fd B hBres
  have hBj : ∀ b ∈ B, ∃ x, j x = b := fun b hb => by
    rw [← hj] at hb
    exact hb
  let i : Pt → (C.R →+* Ol l) := coord j hle
  have hi : ∀ p x, ((i p x : Ol l) : Ql l) = j x p := fun _ _ => rfl
  have hT : ∀ g, ∃ x, g ∈ Gal L → j x = T g := fun g => by
    by_cases hg : g ∈ Gal L
    · obtain ⟨x, hx⟩ := hBj _ (hBT g hg)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose t' ht' using hT
  let r' : Pt → Rep a (Ol l) := fun p => if p = p₀ then σ else r p
  have r₀ : r' p₀ = σ := if_pos rfl
  have r₁ : ∀ p, p ≠ p₀ → r' p = r p := fun p hp => if_neg hp
  have hr' : ∀ p, IsHom (Gal L) (r' p) := fun p => by
    by_cases h : p = p₀
    · rw [h, r₀]; exact hσ.1.1
    · rw [r₁ p h]; exact (hrep p).1
  have htr' : ∀ p, ∀ g ∈ Gal L, i p (t' g) = (r' p g).val.trace := fun p g hg => by
    refine Subtype.ext ?_
    rw [hi, ht' g hg, ← gen_tr]
    by_cases h : p = p₀
    · rw [h, r₀]
      obtain ⟨X, hX⟩ := hiso
      simp only [T]
      rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
    · rw [r₁ p h]
  have hres' : ∀ g ∈ Gal L, rr C (t' g) = (ρb g).val.trace := fun g hg => by
    rw [← coord_res j hle hm p₀, ← hσ.2 g hg, ← res_tr]
    change residue (Ol l) (i p₀ (t' g)) = _
    rw [htr' p₀ g hg, r₀]
  obtain ⟨R, hR⟩ := desc C i (coord_local j hle hm) (fun x hx => jinj (by
    rw [map_zero]
    exact funext fun p => (hi p x).symm.trans (by rw [hx p]; rfl))) ha hO hI r' hr' t' htr' hres'
  have hcc : ∀ k, ∃ x, j x = fun p => ev E K (ζ p) (AddMonoidAlgebra.single (fun _ => e k) 1) := fun k =>
    hBj _ (hBev _)
  choose cc hcc using hcc
  have hc' : ∀ k p, ((i p (cc k) : Ol l) : Ql l) = ζ p ^ (e k).val := fun k p => by
    rw [hi, hcc k]
    simp [ev]
  let M : GL (Fin a) C.R := R ⟨g₀, hg₀⟩
  let I := tyI n cc M.val
  have key1 : ∀ y ∈ I, ∀ p, ζ p ^ (l ^ c) ≠ 1 → j y p = 0 := fun y hy p hp => by
    have hpp : p ≠ p₀ := fun h => hp (by rw [h, hp₀, one_pow])
    obtain ⟨X, hX⟩ := hR p
    have h1 := typeIdeal_eq_map (i p) n cc M X (r p g₀) (by rw [← r₁ p hpp]; exact hX ⟨g₀, hg₀⟩) _ fun _ => rfl
    have h2 : i p y ∈ tyI n (fun k => i p (cc k)) (r p g₀).val := h1 ▸ Ideal.mem_map_of_mem _ hy
    have h3 := Ideal.mem_map_of_mem (algebraMap (Ol l) (Ql l)) h2
    rw [TypeIdealGenerators.map_typeIdeal_eq] at h3
    have h4 : (fun k => algebraMap (Ol l) (Ql l) (i p (cc k))) = fun k => ζ p ^ (e k).val :=
      funext fun k => hc' k p
    rw [h4] at h3
    have h5 : tyI n (fun k => ζ p ^ (e k).val) ((r p g₀).val.map (algebraMap (Ol l) (Ql l))) = ⊥ := hty p hp
    rw [h5] at h3
    exact h3
  have key2 : ∀ y ∈ I, i p₀ y ∈ Ideal.span {(l : Ol l) ^ (K - c)} := fun y hy => by
    have hjy : j y ∈ B := by
      rw [← hj]; exact ⟨y, rfl⟩
    obtain ⟨Y, hY⟩ := hBY _ hjy
    exact mem_span_l (val_bound hcK.le ζ P hsp hne Y (j y) hY p₀ hp₀ (key1 y hy))
  obtain ⟨X, hX⟩ := hR p₀
  have h1 := typeIdeal_eq_map (i p₀) n cc M X (σ g₀) (by rw [← r₀]; exact hX ⟨g₀, hg₀⟩) (fun _ => 1) fun k =>
    Subtype.ext (by rw [hc', hp₀, one_pow]; rfl)
  rw [h1]
  exact Ideal.map_le_iff_le_comap.2 key2

end
end TameTaylorWilesSystems.ParahoricCharacters
end
