import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix commutatorElement
section
variable {B H V : Type} [CommRing B] [Group H] (T : Subring B) (D : Subgroup H) (g : H → B ≃+* B) {n : ℕ} (Z : Set V) (R : V → Fin n → B) (κ Φ : H → V → V) (ε φ : H → Fin n → B) (S : Set (Fin n))
structure triangularSemilinearCoordinates : Prop where
  sp : ∃ b : Fin n → V, (∀ k, b k ∈ Z) ∧ (Matrix.of fun j k => R (b k) j).det ≠ 0
  ac : ∀ γ ∈ D, (∀ d ∈ Z, κ γ d ∈ Z) ∧ ∃ c ∈ T, ∃ N : Matrix (Fin n) (Fin n) B, (c ≠ 0 ∧ ∀ d ∈ Z, c • R (κ γ d) = N *ᵥ R d) ∧ ∀ j k, N j k ∈ T
  one : ∀ d, κ 1 d = d
  mul : ∀ x y d, κ (x * y) d = κ x (κ y d)
  cj : ∀ e γ d, Φ e (κ γ d) = κ (e * γ * e⁻¹) (Φ e d)
  ph : ∀ e, ∀ d ∈ Z, Φ e d ∈ Z
  ne : ∀ e i, ε e i ∈ T ∧ φ e i ∈ T ∧ ε e i ≠ 0 ∧ φ e i ≠ 0
  tr : ∀ e i, ∃ (c : B) (a : Fin n → B), c ≠ 0 ∧ c ∈ T ∧ (∀ m, a m ∈ T ∧ (i ∈ S ∨ m ∈ S → a m = 0)) ∧ ∀ d ∈ Z, c * (ε e i * R (Φ e d) i - φ e i * g e (R d i)) = ∑ m with m < i, a m * g e (R d m)
variable {T D g Z R κ Φ ε φ S} {K L : Type} [Field K] [Field L]
theorem matrix_ext_of_mulVec_coords (h : triangularSemilinearCoordinates T D g Z R κ Φ ε φ S) (f : B →+* L) (i : Function.Injective f) {a : ℕ} {M M' : Matrix (Fin a) (Fin n) L} (e : ∀ d ∈ Z, M *ᵥ (f ∘ R d) = M' *ᵥ (f ∘ R d)) : M = M' := by
  obtain ⟨b, b1, b2⟩ := h.sp
  have u : IsUnit ((Matrix.of fun j k => R (b k) j).map f).det := Ne.isUnit fun o => b2 (i ((f.map_det _).trans (o.trans f.map_zero.symm)))
  rw [← Matrix.mul_nonsing_inv_cancel_right _ M u, ← Matrix.mul_nonsing_inv_cancel_right _ M' u]
  exact congrArg (· * _) (Matrix.ext fun x k => congrFun (e _ (b1 k)) x)
theorem exists_triangular_semilinear_action (h : triangularSemilinearCoordinates T D g Z R κ Φ ε φ S) (lf : B → K) (ι : K →+* L) (j : B →+* L) (ij : Function.Injective j) (σ : H → K ≃+* K) (c1 : ∀ x ∈ T, ι (lf x) = j x) (c2 : ∀ e, ∀ x ∈ T, ι (σ e (lf x)) = j (g e x)) :
    ∃ (τ : D →* Matrix (Fin n) (Fin n) K) (v : H → Matrix (Fin n) (Fin n) K), (∀ γ : D, ∀ d ∈ Z, j ∘ R (κ γ d) = (τ γ).map ι *ᵥ (j ∘ R d)) ∧
      (∀ e (γ γ' : D), γ'.1 = e * γ * e⁻¹ → τ γ' * v e = v e * (τ γ).map (σ e)) ∧ ∀ e i, j (ε e i) * ι (v e i i) = j (φ e i) ∧ ∀ m, i < m ∨ m ≠ i ∧ (i ∈ S ∨ m ∈ S) → v e i m = 0 := by
  have im := Matrix.map_injective (m := Fin n) (n := Fin n) ι.injective
  have jn := fun x => (map_ne_zero_iff j ij (x := x)).2
  choose c cT N hN NT using fun γ : D => (h.ac γ γ.2).2
  have t : ∀ (f : B →+* L) (ι' : K →+* L), Function.Injective f → (∀ x ∈ T, ι' (lf x) = f x) → ∀ γ : D, ∀ d ∈ Z, f ∘ R (κ γ d) = ((lf (c γ))⁻¹ • (N γ).map lf).map ι' *ᵥ (f ∘ R d) := fun f ι' i o γ d m => funext fun x => by
    have := congrArg f (congrFun ((hN γ).2 d m) x)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.smul_apply, map_inv₀, o _ (cT γ), o _ (NT γ _ _), Function.comp_apply, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [← this, inv_mul_cancel_left₀ ((map_ne_zero_iff f i).2 (hN γ).1)]
  have t1 := t j ι ij c1
  choose b a b0 bT aT hb using h.tr
  let v : H → Matrix (Fin n) (Fin n) K := fun e => .of fun i m => (lf (ε e i))⁻¹ * ((if i = m then lf (φ e i) else 0) + if m < i then (lf (b e i))⁻¹ * lf (a e i m) else 0)
  have t2 : ∀ e, ∀ d ∈ Z, j ∘ R (Φ e d) = (v e).map ι *ᵥ (j.comp (g e).toRingHom ∘ R d) := fun e d m => funext fun x => by
    have := congrArg j (hb e x d m)
    simp only [v, Matrix.mulVec, dotProduct, map_sum, map_mul, map_sub, map_add, Matrix.map_apply, Matrix.of_apply, map_inv₀, apply_ite ι, map_zero, c1 _ (bT _ _), c1 _ (aT _ _ _).1, c1 _ (h.ne _ _).1,
      c1 _ (h.ne _ _).2.1, Function.comp_apply, mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_filter,
      RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this ⊢
    rw [← this, inv_mul_cancel_left₀ (jn _ (b0 e x)), add_sub_cancel, inv_mul_cancel_left₀ (jn _ (h.ne e x).2.2.1)]
  refine ⟨⟨⟨fun γ => (lf (c γ))⁻¹ • (N γ).map lf, im (matrix_ext_of_mulVec_coords h j ij fun d m => ?_)⟩, fun x y => im (matrix_ext_of_mulVec_coords h j ij fun d m => ?_)⟩, v, t1, fun e γ γ' q => im
    (matrix_ext_of_mulVec_coords h (j.comp (g e).toRingHom) (ij.comp (g e).injective) fun d m => ?_), fun e i => ⟨?_, fun m o => ?_⟩⟩
  · rw [← t1 _ d m]
    simp [h.one]
  · simp only
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, ← t1 _ d m, ← t1 _ d m, ← t1 _ _ ((h.ac y y.2).1 d m), Subgroup.coe_mul, h.mul]
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← t2 e d m, ← t1 _ _ (h.ph e d m), q, ← h.cj, t2 _ _ ((h.ac γ γ.2).1 d m),
      t (j.comp (g e).toRingHom) (ι.comp (σ e).toRingHom) (ij.comp (g e).injective) (c2 e) γ d m]
    rfl
  · simp [v, c1 _ (h.ne _ _).1, c1 _ (h.ne _ _).2.1, jn _ (h.ne e i).2.2.1]
  · have z : lf 0 = 0 := ι.injective (by rw [c1 _ (zero_mem _), map_zero, map_zero])
    rcases o with o | ⟨o, w⟩
    · simp [v, o.ne, o.not_gt]
    · simp [v, o.symm, (aT e i m).2 w, z]
theorem intertwines_on_commutator_of_projective {a : ℕ} (ρ : D →* Matrix (Fin a) (Fin a) L) (τ : D →* Matrix (Fin n) (Fin n) L) (C : Matrix (Fin a) (Fin n) L) (h : ∀ γ, ∃ c : L, c ≠ 0 ∧ C * τ γ = c • (ρ γ * C))
    (γ : D) (m : γ.1 ∈ ⁅D, D⁆) : ρ γ * C = C * τ γ := by
  have mu : ∀ x y (c c' : L), C * τ x = c • (ρ x * C) → C * τ y = c' • (ρ y * C) → C * τ (x * y) = (c * c') • (ρ (x * y) * C) := fun x y c c' p q => by
    rw [map_mul, map_mul, ← Matrix.mul_assoc, p, Matrix.smul_mul, Matrix.mul_assoc, q, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have iv : ∀ x (c : L), c ≠ 0 → C * τ x = c • (ρ x * C) → C * τ x⁻¹ = c⁻¹ • (ρ x⁻¹ * C) := fun x c o p => by
    have := congrArg (ρ x⁻¹ * · * τ x⁻¹) p
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] at this
    rw [this, inv_smul_smul₀ o, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  let U : Subgroup D := ⟨⟨⟨{x | C * τ x = (1 : L) • (ρ x * C)}, fun p q => by simpa using mu _ _ _ _ p q⟩, by simp⟩, fun p => by simpa using iv _ _ one_ne_zero p⟩
  have : ⁅D, D⁆ ≤ U.map D.subtype := Subgroup.commutator_le.2 fun x p y q => by
    obtain ⟨c, c0, e⟩ := h ⟨x, p⟩
    obtain ⟨c', c0', e'⟩ := h ⟨y, q⟩
    have := mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ e e') (iv _ _ c0 e)) (iv _ _ c0' e')
    rw [show c * c' * c⁻¹ * c'⁻¹ = 1 by field_simp] at this
    exact ⟨_, this, rfl⟩
  obtain ⟨x, p, e⟩ := this m
  rw [← show x = γ from Subtype.ext e, show C * τ x = _ from p, one_smul]
theorem span_eq_top_of_trace_nondegenerate {A I : Type} [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K] (τ : I → Matrix (Fin n) (Fin n) K)
    (h : ∀ C : Matrix (Fin n) (Fin n) A, (∀ i, (C.map (algebraMap A K) * τ i).trace = 0) → C = 0) : Submodule.span K (Set.range τ) = ⊤ := by
  by_contra o
  obtain ⟨f, f0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun x : Fin n × Fin n => f (Matrix.single x.2 x.1 1)
  choose c hc using hb
  have e : ∀ M, ((Matrix.of fun i k => c (i, k)).map (algebraMap A K) * M).trace = b.1 • f M := fun M => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single M, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hc, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have z := h _ fun i => by rw [e, show f (τ i) = 0 from k (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
  refine f0 (LinearMap.ext fun M => ?_)
  have := e M
  rw [z, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.trace_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (nonZeroDivisors.coe_ne_zero b))
theorem intertwiner_coord_eq_zero_of_support (y8 : Y8) [IsDomain B] [D.Normal] {V₀ : Type} {a : ℕ} {Z₀ : Set V₀} {R₀ : V₀ → Fin a → B} {κ₀ Φ₀ ε₀ φ₀ S₀} (h₀ : triangularSemilinearCoordinates T D g Z₀ R₀ κ₀ Φ₀ ε₀ φ₀ S₀) (h : triangularSemilinearCoordinates T D g Z R κ Φ ε φ S) (hS : ∀ j, j ∈ S)
    (hg : ∀ e f, g e f ∈ T ↔ f ∈ T) (β : V → V₀) (b1 : ∀ d ∈ Z, β d ∈ Z₀) (C : Matrix (Fin a) (Fin n) B) {δ : B} (d0 : δ ≠ 0) (hC : ∀ d ∈ Z, δ • R₀ (β d) = C *ᵥ R d)
    (iw : ∀ γ ∈ D, ∃ c ≠ (0 : B), ∀ d ∈ Z, R₀ (β (κ γ d)) = c • R₀ (κ₀ γ (β d)))
    (ai : ∀ M : Matrix (Fin n) (Fin n) B, (∀ γ ∈ ⁅D, D⁆, ∀ (c : B) N, (∀ d ∈ Z, c • R (κ γ d) = N *ᵥ R d) → (M * N).trace = 0) → M = 0) (W : Fin a → Fin n → Prop) (r1 : ∀ i j, W i j → i ∈ S₀)
    (r2 : ∀ z : Fin n → Fin a, (∀ i l, ∃ F ∈ T, ∃ G ∈ T, F ≠ 0 ∧ G ≠ 0 ∧ ∀ e, φ₀ e (z i) * ε₀ e (z l) * ε e i * φ e l * g e F * G = φ₀ e (z l) * ε₀ e (z i) * ε e l * φ e i * F * g e G) → ∀ j, W (z j) j) :
    ∀ i, ∀ d ∈ Z, (∀ j, W i j → R d j = 0) → R₀ (β d) i = 0 := by
  classical
  let K := FractionRing T
  let L := FractionRing B
  let α := algebraMap T K
  let j := algebraMap B L
  have ij : Function.Injective j := IsFractionRing.injective B L
  have jn := fun x => (map_ne_zero_iff j ij (x := x)).2
  let ι : K →+* L := IsFractionRing.lift (g := j.comp T.subtype) (ij.comp Subtype.val_injective)
  have hι : ∀ x, ι (α x) = j x := fun x => IsFractionRing.lift_algebraMap _ x
  let g' : H → T ≃+* T := fun e => ⟨(g e).toEquiv.subtypeEquiv fun f => (hg e f).symm, fun x y => Subtype.ext (map_mul (g e) x.1 y.1), fun x y => Subtype.ext (map_add (g e) x.1 y.1)⟩
  let σ : H → K ≃+* K := fun e => IsFractionRing.ringEquivOfRingEquiv (g' e)
  have hσ : ∀ e x, ι (σ e (α x)) = j (g e x) := fun e x => (congrArg ι (IsFractionRing.ringEquivOfRingEquiv_algebraMap (g' e) x)).trans (hι _)
  let lf : B → K := fun x => if m : x ∈ T then α ⟨x, m⟩ else 0
  have c1 : ∀ x ∈ T, ι (lf x) = j x := fun x m => (congrArg ι (dif_pos m)).trans (hι _)
  have c2 : ∀ e, ∀ x ∈ T, ι (σ e (lf x)) = j (g e x) := fun e x m => (congrArg (ι ∘ σ e) (dif_pos m)).trans (hσ e _)
  obtain ⟨ρ, v, ρ1, ρ2, ρ3⟩ := exists_triangular_semilinear_action h₀ lf ι j ij σ c1 c2
  obtain ⟨τ, w, τ1, τ2, τ3⟩ := exists_triangular_semilinear_action h lf ι j ij σ c1 c2
  let := ι.toAlgebra
  have mv : ∀ {m} {c : B} {x : Fin m → B} {N : Matrix (Fin m) (Fin n) B} {y}, c • x = N *ᵥ y → j c • j ∘ x = N.map j *ᵥ j ∘ y := fun o => funext fun k =>
    (map_mul j _ _).symm.trans ((congrArg j (congrFun o k)).trans (j.map_mulVec _ _ k))
  have w0 : ∀ e i, w e i i ≠ 0 := fun e i o => jn _ (h.ne e i).2.2.2 (by rw [← (τ3 e i).1, o, map_zero, mul_zero])
  have wd : ∀ e, w e = Matrix.diagonal fun i => w e i i := fun e => Matrix.ext fun i k => by
    by_cases q : i = k
    · simp [q]
    · rw [Matrix.diagonal_apply_ne _ q, (τ3 e i).2 k (.inr ⟨Ne.symm q, .inl (hS i)⟩)]
  let ic := Subgroup.inclusion (Subgroup.commutator_le_left D D)
  have key := (y8 K L ↥⁅D, D⁆ H a n (ρ.comp ic) (τ.comp ic) (C.map j) ⊤ σ v (fun e i => .mk0 _ (w0 e i)) (span_eq_top_of_trace_nondegenerate (A := T) _ fun M o => ?_)
    (fun x => intertwines_on_commutator_of_projective (ι.mapMatrix.toMonoidHom.comp ρ) (ι.mapMatrix.toMonoidHom.comp τ) _ (fun y => ?_) _ x.2)
    (.of_forall fun e => ⟨fun i k => ⟨fun o => jn _ (h₀.ne e i).2.2.2 (by rw [← (ρ3 e i).1, o, map_zero, mul_zero]), fun q => (ρ3 e i).2 k (.inl q)⟩,
      MulAut.conjNormal e, fun x => ⟨ρ2 e _ _ rfl, fun i k => ?_⟩⟩) _ fun _ => Iff.rfl).2 W (fun z ⟨f, q'⟩ => r2 z fun i l => ?_)
    (.of_forall fun e i k m o q => ⟨(ρ3 e i).2 m (.inr ⟨q, .inl (r1 i k o)⟩), (ρ3 e m).2 i (.inr ⟨q.symm, .inr (r1 i k o)⟩)⟩)
  · refine fun i d m o => (mul_eq_zero.1 ((congrFun (hC d m) i).trans (show ∑ k, C i k * R d k = 0 from Finset.sum_eq_zero fun k _ => ?_))).resolve_left d0
    exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun q => o k (key i k (jn _ q)))
  · refine Matrix.map_injective Subtype.val_injective ((ai (M.map T.subtype) fun γ m c N q => ij ?_).trans (Matrix.map_zero _ rfl).symm)
    have e : N.map j = j c • (τ (ic ⟨γ, m⟩)).map ι := matrix_ext_of_mulVec_coords h j ij fun d k => by rw [← mv (q d k), Matrix.smul_mulVec, ← τ1 _ d k]; rfl
    have := congrArg ι (o ⟨γ, m⟩)
    rw [AddMonoidHom.map_trace, Matrix.map_mul, map_zero] at this
    rw [AddMonoidHom.map_trace, Matrix.map_mul, e, Matrix.mul_smul, Matrix.trace_smul, map_zero,
      show (M.map T.subtype).map j = (M.map α).map ι from Matrix.ext fun _ _ => (hι _).symm]
    exact smul_eq_zero_of_right _ this
  · obtain ⟨c, c0, q⟩ := iw y y.2
    refine ⟨j c, jn _ c0, matrix_ext_of_mulVec_coords h j ij fun d k => ?_⟩
    show (C.map j * (τ y).map ι) *ᵥ _ = (j c • ((ρ y).map ι * C.map j)) *ᵥ _
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← τ1 _ d k, ← mv (hC d k), ← mv (hC _ ((h.ac y y.2).1 d k)), Matrix.mulVec_smul, ← ρ1 _ _ (b1 d k), q d k, smul_comm]
    exact congrArg _ (funext fun _ => map_mul j _ _)
  · have := congrFun (congrFun (τ2 e (ic x) (ic (MulAut.conjNormal e x)) rfl) i) k
    rwa [wd e, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  obtain ⟨F, G, m, q⟩ := IsFractionRing.div_surjective (A := T) (f i / f l : K)
  have G0 := nonZeroDivisors.ne_zero m
  rw [div_eq_div_iff ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) (f l).ne_zero] at q
  refine ⟨F, F.2, G, G.2, fun u => ?_, fun u => G0 (Subtype.ext u), fun e => ij ?_⟩
  · rw [show F = 0 from Subtype.ext u, map_zero, zero_mul] at q
    exact mul_ne_zero (f i).ne_zero ((map_ne_zero_iff α (IsFractionRing.injective T K)).2 G0) q.symm
  have q1 := congrArg ι q
  have q2 := congrArg (ι ∘ σ e) q
  have q3 := congrArg ι (eventually_top.1 q' e i l)
  simp only [Function.comp_apply, map_mul, Units.val_mk0] at q1 q2 q3 ⊢
  rw [hι, hι] at q1
  rw [hσ, hσ] at q2
  refine mul_left_cancel₀ (mul_ne_zero ((map_ne_zero ι).2 (f l).ne_zero) ((map_ne_zero ι).2 ((map_ne_zero (σ e)).2 (f l).ne_zero))) ?_
  rw [← (ρ3 e (z i)).1, ← (ρ3 e (z l)).1, ← (τ3 e i).1, ← (τ3 e l).1]
  linear_combination j (ε₀ e (z i)) * j (ε₀ e (z l)) * j (ε e i) * j (ε e l) * (ι (v e (z i) (z i)) * ι (w e l l) * j G * ι (f l) * q2 + j G * j (g e G) * q3 -
    ι (v e (z l) (z l)) * ι (w e i i) * ι (σ e (f l)) * j (g e G) * q1)
end
end ProPGrothendieck.HyperbolicCurves
