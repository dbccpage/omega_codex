import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
theorem exists_linearEquiv_of_ker_iff {Z V V' : Type} [AddCommGroup Z] [Module R Z] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
    (q : Z →ₗ[R] V) (q' : Z →ₗ[R] V') (s : ∀ v, v ∈ Submodule.span K (Set.range q)) (s' : ∀ v, v ∈ Submodule.span K (Set.range q')) (k : ∀ c, q c = 0 ↔ q' c = 0) :
    ∃ E : V ≃ₗ[K] V', ∀ c, E (q c) = q' c := by
  let W := Submodule.span K (Set.range (q.prod q'))
  have w : ∀ z ∈ W, ∃ (d : R) (c : Z), d ≠ 0 ∧ d • z = q.prod q' c := fun z m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨c, rfl⟩ := m; exact ⟨1, c, one_ne_zero, one_smul _ _⟩
    | zero => exact ⟨1, 0, one_ne_zero, by rw [map_zero, smul_zero]⟩
    | add a b _ _ s t =>
      obtain ⟨d, c, n, e⟩ := s
      obtain ⟨d', c', n', e'⟩ := t
      exact ⟨d * d', d' • c + d • c', mul_ne_zero n n', by rw [map_add, map_smul, map_smul, ← e, ← e', smul_add, smul_smul, smul_smul, mul_comm d']⟩
    | smul a b _ s =>
      obtain ⟨d, c, n, e⟩ := s
      obtain ⟨⟨u, v⟩, f⟩ := IsLocalization.surj (nonZeroDivisors R) a
      refine ⟨d * v, u • c, mul_ne_zero n (nonZeroDivisors.coe_ne_zero v), ?_⟩
      rw [map_smul, ← e, smul_comm u, mul_smul, ← algebraMap_smul K u, ← f, ← algebraMap_smul K v.1, smul_smul (algebraMap R K _), mul_comm]
  have z : ∀ z ∈ W, z.1 = 0 ∨ z.2 = 0 → z = 0 := fun z m o => by
    obtain ⟨d, c, n, e⟩ := w z m
    have e1 : d • z.1 = q c := congrArg Prod.fst e
    have e2 : d • z.2 = q' c := congrArg Prod.snd e
    have a : q c = 0 := o.elim (fun o => by rw [← e1, o, smul_zero]) fun o => (k c).2 (by rw [← e2, o, smul_zero])
    rw [show q.prod q' c = 0 from Prod.ext a ((k c).1 a), ← algebraMap_smul K] at e
    exact (smul_eq_zero.1 e).resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 n)
  let E := LinearEquiv.ofBijective (LinearMap.fst K V V' ∘ₗ W.subtype) ⟨(injective_iff_map_eq_zero _).2 fun a o => Subtype.ext (z _ a.2 (.inl o)), fun v =>
    (Submodule.span_le (p := LinearMap.range _)).2 (by rintro _ ⟨c, rfl⟩; exact ⟨⟨_, Submodule.subset_span ⟨c, rfl⟩⟩, rfl⟩) (s v)⟩
  let E' := LinearEquiv.ofBijective (LinearMap.snd K V V' ∘ₗ W.subtype) ⟨(injective_iff_map_eq_zero _).2 fun a o => Subtype.ext (z _ a.2 (.inr o)), fun v =>
    (Submodule.span_le (p := LinearMap.range _)).2 (by rintro _ ⟨c, rfl⟩; exact ⟨⟨_, Submodule.subset_span ⟨c, rfl⟩⟩, rfl⟩) (s' v)⟩
  refine ⟨E.symm.trans E', fun c => ?_⟩
  rw [LinearEquiv.trans_apply, E.symm_apply_eq.2 (show q c = E ⟨_, Submodule.subset_span ⟨c, rfl⟩⟩ from rfl)]
  rfl
theorem exists_dualNumber_hom_extending_derivation (D : R →+ R) (h : ∀ a b, D (a * b) = a * D b + D a * b) : ∃ φ : K →+* DualNumber K, (∀ a, (φ a).fst = a) ∧ ∀ a, (φ (algebraMap R K a)).snd = algebraMap R K (D a) := by
  have h1 : D 1 = 0 := by simpa using h 1 1
  let e : R →+* DualNumber K :=
    { toFun := fun f => inl (algebraMap R K f) + inr (algebraMap R K (D f))
      map_one' := by ext <;> simp [h1]
      map_zero' := by ext <;> simp
      map_add' := fun f g => by ext <;> simp [Algebra.smul_def]
      map_mul' := fun f g => by ext <;> simp [h, -DualNumber.inr_eq_smul_eps] }
  have u : ∀ y : nonZeroDivisors R, IsUnit (e y) := fun y => by
    simp [isUnit_iff_isUnit_fst, e]
  refine ⟨IsLocalization.lift u, DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors R) (j := (fstHom K K K).toRingHom.comp (IsLocalization.lift u)) (k := .id K) ?_), fun a => by simp [e, -DualNumber.inr_eq_smul_eps]⟩
  ext a
  simp [e]
end
variable {K N I : Type} [Field K] [Fintype I] {r : ℕ}
theorem span_eq_top_of_trace_form_det_ne_zero (ρ : I → N → Matrix (Fin r) (Fin r) K) (k : Fin (Fintype.card I * r ^ 2) → N) (h : (of fun a b => ∑ i, (ρ i (k a) * ρ i (k b)).trace).det ≠ 0) :
    Submodule.span K (Set.range fun u i => ρ i u) = ⊤ := by
  have li : LinearIndependent K ((fun u i => ρ i u) ∘ k) := Fintype.linearIndependent_iff.2 fun a e => congrFun (eq_zero_of_vecMul_eq_zero h (funext fun j => by
    have := congrArg (fun M : I → _ => ∑ i, (M i * ρ i (k j)).trace) e
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul] at this
    rw [Finset.sum_comm] at this
    simpa [vecMul, dotProduct, Finset.mul_sum] using this))
  exact eq_top_iff.2 ((li.span_eq_top_of_card_eq_finrank' (by simp [finrank_pi_fintype, finrank_matrix, sq])).ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))
theorem trace_eq_sum_trace_of_vecMul {r' : ℕ} (E : (I → Fin r → K) ≃ₗ[K] (Fin r' → K)) (A : I → Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r') (Fin r') K) (h : ∀ v, E (fun i => v i ᵥ* A i) = E v ᵥ* B) :
    B.trace = ∑ i, (A i).trace := by
  classical
  let F : End K (I → Fin r → K) := LinearMap.pi fun i => toLin' (A i)ᵀ ∘ₗ LinearMap.proj i
  have e : E.conj F = toLin' Bᵀ := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := E.surjective v
    rw [toLin'_apply, mulVec_transpose, ← h, LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    congr 1
    funext i
    simp [F, mulVec_transpose]
  rw [← trace_transpose, ← trace_toLin'_eq, ← e, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basis fun _ => Pi.basisFun K (Fin r))]
  simp [trace, LinearMap.toMatrix_apply, Fintype.sum_sigma, F]
theorem snd_eq_zero_on_block_of_sum [CharZero K] [Monoid N] (b1 : B1) (ρ : I → N →* Matrix (Fin r) (Fin r) K) (sp : Submodule.span K (Set.range fun u i => ρ i u) = ⊤) (φ : K →+* DualNumber K) (f : ∀ a, (φ a).fst = a)
    (Δ : N →* K) {s : ℕ} (H : ∀ u, Δ u ≠ 0 ∧ ∑ i, (ρ i u).trace ≠ 0 ∧ ∃ Γ, Γ * Δ u = (∑ i, (ρ i u).trace) ^ (s + 1) ∧ (φ Γ).snd = 0) (i u γ) (n : (ρ i u).det ≠ 0)
    (e : γ * (ρ i u).det = (ρ i u).trace ^ r) : (φ γ).snd = 0 := by
  let D : K →+ K := (sndHom K K).toAddMonoidHom.comp φ.toAddMonoidHom
  have d0 : ∀ a, (φ a).snd = D a := fun _ => rfl
  have d : ∀ a b, D (a * b) = a * D b + D a * b := fun a b => by simp only [← d0, map_mul, DualNumber.snd_mul, f]
  have s0 : (s + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero s
  let l : N → K := fun u => D (Δ u) / ((s + 1) * Δ u)
  obtain ⟨Z, hZ⟩ := b1 K N I r ρ (fun i u => (ρ i u).map D - l u • ρ i u) sp (fun i u v => by
    have : l (u * v) = l u + l v := by
      have := (H u).1
      have := (H v).1
      simp only [l, map_mul, d]
      field_simp
      ring
    rw [this, map_mul, show (ρ i u * ρ i v).map D = ρ i u * (ρ i v).map D + (ρ i u).map D * ρ i v from Matrix.ext fun a b => by simp [mul_apply, d, Finset.sum_add_distrib]]
    simp only [sub_mul, mul_sub, add_smul, smul_mul_assoc, mul_smul_comm]
    abel) (fun u => by
    obtain ⟨n1, n2, Γ, e1, e2⟩ := H u
    simp only [trace_sub, trace_smul, ← AddMonoidHom.map_trace, Finset.sum_sub_distrib, ← map_sum, smul_eq_mul, ← Finset.mul_sum]
    generalize ∑ i, (ρ i u).trace = T at *
    have := congrArg (fun a => (φ a).snd) e1
    simp only [map_mul, map_pow, DualNumber.snd_mul, e2, f, snd_pow, d0, smul_eq_mul, Nat.pred_succ, nsmul_eq_mul] at this
    push_cast at this
    simp only [l]
    field_simp
    refine mul_left_cancel₀ (pow_ne_zero s n2) ?_
    linear_combination D (Δ u) * e1 - Δ u * this) i
  have z := sub_eq_iff_eq_add.1 (hZ u)
  set A := ρ i u
  let ι := inlHom K K
  let c : DualNumber K := 1 + inr (l u)
  let Y : Matrix _ _ (DualNumber K) := Z.map inr
  have P : (1 - Y) * (1 + Y) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, show Y * Y = 0 from Matrix.ext fun a b => by ext <;> simp [Y, mul_apply], add_zero, add_sub_cancel_right]
  have k : A.map φ = (1 + Y) * (c • A.map ι) * (1 - Y) := by
    simp only [add_mul, mul_sub, one_mul, mul_one]
    ext a b
    · simp [f, c, ι, Y, mul_apply, fst_sum]
    · refine (congrFun (congrFun z a) b).trans ?_
      simp [c, ι, Y, mul_apply, snd_sum, fst_sum, mul_comm]
      ring
  have k1 : φ A.trace = c * ι A.trace := by
    rw [AddMonoidHom.map_trace φ, k, trace_mul_comm, ← mul_assoc, P, one_mul, trace_smul, AddMonoidHom.map_trace ι, smul_eq_mul]
  have k2 : φ A.det = c ^ r * ι A.det := by
    rw [φ.map_det, RingHom.mapMatrix_apply, k, det_mul_comm, ← mul_assoc, P, one_mul, det_smul, ι.map_det, Fintype.card_fin, RingHom.mapMatrix_apply]
  have := congrArg φ e
  rw [map_mul, map_pow, k1, k2, mul_pow, ← map_pow, ← e, map_mul, mul_left_comm (c ^ r), IsUnit.mul_left_inj ((isUnit_iff_isUnit_fst.2 (by simp [c])).pow r |>.mul (n.isUnit.map ι))] at this
  rw [this]
  rfl
end ProPGrothendieck.IR
