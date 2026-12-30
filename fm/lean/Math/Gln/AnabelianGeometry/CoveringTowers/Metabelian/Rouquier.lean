import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {ι O R R₀ : Type} [Fintype ι] [DecidableEq ι] [Monoid O] [CommRing R] [CommRing R₀] {τ : O → R}

theorem IsTrace.map [IsDomain R₀] (h : IsTrace ι τ) (f : R →+* R₀) (hf : Function.Injective f) :
    IsTrace ι fun z => f (τ z) := by
  obtain ⟨Ω, _, i, r, hi, hr⟩ := h
  let _ := i.toAlgebra
  let _ := f.toAlgebra
  have hK := IsFractionRing.injective R₀ (FractionRing R₀)
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R Ω (FractionRing R₀) hi
    (hK.comp hf)
  obtain ⟨m, _⟩ := Ideal.exists_maximal (TensorProduct R Ω (FractionRing R₀))
  let α := (Ideal.Quotient.mkₐ R m).comp Algebra.TensorProduct.includeLeft
  let β := (Ideal.Quotient.mkₐ R m).comp Algebra.TensorProduct.includeRight
  refine ⟨_, Ideal.Quotient.field m, β.toRingHom.comp (algebraMap R₀ _),
    α.toRingHom.mapMatrix.toMonoidHom.comp r, β.toRingHom.injective.comp hK, fun z => ?_⟩
  exact (AddMonoidHom.map_trace α (r z)).symm.trans
    ((congr_arg α (hr z)).trans ((α.commutes _).trans (β.commutes _).symm))

namespace Rouquier

variable {A Ω κ : Type} [Ring A] [Algebra R A] [Field Ω] [Algebra R Ω] [Fintype κ] {t : A →ₗ[R] R}
  {I J : Ideal R}

theorem eq_zero_of_mem_pow [IsHausdorff I R] {c : R} (h : ∀ m, c ∈ I ^ m) : c = 0 :=
  IsHausdorff.haus' (I := I) c fun m => by simpa [SModEq.zero] using h m

structure IsDual (t : A →ₗ[R] R) (x y : κ → A) : Prop where
  comm : ∀ a b, t (a * b) = t (b * a)
  expand : ∀ a b, t (a * b) = ∑ k, t (a * x k) * t (y k * b)

theorem IsDual.mul_mem {x y : κ → A} (h : IsDual t x y) {a b : A} (ha : ∀ c, t (a * c) ∈ I)
    (hb : ∀ c, t (b * c) ∈ J) : t (a * b) ∈ I * J :=
  h.expand a b ▸ sum_mem fun _ _ => Ideal.mul_mem_mul (ha _) (h.comm _ _ ▸ hb _)

theorem IsDual.exists_idempotent [IsAdicComplete I R] {x y : κ → A} (h : IsDual t x y) {a : A}
    (ha : ∀ b, t ((a * a - a) * b) ∈ I) :
    ∃ e, ∀ b, t ((e * e - e) * b) = 0 ∧ t ((a - e) * b) ∈ I := by
  obtain ⟨f, rfl, hf⟩ : ∃ f : ℕ → A, f 0 = a ∧ ∀ m, f (m + 1) = 3 * f m ^ 2 - 2 * f m ^ 3 :=
    ⟨Nat.rec a fun _ c => 3 * c ^ 2 - 2 * c ^ 3, rfl, fun _ => rfl⟩
  have hd : ∀ m b, t ((f m * f m - f m) * b) ∈ I ^ (m + 1) := fun m => by
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      intro b
      have : (f (m + 1) * f (m + 1) - f (m + 1)) * b =
          (f m * f m - f m) * ((f m * f m - f m) * ((4 * (f m * f m - f m) - 3) * b)) := by
        rw [hf]; noncomm_ring
      rw [this, pow_succ]
      exact h.mul_mem ih fun c => by rw [mul_assoc]; exact Ideal.pow_le_self m.succ_ne_zero (ih _)
  have hs : ∀ m l, m ≤ l → ∀ b, t ((f m - f l) * b) ∈ I ^ (m + 1) := fun m l hl b => by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have : (f m - f (l + 1)) * b = (f m - f l) * b + (f l * f l - f l) * ((2 * f l - 1) * b) := by
        rw [hf]; noncomm_ring
      rw [this, map_add]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega) (hd l _))
  choose c hc using fun k => IsPrecomplete.prec' (I := I) (fun m => t (f m * x k)) fun {m l} hl => by
    simpa [SModEq.sub_mem, sub_mul] using Ideal.pow_le_pow_right m.le_succ (hs m l hl (x k))
  obtain ⟨e, he⟩ : ∃ e, ∀ m b, t ((f m - e) * b) ∈ I ^ m := by
    refine ⟨∑ k, c k • y k, fun m b => ?_⟩
    rw [sub_mul, map_sub, h.expand, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ← sub_mul]
    exact Ideal.mul_mem_right _ _ (by simpa [SModEq.sub_mem] using hc k m)
  refine ⟨e, fun b => ⟨eq_zero_of_mem_pow (I := I) fun m => ?_, ?_⟩⟩
  · have : (e * e - e) * b =
        (f m * f m - f m) * b + (f m - e) * (b - e * b) - f m * ((f m - e) * b) := by noncomm_ring
    rw [this, map_sub, map_add, h.comm (f m), mul_assoc]
    exact sub_mem (add_mem (Ideal.pow_le_pow_right m.le_succ (hd m b)) (he _ _)) (he _ _)
  · simpa [sub_mul] using add_mem (hs 0 1 zero_le_one b) (he 1 b)

theorem exists_eq_vecMulVec {s : Set (Matrix ι ι Ω)} (hs : Submodule.span Ω s = ⊤) {e : Matrix ι ι Ω}
    (he : e.trace ≠ 0) (h : ∀ b ∈ s, e.trace • (e * b * e) = (e * b).trace • e) :
    ∃ v w, e = vecMulVec v w := by
  obtain ⟨i, -, hi : e i i ≠ 0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have : e.trace • (e * single i i 1 * e) = (e * single i i 1).trace • e :=
    LinearMap.congr_fun (LinearMap.ext_on (f := e.trace • LinearMap.mulLeftRight Ω (e, e))
      (g := (traceLinearMap ι Ω Ω ∘ₗ LinearMap.mulLeft Ω e).smulRight e) hs h) _
  refine ⟨fun k => e.trace * e k i / e i i, e i, ?_⟩
  ext k l
  have : e.trace * (e k i * e i l) = e i i * e k l := by
    simpa [trace_mul_single, mul_apply, single_apply, ite_and] using congr_fun₂ this k l
  rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination -this

variable [FaithfulSMul R Ω] {φ : A →ₐ[R] Matrix ι ι Ω} (hφ : ∀ a, (φ a).trace = algebraMap R Ω (t a))

include hφ

theorem exists_isDual {x : ι × ι → A} (hx : IsUnit (of fun k l => t (x k * x l)).det) :
    Submodule.span Ω (Set.range fun k => φ (x k)) = ⊤ ∧ ∃ y, IsDual t x y := by
  have hi := FaithfulSMul.algebraMap_injective R Ω
  have hs : Submodule.span Ω (Set.range fun k => φ (x k)) = ⊤ := by
    refine (Burnside.isUnit_discriminant_iff (by simp [sq]) _).1 ?_
    simp only [Burnside.discriminant, ← map_mul, hφ]
    exact (congr_arg IsUnit ((algebraMap R Ω).map_det _)).mp (hx.map _)
  obtain ⟨y, hy⟩ : ∃ y : ι × ι → A, ∀ k l, t (y k * x l) = if k = l then 1 else 0 :=
    ⟨fun k => ∑ l, (of fun k l => t (x k * x l))⁻¹ k l • x l, fun k l => by
      simpa [Finset.sum_mul, mul_apply, one_apply] using congr_fun₂ (nonsing_inv_mul _ hx) k l⟩
  refine ⟨hs, y, fun a b => hi (by rw [← hφ, ← hφ, map_mul, map_mul, trace_mul_comm]), fun a b => hi ?_⟩
  have : φ a = φ (∑ k, t (a * x k) • y k) := Burnside.eq_of_trace_mul_eq hs fun l => by
    rw [← map_mul, ← map_mul, hφ, hφ]
    simp [Finset.sum_mul, hy]
  rw [← hφ, map_mul, this, ← map_mul, hφ]
  simp [Finset.sum_mul]

variable [Algebra R R₀] [IsLocalHom (algebraMap R R₀)] [IsAdicComplete (RingHom.ker (algebraMap R R₀)) R]
  {ψ : A →ₐ[R] Matrix ι ι R₀} (hψ : ∀ a, (ψ a).trace = algebraMap R R₀ (t a)) (hs : Function.Surjective ψ)

include hψ hs

theorem exists_rank_one (i : ι) : ∃ e, ψ e = single i i 1 ∧ ∃ v w, φ e = vecMulVec v w := by
  let I := RingHom.ker (algebraMap R R₀)
  have hI : ∀ a, (∀ b, t (a * b) ∈ I) ↔ ψ a = 0 := fun a => by
    rw [ext_iff_trace_mul_right, hs.forall]
    simp [I, ← hψ]
  obtain ⟨x, hx⟩ := hs.comp_left (stdBasis R₀ ι ι)
  obtain ⟨hspan, y, h⟩ := exists_isDual hφ (x := x) <| .of_map (algebraMap R R₀) _ <| by
    have := (Burnside.isUnit_discriminant_iff (by simp [sq]) _).2 (hx ▸ (stdBasis R₀ ι ι).span_eq)
    simp only [Burnside.discriminant, Function.comp_apply, ← map_mul, hψ] at this
    rwa [RingHom.map_det]
  have h0 : ∀ a, (∀ b, t (a * b) = 0) → φ a = 0 := fun a ha =>
    Burnside.eq_of_trace_mul_eq hspan fun k => by rw [← map_mul, hφ, ha]; simp
  obtain ⟨a, ha⟩ := hs (single i i 1)
  obtain ⟨e, he⟩ := h.exists_idempotent ((hI (a * a - a)).2 (by simp [ha]))
  have hψe : ψ e = single i i 1 := by
    rw [← ha, eq_comm, ← sub_eq_zero, ← map_sub]
    exact (hI _).1 fun b => (he b).2
  have hee : φ e * φ e = φ e := by simpa [sub_eq_zero] using h0 _ fun b => (he b).1
  have hu : IsUnit (t e) := .of_map (algebraMap R R₀) _ (by simp [← hψ, hψe])
  let T (b : A) := t e • (e * b * e) - t (e * b) • e
  have hφT : ∀ b, φ (T b) = (φ e).trace • (φ e * φ b * φ e) - (φ e * φ b).trace • φ e := fun b => by
    simp only [T, map_sub, map_smul, ← algebraMap_smul Ω (t _) (φ _), ← hφ]
    simp only [map_mul]
  have hψT : ∀ b, ψ (T b) = 0 := fun b => by
    simp only [T, map_sub, map_smul, ← algebraMap_smul R₀ (t _) (ψ _), ← hψ]
    simp [hψe, trace_single_mul]
  have hT : ∀ b c, t e * t (T b * c) = t (T b * T c) := fun b c => by
    have h₁ : φ e * φ (T b) = φ (T b) := by simp [hφT, mul_sub, ← mul_assoc, hee]
    have h₂ : φ (T b) * φ e = φ (T b) := by simp [hφT, sub_mul, mul_assoc, hee]
    have h₃ : (φ (T b)).trace = 0 := by simp [hφT, trace_mul_cycle _ _ (φ e), hee, mul_comm]
    apply FaithfulSMul.algebraMap_injective R Ω
    simp [← hφ, hφT c, mul_sub, ← mul_assoc, h₂, h₃, trace_mul_cycle _ _ (φ e), h₁]
  have hpow : ∀ b m c, t (T b * c) ∈ I ^ m := fun b m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro c
      rw [← Ideal.unit_mul_mem_iff_mem _ hu, hT, pow_succ]
      exact h.mul_mem ih ((hI _).2 (hψT c))
  refine ⟨e, hψe, exists_eq_vecMulVec hspan (hφ e ▸ (hu.map _).ne_zero)
    (Set.forall_mem_range.2 fun k => ?_)⟩
  rw [← sub_eq_zero, ← hφT]
  exact h0 _ fun c => eq_zero_of_mem_pow fun m => hpow _ m c

theorem exists_conj : ∃ P Q : Matrix ι ι Ω, Q * P = 1 ∧ ∀ a, ∃ m : Matrix ι ι R,
    (algebraMap R Ω).mapMatrix m = Q * φ a * P ∧ (algebraMap R R₀).mapMatrix m = ψ a := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨1, 1, mul_one _, fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  obtain ⟨e, he, v, w, hvw⟩ := exists_rank_one hφ hψ hs i
  choose x hx using fun k l => hs (single k l 1)
  let m (a : A) : Matrix ι ι R := of fun k l => t (x i k * a * x l i * e)
  let P : Matrix ι ι Ω := of fun k l => (φ (x l i) *ᵥ v) k
  let Q : Matrix ι ι Ω := of fun k => w ᵥ* φ (x i k)
  have h₁ : ∀ a, (algebraMap R Ω).mapMatrix (m a) = Q * φ a * P := fun a => by
    ext k l
    change algebraMap R Ω (t _) = w ᵥ* φ (x i k) ᵥ* φ a ⬝ᵥ φ (x l i) *ᵥ v
    rw [← hφ, map_mul, hvw, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    simp only [map_mul, dotProduct_mulVec, vecMul_vecMul]
  have h₂ : ∀ a, (algebraMap R R₀).mapMatrix (m a) = ψ a := fun a => by
    ext k l
    simp [m, ← hψ, hx, he]
  have hu : (m 1)⁻¹ * m 1 = 1 := nonsing_inv_mul _ <| .of_map (algebraMap R R₀) _ <| by
    rw [RingHom.map_det, h₂]; simp
  have hinv : (algebraMap R R₀).mapMatrix (m 1)⁻¹ = 1 := by
    simpa only [map_mul, h₂, map_one, mul_one] using congr_arg (algebraMap R R₀).mapMatrix hu
  refine ⟨P, (algebraMap R Ω).mapMatrix (m 1)⁻¹ * Q, ?_, fun a => ⟨(m 1)⁻¹ * m a, ?_, ?_⟩⟩
  · simpa only [map_mul, h₁, map_one, mul_one, mul_assoc] using congr_arg (algebraMap R Ω).mapMatrix hu
  · simp only [map_mul, h₁, mul_assoc]
  · rw [map_mul, hinv, h₂, one_mul]

end Rouquier

theorem IsTrace.exists_lift (h : IsTrace ι τ) (π : R →+* R₀) (hπ : Function.Surjective π)
    [IsAdicComplete (RingHom.ker π) R] (σ : O →* Matrix ι ι R₀)
    (hσ : Submodule.span R₀ (Set.range σ) = ⊤) (ht : ∀ z, (σ z).trace = π (τ z)) :
    ∃ r : O →* Matrix ι ι R, ∀ z, (r z).trace = τ z ∧ (r z).map π = σ z := by
  obtain ⟨Ω, _, i, r, hi, hr⟩ := h
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R Ω, algebraMap R Ω = i := ⟨i.toAlgebra, rfl⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R R₀, algebraMap R R₀ = π := ⟨π.toAlgebra, rfl⟩
  have := (faithfulSMul_iff_algebraMap_injective R Ω).2 hi
  have : IsLocalHom (algebraMap R R₀) := ⟨fun a ha => by
    obtain ⟨b, hb⟩ := hπ.exists.1 ha.exists_right_inv
    exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot (a * b)
      (IsAdicComplete.le_jacobson_bot (RingHom.ker (algebraMap R R₀)) (by simp [hb])))⟩
  let t := (MonoidAlgebra.basis O R).constr R τ
  have key {S : Type} [CommRing S] [Algebra R S] (r : O →* Matrix ι ι S)
      (hr : ∀ z, (r z).trace = algebraMap R S (τ z)) :
      ∀ a, (MonoidAlgebra.lift R _ O r a).trace = algebraMap R S (t a) :=
    LinearMap.congr_fun <| (MonoidAlgebra.basis O R).ext
      (f₁ := traceLinearMap ι R S ∘ₗ (MonoidAlgebra.lift R _ O r).toLinearMap)
      (f₂ := Algebra.linearMap R S ∘ₗ t) fun z => by
        simp only [t, LinearMap.comp_apply, Module.Basis.constr_basis]
        simp [hr]
  obtain ⟨P, Q, hQP, h⟩ := Rouquier.exists_conj (key r hr) (key σ ht) <|
    (LinearMap.range_eq_top (f := (MonoidAlgebra.lift R _ O σ).toLinearMap)).1 <|
      eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff (f := σ).2 fun z => ⟨.of R O z, by simp⟩))
        (by rw [← Submodule.restrictScalars_span R R₀ hπ, hσ]; rfl)
  choose m h₁ h₂ using fun z => h (.of R O z)
  simp only [MonoidAlgebra.lift_of] at h₁ h₂
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hinj : Function.Injective ((algebraMap R Ω).mapMatrix (m := ι)) := map_injective hi
  refine ⟨⟨⟨m, hinj ?_⟩, fun z z' => hinj ?_⟩, fun z => ⟨hi ?_, h₂ z⟩⟩
  · simp only [h₁, map_one, mul_one, hQP]
  · simp only [map_mul, h₁, mul_assoc]
    rw [← mul_assoc P, hPQ, one_mul]
  · refine (AddMonoidHom.map_trace _ _).trans ((congr_arg trace (h₁ z)).trans ?_)
    rw [trace_mul_cycle, hPQ, one_mul, hr]

omit [Monoid O] in
theorem span_eq_top_of_map (π : R →+* R₀) (hπ : Function.Surjective π) [IsLocalHom π]
    {r : O → Matrix ι ι R} (hr : Submodule.span R₀ (Set.range fun z => (r z).map π) = ⊤) :
    Submodule.span R (Set.range r) = ⊤ := by
  have : RingHomSurjective π := ⟨hπ⟩
  have hκ : Fintype.card (ι × ι) = Fintype.card ι ^ 2 := by simp [sq]
  have h : (Submodule.span R (Set.range r)).map π.toSemilinearMap.mapMatrix = ⊤ := by
    rwa [Submodule.map_span, ← Set.range_comp]
  choose x hx hm using fun k => Submodule.eq_top_iff'.1 h (stdBasis R₀ ι ι k)
  refine eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hx))
    ((Burnside.isUnit_discriminant_iff hκ x).1 (.of_map π _ ?_))
  rw [← Burnside.discriminant_map, Burnside.isUnit_discriminant_iff hκ, ← (stdBasis R₀ ι ι).span_eq]
  congr 2
  exact funext hm

theorem exists_conj_of_map_eq (π : R →+* R₀) (hπ : Function.Surjective π) [IsLocalHom π]
    (r r' : O →* Matrix ι ι R) (hr : Submodule.span R₀ (Set.range fun z => (r z).map π) = ⊤)
    (ht : ∀ z, (r' z).trace = (r z).trace) (hm : ∀ z, (r' z).map π = (r z).map π) :
    ∃ u : Matrix ι ι R, u.map π = 1 ∧ ∀ z, r' z * u = u * r z := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨k⟩⟩
  · exact ⟨1, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have hs := span_eq_top_of_map π hπ hr
  obtain ⟨f, hf⟩ := Burnside.exists_algEquiv_of_trace_eq r r' hs ht
  have hπf : ∀ a, (f a).map π = a.map π := LinearMap.congr_fun <| LinearMap.ext_on_range
    (f := π.toSemilinearMap.mapMatrix.comp f.toLinearMap) (g := π.toSemilinearMap.mapMatrix) hs
    fun z => (congr_arg (Matrix.map · π) (hf z)).trans (hm z)
  refine ⟨of fun l j => f (single j k 1) l k, ?_, fun z => ?_⟩ <;> ext l j
  · refine (congr_fun₂ (hπf _) l k).trans ?_
    simp [single_apply, one_apply, eq_comm]
  · have : r z * single j k 1 = ∑ m, r z m j • single m k (1 : R) := by
      ext l' j'
      simp [mul_apply, Matrix.sum_apply, single_apply, ite_and]
    change (r' z * f (single j k 1)) l k = _
    rw [← hf, ← map_mul, this, map_sum, Matrix.sum_apply, mul_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, mul_comm]; rfl

end MainClauses.AnabelianReciprocity.Tower.Metabelian
