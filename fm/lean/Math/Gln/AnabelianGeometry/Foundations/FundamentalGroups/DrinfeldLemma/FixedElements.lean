import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearMaps.FixedVectorCount
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigB
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem rng {E : Type} [Field E] [IsAlgClosed E] (e : E →+* Ω) (q : Polynomial Ω) (hq : q.Monic) (h : ∀ n, q.coeff n ∈ e.range) (y : Ω) (hy : q.eval y = 0) : y ∈ e.range := by
  obtain ⟨r, rfl, -, h3⟩ := lifts_and_natDegree_eq_and_monic (f := e) ((lifts_iff_coeff_lifts _).2 h) hq
  letI := e.toAlgebra
  have : IsIntegral E y := ⟨r, h3, by rwa [eval_map] at hy⟩
  exact minpoly.mem_range_of_degree_eq_one E y (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible this))
theorem map_mem_adjoin_singleton₂ (θ : Ω →+* Ω) (u : Ω) (hu : θ u = u) (hc : ∀ c, ∃ c', θ (algebraMap F Ω c) = algebraMap F Ω c') (x : Ω) (hx : x ∈ Algebra.adjoin F {u}) : θ x ∈ Algebra.adjoin F {u} := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl := h; rw [hu]; exact Algebra.self_mem_adjoin_singleton _ _
  | algebraMap c => obtain ⟨c', h⟩ := hc c; rw [h]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
theorem imap (θ : Ω →+* Ω) (u : Ω) (hu : θ u = u) (hc : ∀ c, ∃ c', θ (algebraMap F Ω c) = algebraMap F Ω c') {y : Ω} (hy : IsIntegral (Algebra.adjoin F {u}) y) :
    IsIntegral (Algebra.adjoin F {u}) (θ y) :=
  IsIntegral.map_of_comp_eq (θ.restrict _ _ (map_mem_adjoin_singleton₂ θ u hu hc)) θ rfl hy
theorem ic {u : Ω} (hu : Transcendental F u) : IsIntegrallyClosed (Algebra.adjoin F {u}) :=
  IsIntegrallyClosed.of_equiv (algEquivOfTranscendental F u hu).toRingEquiv
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem icl {u : Ω} (hu : Transcendental F u) {z : Ω} (hz : z ∈ F⟮u⟯) (h : IsIntegral (Algebra.adjoin F {u}) z) : ∃ P : F[X], aeval u P = z := by
  have := ic hu
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Algebra.adjoin F {u}) (x := (⟨z, hz⟩ : F⟮u⟯))
    ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F⟮u⟯ Ω).injective).1 h)
  have : r.1 = z := congrArg Subtype.val hr
  have h2 := r.2
  rwa [this, Algebra.adjoin_singleton_eq_range_aeval] at h2
theorem flip {u : Ω} (hu : u ≠ 0) (x : Ω) (hx : x ∈ Algebra.adjoin F {u}) : ∃ m : ℕ, x * u⁻¹ ^ m ∈ Algebra.adjoin F {u⁻¹} := by
  have s := Algebra.self_mem_adjoin_singleton F u⁻¹
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl := h; exact ⟨1, by simp [hu]⟩
  | algebraMap c => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
    exact ⟨m + n, by convert add_mem (mul_mem a (pow_mem s n)) (mul_mem b (pow_mem s m)) using 1; ring⟩
  | mul x y _ _ a b =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
    exact ⟨m + n, by convert mul_mem a b using 1; ring⟩
theorem adj_inv (t : Ω) : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F t⁻¹)))
variable (F) in
def V (t : Ω) (m : ℕ) : Submodule F Ω where
  carrier := {y | IsIntegral (Algebra.adjoin F {t}) y ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (y * t⁻¹ ^ m)}
  add_mem' a b := ⟨a.1.add b.1, by rw [add_mul]; exact a.2.add b.2⟩
  zero_mem' := ⟨isIntegral_zero, by rw [zero_mul]; exact isIntegral_zero⟩
  smul_mem' c y a := ⟨a.1.smul c, by rw [smul_mul_assoc]; exact a.2.smul c⟩
theorem V_mul {t x y : Ω} {m n : ℕ} (a : x ∈ V F t m) (b : y ∈ V F t n) : x * y ∈ V F t (m + n) :=
  ⟨a.1.mul b.1, by rw [pow_add, mul_mul_mul_comm]; exact a.2.mul b.2⟩
theorem V_map (θ : Ω →+* Ω) {t : Ω} (hu : θ t = t) (hc : ∀ c, ∃ c', θ (algebraMap F Ω c) = algebraMap F Ω c') {y : Ω} {m : ℕ} (a : y ∈ V F t m) : θ y ∈ V F t m :=
  ⟨imap θ t hu hc a.1, by simpa [hu] using imap θ t⁻¹ (by simp [hu]) hc a.2⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mult (u y : Ω) (h : IsAlgebraic F⟮u⟯ y) : ∃ a ∈ Algebra.adjoin F {u}, a ≠ 0 ∧ IsIntegral (Algebra.adjoin F {u}) (a * y) := by
  obtain ⟨a, a0, h⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin F {u}) F⟮u⟯ Ω).2 h).exists_integral_multiple
  exact ⟨a, a.2, by simpa using a0, h⟩
theorem V_ex {t : Ω} (ht : t ≠ 0) (y : Ω) (h : IsAlgebraic F⟮t⟯ y) : ∃ c ∈ F⟮t⟯, c ≠ 0 ∧ ∃ m, c * y ∈ V F t m := by
  obtain ⟨a, a1, a0, a2⟩ := mult t y h
  obtain ⟨c, c1, c0, c2⟩ := mult t⁻¹ y (adj_inv (F := F) t ▸ h)
  obtain ⟨m, hm⟩ := flip ht a a1
  obtain ⟨k, hk⟩ := flip (inv_ne_zero ht) c c1
  rw [inv_inv] at hk
  refine ⟨c * t ^ k * a, algebra_adjoin_le_adjoin F _ (mul_mem hk a1), by simp [*], m + k, ?_, ?_⟩
  · rw [mul_assoc]; exact (isIntegral_algebraMap (x := (⟨_, hk⟩ : Algebra.adjoin F {t}))).mul a2
  · rw [show c * t ^ k * a * y * t⁻¹ ^ (m + k) = a * t⁻¹ ^ m * (c * y) by rw [pow_add, inv_pow t k]; field_simp]
    exact (isIntegral_algebraMap (x := (⟨_, hm⟩ : Algebra.adjoin F {t⁻¹}))).mul c2
theorem V_K {t : Ω} (ht : Transcendental F t) {z : Ω} (hz : z ∈ F⟮t⟯) {m : ℕ} (h : z ∈ V F t m) : z ∈ (degreeLT F (m + 1)).map (aeval t).toLinearMap := by
  have t0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  obtain ⟨P, rfl⟩ := icl ht hz h.1
  obtain ⟨Q, hQ⟩ := icl (u := t⁻¹) (fun h => ht (IsAlgebraic.inv_iff.1 h)) (mul_mem (adj_inv (F := F) t ▸ hz) (pow_mem (mem_adjoin_simple_self _ _) m)) h.2
  refine ⟨P, mem_degreeLT.2 ?_, rfl⟩
  by_cases P0 : P = 0
  · rw [P0, degree_zero]; exact WithBot.bot_lt_coe _
  have : P * X ^ Q.natDegree = X ^ m * Q.reverse := transcendental_iff_injective.1 ht (by
    letI := invertibleOfNonzero (inv_ne_zero t0)
    have := eval₂_reverse_mul_pow (algebraMap F Ω) t⁻¹ Q
    rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def, hQ] at this
    simp only [map_mul, map_pow, aeval_X]
    simp only [inv_pow] at this
    field_simp at this
    linear_combination -this)
  have h1 := congrArg natDegree this
  rw [natDegree_mul_X_pow _ P0] at h1
  have h2 : (X ^ m * Q.reverse).natDegree ≤ m + Q.natDegree := natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le m) Q.reverse_natDegree_le)
  exact (natDegree_lt_iff_degree_lt P0).1 (by omega)
theorem V_fd [IsAlgClosed Ω] {t : Ω} (ht : Transcendental F t) [Normal F⟮t⟯ Ω] (L : IntermediateField F⟮t⟯ Ω) [FiniteDimensional F⟮t⟯ L] [Algebra.IsSeparable F⟮t⟯ L] (m : ℕ)
    (W : Submodule F Ω) (h1 : W ≤ V F t m) (h2 : ∀ y ∈ W, y ∈ L) : FiniteDimensional F W := by
  have t0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  let b := Module.finBasis F⟮t⟯ L
  choose c c1 c0 n hn using fun i => V_ex (F := F) t0 (b i).1 (Algebra.IsAlgebraic.isAlgebraic _)
  choose σ hσ using fun s : L →ₐ[F⟮t⟯] Ω => (⟨s.liftNormal Ω, s.liftNormal_commutes Ω⟩ : ∃ σ : Ω →ₐ[F⟮t⟯] Ω, ∀ x : L, σ x = s x)
  let T : Ω →ₗ[F] Ω := ∑ s, ((σ s).restrictScalars F).toLinearMap
  have hT : ∀ x : L, T x = Algebra.trace F⟮t⟯ L x := fun x => by
    refine Eq.trans ?_ (trace_eq_sum_embeddings Ω (K := F⟮t⟯) (x := x)).symm
    simp [T, hσ]
  have hT2 : ∀ i (y : W), T (c i * b i * y) = Algebra.trace F⟮t⟯ L ((⟨c i, c1 i⟩ : F⟮t⟯) • (b i * ⟨y, h2 y y.2⟩)) := fun i y => by
    rw [← hT, mul_assoc]; rfl
  let f : W →ₗ[F] ∀ i, (degreeLT F (n i + m + 1)).map (aeval t).toLinearMap := LinearMap.pi fun i =>
    (T ∘ₗ LinearMap.mulLeft F (c i * b i) ∘ₗ W.subtype).codRestrict _ fun y => V_K ht (by
      change T (c i * b i * y) ∈ _; rw [hT2]; exact Subtype.property _) (by
      change T (c i * b i * y) ∈ _
      simp only [T, LinearMap.sum_apply]
      exact sum_mem fun s _ => V_map (σ s).toRingHom ((σ s).commutes (AdjoinSimple.gen F t)) (fun c => ⟨c, ((σ s).restrictScalars F).commutes c⟩) (V_mul (hn i) (h1 y.2)))
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).2 fun y hy => ?_)
  have h3 : ∀ i, Algebra.trace F⟮t⟯ L (b i * ⟨y, h2 y y.2⟩) = 0 := fun i => by
    have : T (c i * b i * y) = 0 := congrArg Subtype.val (congrFun hy i)
    rw [hT2, map_smul] at this
    simpa [c0 i] using this
  have : (⟨y, h2 y y.2⟩ : L) = 0 := (traceForm_nondegenerate F⟮t⟯ L).1 _ fun x => by
    rw [← b.sum_repr x, map_sum]; simp [mul_comm _ (b _), h3]
  exact Subtype.ext (congrArg (fun x : L => x.1) this)
theorem mem_range_of_integral_fixed {E : Type} [Field E] [IsAlgClosed E] (e : E →+* Ω) {t : Ω} (ht : Transcendental F t) (he : t ∈ e.range) (Ψ : Ω →+* Ω) (ψ : F →+* F) (Q : ℕ) (hQ : 2 ≤ Q)
    (h0 : ∀ c, ψ c = c ^ Q) (h1 : Ψ t = t) (h2 : ∀ c, Ψ (algebraMap F Ω c) = algebraMap F Ω (ψ c)) (y : Ω) (hy : IsIntegral (Algebra.adjoin F {t}) y) (h : Ψ y = y) : y ∈ e.range := by
  have := ic ht
  let θ := Ψ.restrict _ _ (map_mem_adjoin_singleton₂ Ψ t h1 fun c => ⟨_, h2 c⟩)
  have hm := minpoly.monic hy
  have h3 : (minpoly _ y).map θ = minpoly (Algebra.adjoin F {t}) y := eq_of_monic_of_dvd_of_natDegree_le hm (hm.map θ) (minpoly.isIntegrallyClosed_dvd hy (by
    have := congrArg Ψ (minpoly.aeval (Algebra.adjoin F {t}) y)
    rw [aeval_def, hom_eval₂, h, map_zero] at this
    rw [aeval_def, eval₂_map]; exact this)) natDegree_map_le
  refine rng e _ (hm.map (algebraMap _ Ω)) (fun n => ?_) y (by simp)
  have h4 : Ψ ((minpoly (Algebra.adjoin F {t}) y).coeff n) = (minpoly (Algebra.adjoin F {t}) y).coeff n := by
    conv_rhs => rw [← h3, coeff_map]
    rfl
  rw [coeff_map]
  generalize (minpoly (Algebra.adjoin F {t}) y).coeff n = z at h4
  obtain ⟨z, hz⟩ := z
  obtain ⟨P, rfl⟩ : ∃ P : F[X], aeval t P = z := by rwa [Algebra.adjoin_singleton_eq_range_aeval] at hz
  have h5 : P.map ψ = P := transcendental_iff_injective.1 ht (by
    refine Eq.trans ?_ h4
    simp only [aeval_def, hom_eval₂, h1, eval₂_map]
    congr 1; exact (RingHom.ext h2).symm)
  change aeval t P ∈ _
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine mul_mem (rng e (X ^ Q - X) (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hQ)) (fun n => ?_) _ ?_) (pow_mem he _)
  · rw [coeff_sub, coeff_X_pow, coeff_X]
    refine sub_mem ?_ ?_ <;> split_ifs <;> simp
  · have := congrArg (coeff · i) h5
    simp only [coeff_map, h0] at this
    simp [← map_pow, this]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigB
