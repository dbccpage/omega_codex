import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Diagonal
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.PolynomialNorms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.BrianconSkoda
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Coordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

namespace CoronaBrianconSkoda

open Polynomial in
theorem exists_equation_of_valuation {L : Type} [Field L] {B : Subring L} (I : Ideal B) (b : B)
    (h : ∀ V : ValuationSubring L, (∀ a : B, a.1 ∈ V) → ∃ a ∈ I, V.valuation b ≤ V.valuation a) :
    ∃ E : B[X], E.Monic ∧ E.eval b = 0 ∧ ∀ k, E.coeff k ∈ I ^ (E.natDegree - k) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨X, monic_X, eval_X, fun k => by cases k <;> simp⟩
  have hb' : b.1 ≠ 0 := by simpa using hb
  let ev : reesAlgebra I →+* L := (eval₂RingHom B.subtype b.1⁻¹).comp (reesAlgebra I).val.toRingHom
  let J := RingHom.ker (constantCoeff.comp (reesAlgebra I).val.toRingHom)
  have top : J.map ev.rangeRestrict = ⊤ := by
    by_contra hJ
    obtain ⟨V, hV, hJV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hJ
    obtain ⟨a, ha, le⟩ := h V fun a => hV ⟨algebraMap B _ a, by simp [ev]⟩
    have : a.1 / b ∈ V.nonunits := hJV ⟨_, Ideal.mem_map_of_mem _
      (x := ⟨monomial 1 a, reesAlgebra.monomial_mem.2 (by simpa using ha)⟩) (by simp [J]),
      (eval₂_monomial B.subtype b.1⁻¹).trans (by simp [div_eq_mul_inv])⟩
    rw [V.mem_nonunits_iff, map_div₀, div_lt_one₀ (V.valuation.pos_iff.2 hb')] at this
    exact this.not_ge le
  obtain ⟨Q, hQ, e⟩ := (Ideal.mem_map_iff_of_surjective _ ev.rangeRestrict_surjective).1
    ((Ideal.eq_top_iff_one _).1 top)
  obtain ⟨R, hR, h₀, e⟩ : ∃ R ∈ reesAlgebra I, R.coeff 0 = 1 ∧ R.eval₂ B.subtype b.1⁻¹ = 0 :=
    ⟨1 - Q, (1 - Q).2, by simpa [J] using hQ, by
      rw [eval₂_sub, eval₂_one, sub_eq_zero]; exact (congrArg Subtype.val e).symm⟩
  have hT : R.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (.inr (by simp [h₀]))
  refine ⟨R.reverse, by rw [Monic, reverse_leadingCoeff, trailingCoeff, hT, h₀], ?_, fun k => ?_⟩
  · let _ := invertibleOfNonzero (inv_ne_zero hb')
    rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv] at e
    exact Subtype.ext ((eval₂_at_apply B.subtype b).symm.trans e)
  · rw [reverse_natDegree, hT, Nat.sub_zero]
    rcases le_total k R.natDegree with hk | hk
    · rw [coeff_reverse, revAt_le hk]; exact hR _
    · simp [Nat.sub_eq_zero_of_le hk]

theorem mem_integers_iff_valuation {x : Fin d → W} {b : W} : b ∈ integers v x ↔
    ∀ V : ValuationSubring W, (∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ V) → (∀ i, x i ∈ V) → b ∈ V := by
  rw [integers, polynomials, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h V h₁ h₂ => h ⟨V, Set.union_subset (Set.forall_mem_image.2 h₁) (Set.forall_mem_range.2 h₂)⟩,
    fun h V => h V (fun c hc => V.2 (.inl ⟨c, hc, rfl⟩)) fun i => V.2 (.inr ⟨i, rfl⟩)⟩

theorem exists_missed_point (hv : IsAbove v ℓ) {x : Fin d → W} (h : ¬ AlgebraicIndependent Qbar x) :
    ∃ a : Fin d → Qbar, (∀ i, v (a i) ≤ 1) ∧ ∀ V : ValuationSubring W,
      (∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ V) → ∃ i, 1 ≤ V.valuation (x i - algebraMap Qbar W (a i)) := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q, hQ, h₀⟩ := h
  obtain ⟨a, ha, e, -⟩ := Spectral.exists_eval_eq_gaussNorm hv.isNonarchimedean Q Q
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h₀
  have pos : 0 < v (Q.eval a) := (v.pos hα).trans_le (e ▸ Spectral.le_gaussNorm α)
  obtain ⟨R, hR⟩ := Spectral.exists_map_eq (O := hv.ring) (Q := .C (Q.eval a)⁻¹ * Q) fun α => by
    change v _ ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ pos, e]
    exact Spectral.le_gaussNorm α
  refine ⟨a, ha, fun V hV => ?_⟩
  by_contra! hx
  have key : MvPolynomial.aeval x (R.map (algebraMap hv.ring Qbar)) ∈ V ∧
      V.valuation (MvPolynomial.aeval x (R.map (algebraMap hv.ring Qbar)) -
        algebraMap Qbar W ((R.map (algebraMap hv.ring Qbar)).eval a)) < 1 := by
    clear hR
    induction R using MvPolynomial.induction_on with
    | C c => exact ⟨by rw [MvPolynomial.map_C, MvPolynomial.aeval_C]; exact hV _ c.2, by simp⟩
    | add R S hR hS =>
      simp only [map_add, add_sub_add_comm]
      exact ⟨add_mem hR.1 hS.1, V.valuation.map_add_lt hR.2 hS.2⟩
    | mul_X R i hR =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      refine ⟨mul_mem hR.1 (by simpa using add_mem (V.mem_of_valuation_le_one _ (hx i).le) (hV _ (ha i))), ?_⟩
      rw [show ∀ a b c d : W, a * b - c * d = a * (b - d) + d * (a - c) by intros; ring]
      refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      exacts [(mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hR.1)).trans_lt (hx i),
        (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV _ (ha i)))).trans_lt hR.2]
  rw [hR, map_mul, map_mul, hQ, MvPolynomial.eval_C, inv_mul_cancel₀ (v.pos_iff.1 pos)] at key
  simp at key

theorem exists_normalization (hv : IsAbove v ℓ) {V₀ : ValuationSubring W}
    (hO : ∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ V₀) {Y : Set W} (hY : 1 ∈ Y) {n : ℕ} {s : Fin n → W}
    (hs : ∀ i, s i ∈ V₀) (h : ∀ V : ValuationSubring W, (∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ V) →
      ∀ y ∈ Y, ∃ i, V.valuation y ≤ V.valuation (s i)) :
    ∃ (d : ℕ) (x : Fin d → W), AlgebraicIndependent Qbar x ∧ (∀ i, x i ∈ V₀) ∧
      ∃ e ∈ V₀, e ≠ 0 ∧ ∀ y ∈ Y, y / e ∈ integers v x := by
  induction n with
  | zero => exact (h V₀ hO 1 hY).choose.elim0
  | succ n ih =>
    obtain ⟨k, hk⟩ := h V₀ hO 1 hY
    have h₀ : s k ≠ 0 := fun e => by simp [e] at hk
    have mem : ∀ (V : ValuationSubring W) y, y / s k ∈ V ↔ V.valuation y ≤ V.valuation (s k) := fun V y => by
      rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.2 h₀)]
    by_cases hx : AlgebraicIndependent Qbar fun i => s (k.succAbove i) / s k
    · refine ⟨n, _, hx, fun i => (mem _ _).2 (((V₀.valuation_le_one_iff _).2 (hs _)).trans (by simpa using hk)),
        s k, hs k, h₀, fun y hy => mem_integers_iff_valuation.2 fun V hV hxV => (mem _ _).2 ?_⟩
      obtain ⟨i, hi⟩ := h V hV y hy
      rcases k.eq_self_or_eq_succAbove i with rfl | ⟨i, rfl⟩
      exacts [hi, hi.trans ((mem _ _).1 (hxV i))]
    obtain ⟨a, ha, miss⟩ := exists_missed_point hv hx
    refine ih (s := fun i => s (k.succAbove i) - s k * algebraMap Qbar W (a i))
      (fun i => sub_mem (hs _) (mul_mem (hs k) (hO _ (ha i)))) fun V hV y hy => ?_
    obtain ⟨j, hj⟩ := miss V hV
    rw [div_sub' h₀, map_div₀, one_le_div₀ (V.valuation.pos_iff.2 h₀)] at hj
    obtain ⟨i, hi⟩ := h V hV y hy
    rcases k.eq_self_or_eq_succAbove i with rfl | ⟨i, rfl⟩
    · exact ⟨j, hi.trans hj⟩
    rw [← sub_add_cancel (s (k.succAbove i)) (s k * algebraMap Qbar W (a i))] at hi
    refine (le_max_iff.1 (hi.trans (V.valuation.map_add _ _))).elim (⟨i, ·⟩) fun h => ⟨j, h.trans ?_⟩
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hV _ (ha i)))).trans hj

theorem exists_point [Algebra.EssFiniteType Qbar W] (C : Coordinates W d) (hv : IsAbove v ℓ)
    {V₀ : ValuationSubring W} (hO : ∀ c, algebraMap Qbar W c ∈ V₀ ↔ v c ≤ 1) {Y : Set W} (hY : Y.Finite)
    (h₁ : 1 ∈ Y) (hx : ∀ i, C.x i ∈ Y) (hV : Y ⊆ V₀) :
    ∃ z : Point W, ∀ y ∈ Y, y ∈ z.ring ∧ v (z y) ≤ 1 := by
  obtain ⟨n, s, hs⟩ := hY.fin_embedding
  obtain ⟨d', x, hx', hxV, e, he, h₀, h⟩ := exists_normalization hv (fun c => (hO c).2) h₁ (s := s)
    (fun i => hV (hs.le ⟨i, rfl⟩)) fun V _ y hy => (hs.ge hy).imp fun i hi => by rw [hi]
  have reg := fun y hy => mem_regular_of_mem_integers (h y hy)
  obtain ⟨C', rfl⟩ := exists_coordinates (hx'.isTranscendenceBasis_iff_isAlgebraic.2 <|
    C.isTranscendenceBasis.isAlgebraic_iff.2 fun i => by
      simpa [h₀] using (IsIntegral.isAlgebraic (reg _ (hx i))).mul (IsIntegral.isAlgebraic (reg _ h₁)).inv)
  obtain ⟨j, hj⟩ := (mem_regular_iff C').1 (reg _ h₁)
  obtain ⟨S, hS, denominatorInv⟩ := exists_denominatorInv_points C' hv j 1
  obtain ⟨z, hz, hze⟩ : ∃ z ∈ S, 1 ≤ v (z (1 / e)) := by
    by_contra! lt
    obtain ⟨c, hc, hc₀, hcS⟩ := ((eventually_gt_nhds (zero_lt_one' ℝ)).and
      (S.eventually_all.2 fun z hz => eventually_gt_nhds (lt z hz))).exists_lt
    obtain ⟨π, hπ, hπ₁⟩ := hv.exists_btwn hc₀.le hc
    have : π⁻¹ • (1 / e) ∈ integers v C'.x := (mem_integers_iff C' hv).2 ⟨Subalgebra.smul_mem _ (reg _ h₁) _,
      denominatorInv _ (Submodule.smul_mem _ _ hj) _ fun z hz => by
        rw [z.value_smul, map_mul, map_inv₀, inv_mul_le_one₀ (hc₀.trans hπ)]
        exact ((hcS z hz).trans hπ).le⟩
    have := mul_mem (mem_integers_iff_valuation.1 this V₀ (fun c => (hO c).2) hxV) he
    rw [smul_mul_assoc, one_div_mul_cancel h₀, ← Algebra.algebraMap_eq_smul_one, hO, map_inv₀,
      inv_le_one₀ (hc₀.trans hπ)] at this
    exact this.not_gt hπ₁
  refine ⟨z, fun y hy => ?_⟩
  have ne : z (1 / e) ≠ 0 := v.pos_iff.1 (zero_lt_one.trans_le hze)
  have mem : y / e ∈ z.ring := Different.regular_le (fun i => ((hS z hz).1 i).1) (reg y hy)
  rw [show y = y / e / (1 / e) by field_simp, z.value_div mem ne, map_div₀]
  exact ⟨z.div_mem mem ne, div_le_one_of_le₀ (((gaussLE_iff C' hv (reg y hy)).1
    ((mem_integers_iff C' hv).1 (h y hy)).2 z (hS z hz).1).trans hze) (v.nonneg _)⟩

theorem valuation_le [Algebra.EssFiniteType Qbar W] (C : Coordinates W d) (hv : IsAbove v ℓ) {ι : Type}
    [Fintype ι] {f : ι → W} {g : W} (hg : g ∈ integers v C.x)
    (h : ∀ z : Point W, InPolydisc v C.x 1 z → z g ≠ 0 → ∃ i, v (z g) ≤ v (z (f i))) {t π : Qbar} (ht : t ≠ 0)
    (hπ : v π < 1) {V : ValuationSubring W} (hO : ∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ V)
    (hx : ∀ i, C.x i ∈ V) : ∃ a ∈ insert (algebraMap Qbar W t) (Set.range f), ∃ b ∈ V, b * a = π • g := by
  by_contra hc
  have lt : ∀ a ∈ insert (algebraMap Qbar W t) (Set.range f), V.valuation a < V.valuation (π • g) :=
    fun a ha => not_le.1 fun le => ((V.valuation_le_iff _ _).1 le).elim fun b hb => hc ⟨a, ha, b, b.2, hb⟩
  have hgV := mem_integers_iff_valuation.1 hg V hO hx
  have pos := zero_le.trans_lt (lt _ (.inl rfl))
  obtain ⟨z, hz⟩ := exists_point C hv (V₀ := V) (fun c => ⟨fun hcV => not_lt.1 fun h₁ => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v (π / t)) h₁
      have : c ≠ 0 := v.pos_iff.1 (zero_lt_one.trans h₁)
      refine hc ⟨_, .inl rfl, _, mul_mem (mul_mem (hO (π / t / c ^ n) ?_) (pow_mem hcV n)) hgV, ?_⟩
      · rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le (by positivity)
      · rw [mul_right_comm, ← map_pow, ← map_mul, ← map_mul, Algebra.smul_def]; congr 2; field_simp, hO c⟩)
    (Y := insert 1 (Set.range C.x ∪ (· / π • g) '' insert (algebraMap Qbar W t) (Set.range f)))
    (Set.toFinite _) (.inl rfl) (fun i => .inr (.inl ⟨i, rfl⟩))
    (Set.insert_subset V.one_mem (Set.union_subset (Set.forall_mem_range.2 hx) (Set.forall_mem_image.2
      fun a ha => V.mem_of_valuation_le_one _ (by rw [map_div₀, div_le_one₀ pos]; exact (lt a ha).le))))
  have disc : InPolydisc v C.x 1 z := fun i => hz _ (.inr (.inl ⟨i, rfl⟩))
  have le : ∀ a ∈ insert (algebraMap Qbar W t) (Set.range f), v (z a) ≤ v π * v (z g) := fun a ha => by
    obtain ⟨h₁, h₂⟩ := hz _ (.inr (.inr ⟨a, ha, rfl⟩))
    rw [← div_mul_cancel₀ a (V.valuation.pos_iff.1 pos), z.value_mul h₁ (z.smul_mem _
      (Different.regular_le (fun i => (disc i).1) (mem_regular_of_mem_integers hg))), z.value_smul,
      map_mul, map_mul]
    exact mul_le_of_le_one_left (by positivity) h₂
  have ne : z g ≠ 0 := fun e => ht (by simpa [e] using le _ (.inl rfl))
  obtain ⟨i, hi⟩ := h z disc ne
  exact (mul_lt_of_lt_one_left (v.pos ne) hπ).not_ge (hi.trans (le _ (.inr ⟨i, rfl⟩)))

end CoronaBrianconSkoda

variable [Algebra.EssFiniteType Qbar W] (C : Coordinates W d) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  [Algebra W Ω] [IsScalarTower Qbar W Ω] [IsAlgClosure W Ω]

theorem corona (hv : IsAbove v ℓ) {ι : Type} [Fintype ι] {f : ι → W} (hf : ∀ i, f i ∈ integers v C.x) {g : W}
    (hg : g ∈ integers v C.x) (h : ∀ z : Point W, InPolydisc v C.x 1 z → z g ≠ 0 → ∃ i, v (z g) ≤ v (z (f i)))
    {t : Qbar} (ht : t ≠ 0) : ∃ (b : ι → Ω) (r : Ω), (∀ i, b i ∈ integers v (algebraMap W Ω ∘ C.x)) ∧
      r ∈ integers v (algebraMap W Ω ∘ C.x) ∧
      algebraMap W Ω ((ℓ * g) ^ (Fintype.card ι + 1)) = ∑ i, f i • b i + t • r := by
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  set B := integers v (algebraMap W Ω ∘ C.x)
  have const : ∀ c, v c ≤ 1 → algebraMap Qbar Ω c ∈ B := fun c hc =>
    CoronaBrianconSkoda.mem_integers_iff_valuation.2 fun V hV _ => hV c hc
  have up : ∀ b ∈ integers v C.x, algebraMap W Ω b ∈ B := fun b hb => CoronaBrianconSkoda.mem_integers_iff_valuation.2
    fun V hV hx => CoronaBrianconSkoda.mem_integers_iff_valuation.1 hb (V.comap (algebraMap W Ω))
      (by simpa [← IsScalarTower.algebraMap_apply] using hV) hx
  obtain ⟨_, hB⟩ : ∃ _ : Algebra hv.ring B, ∀ c, (algebraMap hv.ring B c).1 = algebraMap Qbar Ω c :=
    ⟨((algebraMap Qbar Ω).restrict hv.ring B const).toAlgebra, fun _ => rfl⟩
  obtain ⟨π, hπ⟩ := HasAllRoots.exists_root (ℓ : hv.ring) 2 two_pos
  have hπ' : π.1 ^ 2 = ℓ := congrArg Subtype.val hπ
  have hπ₀ : π.1 ≠ 0 := ne_zero_pow two_ne_zero (hπ' ▸ Nat.cast_ne_zero.2 hv.prime.ne_zero)
  have hπ₁ : v π < 1 := (pow_lt_one_iff_of_nonneg (v.nonneg _) two_ne_zero).1 (by
    rw [← map_pow, hπ', hv.apply_eq]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hv.prime.one_lt))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (v.pos ht) hπ₁
  let f' : ι → B := fun i => ⟨_, up _ (hf i)⟩
  let I := Ideal.span (insert (algebraMap hv.ring B (π ^ n)) (Set.range f'))
  obtain ⟨E, hE, hEb, hEI⟩ := CoronaBrianconSkoda.exists_equation_of_valuation (I ^ (Fintype.card ι + 1))
    ((algebraMap hv.ring B π * ⟨_, up _ hg⟩) ^ (Fintype.card ι + 1)) fun V hV => by
      obtain ⟨a, ha, b, hb, e⟩ := CoronaBrianconSkoda.valuation_le C hv hg h (pow_ne_zero n hπ₀) hπ₁
        (V := V.comap (algebraMap W Ω))
        (fun c hc => hV ⟨_, up _ (CoronaBrianconSkoda.mem_integers_iff_valuation.2 fun _ h _ => h c hc)⟩)
        fun i => hV ⟨_, up _ (CoronaBrianconSkoda.mem_integers_iff_valuation.2 fun _ _ h => h i)⟩
      obtain ⟨a', ha', e'⟩ : ∃ a' ∈ I, a'.1 = algebraMap W Ω a := by
        rcases ha with rfl | ⟨i, rfl⟩
        exacts [⟨_, Ideal.subset_span (.inl rfl), (hB _).trans (IsScalarTower.algebraMap_apply _ _ _ _)⟩,
          ⟨_, Ideal.subset_span (.inr ⟨i, rfl⟩), rfl⟩]
      refine ⟨_, Ideal.pow_mem_pow ha' _, ?_⟩
      simp only [Subring.coe_pow, map_pow]
      refine pow_le_pow_left' ((V.valuation_le_iff _ _).2 ⟨⟨_, hb⟩, ?_⟩) _
      rw [e', ← map_mul, e, Algebra.smul_def, map_mul, Subring.coe_mul, hB, ← IsScalarTower.algebraMap_apply]
  have key := briancon_skoda (t := π ^ n) (π := π ^ (Fintype.card ι + 1)) (N := Fintype.card ι + 1) hv.prime
    ⟨n, pow_dvd_pow_of_dvd (hπ ▸ dvd_pow_self _ two_ne_zero) _⟩
    ⟨n, pow_dvd_pow_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)) _⟩ f' hE hEb fun k => by
      rw [pow_mul]; exact hEI k
  rw [Nat.add_sub_cancel_left, pow_one, Ideal.mem_span_insert, Algebra.smul_def, map_pow, ← mul_pow,
    ← mul_assoc, ← map_mul, ← sq, hπ, map_natCast] at key
  obtain ⟨r, _, hy, e⟩ := key
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
  refine ⟨fun i => b i, algebraMap Qbar Ω (π ^ n / t) * r, fun i => (b i).2, mul_mem (const _ ?_) r.2, ?_⟩
  · rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le (v.nonneg _)
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ht, add_comm (Finset.sum _ _)]
  simpa [hB, f', Algebra.smul_def, mul_comm] using congrArg Subtype.val e

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
