import Mathlib
noncomputable section
open Filter Topology Finset
namespace ArtinSoluble.X.A12.Deep

theorem extend_char {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (χ : A →* ℂˣ) (h : f.ker ≤ χ.ker) : ∃ ψ : B →* ℂˣ, ∀ a, ψ (f a) = χ a := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {m} m0 a => by
    obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.1 (Nat.pos_of_ne_zero m0)
    exact ⟨.ofMul (.mk0 b (ne_zero_pow m0 (e ▸ Units.ne_zero _))), Additive.toMul.injective (Units.ext e)⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨g, e⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom (M := Additive (A ⧸ f.ker)) (N := Additive B)
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f) (QuotientGroup.lift _ χ h).toAdditive
  exact ⟨MonoidHom.toAdditive.symm g, fun a => DFunLike.congr_fun e (.ofMul (a : A ⧸ f.ker))⟩

variable {K E : Type} [NormedField K] [NormedField E]

theorem lt_one {f : K →+* E} (c : Continuous f) {a : K} (h : ‖a‖ < 1) : ‖f a‖ < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at h ⊢
  simpa [Function.comp_def] using (c.tendsto 0).comp h

theorem descend [CompleteSpace K] [CharZero K] [IsUltrametricDist E] [Algebra K E] (ct : Continuous (algebraMap K E)) {n q : ℕ} (n0 : 0 < n)
    (dim : Module.finrank K E = n) (q1 : 1 < q) (hq : ‖(q : K)‖ < 1) {ζ : E} (hζ : ζ ^ (q ^ n - 1) = 1) (σ : E ≃ₐ[K] E) (ord : ∀ i : ℕ, (σ ^ i) ζ = ζ → n ∣ i) :
    Continuous σ ∧ ∀ (χ : Eˣ →* ℂˣ) (r : ℝ), Continuous χ → 0 < r → r < 1 → (∀ u v : Eˣ, ‖u.1 - 1‖ ≤ r → σ u = v → χ v = χ u) →
      ∃ ψ : Kˣ →* ℂˣ, Continuous ψ ∧ ∀ u : Eˣ, ‖u.1 - 1‖ ≤ r → ψ (u.map (Algebra.norm K)) = χ u := by
  let _ := NontriviallyNormedField.ofNormNeOne ⟨(q : K), Nat.cast_ne_zero.2 (by omega), hq.ne⟩
  have : FiniteDimensional K E := .of_finrank_pos (dim ▸ n0)
  have := continuousSMul_of_algebraMap K E ct
  have C (τ : E ≃ₐ[K] E) : Continuous τ := τ.toLinearMap.continuous_of_finiteDimensional
  have I (τ : E ≃ₐ[K] E) {a : E} (h : ‖a‖ ≤ 1) : ‖τ a‖ ≤ 1 := not_lt.1 fun l => by
    have := lt_one (f := (τ.symm : E →+* E)) (C τ.symm) (a := (τ a)⁻¹) (by simpa using inv_lt_one_of_one_lt₀ l)
    norm_num [show a = 0 by simpa [inv_lt_one_iff₀, h.not_gt] using this] at l
  have o1 := Nat.le_of_dvd (orderOf_pos σ) (ord _ (by rw [pow_orderOf_eq_one]; rfl))
  have card := (AlgEquiv.card_le.trans dim.le).antisymm (o1.trans orderOf_le_card_univ)
  have := IsGalois.of_card_aut_eq_finrank K E (by simp [card, dim])
  have σn : σ ^ n = 1 := card ▸ pow_card_eq_one
  have bij : Function.Bijective fun i : Fin n => σ ^ i.1 := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (i.2.trans_le o1) (j.2.trans_le o1) e), by simp [card]⟩
  obtain ⟨c, c1, tr⟩ : ∃ c : E, ‖c‖ ≤ 1 ∧ ∑ i ∈ range n, (σ ^ i) c = 1 := by
    have N1 : ‖((q ^ n - 1 : ℕ) : E)‖ = 1 := by
      have l : ‖(q : E) ^ n‖ < ‖(-1 : E)‖ := by simpa using pow_lt_one₀ (norm_nonneg _) (lt_one ct hq) n0.ne'
      rw [Nat.cast_pred (by positivity), Nat.cast_pow, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]; simp
    generalize q ^ n - 1 = N at hζ N1
    have N0 : N ≠ 0 := by rintro rfl; simp at N1
    have z1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, by omega, hζ⟩).norm_eq_one
    have z0 : ζ ≠ 0 := by rintro rfl; simp at z1
    obtain ⟨j, -, l⟩ := IsUltrametricDist.exists_norm_finset_sum_le (range N) fun j => ∑ i ∈ range n, ((σ ^ i) ζ / ζ) ^ j
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 n0) fun i m i0 => by
      rw [geom_sum_eq fun e => i0 (Nat.eq_zero_of_dvd_of_lt (ord i (eq_of_div_eq_one e)) (mem_range.1 m)), div_pow, ← map_pow, hζ, map_one]; simp] at l
    have T (a : E) : ∑ i ∈ range n, (σ ^ i) a = algebraMap K E (Algebra.trace K E a) := by rw [trace_eq_sum_automorphisms, ← bij.sum_comp, sum_range]
    simp only [div_pow, ← map_pow, ← sum_div, T] at l
    replace l : 1 ≤ ‖algebraMap K E (Algebra.trace K E (ζ ^ j))‖ := by simpa [z0, N1, z1] using l
    refine ⟨(Algebra.trace K E (ζ ^ j))⁻¹ • ζ ^ j, by simpa [Algebra.smul_def, z1] using inv_le_one_of_one_le₀ l, ?_⟩
    rw [T, map_smul, smul_eq_mul, inv_mul_cancel₀ fun z => by norm_num [z] at l, map_one]
  refine ⟨C σ, fun χ r cχ r0 r1 inv => ?_⟩
  have one {a : E} (h : ‖a - 1‖ ≤ r) : ‖a‖ = 1 := by
    simpa [h.trans r1.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by simpa using (h.trans_lt r1).ne)
  have mul (a b : E) (h : ‖a - 1‖ ≤ r) (k : ‖b - 1‖ ≤ r) : ‖a * b - 1‖ ≤ r := by
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [one h, h, k])
  let U : Subgroup Eˣ := {
    carrier := {u | ‖u.1 - 1‖ ≤ r}
    one_mem' := by simp [r0.le]
    mul_mem' := mul _ _
    inv_mem' := fun {u} (h : ‖u.1 - 1‖ ≤ r) => show ‖u⁻¹.1 - 1‖ ≤ r by rw [← one_mul ‖_‖, ← one h, ← norm_mul]; simpa [mul_sub, norm_sub_rev] using h }
  obtain ⟨ψ, H⟩ := extend_char ((Units.map (Algebra.norm K)).comp U.subtype) (χ.comp U.subtype) fun ⟨u, (m : ‖u.1 - 1‖ ≤ r)⟩ k => by
    have P : ∏ i ∈ range n, (σ ^ i) u = 1 := by
      rw [prod_range, bij.prod_comp (· u), ← Algebra.norm_eq_prod_automorphisms, show Algebra.norm K u.1 = 1 from congrArg Units.val k, map_one]
    have near (τ : E ≃ₐ[K] E) : ‖τ u - 1‖ ≤ r := by
      obtain ⟨ρ, M⟩ := Finite.exists_max fun ρ : E ≃ₐ[K] E => ‖ρ (u - 1)‖
      by_cases z : u.1 - 1 = 0
      · simp [sub_eq_zero.1 z, r0.le]
      exact ((div_le_one (norm_pos_iff.2 z)).1 (by
        simpa using I ρ.symm (a := (ρ * τ) (u - 1) / ρ (u - 1)) (by rw [norm_div]; exact div_le_one_of_le₀ (M _) (norm_nonneg _)))).trans m
    obtain ⟨v, v1, v2⟩ : ∃ v : E, ‖v - 1‖ ≤ r ∧ u * σ v = v := by
      let t (i : ℕ) := (∏ j ∈ range i, (σ ^ j) u) * (σ ^ i) c
      refine ⟨∑ i ∈ range n, t i, ?_, ?_⟩
      · rw [← tr, ← sum_sub_distrib]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0.le fun i _ => ?_
        grw [← sub_one_mul, norm_mul, I _ c1, mul_one]
        exact prod_induction _ (‖· - 1‖ ≤ r) mul (by simp [r0.le]) fun _ _ => near _
      · have (i : ℕ) : u * σ (t i) = t (i + 1) := by
          simp only [t, map_mul, map_prod, prod_range_succ', pow_succ', AlgEquiv.mul_apply, pow_zero, AlgEquiv.one_apply]; ring
        simp only [map_sum, mul_sum, this]
        rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub]; simp only [t, P, σn]; simp
    have v0 : v ≠ 0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one (one v1))
    have := congrArg χ (Units.ext v2 : u * .mk0 (σ v) (by simpa) = .mk0 v v0)
    rwa [map_mul, inv (.mk0 v v0) (.mk0 (σ v) _) v1 rfl, mul_eq_right] at this
  refine ⟨ψ, continuous_of_tendsto_nhds_one ψ ?_, fun u m => H ⟨u, m⟩⟩
  have : Filter.map (· ^ n) (𝓝 (1 : Kˣ)) = 𝓝 1 := Filter.map_injective Units.val_injective (by
    have := (hasStrictDerivAt_pow n (1 : K)).map_nhds_eq (by simp [n0.ne'])
    rw [one_pow, ← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq] at this
    exact this)
  rw [← this, tendsto_map'_iff]
  refine ((cχ.comp (Units.continuous_map (f := (algebraMap K E).toMonoidHom) ct)).tendsto' 1 1 (by simp)).congr' ?_
  filter_upwards [(Continuous.tendsto' (f := fun t : Kˣ => ‖algebraMap K E t - 1‖) (by fun_prop) 1 0 (by simp)).eventually_le_const r0] with t m
  exact (H ⟨t.map (algebraMap K E).toMonoidHom, m⟩).symm.trans (congrArg ψ (Units.ext (by simp [Algebra.norm_algebraMap, dim])))

theorem exists_aut {L : Type} [Field L] [Algebra K E] [Algebra K L] (d : 0 < Module.finrank K E) (j : E →ₐ[K] L) {ζ : L} (h : IntermediateField.adjoin K {ζ} = j.fieldRange)
    (g : L ≃ₐ[K] L) {k : ℕ} (e : g ζ = ζ ^ k) : ∃ σ : E ≃ₐ[K] E, ∀ a, j (σ a) = g (j a) := by
  have : FiniteDimensional K E := .of_finrank_pos d
  have l : j.fieldRange ≤ j.fieldRange.comap g.toAlgHom := by
    rw [← h, IntermediateField.adjoin_simple_le_iff]
    exact (e ▸ pow_mem (IntermediateField.mem_adjoin_simple_self K ζ) k : g ζ ∈ IntermediateField.adjoin K {ζ})
  choose s hs using fun a => (l ⟨a, rfl⟩ : ∃ b, j b = g (j a))
  have i : Function.Injective j := j.injective
  replace hs : ∀ a, j (s a) = g (j a) := hs
  exact ⟨.ofBijective (.ofLinearMap ⟨⟨s, fun _ _ => i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩ (i (by simp [hs])) fun _ _ => i (by simp [hs])) (AlgHom.bijective _), hs⟩

end ArtinSoluble.X.A12.Deep
