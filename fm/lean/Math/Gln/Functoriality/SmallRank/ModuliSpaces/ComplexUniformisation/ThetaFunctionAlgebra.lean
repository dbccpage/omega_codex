import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
section
open MvPolynomial Complex
open scoped Real
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}

theorem herm_add_l (u v w) : herm E (u + v) w = herm E u w + herm E v w := by
  simp [herm]; ring
theorem herm_add_r (u v w) : herm E u (v + w) = herm E u v + herm E u w := by
  simp [herm]; ring
theorem herm_neg_l (v w) : herm E (-v) w = -herm E v w := by simp [herm]; ring
theorem herm_neg_r (v w) : herm E v (-w) = -herm E v w := by simp [herm]; ring
theorem herm_real_l (r : ℝ) (v w) : herm E (r • v) w = r * herm E v w := by
  rw [herm, smul_comm I r v, E.map_smul r, E.map_smul r]; simp [herm]; ring
theorem herm_real_r (r : ℝ) (v w) : herm E v (r • w) = r * herm E v w := by
  simp [herm]; ring
theorem herm_I_l (v w) : herm E (I • v) w = I * herm E v w := by
  rw [herm, smul_smul, I_mul_I]; simp [herm, mul_add, ← mul_assoc]; ring
theorem herm_smul_l (c : ℂ) (v w) : herm E (c • v) w = c * herm E v w := by
  have : c • v = c.re • v + c.im • I • v := by ext i; simp; rw [← mul_assoc, ← add_mul, re_add_im]
  rw [this, herm_add_l, herm_real_l, herm_real_l, herm_I_l]
  conv_rhs => rw [← re_add_im c]
  ring
theorem herm_nat_r (n : ℕ) (v w) : herm E v ((n : ℂ) • w) = n * herm E v w := by
  have : (n : ℂ) • w = (n : ℝ) • w := by ext i; simp
  rw [this, herm_real_r]; simp

theorem herm_diff (w) : Differentiable ℂ fun v => herm E v w :=
  (LinearMap.toContinuousLinearMap (⟨⟨fun v => herm E v w, fun u v => herm_add_l u v w⟩,
    fun c v => herm_smul_l c v w⟩ : (Fin g → ℂ) →ₗ[ℂ] ℂ)).differentiable

theorem neronSeveriForm_antisymm (h : NSForm Λ E) (v w) : E v w = -E w v := by
  have := h.alt (v + w)
  simp only [map_add, LinearMap.add_apply, h.alt] at this
  linarith

theorem herm_sub_swap (h : NSForm Λ E) (a b) : herm E b a - herm E a b = -(2 * I * E a b) := by
  have h1 : E (I • b) a = E (I • a) b := by
    rw [← h.J, smul_smul, I_mul_I, neronSeveriForm_antisymm h]; simp
  rw [herm, herm, h1, neronSeveriForm_antisymm h b a]; push_cast; ring

def Th (Λ : Submodule ℤ (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (m : ℕ) :
    Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {θ | IsTheta Λ E m θ}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun a ha v => by
    simp only [Pi.add_apply, hf.2 a ha, hg.2 a ha]; ring⟩
  zero_mem' := ⟨differentiable_const 0, by simp⟩
  smul_mem' := fun c _ hf => ⟨hf.1.const_smul c, fun a ha v => by
    simp only [Pi.smul_apply, hf.2 a ha, smul_eq_mul]; ring⟩

variable {m : ℕ} {θ θ' : (Fin g → ℂ) → ℂ}
theorem th_neg (h : IsTheta Λ E m θ) : IsTheta Λ E m fun v => θ (-v) :=
  ⟨h.1.comp (by fun_prop), fun a ha v => by
    simp only [neg_add, h.2 (-a) (Λ.neg_mem ha), herm_neg_l, herm_neg_r, neg_neg]⟩

theorem isTheta_mul_add_sub_left (h : IsTheta Λ E m θ) (h' : IsTheta Λ E m θ') (w) :
    IsTheta Λ E (2 * m) fun v => θ (v + w) * θ' (v - w) :=
  ⟨(h.1.comp (by fun_prop)).mul (h'.1.comp (by fun_prop)), fun a ha v => by
    simp only
    rw [add_right_comm, add_sub_right_comm, h.2 a ha, h'.2 a ha, mul_mul_mul_comm, ← exp_add,
      sub_eq_add_neg v w, herm_add_l, herm_add_l, herm_neg_l]
    congr 2; push_cast; ring⟩

theorem isTheta_mul_add_sub_right (h : IsTheta Λ E m θ) (h' : IsTheta Λ E m θ') (v) :
    IsTheta Λ E (2 * m) fun w => θ (v + w) * θ' (v - w) := by
  have := isTheta_mul_add_sub_left h (th_neg h') v
  simpa only [neg_sub, add_comm _ v] using this

noncomputable def tw (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (m n : ℕ) (b : Fin g → ℂ)
    (θ : (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) : ℂ :=
  exp (-(2 * m * π * herm E v b)) * θ ((n : ℂ) • v + (n : ℂ)⁻¹ • b)

theorem nat_smul_mem (n : ℕ) {a} (ha : a ∈ Λ) : (n : ℂ) • a ∈ Λ := by
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem ha n

theorem th_tw (hE : NSForm Λ E) (h : IsTheta Λ E m θ) {n : ℕ} (hn : 0 < n) {b} (hb : b ∈ Λ) :
    IsTheta Λ E (n * n * m) (tw E m n b θ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨((herm_diff b).const_mul _).neg.cexp.mul (h.1.comp (by fun_prop)), fun a ha v => ?_⟩
  obtain ⟨k, hk⟩ := hE.int a ha b hb
  have h1 := herm_sub_swap hE a b
  rw [tw, tw, smul_add, add_right_comm, h.2 _ (nat_smul_mem n ha), ← mul_assoc, ← mul_assoc, ← exp_add,
    ← exp_add, herm_add_l, herm_add_l, herm_nat_r, herm_nat_r, herm_nat_r, herm_smul_l, herm_smul_l,
    herm_smul_l, sub_eq_iff_eq_add.1 h1, hk]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-(2 * m * k), ?_⟩
  push_cast; field_simp; ring

theorem tw_shift (hE : NSForm Λ E) (h : IsTheta Λ E m θ) {n : ℕ} (hn : 0 < n) {a} (ha : a ∈ Λ) (b v) :
    tw E m n b θ (v + (n : ℂ)⁻¹ • a) = exp (-(4 * m * π * I * E a b / n)) *
      exp (m * π * (2 * herm E ((n : ℂ) • v) a + herm E a a)) * tw E m n b θ v := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := herm_sub_swap hE a b
  rw [tw, tw, smul_add, smul_smul, mul_inv_cancel₀ hn', one_smul, add_right_comm, h.2 _ ha,
    ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add, herm_add_l, herm_add_l, herm_smul_l,
    herm_smul_l, herm_smul_l, sub_eq_iff_eq_add.1 h1]
  congr 2
  field_simp; ring

theorem bi_decomp {V W : Type} (T : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ T]
    (T' : Submodule ℂ (W → ℂ)) (G : V → W → ℂ) (h : ∀ w, (fun v => G v w) ∈ T) (h' : ∀ v, G v ∈ T') :
    ∃ (n : ℕ) (a : Fin n → V → ℂ) (b : Fin n → W → ℂ), (∀ i, a i ∈ T) ∧ (∀ i, b i ∈ T') ∧
      ∀ v w, G v w = ∑ i, a i v * b i w := by
  let bs := Module.finBasis ℂ T
  let ev : V → Module.Dual ℂ T := fun v => (LinearMap.proj v).comp T.subtype
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! hc
    exact hz (Subtype.ext (funext fun v => hc _ ⟨v, rfl⟩))
  have key : ∀ l : Module.Dual ℂ T, (fun w => l ⟨_, h w⟩) ∈ T' := fun l => by
    have : l ∈ Submodule.span ℂ (Set.range ev) := hs ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h' v
    | zero => exact T'.zero_mem
    | add x y _ _ hx hy => exact T'.add_mem hx hy
    | smul c x _ hx => exact T'.smul_mem c hx
  refine ⟨_, fun i => bs i, fun i w => bs.coord i ⟨_, h w⟩, fun i => (bs i).2, fun i => key _, fun v w => ?_⟩
  have := congrArg (ev v) (bs.sum_repr ⟨_, h w⟩)
  rw [map_sum] at this
  refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [ev, mul_comm]

theorem th_fd {M : ℕ} {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (h : ThetaEmb Λ E m M θ) (j : ℕ) :
    FiniteDimensional ℂ (Th Λ E (j * m)) := by
  let L : MvPolynomial (Fin (M + 1)) ℂ →ₗ[ℂ] ((Fin g → ℂ) → ℂ) :=
    LinearMap.pi fun v => (aeval fun i => θ i v).toLinearMap
  refine Submodule.finiteDimensional_of_le (S₂ := (restrictTotalDegree _ ℂ j).map L) fun f hf => ?_
  obtain ⟨P, hP, e⟩ := h.gen j f hf
  exact ⟨P, (mem_restrictTotalDegree ..).2 hP.totalDegree_le, funext fun v => (e v).symm⟩
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ}

lemma card_bound (Γ : Subgroup (GL (Fin N) ℂ))
    (hfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ ∀ i j, ‖γ.val i j‖ ≤ R}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ s : Finset (GL (Fin N) ℂ),
      (∀ γ ∈ s, γ ∈ Γ ∧ ns γ.val ≤ R ∧ ns (γ⁻¹).val ≤ R) → (s.card : ℝ) ≤ C * R ^ D := by
  obtain ⟨ε, hε, hsep⟩ := exists_sep Γ hfin
  set C₁ : ℝ := 8 * (N ^ 2 + 1) / ε + 5
  refine ⟨C₁ ^ (2 * (N * N)), by positivity, 4 * (N * N), fun R hR s hs => ?_⟩
  set s₀ : ℝ := ε / (4 * (N ^ 2 + 1) * R)
  have hR0 : 0 < R := by linarith
  have hs₀ : 0 < s₀ := by positivity
  set M : ℕ := ⌈R / s₀⌉₊ + 1
  let f : GL (Fin N) ℂ → (Fin N → Fin N → ℤ × ℤ) := fun γ i j =>
    (⌊(γ.val i j).re / s₀⌋, ⌊(γ.val i j).im / s₀⌋)
  set I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  set T := Fintype.piFinset (fun _ : Fin N => Fintype.piFinset (fun _ : Fin N => I ×ˢ I))
  have hmaps : ∀ γ ∈ s, f γ ∈ T := by
    intro γ hγ
    simp only [T, Fintype.mem_piFinset, Finset.mem_product]
    intro i j
    have hb := (norm_entry_le_matrixNorm γ.val i j).trans (hs γ hγ).2.1
    exact ⟨floor_bound hs₀ ((Complex.abs_re_le_norm _).trans hb),
      floor_bound hs₀ ((Complex.abs_im_le_norm _).trans hb)⟩
  have hinj : Set.InjOn f s := by
    intro γ hγ γ' hγ' hf
    by_contra hne
    have hd : γ'⁻¹ * γ ≠ 1 := by intro h; apply hne; rw [inv_mul_eq_one] at h; exact h.symm
    have hmem : γ'⁻¹ * γ ∈ Γ := Γ.mul_mem (Γ.inv_mem (hs γ' hγ').1) (hs γ hγ).1
    have h1 := hsep _ hmem hd
    have h2 : (γ'⁻¹ * γ).val - 1 = (γ'⁻¹).val * (γ.val - γ'.val) := by
      rw [Units.val_mul, mul_sub]; simp
    have h3 : ∀ i j, ‖(γ.val - γ'.val) i j‖ ≤ 2 * s₀ := by
      intro i j
      have e := congrFun (congrFun hf i) j
      simp only [f, Prod.mk.injEq] at e
      have ere := Int.abs_sub_lt_one_of_floor_eq_floor e.1
      have eim := Int.abs_sub_lt_one_of_floor_eq_floor e.2
      rw [← sub_div, abs_div, abs_of_pos hs₀, div_lt_one hs₀] at ere eim
      rw [Matrix.sub_apply]
      calc ‖γ.val i j - γ'.val i j‖ ≤ |(γ.val i j - γ'.val i j).re| + |(γ.val i j - γ'.val i j).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 * s₀ := by simp only [Complex.sub_re, Complex.sub_im]; linarith
    have h4 : ns (γ.val - γ'.val) ≤ N * N * (2 * s₀) := by
      unfold ns
      calc ∑ i, ∑ j, ‖(γ.val - γ'.val) i j‖ ≤ ∑ i : Fin N, ∑ j : Fin N, 2 * s₀ := by
            gcongr with i _ j _; exact h3 i j
        _ = _ := by simp; ring
    have h5 := matrixNorm_mul_le₂ (γ'⁻¹).val (γ.val - γ'.val)
    rw [← h2] at h5
    have h6 : ns (γ'⁻¹).val ≤ R := (hs γ' hγ').2.2
    have h7 : ε ≤ R * (N * N * (2 * s₀)) :=
      h1.trans (h5.trans (mul_le_mul h6 h4 (zero_le_ns _) hR0.le))
    have h8 : R * (N * N * (2 * s₀)) = ε * (N ^ 2 / (2 * (N ^ 2 + 1))) := by
      simp only [s₀]; field_simp; ring
    rw [h8] at h7
    have : (N:ℝ) ^ 2 / (2 * (N ^ 2 + 1)) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    nlinarith
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  have hIc : I.card = 2 * M + 1 := by simp only [I, Int.card_Icc]; omega
  have hT : T.card = ((2 * M + 1) ^ 2) ^ (N * N) := by
    simp only [T, Fintype.card_piFinset, Finset.card_product, hIc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hM : (M : ℝ) ≤ 4 * (N ^ 2 + 1) / ε * R ^ 2 + 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg hR0.le hs₀.le) 
    have e : R / s₀ = 4 * (N ^ 2 + 1) / ε * R ^ 2 := by simp only [s₀]; field_simp
    simp only [M]; push_cast; rw [e] at this ⊢; linarith
  have hM2 : ((2 * M + 1 : ℕ) : ℝ) ≤ C₁ * R ^ 2 := by
    push_cast
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have : 0 ≤ 4 * (N ^ 2 + 1) / ε := by positivity
    have h8 : 8 * ((N:ℝ) ^ 2 + 1) / ε = 2 * (4 * (N ^ 2 + 1) / ε) := by ring
    simp only [C₁]; rw [h8]; nlinarith
  calc (s.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = ((((2 * M + 1 : ℕ) : ℝ)) ^ 2) ^ (N * N) := by rw [hT]; push_cast; ring
    _ ≤ ((C₁ * R ^ 2) ^ 2) ^ (N * N) := by gcongr
    _ = C₁ ^ (2 * (N * N)) * R ^ (4 * (N * N)) := by ring

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ}

noncomputable def sz (γ : GL (Fin N) ℂ) : ℝ := 1 + ns γ.val + ns (γ⁻¹).val

lemma one_le_sz (γ : GL (Fin N) ℂ) : 1 ≤ sz γ := by
  unfold sz; linarith [zero_le_ns γ.val, zero_le_ns (γ⁻¹).val]

lemma summable_sz (Γ : Subgroup (GL (Fin N) ℂ))
    (hfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ ∀ i j, ‖γ.val i j‖ ≤ R}.Finite) :
    ∃ D : ℕ, ∀ k : ℕ, D + 2 ≤ k → Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k) := by
  obtain ⟨C, hC, D, hcount⟩ := card_bound Γ hfin
  refine ⟨D, fun k hk => ?_⟩
  have hs2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine summable_of_sum_le (c := C * ∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1) ^ 2)
    (fun γ => by have := one_le_sz (γ : GL (Fin N) ℂ); positivity) fun t => ?_
  set g : Γ → ℕ := fun γ => ⌊sz (γ : GL (Fin N) ℂ) - 1⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := t.image g)
    (fun x hx => Finset.mem_image_of_mem g hx)]
  calc ∑ n ∈ t.image g, ∑ γ ∈ t with g γ = n, (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k
        ≤ ∑ n ∈ t.image g, C * (1 / ((n:ℝ) + 1) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        set F := t.filter (fun γ => g γ = n)
        have hw : ∀ γ ∈ F, (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k ≤ ((n:ℝ) + 1)⁻¹ ^ k := by
          intro γ hγ
          have hg : g γ = n := (Finset.mem_filter.mp hγ).2
          have h1 := one_le_sz (γ : GL (Fin N) ℂ)
          have h2 : (n : ℝ) ≤ sz (γ : GL (Fin N) ℂ) - 1 := by
            rw [← hg]; exact Nat.floor_le (by linarith)
          gcongr; linarith
        have hF : (F.card : ℝ) ≤ C * ((n:ℝ) + 1) ^ D := by
          rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Γ))]
          refine hcount _ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) _ fun γ hγ => ?_
          obtain ⟨γ', hγ', rfl⟩ := Finset.mem_map.mp hγ
          have hg : g γ' = n := (Finset.mem_filter.mp hγ').2
          have h2 : sz (γ' : GL (Fin N) ℂ) - 1 < n + 1 := by
            rw [← hg]; exact Nat.lt_floor_add_one _
          have h3 := zero_le_ns (γ' : GL (Fin N) ℂ).val
          have h4 := zero_le_ns ((γ' : GL (Fin N) ℂ)⁻¹).val
          simp only [sz] at h2
          exact ⟨γ'.2, by show ns (γ' : GL (Fin N) ℂ).val ≤ _; linarith,
            by show ns ((γ' : GL (Fin N) ℂ)⁻¹).val ≤ _; linarith⟩
        have hle : ((n:ℝ) + 1)⁻¹ ^ k ≤ ((n:ℝ) + 1)⁻¹ ^ (D + 2) :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by
            have := Nat.cast_nonneg (α := ℝ) n; linarith)) hk
        calc ∑ γ ∈ F, (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k ≤ ∑ γ ∈ F, ((n:ℝ) + 1)⁻¹ ^ k :=
              Finset.sum_le_sum hw
          _ = (F.card : ℝ) * ((n:ℝ) + 1)⁻¹ ^ k := by simp
          _ ≤ (C * ((n:ℝ) + 1) ^ D) * ((n:ℝ) + 1)⁻¹ ^ (D + 2) := by gcongr
          _ = C * (1 / ((n:ℝ) + 1) ^ 2) := by
              have : (n:ℝ) + 1 ≠ 0 := by positivity
              rw [inv_pow, pow_add]; field_simp
    _ = C * ∑ n ∈ t.image g, 1 / ((n:ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact hs2.sum_le_tsum _ (fun _ _ => by positivity)

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

lemma ns_le_of_column_bound (M : Matrix (Fin N) (Fin N) ℂ) (B : ℝ) (h : ∀ j, ‖M *ᵥ Pi.single j 1‖ ≤ B) :
    ns M ≤ N * N * B := by
  unfold ns
  calc ∑ i, ∑ j, ‖M i j‖ ≤ ∑ i : Fin N, ∑ j : Fin N, B := by
        gcongr with i _ j _
        have : M i j = (M *ᵥ Pi.single j 1) i := by simp [Matrix.mulVec_single_one]
        rw [this]; exact (norm_le_pi_norm _ i).trans (h j)
    _ = N * N * B := by simp; ring

lemma norm_single_le (j : Fin N) : ‖(Pi.single j (1 : ℂ) : Fin N → ℂ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma col_le (M : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) {t : ℝ} (ht : 0 < t) (j : Fin N) :
    ‖M *ᵥ Pi.single j 1‖ ≤ (‖M *ᵥ (b + (t : ℂ) • Pi.single j 1)‖ + ‖M *ᵥ b‖) / t := by
  have e : M *ᵥ Pi.single j 1 = ((t : ℂ)⁻¹) • (M *ᵥ (b + (t : ℂ) • Pi.single j 1) - M *ᵥ b) := by
    rw [mulVec_add, mulVec_smul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, inv_mul_eq_div]
  gcongr; exact norm_sub_le _ _

lemma mem_neg_of_U {γ : Matrix (Fin N) (Fin N) ℂ} (h : γᴴ * Q * γ = Q) {x : Fin N → ℂ}
    (hx : x ∈ Neg Q) : γ *ᵥ x ∈ Neg Q := by
  rw [mem_neg, hermitianForm_mulVec_mulVec Q γ h]; exact hx

lemma mul_inv_vec (γ : GL (Fin N) ℂ) (b : Fin N → ℂ) : γ.val *ᵥ ((γ⁻¹).val *ᵥ b) = b := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma inv_mul_vec (γ : GL (Fin N) ℂ) (b : Fin N → ℂ) : (γ⁻¹).val *ᵥ (γ.val *ᵥ b) = b := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

theorem key_bound (hL : Lor Q) (Γ : Subgroup (GL (Fin N) ℂ))
    (hU : ∀ γ ∈ Γ, γ.valᴴ * Q * γ.val = Q) {a z₀ : Fin N → ℂ} (ha : a ∈ Neg Q) (hz₀ : z₀ ∈ Neg Q) :
    ∃ B > 0, ∃ r > 0, Metric.ball z₀ r ⊆ Neg Q ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ γ ∈ Γ, sz γ ≤ B * ‖qf Q a (γ.val *ᵥ z)‖ := by
  obtain ⟨Ca, hCa, hAa⟩ := norm_le_mul_norm_form_of_neg hL ha
  obtain ⟨Cu, hCu, ru, hru, hUu⟩ := norm_le_mul_norm_sesqForm_locally_uniform hL hz₀
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.mp isOpen_neg a ha
  obtain ⟨ρ', hρ', hρ'N⟩ := Metric.isOpen_iff.mp isOpen_neg z₀ hz₀
  set K := entryNormSum₂ Q
  have hK := zero_le_qK Q
  set r := min ru (ρ' / 2)
  have hr : 0 < r := lt_min hru (by linarith)
  set ta := ρ / 2
  have hta : 0 < ta := by positivity
  have hqa : 0 < ‖qf Q a a‖ := norm_pos_iff.mpr (sesqForm_self_ne_zero_of_mem_Neg ha)
  set L := K * (Cu * K * Ca * ‖a‖) ^ 2
  set B₁ := N * N * (Cu * K * Ca * (‖a‖ + ta + ‖a‖) / ta) +
    N * N * ((Ca * K * (Cu * K * Ca * ‖a‖) * (‖z₀‖ + r + r) + Ca) / r)
  set B₂ := 1 + L / ‖qf Q a a‖
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hball : Metric.ball z₀ r ⊆ Neg Q := fun z hz =>
    hρ'N (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (by linarith))))
  refine ⟨B₁ + B₂, by positivity, r, hr, hball, fun z hz γ hγ => ?_⟩
  have hzN := hball hz
  have hzu : dist z z₀ < ru := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
  have hUγ := hU γ hγ
  set φ := ‖qf Q a (γ.val *ᵥ z)‖
  have h1 : ‖γ.val *ᵥ z‖ ≤ Ca * φ := hAa _ (mem_neg_of_U hUγ hzN)
  have h2 : ∀ b ∈ Neg Q, ‖(γ⁻¹).val *ᵥ b‖ ≤ Cu * K * Ca * ‖b‖ * φ := by
    intro b hb
    have hb' : (γ⁻¹).val *ᵥ b ∈ Neg Q := mem_neg_of_U (hU _ (Γ.inv_mem hγ)) hb
    have e : qf Q z ((γ⁻¹).val *ᵥ b) = qf Q (γ.val *ᵥ z) b := by
      rw [← hermitianForm_mulVec_mulVec Q γ.val hUγ, mul_inv_vec]
    calc ‖(γ⁻¹).val *ᵥ b‖ ≤ Cu * ‖qf Q z ((γ⁻¹).val *ᵥ b)‖ := hUu z hzu _ hb'
      _ ≤ Cu * (K * (Ca * φ) * ‖b‖) := by
          rw [e]; gcongr
          exact (norm_hermitianForm_le Q _ _).trans (by gcongr)
      _ = _ := by ring
  have h3 : ∀ b ∈ Neg Q, ‖γ.val *ᵥ b‖ ≤ Ca * K * (Cu * K * Ca * ‖a‖ * φ) * ‖b‖ := by
    intro b hb
    have e : qf Q a (γ.val *ᵥ b) = qf Q ((γ⁻¹).val *ᵥ a) b := by
      rw [← hermitianForm_mulVec_mulVec Q γ.val hUγ ((γ⁻¹).val *ᵥ a), mul_inv_vec]
    calc ‖γ.val *ᵥ b‖ ≤ Ca * ‖qf Q a (γ.val *ᵥ b)‖ := hAa _ (mem_neg_of_U hUγ hb)
      _ ≤ Ca * (K * (Cu * K * Ca * ‖a‖ * φ) * ‖b‖) := by
          rw [e]; gcongr
          exact (norm_hermitianForm_le Q _ _).trans (by gcongr; exact h2 a ha)
      _ = _ := by ring
  have hinv : ns (γ⁻¹).val ≤ N * N * (Cu * K * Ca * (‖a‖ + ta + ‖a‖) / ta) * φ := by
    have := ns_le_of_column_bound (γ⁻¹).val (Cu * K * Ca * (‖a‖ + ta + ‖a‖) / ta * φ) fun j => by
      refine (col_le _ a hta j).trans ?_
      have hm : a + (ta : ℂ) • Pi.single j 1 ∈ Neg Q := by
        refine hρN (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hta]
        calc ta * ‖(Pi.single j (1:ℂ) : Fin N → ℂ)‖ ≤ ta * 1 := by gcongr; exact norm_single_le j
          _ < ρ := by simp only [ta]; linarith
      have hn : ‖a + (ta : ℂ) • Pi.single j 1‖ ≤ ‖a‖ + ta := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hta]
        have := norm_single_le (N := N) j; nlinarith
      have e1 := h2 _ hm
      have e2 := h2 a ha
      rw [div_le_iff₀ hta]
      have hφ : 0 ≤ φ := norm_nonneg _
      have : Cu * K * Ca * ‖a + (ta : ℂ) • Pi.single j 1‖ * φ ≤ Cu * K * Ca * (‖a‖ + ta) * φ := by gcongr
      have e3 : Cu * K * Ca * (‖a‖ + ta + ‖a‖) / ta * φ * ta = Cu * K * Ca * (‖a‖ + ta + ‖a‖) * φ := by
        field_simp
      rw [e3]; nlinarith
    calc _ ≤ _ := this
      _ = _ := by ring
  have hγc : ns γ.val ≤ N * N * ((Ca * K * (Cu * K * Ca * ‖a‖) * (‖z₀‖ + r + r) + Ca) / r) * φ := by
    have hz' : ‖z - z₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have := ns_le_of_column_bound γ.val ((Ca * K * (Cu * K * Ca * ‖a‖) * (‖z₀‖ + r + r) + Ca) / r * φ) fun j => by
      refine (col_le _ z hr j).trans ?_
      have hsn : ‖(r:ℂ) • (Pi.single j (1:ℂ) : Fin N → ℂ)‖ ≤ r := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        have := norm_single_le (N := N) j; nlinarith
      have hm : z + (r : ℂ) • Pi.single j 1 ∈ Neg Q := by
        refine hρ'N (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm]
        calc ‖z + (r:ℂ) • Pi.single j 1 - z₀‖ = ‖(z - z₀) + (r:ℂ) • Pi.single j 1‖ := by
              congr 1; abel
          _ ≤ ‖z - z₀‖ + ‖(r:ℂ) • Pi.single j 1‖ := norm_add_le _ _
          _ < r + r := by linarith
          _ ≤ ρ' := by have := min_le_right ru (ρ'/2); linarith
      have hn : ‖z + (r : ℂ) • Pi.single j 1‖ ≤ ‖z₀‖ + r + r := by
        have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
          calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        linarith [norm_add_le z ((r:ℂ) • Pi.single j 1)]
      have e1 := h3 _ hm
      have hφ : 0 ≤ φ := norm_nonneg _
      have e2 : Ca * K * (Cu * K * Ca * ‖a‖ * φ) * ‖z + (r : ℂ) • Pi.single j 1‖ ≤
          Ca * K * (Cu * K * Ca * ‖a‖ * φ) * (‖z₀‖ + r + r) := by gcongr
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    calc _ ≤ _ := this
      _ = _ := by ring
  have hlow : 1 ≤ B₂ * φ := by
    have e : qf Q a a = qf Q ((γ⁻¹).val *ᵥ a) ((γ⁻¹).val *ᵥ a) :=
      (hermitianForm_mulVec_mulVec Q _ (hU _ (Γ.inv_mem hγ)) a a).symm
    have h4 : ‖qf Q a a‖ ≤ L * φ ^ 2 := by
      rw [e]; refine (norm_hermitianForm_le Q _ _).trans ?_
      have := h2 a ha
      have h0 : 0 ≤ ‖(γ⁻¹).val *ᵥ a‖ := norm_nonneg _
      calc K * ‖(γ⁻¹).val *ᵥ a‖ * ‖(γ⁻¹).val *ᵥ a‖ ≤
            K * (Cu * K * Ca * ‖a‖ * φ) * (Cu * K * Ca * ‖a‖ * φ) := by gcongr
        _ = L * φ ^ 2 := by ring
    simp only [B₂]
    have hφ0 : 0 ≤ φ := norm_nonneg _
    by_cases hφ : 1 ≤ φ
    · have : 0 ≤ L / ‖qf Q a a‖ * φ := by positivity
      nlinarith
    · push Not at hφ
      have hL0 : 0 ≤ L := by positivity
      have : L * φ ^ 2 ≤ L * φ := by nlinarith
      have h5 : ‖qf Q a a‖ ≤ L * φ := h4.trans this
      have : 1 ≤ L / ‖qf Q a a‖ * φ := by rw [div_mul_eq_mul_div, le_div_iff₀ hqa]; linarith
      nlinarith
  calc sz γ = 1 + ns γ.val + ns (γ⁻¹).val := rfl
    _ ≤ B₂ * φ + N * N * ((Ca * K * (Cu * K * Ca * ‖a‖) * (‖z₀‖ + r + r) + Ca) / r) * φ +
        N * N * (Cu * K * Ca * (‖a‖ + ta + ‖a‖) / ta) * φ := by linarith
    _ = (B₁ + B₂) * φ := by simp only [B₁]; ring

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

noncomputable def lin (c : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ j, c j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j

lemma lin_apply (c z : Fin N → ℂ) : lin c z = c ⬝ᵥ z := by
  simp [lin, dotProduct]

lemma norm_mulVec_le (M : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) : ‖M *ᵥ z‖ ≤ ns M * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by have := zero_le_ns M; positivity)).mpr fun i => ?_
  simp only [mulVec, dotProduct]
  calc ‖∑ j, M i j * z j‖ ≤ ∑ j, ‖M i j‖ * ‖z‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => by rw [norm_mul]; gcongr; exact norm_le_pi_norm z j)
    _ = (∑ j, ‖M i j‖) * ‖z‖ := by rw [Finset.sum_mul]
    _ ≤ ns M * ‖z‖ := by
        gcongr
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)

noncomputable def translatedLinearForm (Q : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℂ) (γ : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → ℂ) →L[ℂ] ℂ := lin (star a ᵥ* (Q * γ))

lemma ellg_apply_eq_qf (a : Fin N → ℂ) (γ : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) :
    translatedLinearForm Q a γ z = qf Q a (γ *ᵥ z) := by
  rw [translatedLinearForm, lin_apply, ← dotProduct_mulVec, qf, mulVec_mulVec]

lemma norm_ellg_le (a : Fin N → ℂ) (γ : Matrix (Fin N) (Fin N) ℂ) :
    ‖translatedLinearForm Q a γ‖ ≤ entryNormSum₂ Q * ‖a‖ * ns γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := zero_le_qK Q; have := zero_le_ns γ; positivity)
    fun z => ?_
  rw [ellg_apply_eq_qf]
  calc ‖qf Q a (γ *ᵥ z)‖ ≤ entryNormSum₂ Q * ‖a‖ * ‖γ *ᵥ z‖ := norm_hermitianForm_le Q _ _
    _ ≤ entryNormSum₂ Q * ‖a‖ * (ns γ * ‖z‖) := by have := zero_le_qK Q; gcongr; exact norm_mulVec_le γ z
    _ = _ := by ring

lemma hasDerivAt_inv_pow (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun y : ℂ => y⁻¹ ^ k) (k * w⁻¹ ^ (k - 1) * (-(w ^ 2)⁻¹)) w :=
  (hasDerivAt_inv hw).pow k

lemma norm_deriv_inv_pow_eq (k : ℕ) (hk : 1 ≤ k) (w : ℂ) :
    ‖(k : ℂ) * w⁻¹ ^ (k - 1) * (-(w ^ 2)⁻¹)‖ = k * ‖w‖⁻¹ ^ (k + 1) := by
  rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
  have : k + 1 = (k - 1) + 2 := by omega
  rw [this, pow_add, inv_pow]; ring

lemma hasFDerivAt_term (k : ℕ) (a : Fin N → ℂ) (γ : Matrix (Fin N) (Fin N) ℂ) {z : Fin N → ℂ}
    (hz : qf Q a (γ *ᵥ z) ≠ 0) :
    HasFDerivAt (fun y => (qf Q a (γ *ᵥ y))⁻¹ ^ k)
      (((k : ℂ) * (qf Q a (γ *ᵥ z))⁻¹ ^ (k - 1) * (-((qf Q a (γ *ᵥ z)) ^ 2)⁻¹)) • translatedLinearForm Q a γ) z := by
  have hz' : translatedLinearForm Q a γ z ≠ 0 := by rwa [ellg_apply_eq_qf]
  have h1 := (hasDerivAt_inv_pow k hz').comp_hasFDerivAt z (translatedLinearForm Q a γ).hasFDerivAt
  have e : (fun y => (qf Q a (γ *ᵥ y))⁻¹ ^ k) = (fun y : ℂ => y⁻¹ ^ k) ∘ translatedLinearForm Q a γ := by
    funext y; simp [ellg_apply_eq_qf]
  rw [ellg_apply_eq_qf] at h1; rwa [e]

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

noncomputable def poincareSeries₂ (Q : Matrix (Fin N) (Fin N) ℂ) (Γ : Subgroup (GL (Fin N) ℂ)) (k : ℕ)
    (a z : Fin N → ℂ) : ℂ :=
  ∑' γ : Γ, (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ k

structure Hyp (Q : Matrix (Fin N) (Fin N) ℂ) (Γ : Subgroup (GL (Fin N) ℂ)) : Prop where
  L : Lor Q
  U : ∀ γ ∈ Γ, γ.valᴴ * Q * γ.val = Q
  fin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ ∀ i j, ‖γ.val i j‖ ≤ R}.Finite

theorem local_bounds {Γ : Subgroup (GL (Fin N) ℂ)} (h : Hyp Q Γ) {k : ℕ}
    (hD : Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k)) (hk : 1 ≤ k)
    {a z₀ : Fin N → ℂ} (ha : a ∈ Neg Q) (hz₀ : z₀ ∈ Neg Q) :
    ∃ r > 0, Metric.ball z₀ r ⊆ Neg Q ∧ ∃ u : Γ → ℝ, Summable u ∧
      ∀ γ : Γ, ∀ z ∈ Metric.ball z₀ r, qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z) ≠ 0 ∧
        ‖(qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ k‖ ≤ u γ ∧
        ‖((k : ℂ) * (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ (k - 1) *
          (-((qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z)) ^ 2)⁻¹)) • translatedLinearForm Q a (γ : GL (Fin N) ℂ).val‖ ≤ u γ := by
  obtain ⟨B, hB, r, hr, hball, hkey⟩ := key_bound h.L Γ h.U ha hz₀
  set K := entryNormSum₂ Q
  have hK := zero_le_qK Q
  refine ⟨r, hr, hball, fun γ => (1 + k * K * ‖a‖ * B) * B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k,
    hD.mul_left _, fun γ z hz => ?_⟩
  have h1 := hkey z hz _ γ.2
  have hs := one_le_sz (γ : GL (Fin N) ℂ)
  set φ := ‖qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z)‖
  have hφ : 0 < φ := by
    by_contra h0; push Not at h0; nlinarith
  have hne : qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z) ≠ 0 := norm_pos_iff.mp hφ
  have hinv : φ⁻¹ ≤ B * (sz (γ : GL (Fin N) ℂ))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hφ]
    calc (1:ℝ) = sz (γ : GL (Fin N) ℂ) * (sz (γ : GL (Fin N) ℂ))⁻¹ := by field_simp
      _ ≤ (B * φ) * (sz (γ : GL (Fin N) ℂ))⁻¹ := by gcongr
      _ = _ := by ring
  have hpow : φ⁻¹ ^ k ≤ B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k := by
    rw [← mul_pow]; gcongr
  have hu0 : 0 ≤ B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k := by positivity
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_pow, norm_inv]
    calc φ⁻¹ ^ k ≤ B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k := hpow
      _ ≤ (1 + k * K * ‖a‖ * B) * (B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k) := by
        have : 0 ≤ (k:ℝ) * K * ‖a‖ * B := by positivity
        nlinarith
      _ = _ := by ring
  · rw [norm_smul, norm_deriv_inv_pow_eq k hk]
    have hl := norm_ellg_le (Q := Q) a (γ : GL (Fin N) ℂ).val
    have hns : ns (γ : GL (Fin N) ℂ).val ≤ B * φ := by
      have := zero_le_ns ((γ : GL (Fin N) ℂ)⁻¹).val
      have : ns (γ : GL (Fin N) ℂ).val ≤ sz (γ : GL (Fin N) ℂ) := by unfold sz; linarith
      linarith
    have e : (k:ℝ) * φ⁻¹ ^ (k + 1) * (K * ‖a‖ * (B * φ)) = k * K * ‖a‖ * B * φ⁻¹ ^ k := by
      rw [pow_succ]; field_simp
    calc (k:ℝ) * φ⁻¹ ^ (k + 1) * ‖translatedLinearForm Q a (γ : GL (Fin N) ℂ).val‖
        ≤ k * φ⁻¹ ^ (k + 1) * (K * ‖a‖ * (B * φ)) := by
          gcongr; exact hl.trans (by gcongr)
      _ = k * K * ‖a‖ * B * φ⁻¹ ^ k := e
      _ ≤ k * K * ‖a‖ * B * (B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k) := by gcongr
      _ ≤ (1 + k * K * ‖a‖ * B) * (B ^ k * (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k) := by nlinarith
      _ = _ := by ring

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

theorem summable_norm_pser_terms {Γ : Subgroup (GL (Fin N) ℂ)} (h : Hyp Q Γ) {k : ℕ}
    (hD : Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k)) (hk : 1 ≤ k)
    {a z : Fin N → ℂ} (ha : a ∈ Neg Q) (hz : z ∈ Neg Q) :
    Summable (fun γ : Γ => ‖(qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ k‖) := by
  obtain ⟨r, hr, -, u, hu, hb⟩ := local_bounds h hD hk ha hz
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun γ => (hb γ z (Metric.mem_ball_self hr)).2.1) hu

theorem differentiableOn_pser {Γ : Subgroup (GL (Fin N) ℂ)} (h : Hyp Q Γ) {k : ℕ}
    (hD : Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k)) (hk : 1 ≤ k)
    {a : Fin N → ℂ} (ha : a ∈ Neg Q) : DifferentiableOn ℂ (poincareSeries₂ Q Γ k a) (Neg Q) := by
  intro z₀ hz₀
  obtain ⟨r, hr, -, u, hu, hb⟩ := local_bounds h hD hk ha hz₀
  have hz0 : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have := hasFDerivAt_tsum_of_isPreconnected (f := fun (γ : Γ) y =>
      (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ y))⁻¹ ^ k) hu Metric.isOpen_ball
    (convex_ball z₀ r).isPreconnected (fun γ y hy => hasFDerivAt_term k a _ (hb γ y hy).1)
    (fun γ y hy => (hb γ y hy).2.2) hz0
    (Summable.of_norm_bounded hu (fun γ => (hb γ z₀ hz0).2.1)) hz0
  exact this.differentiableAt.differentiableWithinAt

theorem pow_mul_pser_smul (Γ : Subgroup (GL (Fin N) ℂ)) (k : ℕ) (a z : Fin N → ℂ) (c : ℂ) (hc : c ≠ 0) :
    c ^ k * poincareSeries₂ Q Γ k a (c • z) = poincareSeries₂ Q Γ k a z := by
  unfold poincareSeries₂
  have e : ∀ γ : Γ, (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ (c • z)))⁻¹ ^ k =
      c⁻¹ ^ k * (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ k := by
    intro γ; rw [mulVec_smul, sesqForm_smul_right, mul_inv, mul_pow]
  simp_rw [e]
  rw [tsum_mul_left, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

theorem pser_mulVec_of_mem (Γ : Subgroup (GL (Fin N) ℂ)) (k : ℕ) (a z : Fin N → ℂ) (γ₀ : GL (Fin N) ℂ)
    (h₀ : γ₀ ∈ Γ) : poincareSeries₂ Q Γ k a (γ₀.val *ᵥ z) = poincareSeries₂ Q Γ k a z := by
  unfold poincareSeries₂
  have := (Equiv.mulRight (⟨γ₀, h₀⟩ : Γ)).tsum_eq
    (fun γ : Γ => (qf Q a ((γ : GL (Fin N) ℂ).val *ᵥ z))⁻¹ ^ k)
  rw [← this]
  congr 1; funext γ
  simp [mulVec_mulVec]

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex Filter Topology
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

lemma tendsto_tsum_pow_one {ι : Type*} [DecidableEq ι] (r : ι → ℂ) (i₀ : ι) (h0 : r i₀ = 1)
    (hlt : ∀ i, i ≠ i₀ → ‖r i‖ < 1) (k₀ : ℕ) (hs : Summable fun i => ‖r i‖ ^ k₀) :
    Tendsto (fun k : ℕ => ∑' i, r i ^ k) atTop (𝓝 1) := by
  have hle : ∀ i, ‖r i‖ ≤ 1 := fun i => by
    by_cases hi : i = i₀
    · rw [hi, h0, norm_one]
    · exact (hlt i hi).le
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k i => r i ^ k)
    (g := fun i => if i = i₀ then 1 else 0) hs (fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [h0, one_pow, if_true]; exact tendsto_const_nhds
      · simp only [hi, if_false]; exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt i hi))
    (eventually_atTop.mpr ⟨k₀, fun k hk i => by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (hle i) hk⟩)
  rwa [tsum_ite_eq] at this

lemma tendsto_tsum_pow_zero {ι : Type*} (b : ι → ℝ) (h0 : ∀ i, 0 ≤ b i) (hlt : ∀ i, b i < 1) (k₀ : ℕ)
    (hs : Summable fun i => b i ^ k₀) : Tendsto (fun k : ℕ => ∑' i, b i ^ k) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k i => b i ^ k)
    (g := fun _ => (0:ℝ)) hs (fun i => tendsto_pow_atTop_nhds_zero_of_lt_one (h0 i) (hlt i))
    (eventually_atTop.mpr ⟨k₀, fun k hk i => by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (h0 i)]
      exact pow_le_pow_of_le_one (h0 i) (hlt i).le hk⟩)
  rwa [tsum_zero] at this

lemma norm_hermitianForm_self_of_mem_neg (hH : Q.IsHermitian) {x : Fin N → ℂ} (hx : x ∈ Neg Q) :
    ‖qf Q x x‖ = -(qf Q x x).re := by
  have him := sesqForm_self_im_eq_zero Q hH x
  have e : qf Q x x = ((qf Q x x).re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_neg hx]

lemma reverse_cauchy_schwarz_lorentzian (hL : Lor Q) {x w : Fin N → ℂ} (hx : x ∈ Neg Q) (hw : w ∈ Neg Q) :
    ‖qf Q x x‖ * ‖qf Q w w‖ ≤ ‖qf Q x w‖ ^ 2 ∧
    ((∀ c : ℂ, w ≠ c • x) → ‖qf Q x x‖ * ‖qf Q w w‖ < ‖qf Q x w‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := rcs hL hx w
  rw [norm_hermitianForm_self_of_mem_neg hL.1 hx, norm_hermitianForm_self_of_mem_neg hL.1 hw]
  exact ⟨by linarith, fun h => by linarith [h2 h]⟩

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex Filter Topology
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

theorem lim_self {Γ : Subgroup (GL (Fin N) ℂ)} (h : Hyp Q Γ)
    (hfree : ∀ γ ∈ Γ, ∀ v ∈ Neg Q, ∀ c : ℂ, γ.val *ᵥ v = c • v → γ = 1) {k₀ : ℕ}
    (hD : Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k₀)) (hk₀ : 1 ≤ k₀)
    {v : Fin N → ℂ} (hv : v ∈ Neg Q) :
    Tendsto (fun k => (qf Q v v) ^ k * poincareSeries₂ Q Γ k v v) atTop (𝓝 1) := by
  set r : Γ → ℂ := fun γ => qf Q v v * (qf Q v ((γ : GL (Fin N) ℂ).val *ᵥ v))⁻¹
  have e : ∀ k, (qf Q v v) ^ k * poincareSeries₂ Q Γ k v v = ∑' γ, r γ ^ k := by
    intro k; unfold poincareSeries₂; rw [← tsum_mul_left]; simp only [r, mul_pow]
  simp_rw [e]
  refine tendsto_tsum_pow_one r 1 (by simp [r, sesqForm_self_ne_zero_of_mem_Neg hv]) (fun γ hγ => ?_) k₀ ?_
  · have hγv : (γ : GL (Fin N) ℂ).val *ᵥ v ∈ Neg Q := mem_neg_of_U (h.U _ γ.2) hv
    have hne : ∀ c : ℂ, (γ : GL (Fin N) ℂ).val *ᵥ v ≠ c • v := fun c hc =>
      hγ (Subtype.ext (hfree _ γ.2 v hv c hc))
    have h2 := (reverse_cauchy_schwarz_lorentzian h.L hv hγv).2 hne
    rw [hermitianForm_mulVec_mulVec Q _ (h.U _ γ.2)] at h2
    have hq : 0 < ‖qf Q v v‖ := norm_pos_iff.mpr (sesqForm_self_ne_zero_of_mem_Neg hv)
    have hlt : ‖qf Q v v‖ < ‖qf Q v ((γ : GL (Fin N) ℂ).val *ᵥ v)‖ := by nlinarith [norm_nonneg (qf Q v ((γ : GL (Fin N) ℂ).val *ᵥ v))]
    simp only [r, norm_mul, norm_inv]
    rw [mul_inv_lt_iff₀ (hq.trans hlt), one_mul]; exact hlt
  · have := (summable_norm_pser_terms h hD hk₀ hv hv).mul_left (‖qf Q v v‖ ^ k₀)
    refine this.congr fun γ => ?_
    simp only [r, norm_mul, norm_pow, norm_inv, mul_pow]

theorem lim_other {Γ : Subgroup (GL (Fin N) ℂ)} (h : Hyp Q Γ) {k₀ : ℕ}
    (hD : ∀ k ≥ k₀, Summable (fun γ : Γ => (sz (γ : GL (Fin N) ℂ))⁻¹ ^ k)) (hk₀ : 1 ≤ k₀)
    {x w : Fin N → ℂ} (hx : x ∈ Neg Q) (hw : w ∈ Neg Q)
    (hne : ∀ γ ∈ Γ, ∀ c : ℂ, γ.val *ᵥ w ≠ c • x) :
    Tendsto (fun k => Real.sqrt (‖qf Q x x‖ * ‖qf Q w w‖) ^ k * ‖poincareSeries₂ Q Γ k x w‖) atTop (𝓝 0) := by
  set ρ := Real.sqrt (‖qf Q x x‖ * ‖qf Q w w‖)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  set b : Γ → ℝ := fun γ => ρ * ‖qf Q x ((γ : GL (Fin N) ℂ).val *ᵥ w)‖⁻¹
  have hb0 : ∀ γ, 0 ≤ b γ := fun γ => by positivity
  have hb1 : ∀ γ, b γ < 1 := by
    intro γ
    have hγw : (γ : GL (Fin N) ℂ).val *ᵥ w ∈ Neg Q := mem_neg_of_U (h.U _ γ.2) hw
    have h2 := (reverse_cauchy_schwarz_lorentzian h.L hx hγw).2 (hne _ γ.2)
    rw [hermitianForm_mulVec_mulVec Q _ (h.U _ γ.2)] at h2
    have hpos : 0 < ‖qf Q x ((γ : GL (Fin N) ℂ).val *ᵥ w)‖ := by
      have : 0 ≤ ‖qf Q x x‖ * ‖qf Q w w‖ := by positivity
      by_contra h0; push Not at h0
      have : ‖qf Q x ((γ : GL (Fin N) ℂ).val *ᵥ w)‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this] at h2; linarith
    have hlt : ρ < ‖qf Q x ((γ : GL (Fin N) ℂ).val *ᵥ w)‖ := (Real.sqrt_lt' hpos).mpr h2
    simp only [b]; rw [mul_inv_lt_iff₀ hpos, one_mul]; exact hlt
  have hsum : ∀ k ≥ k₀, Summable fun γ => b γ ^ k := by
    intro k hk
    have := (summable_norm_pser_terms h (hD k hk) (hk₀.trans hk) hx hw).mul_left (ρ ^ k)
    refine this.congr fun γ => ?_
    simp only [b, norm_pow, norm_inv, mul_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tsum_pow_zero b hb0 hb1 k₀ (hsum k₀ le_rfl)) (Eventually.of_forall fun k => by positivity)
    (eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩)
  have hs := summable_norm_pser_terms h (hD k hk) (hk₀.trans hk) hx hw
  calc ρ ^ k * ‖poincareSeries₂ Q Γ k x w‖ ≤ ρ ^ k * ∑' γ : Γ, ‖(qf Q x ((γ : GL (Fin N) ℂ).val *ᵥ w))⁻¹ ^ k‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hs
    _ = ∑' γ, b γ ^ k := by
        rw [← tsum_mul_left]; congr 1; funext γ; simp only [b, norm_pow, norm_inv, mul_pow]

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex Filter Topology
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

lemma isModularForm_mul_sub_mul {Γ : Subgroup (GL (Fin N) ℂ)} {k : ℕ} {F G : (Fin N → ℂ) → ℂ}
    (hF : IsBallModularForm Q Γ k F) (hG : IsBallModularForm Q Γ k G) (α β : ℂ) :
    IsBallModularForm Q Γ k (fun z => α * F z - β * G z) := by
  refine ⟨((differentiableOn_const α).mul hF.1).sub ((differentiableOn_const β).mul hG.1),
    fun v hv c hc => ?_, fun γ hγ v hv => ?_⟩
  · have e1 := hF.2.1 v hv c hc; have e2 := hG.2.1 v hv c hc
    linear_combination α * e1 - β * e2
  · simp only [hF.2.2 γ hγ v hv, hG.2.2 γ hγ v hv]

end UnitarySimilitudeShimura.PoincareSeriesEstimates

open UnitarySimilitudeShimura.PoincareSeriesEstimates in
theorem UnitarySimilitudeShimura.poincareSeriesOnBall_holds : UnitarySimilitudeShimura.PoincareSeriesOnBall := by
  intro N Q Γ hL hU hfin hfree
  have h : Hyp Q Γ := ⟨hL, hU, hfin⟩
  obtain ⟨D, hD⟩ := summable_sz Γ hfin
  have hk₀ : 1 ≤ D + 2 := by omega
  have hMF : ∀ k ≥ D + 2, ∀ a ∈ Neg Q, IsBallModularForm Q Γ k (poincareSeries₂ Q Γ k a) := fun k hk a ha =>
    ⟨differentiableOn_pser h (hD k hk) (by omega) ha, fun v _ c hc => pow_mul_pser_smul Γ k a v c hc,
      fun γ hγ v _ => pser_mulVec_of_mem Γ k a v γ hγ⟩
  have hself : ∀ v ∈ Neg Q, ∀ᶠ k in atTop, (qf Q v v) ^ k * poincareSeries₂ Q Γ k v v ≠ 0 := fun v hv =>
    (lim_self h hfree (hD (D + 2) le_rfl) hk₀ hv).eventually_ne one_ne_zero
  refine ⟨fun v hv => ?_, fun v hv w hw hsep => ?_⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (hself v hv)
    refine ⟨max K (D + 2), fun k hk => ⟨poincareSeries₂ Q Γ k v, hMF k (le_of_max_le_right hk) v hv, ?_⟩⟩
    exact right_ne_zero_of_mul (hK k (le_of_max_le_left hk))
  · have hsep' : ∀ γ ∈ Γ, ∀ c : ℂ, γ.val *ᵥ w ≠ c • v := by
      intro γ hγ c hc
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        have := congrArg ((γ⁻¹).val *ᵥ ·) hc
        simp only [inv_mul_vec, mulVec_zero] at this
        exact ne_zero_of_neg hw this
      apply hsep _ (Γ.inv_mem hγ) c⁻¹
      have := congrArg ((γ⁻¹).val *ᵥ ·) hc
      simp only [inv_mul_vec, mulVec_smul] at this
      rw [this, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h1 := lim_other h (fun k hk => hD k hk) hk₀ hv hw hsep'
    have h2 := lim_other h (fun k hk => hD k hk) hk₀ hw hv hsep
    rw [mul_comm ‖qf Q w w‖] at h2
    set ρ := Real.sqrt (‖qf Q v v‖ * ‖qf Q w w‖)
    have hρ : ρ ^ 2 = ‖qf Q v v‖ * ‖qf Q w w‖ := Real.sq_sqrt (by positivity)
    set X : ℕ → ℂ := fun k => (qf Q v v) ^ k * (qf Q w w) ^ k *
      (poincareSeries₂ Q Γ k v w * poincareSeries₂ Q Γ k w v)
    have hX : Tendsto X atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := h1.mul h2
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [X, norm_mul, norm_pow]
      rw [show ‖qf Q v v‖ ^ k * ‖qf Q w w‖ ^ k = ρ ^ k * ρ ^ k by rw [← mul_pow, ← hρ]; ring]
      ring
    have hA := lim_self h hfree (hD (D + 2) le_rfl) hk₀ hv
    have hB := lim_self h hfree (hD (D + 2) le_rfl) hk₀ hw
    have hM := (hA.mul hB).sub hX
    rw [mul_one, sub_zero] at hM
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hM.eventually_ne one_ne_zero)
    refine ⟨max K (D + 2), fun k hk => ⟨fun z => poincareSeries₂ Q Γ k w w * poincareSeries₂ Q Γ k v z -
      poincareSeries₂ Q Γ k v w * poincareSeries₂ Q Γ k w z, isModularForm_mul_sub_mul (hMF k (le_of_max_le_right hk) v hv)
        (hMF k (le_of_max_le_right hk) w hw) _ _, ?_, by simp only; ring⟩⟩
    intro h0
    apply hK k (le_of_max_le_left hk)
    simp only [X]
    linear_combination (qf Q v v) ^ k * (qf Q w w) ^ k * h0
end
