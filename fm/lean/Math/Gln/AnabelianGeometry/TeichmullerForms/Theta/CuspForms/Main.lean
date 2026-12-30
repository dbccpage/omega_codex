import Gln.AnabelianGeometry.TeichmullerForms.Theta.CuspForms.Isogeny

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
open Filter Siegel Half

section
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] {Q : Matrix n n ℤ} {ε : ℚ_[p]}

def graph (Q : Matrix n n ℤ) : (n ⊕ n → ℚ_[p]) →ₗ[ℚ_[p]] n × Fin 2 ⊕ n × Fin 2 → ℚ_[p] :=
  .pi (Sum.elim (fun i => .proj (.inl i.1) ∘ₗ ![.id, twist Q] i.2)
    fun i => .proj (.inr i.1) ∘ₗ ![.id, twist Q] i.2)

theorem graph_comp (y : n ⊕ n → ℚ_[p]) (l : Fin 2) :
    graph Q y ∘ Sum.map (·, l) (·, l) = ![y, twist Q y] l := by
  ext (i | i) <;> fin_cases l <;> rfl

def nearHyperplaneSubmodule (u : n → ℚ_[p]) (ε : ℚ_[p]) : Submodule ℤ_[p] (n → ℚ_[p]) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ‖u ⬝ᵥ x‖ ≤ ‖ε‖}
  zero_mem' := by simp
  add_mem' h h' := ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h'.1),
    dotProduct_add u _ _ ▸ (Padic.nonarchimedean _ _).trans (max_le h.2 h'.2)⟩
  smul_mem' c x h := ⟨(norm_smul (c : ℚ_[p]) x).trans_le ((mul_le_of_le_one_left (norm_nonneg _) c.2).trans h.1),
    dotProduct_smul c u x ▸ (norm_mul_le_of_le c.2 h.2).trans_eq (one_mul _)⟩

def weylProd {R I J : Type} [CommRing R] [Fintype I] [Fintype J] (ψ : ℚ_[p] → R)
    (a : I → (n × Fin 4) × Fin 2 ⊕ (n × Fin 4) × Fin 2 → ℚ_[p]) (θ : (n ⊕ n → ℚ_[p]) → R)
    (x : J → (n × Fin 4) × Fin 2 ⊕ (n × Fin 4) × Fin 2 → ℚ_[p]) : R :=
  ∏ j, weylSum ψ a (power (Fin 2) (power (Fin 4) θ)) (x j)

section polynomial
open MvPolynomial
variable {R S I J : Type} [CommRing R] [CommRing S] [Fintype I] [Fintype J] (ψ : ℚ_[p] → R)
  (a : I → (n × Fin 4) × Fin 2 ⊕ (n × Fin 4) × Fin 2 → ℚ_[p])
  (x : J → (n × Fin 4) × Fin 2 ⊕ (n × Fin 4) × Fin 2 → ℚ_[p])

theorem eval₂_weylProd (σ : R →+* S) (θ) : (weylProd (C ∘ ψ) a X x).eval₂ σ θ = weylProd (σ ∘ ψ) a θ x := by
  simp [weylProd, weylSum, weylOperator, power]

theorem isHomogeneous_weylProd : (weylProd (C ∘ ψ) a X x).IsHomogeneous (∑ _ : J, 8) :=
  .prod _ _ _ fun _ _ => .sum _ _ _ fun _ _ => .C_mul (.prod Finset.univ _ (fun _ : Fin 2 => 4) fun _ _ =>
    .prod Finset.univ _ (fun _ : Fin 4 => 1) fun _ _ => isHomogeneous_X _ _) _

theorem isIntegral_weylProd (h : ∀ t, IsIntegral ℤ (ψ t)) (i) :
    IsIntegral ℤ ((weylProd (C ∘ ψ) a X x).coeff i) := by
  rw [show weylProd (C ∘ ψ) a X x = (weylProd (C ∘ fun t => ⟨ψ t, h t⟩) a X x).map
    (integralClosure ℤ R).val.toRingHom by simp [weylProd, weylSum, weylOperator, power], coeff_map]
  exact Subtype.prop (p := (· ∈ integralClosure ℤ R)) _

end polynomial

variable [DecidableEq n]

theorem pairing_graph (hQ : IsTwist p Q) (y z : n ⊕ n → ℚ_[p]) : pairing (graph Q y) (graph Q z) = 0 := by
  rw [pairing, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  exact add_eq_zero_iff_eq_neg'.2 (hQ.pairing_twist y z)

theorem norm_graph_le (hQ : IsTwist p Q) (y : n ⊕ n → ℚ_[p]) : ‖graph Q y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  trans ‖y‖ ≤ 1 ∧ ‖twist Q y‖ ≤ 1
  · simp [pi_norm_le_iff_of_nonneg, graph, forall_and]
    tauto
  · rw [hQ.norm_twist, and_self]

theorem card_slice_le [Nonempty n] {u : n → ℚ_[p]} (hu : ‖u‖ = 1) (h0 : ε ≠ 0) (h1 : ‖ε‖ ≤ 1) :
    Fintype.card {a // ‖u ⬝ᵥ digits ε a‖ ≤ ‖ε‖} ≤ modulus ε ^ (Fintype.card n - 1) := by
  obtain ⟨i, hi : ‖u i‖ = _⟩ := (IsGreatest.pi_norm u).1
  refine (Fintype.card_le_of_injective (fun a (j : {j // j ≠ i}) => a.1 j) fun a b h =>
    Subtype.ext (funext fun j => ?_)).trans_eq (by simp)
  have h (j) (hj : j ≠ i) : a.1 j = b.1 j := congrFun h ⟨j, hj⟩
  refine (em (j = i)).elim (fun e => e ▸ (isTiling_natCast h0 h1).eq_of_le _ _ ?_) (h j)
  have := (Padic.nonarchimedean _ _).trans (max_le a.2 ((norm_neg _).trans_le b.2))
  rwa [← sub_eq_add_neg, ← dotProduct_sub, dotProduct,
    Fintype.sum_eq_single i fun j hj => by simp [digits, h j hj], norm_mul, hi, hu, one_mul] at this

theorem exists_isIsotropic [Nonempty n] (hQ : IsTwist p Q) {u : n ⊕ n → ℚ_[p]} (hu : ‖u‖ = 1) (h0 : ε ≠ 0)
    (h1 : ‖ε‖ ≤ 1) : ∃ (I : Type) (_ : Fintype I) (L : _) (a : I → _) (γ : _ → _), IsIsotropic L a ∧
      Fintype.card I ≤ modulus ε ^ (Fintype.card (n ⊕ n) - 1) * modulus (2 : ℚ_[p]) ^ Fintype.card (n ⊕ n) ∧
      ∀ ψ : ℚ_[p] → ℂ, ψ 0 = 1 → ∀ θ y, slice u ε (onGraph Q θ) y = weylSum ψ a (power (Fin 2) θ) (γ y) := by
  let γ := graph Q ∘ₗ ((2 : ℚ_[p])⁻¹ • ε⁻¹ • (.id : Module.End ℚ_[p] (n ⊕ n → ℚ_[p])))
  have hγ (x) : γ x = graph Q ((2 : ℚ_[p])⁻¹ • ε⁻¹ • x) := rfl
  have hs {c : ℚ_[p]} (hc : c ≠ 0) (x : n ⊕ n → ℚ_[p]) : ‖c⁻¹ • x‖ ≤ 1 ↔ ‖x‖ ≤ ‖c‖ := by
    rw [norm_smul, norm_inv, inv_mul_le_one₀ (by simpa)]
  have hle (x a b) : ‖γ x - γ (a + ε • b)‖ ≤ 1 ↔ ‖ε⁻¹ • (x - a) - b‖ ≤ ‖(2 : ℚ_[p])‖ := by
    rw [← map_sub, hγ, norm_graph_le hQ, hs two_ne_zero, ← sub_sub, smul_sub, inv_smul_smul₀ h0]
  have small {x} (hx : ‖x‖ ≤ ‖ε‖) : x ∈ nearHyperplaneSubmodule u ε :=
    ⟨hx.trans h1, (norm_dotProduct_le u x).trans (by rwa [hu, one_mul])⟩
  have T := isTiling_digits (d := n ⊕ n) h0 h1
  have T₂ := isTiling_digits (d := n ⊕ n) two_ne_zero (norm_two_le p)
  have hb (b) := mem_closedBall_zero_iff.1 (T₂.mem b)
  refine ⟨{a // ‖u ⬝ᵥ digits ε a‖ ≤ ‖ε‖} × (n ⊕ n → Fin (modulus (2 : ℚ_[p]))), inferInstance,
    (nearHyperplaneSubmodule u ε).map (γ.restrictScalars ℤ_[p]), fun i => γ (digits ε i.1.1 + ε • digits 2 i.2), γ,
    ⟨?_, ?_, fun i => ⟨_, ?_, rfl⟩, ?_, ?_⟩, ?_, fun ψ hψ θ y => ?_⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    exact pairing_graph hQ _ _
  · rintro _ ⟨x, -, rfl⟩
    rw [LinearMap.coe_restrictScalars, hγ, splitForm_eq_sum, Fin.sum_univ_two, graph_comp, graph_comp]
    exact add_eq_zero_iff_eq_neg'.2 (hQ.splitForm_twist _)
  · exact (nearHyperplaneSubmodule u ε).add_mem ⟨mem_closedBall_zero_iff.1 (T.mem _), i.1.2⟩
      (small ((hs h0 _).1 (by simpa [h0] using hb _)))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (T.mem_iff x).1 (mem_closedBall_zero_iff.2 hx.1)
    obtain ⟨b, hb⟩ := (T₂.mem_iff _).1 (mem_closedBall_zero_iff.2 ((hs h0 _).2 ha))
    exact ⟨(⟨a, (((nearHyperplaneSubmodule u ε).sub_mem_iff_right hx).1 (small ha)).2⟩, b), (hle ..).2 hb⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [hle, add_sub_right_comm, smul_add, inv_smul_smul₀ h0] at h
    obtain rfl : a = a' := Subtype.ext <| T.eq_of_le _ _ <| (hs h0 _).1 <| (integral_add_iff (hb b)).1 <|
      mem_closedBall_zero_iff.1 ((T₂.mem_iff _).2 ⟨b', h⟩)
    rw [T₂.eq_of_le b b' (by simpa using h)]
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_slice_le hu h0 h1)
  · rw [weylSum, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_
    rw [weylOperator, ← map_add]
    simp only [hγ, pairing_graph hQ, zero_div, hψ, one_mul, power, Fin.prod_univ_two, graph_comp]
    rw [← add_assoc, smul_add ε⁻¹ (_ + _), inv_smul_smul₀ h0]
    rfl

omit [Fintype n] [DecidableEq n] in
theorem norm_power_le {θ : (n ⊕ n → ℚ_[p]) → ℂ} {B : ℝ} (r : ℕ) (h : ∀ y, ‖θ y‖ ≤ B) (y) :
    ‖power (Fin r) θ y‖ ≤ B ^ r := by
  rw [power, norm_prod, ← Fin.prod_const]
  gcongr
  exact h _

omit [Fintype n] [DecidableEq n] in
theorem power_ne_zero {θ : (n ⊕ n → ℚ_[p]) → ℂ} (r : ℕ) (h : θ ≠ 0) : power (Fin r) θ ≠ 0 :=
  let ⟨y, hy⟩ := Function.ne_iff.1 h
  Function.ne_iff.2 ⟨y ∘ Sum.map (·.1) (·.1), Finset.prod_ne_zero_iff.2 fun _ _ =>
    ne_of_eq_of_ne (congrArg θ (by ext (i | i) <;> rfl)) hy⟩

end

theorem exists_cuspForms (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] {k : Type}
    [Field k] (ψ : ℚ_[p] → k) : ∃ w : ℕ, ∀ᶠ N in atTop, ∀ u : Index n → ℚ_[p], ‖u‖ = 1 →
      ∀ B : ℝ, ∀ ε > (0 : ℝ), ∃ (j : ℕ) (S : Set (MvPolynomial (n ⊕ n → ℚ_[p]) k)),
        (∀ f ∈ S, f.IsHomogeneous w ∧ ∀ i, IsIntegral ℤ (f.coeff i)) ∧
        ∀ (σ : k →+* ℂ) ϑ, IsThetaNull (σ ∘ ψ) ϑ → (ϑ ≠ 0 → ∃ f ∈ S, f.eval₂ σ ϑ ≠ 0) ∧
          ((∀ y, ‖ϑ y‖ ≤ B) → ∀ f ∈ S, ∀ y,
            ‖f.eval₂ σ ϑ * tensorPower N (slice u (weilUnit p ^ j) (half ϑ)) y‖ ≤
              ε * factor p n ^ (j * N)) := by
  obtain _ | _ := isEmpty_or_nonempty n
  · exact ⟨0, .of_forall fun _ u hu => by simp [Subsingleton.elim u 0] at hu⟩
  let D := (n × Fin 4) × Fin 2 ⊕ (n × Fin 4) × Fin 2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := Index n))
  refine ⟨∑ _ : D ⊕ D, 8, (eventually_gt_atTop (d * Fintype.card (D ⊕ D))).mono fun N hN u hu B ε hε => ?_⟩
  obtain ⟨C, hC, H⟩ := exists_prod_weylSum_le p ((n × Fin 4) × Fin 2) ((D ⊕ D) ⊕ Fin N)
  rw [Fintype.card_sum, Fintype.card_fin] at H
  generalize Fintype.card (D ⊕ D) = m at H hN
  have h0 := weilUnit_ne_zero p
  have h1 := norm_weilUnit_lt_one p
  have hδ := norm_eq_inv_modulus h0 h1.le
  set q : ℝ := ↑(modulus (weilUnit p)) with hq
  have hq1 : 1 < q := (inv_lt_one₀ (Nat.cast_pos.2 (modulus_pos _))).1 (hδ ▸ h1)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * (B ^ 16 * modulus (2 : ℚ_[p]) ^ (d + 1)) ^ (m + N) / ε ^ 2) hq1
  have hj1 : ‖weilUnit p ^ j‖ ≤ 1 := (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) h1.le)
  obtain ⟨I, _, L, a, γ, h, hI, hslice⟩ := exists_isIsotropic (isTwist_quaternion p n) hu (pow_ne_zero j h0) hj1
  have hI : Fintype.card I ≤ (q ^ j) ^ d * modulus (2 : ℚ_[p]) ^ (d + 1) := by
    rw [← inv_inv (q ^ j), ← inv_pow, ← hδ, ← norm_pow, norm_eq_inv_modulus (pow_ne_zero j h0) hj1, inv_inv]
    rw [hd] at hI
    exact_mod_cast hI
  obtain ⟨t, H⟩ := H I L a h
  refine ⟨j, {f | (∀ x, IsIntegral ℤ (ψ x)) ∧ ∃ z, weylProd (.C ∘ ψ) a .X (Sum.elim (z + t) z) = f}, ?_,
    fun σ ϑ hϑ => ?_⟩
  · rintro _ ⟨hψ, z, rfl⟩
    exact ⟨isHomogeneous_weylProd .., isIntegral_weylProd _ _ _ hψ⟩
  have hF := isThetaNull_power (Fin 2) (isThetaNull_power (Fin 4) hϑ)
  refine ⟨fun hne => ?_, ?_⟩
  · choose z hz using fun i => h.exists_weylSum_mul_ne_zero hF (power_ne_zero 2 (power_ne_zero 4 hne)) (t i)
    refine ⟨_, ⟨fun x => ?_, z, rfl⟩, ?_⟩
    · obtain ⟨r, hr, e⟩ := (hϑ.isUnramifiedChar.isOfFinOrder x).exists_pow_eq_one
      exact .of_pow hr (σ.injective (a₁ := 1) (a₂ := ψ x ^ r) (by simpa using e.symm) ▸ isIntegral_one)
    · rw [eval₂_weylProd, weylProd, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hz i
  rintro hB _ ⟨-, z, rfl⟩ y
  have H := H _ _ _ hF (norm_power_le 2 (norm_power_le 4 hB)) (Sum.elim (Sum.elim (z + t) z) (γ ∘ y))
    fun i => ⟨.inl (.inr i), .inl (.inl i), rfl⟩
  rw [Fintype.prod_sum_type] at H
  simp only [eval₂_weylProd, tensorPower, half, hslice _ hϑ.isUnramifiedChar.map_zero]
  refine le_of_sq_le_sq (H.trans ?_) (by positivity)
  calc _ ≤ C * (B ^ 16 * modulus (2 : ℚ_[p]) ^ (d + 1)) ^ (m + N) * (q ^ j) ^ (d * (m + N)) := by
        grw [hI]
        exact le_of_eq (by simp only [mul_pow, ← pow_mul]; ring)
    _ ≤ ε ^ 2 * (q ^ j) ^ (d * (m + N) + 1) := by
        grw [(div_le_iff₀' (by positivity)).1 hj.le, mul_assoc, ← pow_succ']
    _ ≤ ε ^ 2 * (q ^ j) ^ ((d + 1) * N) := by
        gcongr _ * _ ^ ?_
        exacts [one_le_pow₀ hq1.le, by linarith]
    _ = _ := by
        rw [← hd, Fintype.card_sum, factor, Nat.cast_pow, ← hq]
        ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
