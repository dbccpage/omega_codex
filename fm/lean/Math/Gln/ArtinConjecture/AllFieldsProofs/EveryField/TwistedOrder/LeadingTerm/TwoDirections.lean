import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.HolomorphicCoefficients
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.L Filter Topology

theorem lead_two_dir {p : ℕ} [Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsUltrametricDist C] [IndComplete p C]
    {X : Set (Chars G C)} {f : Chars G C → C} (h : An.HolOn X f) {d δ : G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b)
    (hcδ : Continuous δ) (hdδ : ∀ a b, δ (a * b) = δ a + δ b)
    (dom : ∃ N ∈ 𝓝 (0 : C), ∀ z ∈ N, ∀ x ∈ N, An.expChar (z • d) * An.expChar (x • δ) ∈ X)
    (a : C → ℕ → C) (ha : ∀ᶠ x : C in 𝓝 0, ∀ᶠ z : C in 𝓝 0, HasSum (fun i => z ^ i • a x i) (f (An.expChar (z • d) * An.expChar (x • δ))))
    (c : ℕ → C) (hdiag : ∀ᶠ x : C in 𝓝 0, HasSum (fun i => x ^ i • c i) (f (An.expChar (x • d) * An.expChar (x • δ))))
    {n : ℕ} (low : ∀ᶠ x : C in 𝓝 0, ∀ i < n, a x i = 0) (h0 : c n = 0) : a 0 n = 0 := by
  have hA : Chars.Affinoid (Chars.ball C (.univ : Set G) (1 / 2) ∩ X) :=
    Chars.affinoid_iff.2 ⟨1 / 2, one_half_pos, one_half_lt_one, Set.inter_subset_left⟩
  have hF := h _ Set.inter_subset_right hA
  obtain ⟨N, hN, hNX⟩ := dom
  let D : C → Prop := fun x => x ∈ N ∧ (An.expChar (x • d) ∈ Chars.ball C (.univ : Set G) (1 / 2) ∧ ∀ g, ‖(An.expChar (x • d) g : C) - 1‖ < (p : ℝ)⁻¹ ∧ P.padicLogarithm (An.expChar (x • d) g : C) = x * d g) ∧
    (An.expChar (x • δ) ∈ Chars.ball C (.univ : Set G) (1 / 2) ∧ ∀ g, ‖(An.expChar (x • δ) g : C) - 1‖ < (p : ℝ)⁻¹ ∧ P.padicLogarithm (An.expChar (x • δ) g : C) = x * δ g)
  have hD : ∀ᶠ x : C in 𝓝 0, D x := by
    filter_upwards [hN, An.Runge.ev_exp (p := p) hc hd one_half_pos, An.Runge.ev_exp (p := p) hcδ hdδ one_half_pos] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have mem : ∀ z x, D z → D x → An.expChar (z • d) * An.expChar (x • δ) ∈ Chars.ball C (.univ : Set G) (1 / 2) ∩ X :=
    fun z x hz hx => ⟨Chars.mul_mem_ball one_half_lt_one hz.2.1.1 hx.2.2.1, hNX z hz.1 x hx.1⟩
  have pl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  let fac : ℕ → C := fun i => (Nat.factorial i : C)⁻¹
  let cc : (G →₀ C) → ℕ → ℕ → C := fun α i j => ∑ g ∈ α.support, α g * (fac i * d g ^ i) * (fac j * δ g ^ j)
  let b : (G →₀ C) → C → ℕ → C := fun α x i => ∑ g ∈ α.support, (An.expChar (x • δ) g : C) * α g * (fac i * d g ^ i)
  let cd : (G →₀ C) → ℕ → C := fun α i => ∑ g ∈ α.support, α g * (fac i * (d g + δ g) ^ i)
  have hb : ∀ α z x, D z → D x → HasSum (fun i => z ^ i • b α x i) (Chars.poly α (An.expChar (z • d) * An.expChar (x • δ))) := by
    intro α z x hz hx
    have h1 := Pi.hasSum.1 (An.Runge.hasSum_exp (p := p) (d := d) (φ := fun g => (An.expChar (z • d) g : C)) (x := z) (t := 1)
      (fun g => by simpa using hz.2.1.2 g))
    have h2 := hasSum_sum (s := α.support) fun g _ => (h1 g).mul_left ((An.expChar (x • δ) g : C) * α g)
    convert h2 using 2 with i
    all_goals
      try simp only [b, fac, Chars.poly, Finsupp.sum, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, Pi.pow_apply, one_smul, ContinuousMonoidHom.mul_apply, Units.val_mul]
      all_goals first
        | (refine Finset.sum_congr rfl fun g _ => ?_; ring)
        | ring
        | rfl
  have hcc : ∀ α x i, D x → HasSum (fun j => x ^ j • cc α i j) (b α x i) := by
    intro α x i hx
    have h1 := Pi.hasSum.1 (An.Runge.hasSum_exp (p := p) (d := δ) (φ := fun g => (An.expChar (x • δ) g : C)) (x := x) (t := 1)
      (fun g => by simpa using hx.2.2.2 g))
    have h2 := hasSum_sum (s := α.support) fun g _ => (h1 g).mul_left (α g * (fac i * d g ^ i))
    convert h2 using 2 with j
    all_goals
      try simp only [b, cc, fac, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, Pi.pow_apply, one_smul]
      all_goals first
        | (refine Finset.sum_congr rfl fun g _ => ?_; ring)
        | ring
        | rfl
  have hcd : ∀ α x, D x → HasSum (fun i => x ^ i • cd α i) (Chars.poly α (An.expChar (x • d) * An.expChar (x • δ))) := by
    intro α x hx
    have h1 := Pi.hasSum.1 (An.Runge.hasSum_exp (p := p) (d := fun g => d g + δ g) (φ := fun g => ((An.expChar (x • d) * An.expChar (x • δ)) g : C)) (x := x) (t := 1)
      (fun g => by
        have u := (hx.2.1.2 g)
        have v := (hx.2.2.2 g)
        refine ⟨?_, ?_⟩
        · rw [ContinuousMonoidHom.mul_apply, Units.val_mul]
          rw [show ((An.expChar (x • d) g : C) * (An.expChar (x • δ) g : C) - 1) = ((An.expChar (x • d) g : C) - 1) * ((An.expChar (x • δ) g : C) - 1) + (((An.expChar (x • d) g : C) - 1) + ((An.expChar (x • δ) g : C) - 1)) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (v.1.trans pl).le).trans_lt u.1))
            ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u.1 v.1)))
        · rw [ContinuousMonoidHom.mul_apply, Units.val_mul, (HasLog.of_lt p (u.1.trans pl)).padicLog_mul (.of_lt p (v.1.trans pl)), u.2, v.2]
          ring))
    have h2 := hasSum_sum (s := α.support) fun g _ => (h1 g).mul_left (α g)
    convert h2 using 2 with i
    all_goals
      try simp only [cd, fac, Chars.poly, Finsupp.sum, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, Pi.pow_apply, one_smul]
      all_goals first
        | (refine Finset.sum_congr rfl fun g _ => ?_; ring)
        | ring
        | rfl
  have est : ∀ (i : ℕ) (c : ℕ → C) (F : C → C) (k : ℕ) (M : ℝ), (∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => (x * (p : C) ^ k) ^ n • c n) (F (x * (p : C) ^ k))) →
      (∀ x : C, ‖x‖ ≤ 1 → ‖F (x * (p : C) ^ k)‖ ≤ M) → ‖c i‖ ≤ M / ‖(p : C) ^ k‖ ^ i := by
    intro i c F k M hs hM
    have h1 := An.Runge.cauchy (p := p) (C := C) (a := fun n => ((p : C) ^ k) ^ n * c n)
      (f := fun x => F (algebraMap (PadicAlgCl p) C x * (p : C) ^ k))
      (fun x hx => by
        refine (hs _ (by rw [norm_algebraMap']; exact hx.le)).congr_fun fun n => ?_
        simp only [smul_eq_mul, mul_pow]; ring)
      (fun x hx => hM _ (by rw [norm_algebraMap']; exact hx.le)) i
    have hp : (0 : ℝ) < ‖(p : C) ^ k‖ ^ i := pow_pos (norm_pos_iff.2 (pow_ne_zero _ (An.Runge.p_ne p C))) i
    rw [le_div_iff₀ hp, mul_comm, ← norm_pow, ← norm_mul]
    exact h1
  obtain ⟨k, hk⟩ := An.Runge.exists_disc p (hD.and (ha.and (hdiag.and low)))
  have hq : (0 : ℝ) < ‖(p : C) ^ k‖ := norm_pos_iff.2 (pow_ne_zero _ (An.Runge.p_ne p C))
  have D0 : D 0 := hD.self_of_nhds
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  rw [zero_add]
  let ε : ℝ := η * ‖(p : C) ^ k‖ ^ n
  have hε : 0 < ε := mul_pos hη (pow_pos hq _)
  obtain ⟨α, hα⟩ := hF ε hε
  have hab : ∀ x, D x → (∀ᶠ z : C in 𝓝 0, HasSum (fun i => z ^ i • a x i) (f (An.expChar (z • d) * An.expChar (x • δ)))) → ∀ i,
      ‖a x i - b α x i‖ ≤ ε / ‖(p : C) ^ k‖ ^ i := by
    intro x hx hax i
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    obtain ⟨k', hk'⟩ := An.Runge.exists_disc p (hD.and hax)
    have hq' : (0 : ℝ) < ‖(p : C) ^ k'‖ ^ i := pow_pos (norm_pos_iff.2 (pow_ne_zero _ (An.Runge.p_ne p C))) i
    obtain ⟨β, hβ⟩ := hF (min ε (θ * ‖(p : C) ^ k'‖ ^ i)) (lt_min hε (mul_pos hθ hq'))
    have e1 : ‖a x i - b β x i‖ ≤ θ := by
      refine (est i (fun j => a x j - b β x j) (fun z => f (An.expChar (z • d) * An.expChar (x • δ)) - Chars.poly β (An.expChar (z • d) * An.expChar (x • δ))) k' _
        (fun z hz => ?_) (fun z hz => (hβ _ (mem _ _ (hk' z hz).1 hx)).trans (min_le_right _ _))).trans (le_of_eq (mul_div_cancel_right₀ _ hq'.ne'))
      simpa [smul_sub, mul_sub] using (hk' z hz).2.sub (hb β _ x (hk' z hz).1 hx)
    have e2 : ‖b β x i - b α x i‖ ≤ ε / ‖(p : C) ^ k‖ ^ i := by
      refine est i (fun j => b β x j - b α x j) (fun z => Chars.poly β (An.expChar (z • d) * An.expChar (x • δ)) - Chars.poly α (An.expChar (z • d) * An.expChar (x • δ))) k _
        (fun z hz => ?_) (fun z hz => ?_)
      · simpa [smul_sub, mul_sub] using (hb β _ x (hk z hz).1 hx).sub (hb α _ x (hk z hz).1 hx)
      · have mm := mem _ _ (hk z hz).1 hx
        rw [← sub_sub_sub_cancel_left _ _ (f _), sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hα _ mm) (by rw [norm_neg]; exact (hβ _ mm).trans (min_le_left _ _)))
    calc ‖a x i - b α x i‖ = ‖(a x i - b β x i) + (b β x i - b α x i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ θ + ε / ‖(p : C) ^ k‖ ^ i := (norm_add_le _ _).trans (add_le_add e1 e2)
      _ = ε / ‖(p : C) ^ k‖ ^ i + θ := add_comm _ _
  have hlow : ∀ i < n, ∀ j, ‖cc α i j‖ ≤ ε / ‖(p : C) ^ k‖ ^ i / ‖(p : C) ^ k‖ ^ j := fun i hi j =>
    est j (cc α i) (fun x => b α x i) k _ (fun x hx => hcc α _ i (hk x hx).1) fun x hx => by
      have := hab _ (hk x hx).1 (hk x hx).2.1 i
      simpa [(hk x hx).2.2.2 i hi] using this
  have hdg : ‖cd α n‖ ≤ η := by
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    obtain ⟨β, hβ⟩ := hF (min ε (θ * ‖(p : C) ^ k‖ ^ n)) (lt_min hε (mul_pos hθ (pow_pos hq _)))
    have e1 := est n (fun j => c j - cd α j) (fun z => f (An.expChar (z • d) * An.expChar (z • δ)) - Chars.poly α (An.expChar (z • d) * An.expChar (z • δ))) k ε
      (fun z hz => by simpa [smul_sub, mul_sub] using (hk z hz).2.2.1.sub (hcd α _ (hk z hz).1)) fun z hz => hα _ (mem _ _ (hk z hz).1 (hk z hz).1)
    simp only [h0, zero_sub, norm_neg, ε, mul_div_cancel_right₀ _ (pow_pos hq n).ne'] at e1
    exact e1.trans (le_add_of_nonneg_right hθ.le)
  have hcn : cc α n 0 = cd α n - ∑ i ∈ Finset.range n, cc α i (n - i) := by
    have hbin : cd α n = ∑ i ∈ Finset.range (n + 1), cc α i (n - i) := by
      simp only [cd, cc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : CharZero C := Algebra.charZero_of_charZero ℚ_[p] C
      simp only [fac, Nat.cast_choose C (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      have nf : (n.factorial : C) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have nf' : ∀ j : ℕ, (j.factorial : C) ≠ 0 := fun j => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      field_simp [nf, nf']
    rw [hbin, Finset.sum_range_succ, Nat.sub_self, add_sub_cancel_left]
  have hc0 : ‖cc α n 0‖ ≤ η := by
    rw [hcn, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdg ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη.le fun i hi => (hlow i (Finset.mem_range.1 hi) _).trans (le_of_eq ?_)
    rw [div_div, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hi).le]
    exact mul_div_cancel_right₀ _ (pow_pos hq n).ne'
  have hb0 : b α 0 n = cc α n 0 := by
    refine (hcc α 0 n D0).unique ?_
    simpa using hasSum_single (f := fun j => (0 : C) ^ j • cc α n j) 0 (fun j hj => by simp [hj])
  have hl : ‖a 0 n - b α 0 n‖ ≤ η := (hab 0 D0 ha.self_of_nhds n).trans (le_of_eq (mul_div_cancel_right₀ _ (pow_pos hq n).ne'))
  calc ‖a 0 n‖ = ‖(a 0 n - b α 0 n) + b α 0 n‖ := by rw [sub_add_cancel]
    _ ≤ η := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl (hb0 ▸ hc0))

end ArtinAllFieldsProofs.RetractionTameTwist
