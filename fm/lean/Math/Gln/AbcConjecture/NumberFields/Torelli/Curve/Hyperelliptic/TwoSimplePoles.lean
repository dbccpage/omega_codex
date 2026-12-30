import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli.TwoSimplePoles
open Filter Set
open Module (finrank)

private theorem del_sub_const (S : Surf) (a : S.C → ℂ) (t : ℂ) :
    S.del 0 (fun Q => a Q - t) = S.del 0 a := by
  funext P
  simp only [Surf.del, Surf.chartCoeff_type_zero_zero, dz, fderiv_sub_const]

private theorem ord_nonneg_of_sub_const (S : Surf) {a : S.C → ℂ} {P : S.C} {t : ℂ}
    (hs : S.IsMeromorphicTensorAt 0 (fun Q => a Q - t) P) (h : 0 ≤ S.ord 0 (fun Q => a Q - t) P) : 0 ≤ S.ord 0 a P := by
  have e := Surf.min_le_ord_add hs (Surf.IsMeromorphicTensorAt.const (S := S) (P := P) t)
  simp only [sub_add_cancel] at e
  exact le_trans (le_min h (Surf.HolAt.const (S := S) (P := P) t).ord_nonneg) e

variable [UptoInvol]

private theorem multisetDivisor_pair_apply {α : Type} [DecidableEq α] (A B Q : α) :
    divisorOfMultiset ({A, B} : Multiset α) Q = (if Q = A then 1 else 0) + (if Q = B then 1 else 0) := by
  classical
  rw [multisetDivisor_apply]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> simp_all

private theorem succ_le_l_nsmul {F X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X]
    {f : F} (hf : f ≠ 0) {B : X →₀ ℤ} (hB : 0 ≤ B) (hfB : 0 ≤ V.dv f + B) {R : X}
    (hfR : V.dv f R = -1) (hBR : B R = 1) (j : ℕ) : j + 1 ≤ V.l (j • B) := by
  induction j with
  | zero => simp [V.l_zero]
  | succ j ih =>
    have hle : j • B ≤ (j + 1) • B - Finsupp.single R 1 := by
      classical
      intro P
      have h0 := hB P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_apply]
      split_ifs with h
      · rw [← h, hBR]; push_cast; linarith
      · push_cast; nlinarith
    have hlt : V.l ((j + 1) • B - Finsupp.single R 1) < V.l ((j + 1) • B) := by
      rw [V.l_lt_iff R]
      refine ⟨f ^ ((j + 1 : ℕ) : ℤ), zpow_ne_zero _ hf, ?_, ?_⟩
      · rw [V.places_divisor_zpow]
        intro P
        have := hfB P
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply,
          smul_eq_mul, nsmul_eq_mul] at this ⊢
        push_cast
        nlinarith
      · rw [V.places_divisor_zpow]
        simp [hfR, hBR]
    have := V.l_mono hle
    omega


private theorem exists_form_of_two_poles {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W}
    (hm : c.MinimalIn K) (hc : c.Theory K) {g : ℕ} (hg : finrank ℂ K = g + 1) {R R' : c.C} (hR : R' ≠ R)
    {X : c.C → ℂ} (hX : c.IsMeromorphicTensor 0 X) (h1 : c.ord 0 X R = (-1 : ℤ)) (h2 : c.ord 0 X R' = (-1 : ℤ))
    (h3 : ∀ P, P ≠ R → P ≠ R' → 0 ≤ c.ord 0 X P) :
    ∃ w ∈ K, c.IsDiv 1 (c.form w) (g • divisorOfMultiset {R, R'}) := by
  classical
  have : Nonempty c.C := ⟨R⟩
  obtain ⟨w₀, hw₀K, hw₀⟩ : ∃ w ∈ K, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot] at hg
    omega)
  obtain ⟨Kd, hKd⟩ : ∃ Kd, c.IsDiv 1 (c.form w₀) Kd := by
    rcases Surf.IsMeromorphicTensor.zero_or_div (S := c.toSurf) (fun P => (c.form_hol w₀ P).merAt) with h | h
    · exfalso
      have e1 := hm w₀ w₀
      rw [Submodule.starProjection_eq_self_iff.mpr hw₀K] at e1
      have e2 : c.gram w₀ w₀ = 0 := by
        unfold Curve.gram
        rw [Surf.int_congr (k := fun _ => 0) (h.mono fun P hP => by simp [hP])]
        exact Surf.int_zero
      rw [e2, eq_comm, inner_self_eq_zero] at e1
      exact hw₀ e1
    · exact h
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  have hRR : Φ.V.PlacesRiemannRoch (g + 1) Kd := hg ▸ hc.rr Φ _ _ hKd
  obtain ⟨f, hf⟩ := Φ.onto X hX
  have hord : ∀ P, c.ord 0 (Φ.r f) P = c.ord 0 X P := fun P =>
    Surf.ord_congr (Surf.nhdsNE_le_cofinite P hf)
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h0 : c.ord 0 X R = ⊤ := by
      rw [← hord, Φ.r_zero]
      exact Surf.ord_eq_top_iff.mpr EventuallyEq.rfl
    rw [h1] at h0
    exact WithTop.coe_ne_top h0
  have hdv : ∀ P, (Φ.V.dv f P : WithTop ℤ) = c.ord 0 X P := fun P => by
    rw [← hord, (Φ.div f hf0).2 P]
  have hfR : Φ.V.dv f R = -1 := by
    have := hdv R
    rw [h1] at this
    exact_mod_cast this
  have hfR' : Φ.V.dv f R' = -1 := by
    have := hdv R'
    rw [h2] at this
    exact_mod_cast this
  have hfo : ∀ P, P ≠ R → P ≠ R' → 0 ≤ Φ.V.dv f P := fun P hP hP' => by
    have := h3 P hP hP'
    rw [← hdv P] at this
    exact_mod_cast this
  set B : c.C →₀ ℤ := divisorOfMultiset {R, R'} with hBdef
  have hBa : ∀ Q, B Q = (if Q = R then 1 else 0) + (if Q = R' then 1 else 0) := fun Q =>
    multisetDivisor_pair_apply R R' Q
  have hB : 0 ≤ B := fun Q => by
    rw [Finsupp.coe_zero, Pi.zero_apply, hBa]
    split_ifs <;> norm_num
  have hBR : B R = 1 := by rw [hBa]; simp [Ne.symm hR]
  have hfB : 0 ≤ Φ.V.dv f + B := fun Q => by
    rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, hBa]
    by_cases hQ : Q = R
    · subst hQ; simp [Ne.symm hR, hfR]
    by_cases hQ' : Q = R'
    · subst hQ'; simp [hR, hfR']
    simp only [hQ, hQ', ↓reduceIte, add_zero]
    exact hfo Q hQ hQ'
  have hl : g + 1 ≤ Φ.V.l (g • B) := succ_le_l_nsmul Φ.V hf0 hB hfB hfR hBR g
  have hdeg : (g • B).degree = 2 * ((g + 1 : ℕ) : ℤ) - 2 := by
    rw [map_nsmul, hBdef, multisetDivisor_degree]
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨h, hh0, hhD⟩ := Places.PlacesRiemannRoch.canonical Φ.V hRR hdeg hl
  obtain ⟨b, hbN, hbD, -⟩ := Φ.exists_tensor hKd hh0
  rw [hhD] at hbD
  have hbH : ∀ P, c.HolAt 1 b P := fun P => by
    refine hbN.2 P ?_
    rw [hbD.2 P]
    exact_mod_cast (show 0 ≤ (g • B) P from by
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact mul_nonneg (by positivity) (hB P))
  obtain ⟨w, hwK, hw⟩ := hc.forms b hbH
  exact ⟨w, hwK, hw ▸ hbD⟩



private theorem facts_of_divisors {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W}
    {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) :
    (∀ P, P = R ∨ P = σ R → c.ord 0 X P = (-1 : ℤ) ∧ c.ord 1 (c.del 0 X) P = (-2 : ℤ)) ∧
    (c.back c.toSurf σ 1 0 (c.del 0 X) =ᶠ[cofinite] c.del 0 X) ∧ ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 X P ∧
      X (σ P) = X P ∧ (σ P ≠ P → c.ord 1 (c.del 0 X) P = 0) ∧ (σ P = P → c.ord 1 (c.del 0 X) P = 1) ∧
      ∀ Q, Q ≠ R → Q ≠ σ R → X P = X Q → Q = P ∨ Q = σ P := by
  classical
  have hoff : ∀ P, P ≠ R → P ≠ σ R → σ P ≠ R ∧ σ P ≠ σ R := fun P hP hP' =>
    ⟨fun e => hP' (by rw [← e, h.invol]), fun e => hP (σ.injective e)⟩
  have hordsub : ∀ P, P ≠ R → P ≠ σ R → ∀ Q, c.ord 0 (fun Q => X Q - X P) Q =
      (((if Q = P then 1 else 0) + (if Q = σ P then 1 else 0) -
        ((if Q = R then 1 else 0) + (if Q = σ R then 1 else 0)) : ℤ) : WithTop ℤ) := by
    intro P hP hP' Q
    rw [(hd P hP hP').2 Q, Finsupp.coe_sub, Pi.sub_apply, multisetDivisor_pair_apply, multisetDivisor_pair_apply]
  have key : ∀ P, P ≠ R → P ≠ σ R → ∀ Q, Q ≠ R → Q ≠ σ R → c.ord 0 (fun Q => X Q - X P) Q =
      (((if Q = P then 1 else 0) + (if Q = σ P then 1 else 0) : ℤ) : WithTop ℤ) := by
    intro P hP hP' Q hQ hQ'
    rw [hordsub P hP hP' Q]
    simp [hQ, hQ']
  have hhol : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 X P := by
    intro P hP hP'
    refine hX.2 P (ord_nonneg_of_sub_const c.toSurf ((hd P hP hP').1 P) ?_)
    rw [key P hP hP' P hP hP']
    by_cases hh : σ P = P <;> simp [hh, Ne.symm]
  have hsub : ∀ P Q, Q ≠ R → Q ≠ σ R → c.HolAt 0 (fun Q' => X Q' - X P) Q := fun P Q hQ hQ' =>
    (hhol Q hQ hQ').sub (Surf.HolAt.const _)
  have hsym : ∀ P, P ≠ R → P ≠ σ R → X (σ P) = X P := by
    intro P hP hP'
    obtain ⟨h1, h2⟩ := hoff P hP hP'
    have hpos : (0 : WithTop ℤ) < c.ord 0 (fun Q => X Q - X P) (σ P) := by
      rw [key P hP hP' (σ P) h1 h2]
      by_cases hh : σ P = P <;> simp [hh]
    exact sub_eq_zero.mp ((hsub P (σ P) h1 h2).ord_pos_iff.mp hpos)
  obtain ⟨P₀, hP₀R, hP₀R'⟩ : ∃ P₀, P₀ ≠ R ∧ P₀ ≠ σ R := by
    obtain ⟨P₀, hP₀⟩ := (Set.toFinite ({R, σ R} : Set c.C)).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hP₀
    exact ⟨P₀, hP₀⟩
  have hpole : ∀ T, T = R ∨ T = σ R → c.ord 0 X T = (-1 : ℤ) ∧ c.ord 1 (c.del 0 X) T = (-2 : ℤ) := by
    intro T hT
    obtain ⟨h1, h2⟩ := hoff P₀ hP₀R hP₀R'
    have hm : c.ord 0 (fun Q => X Q - X P₀) T = ((-1 : ℤ) : WithTop ℤ) := by
      rw [hordsub P₀ hP₀R hP₀R' T]
      rcases hT with hT | hT <;> rw [hT]
      · simp [Ne.symm hP₀R, Ne.symm h1, Ne.symm hR]
      · simp [Ne.symm hP₀R', Ne.symm h2, hR]
    have hd2 : c.ord 1 (c.del 0 X) T = ((-2 : ℤ) : WithTop ℤ) := by
      rw [← del_sub_const c.toSurf X (X P₀), Surf.ord_del ((hd P₀ hP₀R hP₀R').1 T) hm (by norm_num)]
      norm_num
    refine ⟨?_, hd2⟩
    have hnh : ¬ c.HolAt 0 X T := fun hH => by
      have := hH.del.ord_nonneg
      rw [hd2] at this
      exact absurd (WithTop.coe_le_coe.mp this) (by norm_num)
    cases hXT : c.ord 0 X T using WithTop.recTopCoe with
    | top => exact absurd (hX.2 T (by rw [hXT]; exact le_top)) hnh
    | coe m =>
      by_cases hm0 : 0 ≤ m
      · exact absurd (hX.2 T (by rw [hXT]; exact_mod_cast hm0)) hnh
      · have h3 := Surf.ord_del (hX.1 T) hXT (by omega)
        rw [hd2] at h3
        have h4 : (-2 : ℤ) = m - 1 := by exact_mod_cast h3
        have h5 : m = -1 := by omega
        rw [h5]
  have hback : c.back c.toSurf σ 1 0 (c.del 0 X) =ᶠ[cofinite] c.del 0 X := by
    rw [← Surf.IsIso.del_back h.iso, Surf.IsIso.back_zero h.iso]
    filter_upwards [eventually_cofinite_ne R, eventually_cofinite_ne (σ R)] with P hP hP'
    apply Surf.del_congr
    filter_upwards [eventually_ne_nhds hP, eventually_ne_nhds hP'] with Q hQ hQ'
    exact hsym Q hQ hQ'
  refine ⟨hpole, hback, fun P hP hP' => ⟨hhol P hP hP', hsym P hP hP', fun hne => ?_, fun heq => ?_,
    fun Q hQ hQ' hPQ => ?_⟩⟩
  · have hk := key P hP hP' P hP hP'
    rw [← del_sub_const c.toSurf X (X P), Surf.ord_del ((hd P hP hP').1 P) (m := 1)
      (by rw [hk]; simp [Ne.symm hne]) (by norm_num)]
    norm_num
  · have hk := key P hP hP' P hP hP'
    rw [← del_sub_const c.toSurf X (X P), Surf.ord_del ((hd P hP hP').1 P) (m := 2)
      (by rw [hk]; simp [heq]) (by norm_num)]
    norm_num
  · have hpos := (hsub P Q hQ hQ').ord_pos_iff.mpr (by simp [hPQ])
    rw [key P hP hP' Q hQ hQ'] at hpos
    by_contra hne
    rw [not_or] at hne
    simp [hne.1, hne.2] at hpos

end AbcNumberFields.Torelli.TwoSimplePoles

namespace AbcNumberFields.Torelli

theorem involutionOddLemmas_holds : InvolutionOddLemmasOf := by
  intro _
  refine ⟨?_, ?_⟩
  · intro W _ _ _ Λ _ c K σ hm hc g hg R hR X hX h1 h2 h3
    exact TwoSimplePoles.exists_form_of_two_poles hm hc hg hR hX h1 h2 h3
  · intro W _ _ _ Λ _ c e σ h R hR X hX hd
    exact TwoSimplePoles.facts_of_divisors h hR hX hd

end AbcNumberFields.Torelli
