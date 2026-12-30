import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.FreeLieAlgebra.Basic

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

variable {K : Type*} [Field K] {m g : ℕ}

theorem of_wt {x : FreeAlgebraOnGenerators K m g} {e : ℕ} (hx : HasWt x e) {v : List (Gen m g)}
    (h : wordWt v ≠ e) : coeff x v = 0 := by
  by_contra h'
  exact h (hx v h')

theorem deriv_one (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g)
    (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y) : N 1 = 0 := by
  have h := hN 1 1
  rw [mul_one, mul_one, one_mul] at h
  calc N 1 = N 1 + N 1 - N 1 := by abel
    _ = N 1 - N 1 := by rw [← h]
    _ = 0 := sub_self _

theorem derivation_bracket (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g)
    (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y) (x y : FreeAlgebraOnGenerators K m g) :
    N (br x y) = br (N x) y + br x (N y) := by
  unfold br
  rw [map_sub, hN, hN]
  abel

theorem lowZero_deriv_mono (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g)
    (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y)
    (hNl : ∀ a, LowZero 3 (N (freeAlgebraLetter K a))) (l : List (Gen m g)) :
    LowZero (l.length + 2) (N (mono l)) := by
  induction l with
  | nil =>
    have h1 : mono (K := K) ([] : List (Gen m g)) = 1 := by simp [mono]
    rw [h1, deriv_one N hN]
    exact lowZero_zero _
  | cons a l ih =>
    have h1 : mono (K := K) (a :: l) = freeAlgebraLetter K a * mono l := by simp [mono]
    rw [h1, hN]
    refine lowZero_add (lowZero_mono (lowZero_mul (hNl a) (lowZero_mono_word l)) ?_)
      (lowZero_mono (lowZero_mul (lowZero_letter a) ih) ?_) <;> simp <;> omega

theorem lowZero_deriv (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g)
    (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y)
    (hNl : ∀ a, LowZero 3 (N (freeAlgebraLetter K a))) {k : ℕ} {x : FreeAlgebraOnGenerators K m g} (hx : LowZero k x) :
    LowZero (k + 2) (N x) := by
  rw [sum_mono x, map_sum]
  apply lowZero_sum
  intro w hw
  rw [map_smul]
  apply lowZero_smul
  apply lowZero_mono (lowZero_deriv_mono N hN hNl _)
  by_contra hlt
  have h0 := hx (FreeMonoid.toList w) (by omega)
  unfold coeff at h0
  rw [FreeMonoid.ofList_toList] at h0
  exact (Finsupp.mem_support_iff.mp hw) h0

theorem span_u_ind {P : FreeAlgebraOnGenerators K m g → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) x, P x → P (r • x)) (hu : ∀ i, P (freeAlgebraLetter K (.u i : Gen m g)))
    {y : FreeAlgebraOnGenerators K m g}
    (hy : y ∈ Submodule.span K (Set.range fun i : Fin g => freeAlgebraLetter K (.u i : Gen m g))) : P y := by
  induction hy using Submodule.span_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact hu i
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

theorem freeLieDerivationCore_holds [CharZero K]
    (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g) (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y)
    (hNlie : ∀ a : Gen m g, IsLie (N (freeAlgebraLetter K a)))
    (hNwt : ∀ a : Gen m g, HasWt (N (freeAlgebraLetter K a)) a.wt)
    (hLowerBlockUnipotentMaximalIdeal : ∀ (a : Gen m g) (v : List (Gen m g)), v.length ≤ 2 → coeff (N (freeAlgebraLetter K a)) v = 0)
    (hd : ∀ (a b : Gen m g) (i j : Fin g),
      coeff (N (freeAlgebraLetter K a)) [b, .u i, .u j] + coeff (N (freeAlgebraLetter K a)) [b, .u j, .u i] = 0)
    (β : Fin (m + 1) → FreeAlgebraOnGenerators K m g) (hβlie : ∀ c, IsLie (β c))
    (hβwt : ∀ c, HasWt (β c) 0)
    (γ : Fin m → FreeAlgebraOnGenerators K m g)
    (hγ : ∀ c, γ c ∈ Submodule.span K (Set.range fun i : Fin g => freeAlgebraLetter K (.u i : Gen m g)))
    (ρ : FreeAlgebraOnGenerators K m g) (hρlie : IsLie ρ) (hρwt : HasWt ρ 1)
    (hρlow : ∀ v : List (Gen m g), v.length ≤ 2 → coeff ρ v = 0)
    (hcusp : ∀ c : Fin m, EqLow (N (freeAlgebraLetter K (.xi c))) (br (freeAlgebraLetter K (.xi c)) (β c.castSucc)))
    (hlast : EqLow (N (lastCusp γ ρ)) (br (lastCusp γ ρ) (β (Fin.last m))))
    (c₀ : Fin (m + 1)) (hc₀ : β c₀ = 0) :
    (∀ (a : Gen m g) (v : List (Gen m g)), v.length = 3 → coeff (N (freeAlgebraLetter K a)) v = 0) ∧
    (∀ (c : Fin (m + 1)) (v : List (Gen m g)), v.length ≤ 2 → coeff (β c) v = 0) := by
  classical
  have hNl3 : ∀ a, LowZero 3 (N (freeAlgebraLetter K a)) := fun a v hv => hLowerBlockUnipotentMaximalIdeal a v (by omega)
  have hN0 : ∀ a, coeff (N (freeAlgebraLetter K a)) [] = 0 := fun a => hLowerBlockUnipotentMaximalIdeal a [] (by simp)
  have hN1 : ∀ a x, coeff (N (freeAlgebraLetter K a)) [x] = 0 := fun a x => hLowerBlockUnipotentMaximalIdeal a [x] (by simp)
  have hN2 : ∀ a x y, coeff (N (freeAlgebraLetter K a)) [x, y] = 0 := fun a x y => hLowerBlockUnipotentMaximalIdeal a [x, y] (by simp)
  have hβ0 : ∀ c, coeff (β c) [] = 0 := fun c => (isLie_ids (hβlie c)).1
  have hβxis : ∀ c c' v, coeff (β c) (.xi c' :: v) = 0 := fun c c' v =>
    of_wt (hβwt c) (by simp [wordWt, Gen.wt])
  have hβws : ∀ c j v, coeff (β c) (.w j :: v) = 0 := fun c j v =>
    of_wt (hβwt c) (by simp [wordWt, Gen.wt])
  have hβxi : ∀ c c', coeff (β c) [.xi c'] = 0 := fun c c' => hβxis c c' []
  have hβw : ∀ c j, coeff (β c) [.w j] = 0 := fun c j => hβws c j []
  have hρl3 : LowZero 3 ρ := fun v hv => hρlow v (by omega)
  have hNρ : LowZero 5 (N ρ) := lowZero_deriv N hN hNl3 hρl3
  have hγv : ∀ c v, (∀ i, v ≠ [.u i]) → coeff (γ c) v = 0 := by
    intro c v hv
    refine span_u_ind (P := fun y => coeff y v = 0) (wordCoeff_zero₃ v) ?_ ?_ ?_ (hγ c)
    · intro x y hx hy; rw [wordCoeff_add₃, hx, hy, add_zero]
    · intro r x hx; rw [wordCoeff_smul₃, hx, mul_zero]
    · intro i; rw [wordCoeff_letter₂, if_neg (hv i)]
  have hγ1 : ∀ c, LowZero 1 (γ c) := fun c v hv =>
    hγv c v (by intro i h; subst h; simp at hv)
  have hγN : ∀ k, (∀ i, LowZero k (N (freeAlgebraLetter K (.u i : Gen m g)))) → ∀ c, LowZero k (N (γ c)) := by
    intro k hk c
    refine span_u_ind (P := fun y => LowZero k (N y)) ?_ ?_ ?_ hk (hγ c)
    · simp only [map_zero]; exact lowZero_zero k
    · intro x y hx hy; simp only [map_add] at hx hy ⊢; exact lowZero_add hx hy
    · intro r x hx; simp only [map_smul] at hx ⊢; exact lowZero_smul r hx
  have hC : ∀ i (v : List (Gen m g)), v.length = 3 → coeff (N (freeAlgebraLetter K (.u i))) v = 0 := by
    intro i v hv
    obtain ⟨-, -, hsh⟩ := isLie_ids (hNlie (.u i))
    rcases v with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hv
    cases x <;> cases y <;> cases z <;>
      first
      | (apply of_wt (hNwt _); simp [wordWt, Gen.wt]; done)
      | skip
    rename_i a b c
    have h1 := hsh (.u a) (.u b) (.u c)
    have h2 := hd (.u i) (.u b) a c
    linear_combination h1 - h2
  have hNu4 : ∀ i, LowZero 4 (N (freeAlgebraLetter K (.u i : Gen m g))) := by
    intro i v hv
    by_cases h3 : v.length = 3
    · exact hC i v h3
    · exact hLowerBlockUnipotentMaximalIdeal _ v (by omega)
  have hΩ2 : LowZero 2 ((∑ i : Fin g, br (freeAlgebraLetter K (.w i : Gen m g)) (freeAlgebraLetter K (.u i : Gen m g)))
        + ∑ c : Fin m, br (freeAlgebraLetter K (.xi c : Gen m g)) (γ c)) :=
    lowZero_add (lowZero_sum _ _ fun i _ => lowZero_bracket (lowZero_letter _) (lowZero_letter _))
      (lowZero_sum _ _ fun c _ => lowZero_bracket (lowZero_letter _) (hγ1 c))
  have hX0 : coeff (lastCusp γ ρ) [] = 0 := by
    unfold lastCusp
    rw [wordCoeff_add₃, wordCoeff_sub₃, wordCoeff_neg₃, wordCoeff_sum₂, hΩ2 [] (by simp), hρlow [] (by simp)]
    simp [wordCoeff_letter₂]
  have hX1 : ∀ a, coeff (lastCusp γ ρ) [a] = -∑ c : Fin m, coeff (freeAlgebraLetter K (.xi c : Gen m g)) [a] := by
    intro a
    unfold lastCusp
    rw [wordCoeff_add₃, wordCoeff_sub₃, wordCoeff_neg₃, wordCoeff_sum₂, hΩ2 [a] (by simp), hρlow [a] (by simp)]
    ring
  have hNX : N (lastCusp γ ρ) = -(∑ c : Fin m, N (freeAlgebraLetter K (.xi c : Gen m g)))
      - ((∑ i : Fin g, (br (N (freeAlgebraLetter K (.w i : Gen m g))) (freeAlgebraLetter K (.u i : Gen m g))
            + br (freeAlgebraLetter K (.w i : Gen m g)) (N (freeAlgebraLetter K (.u i : Gen m g)))))
        + ∑ c : Fin m, (br (N (freeAlgebraLetter K (.xi c : Gen m g))) (γ c)
            + br (freeAlgebraLetter K (.xi c : Gen m g)) (N (γ c)))) + N ρ := by
    simp only [lastCusp, map_add, map_sub, map_neg, map_sum, derivation_bracket N hN]
  have hNΩ4 : LowZero 4 ((∑ i : Fin g, (br (N (freeAlgebraLetter K (.w i : Gen m g))) (freeAlgebraLetter K (.u i : Gen m g))
            + br (freeAlgebraLetter K (.w i : Gen m g)) (N (freeAlgebraLetter K (.u i : Gen m g)))))
        + ∑ c : Fin m, (br (N (freeAlgebraLetter K (.xi c : Gen m g))) (γ c)
            + br (freeAlgebraLetter K (.xi c : Gen m g)) (N (γ c)))) :=
    lowZero_add
      (lowZero_sum _ _ fun i _ => lowZero_add (lowZero_bracket (hNl3 _) (lowZero_letter _))
        (lowZero_bracket (lowZero_letter _) (hNl3 _)))
      (lowZero_sum _ _ fun c _ => lowZero_add (lowZero_bracket (hNl3 _) (hγ1 c))
        (lowZero_bracket (lowZero_letter _) (hγN 3 (fun i => hNl3 _) c)))
  have hNX3 : ∀ v : List (Gen m g), v.length ≤ 3 →
      coeff (N (lastCusp γ ρ)) v = -∑ c : Fin m, coeff (N (freeAlgebraLetter K (.xi c : Gen m g))) v := by
    intro v hv
    rw [hNX, wordCoeff_add₃, wordCoeff_sub₃, wordCoeff_neg₃, wordCoeff_sum₂, hNΩ4 v (by omega), hNρ v (by omega)]
    ring
  have hA : ∀ c a, coeff (β c) [a] = 0 := by
    intro c a
    cases a with
    | xi c' => exact hβxi c c'
    | w j => exact hβw c j
    | u j =>
      induction c using Fin.lastCases with
      | cast c' =>
        have h := hcusp c' [.xi c', .u j] (by simp)
        rw [hN2] at h
        simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hβxi] at h
        linear_combination -h
      | last =>
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          have : c₀ = Fin.last 0 := Fin.ext (by have := c₀.isLt; simp at this ⊢)
          rw [← this, hc₀, wordCoeff_zero₃]
        · have h := hlast [.xi ⟨0, hm⟩, .u j] (by simp)
          rw [hNX3 _ (by simp)] at h
          simp [hN2, br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hβxi, hX0, hX1] at h
          exact h
  have hβuu : ∀ (c' : Fin m) i k,
      coeff (β c'.castSucc) [.u i, .u k] = coeff (β (Fin.last m)) [.u i, .u k] := by
    intro c' i k
    have h1 := hlast [.xi c', .u i, .u k] (by simp)
    rw [hNX3 _ (by simp)] at h1
    have h2 : ∀ c'' : Fin m, coeff (N (freeAlgebraLetter K (.xi c''))) [.xi c', .u i, .u k] =
        if c' = c'' then coeff (β c'.castSucc) [.u i, .u k] else 0 := by
      intro c''
      rw [hcusp c'' _ (by simp)]
      by_cases h : c' = c''
      · subst h; simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hA]
      · simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hA, h]
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hA, hX0, hX1, hβxis] at h1
    linear_combination h1
  have hβuu0 : ∀ c i k, coeff (β c) [.u i, .u k] = 0 := by
    have hlast0 : ∀ i k, coeff (β (Fin.last m)) [.u i, .u k] = 0 := by
      intro i k
      cases c₀ using Fin.lastCases with
      | last => rw [hc₀, wordCoeff_zero₃]
      | cast c1 => rw [← hβuu c1, hc₀, wordCoeff_zero₃]
    intro c i k
    cases c using Fin.lastCases with
    | last => exact hlast0 i k
    | cast c' => rw [hβuu]; exact hlast0 i k
  have hB : ∀ c (v : List (Gen m g)), v.length ≤ 2 → coeff (β c) v = 0 := by
    intro c v hv
    rcases v with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact hβ0 c
    · exact hA c x
    · cases x <;> cases y <;>
        first
        | exact hβuu0 c _ _
        | (apply of_wt (hβwt c); simp [wordWt, Gen.wt]; done)
    · simp at hv
  have hβ3 : ∀ c, LowZero 3 (β c) := fun c v hv => hB c v (by omega)
  have hNxi4 : ∀ c' : Fin m, LowZero 4 (N (freeAlgebraLetter K (.xi c' : Gen m g))) := by
    intro c' v hv
    by_cases h3 : v.length = 3
    · rw [hcusp c' v (by omega)]
      exact lowZero_bracket (lowZero_letter _) (hβ3 _) v (by omega)
    · exact hLowerBlockUnipotentMaximalIdeal _ v (by omega)
  have hNX4 : ∀ v : List (Gen m g), v.length = 4 → coeff (N (lastCusp γ ρ)) v =
      -∑ c : Fin m, coeff (N (freeAlgebraLetter K (.xi c : Gen m g))) v
        - ∑ i : Fin g, coeff (br (N (freeAlgebraLetter K (.w i : Gen m g))) (freeAlgebraLetter K (.u i : Gen m g))) v := by
    intro v hv
    rw [hNX]
    simp only [wordCoeff_add₃, wordCoeff_sub₃, wordCoeff_neg₃, wordCoeff_sum₂]
    rw [hNρ v (by omega)]
    have e1 : ∀ i : Fin g, coeff (br (freeAlgebraLetter K (.w i : Gen m g)) (N (freeAlgebraLetter K (.u i : Gen m g)))) v = 0 :=
      fun i => lowZero_bracket (lowZero_letter _) (hNu4 i) v (by omega)
    have e2 : ∀ c : Fin m, coeff (br (N (freeAlgebraLetter K (.xi c : Gen m g))) (γ c)) v = 0 :=
      fun c => lowZero_bracket (hNxi4 c) (hγ1 c) v (by omega)
    have e3 : ∀ c : Fin m, coeff (br (freeAlgebraLetter K (.xi c : Gen m g)) (N (γ c))) v = 0 :=
      fun c => lowZero_bracket (lowZero_letter _) (hγN 4 hNu4 c) v (by omega)
    simp only [e1, e2, e3, add_zero, Finset.sum_const_zero]
  have hwterm : ∀ (h : Gen m g), h.wt = 1 → ∀ (i j k i' : Fin g),
      coeff (br (N (freeAlgebraLetter K (.w i' : Gen m g))) (freeAlgebraLetter K (.u i' : Gen m g))) [h, .u i, .u j, .u k] =
        if k = i' then coeff (N (freeAlgebraLetter K (.w i'))) [h, .u i, .u j] else 0 := by
    intro h hh i j k i'
    by_cases hk : k = i'
    · subst hk
      simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hN0, hN1, hN2]
      rintro rfl
      simp [Gen.wt] at hh
    · simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hN0, hN1, hN2, hk]
      rintro rfl
      simp [Gen.wt] at hh
  have hXw : ∀ j', coeff (lastCusp γ ρ) [.w j'] = 0 := by
    intro j'; rw [hX1]; simp [wordCoeff_letter₂]
  have hXxi : ∀ c, coeff (lastCusp γ ρ) [.xi c] = -1 := by
    intro c; rw [hX1]; simp [wordCoeff_letter₂]
  have hRHS : ∀ (h : Gen m g), h.wt = 1 → ∀ i j k,
      coeff (br (lastCusp γ ρ) (β (Fin.last m))) [h, .u i, .u j, .u k] =
        coeff (lastCusp γ ρ) [h] * coeff (β (Fin.last m)) [.u i, .u j, .u k] := by
    intro h hh i j k
    have hβh : ∀ c v, coeff (β c) (h :: v) = 0 := fun c v =>
      of_wt (hβwt c) (by simp [wordWt, hh])
    simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, hX0, hβ0, hA, hβuu0, hβh]
  have hxiterm : ∀ (h : Gen m g), h.wt = 1 → ∀ (c : Fin m) (i j k : Fin g),
      coeff (N (freeAlgebraLetter K (.xi c))) [h, .u i, .u j, .u k] =
        if h = .xi c then coeff (β c.castSucc) [.u i, .u j, .u k] else 0 := by
    intro h hh c i j k
    have hβh : ∀ c v, coeff (β c) (h :: v) = 0 := fun c v =>
      of_wt (hβwt c) (by simp [wordWt, hh])
    rw [hcusp c _ (by simp)]
    by_cases e : h = .xi c
    · subst e; simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hA, hβuu0]
    · simp [br, wordCoeff_sub₃, wordCoeff_mul₃, Finset.sum_range_succ, wordCoeff_letter₂, hβ0, hA, hβuu0, e, hβh]
  have hDeq : ∀ (h : Gen m g), h.wt = 1 → ∀ i j k,
      -(∑ c : Fin m, if h = .xi c then coeff (β c.castSucc) [.u i, .u j, .u k] else 0)
        - coeff (N (freeAlgebraLetter K (.w k))) [h, .u i, .u j] =
        coeff (lastCusp γ ρ) [h] * coeff (β (Fin.last m)) [.u i, .u j, .u k] := by
    intro h hh i j k
    have h1 := hlast [h, .u i, .u j, .u k] (by simp)
    rw [hNX4 _ (by simp), hRHS h hh] at h1
    simp only [hxiterm h hh, hwterm h hh, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    exact h1
  have hD1 : ∀ k (h : Gen m g), h.wt = 1 → ∀ i j, coeff (N (freeAlgebraLetter K (.w k))) [h, .u i, .u j] = 0 := by
    have hw : ∀ k j' i j : Fin g, coeff (N (freeAlgebraLetter K (.w k))) [.w j', .u i, .u j] = 0 := by
      intro k j' i j
      have e := hDeq (.w j') rfl i j k
      simp [hXw] at e
      exact e
    have hxi : ∀ (k : Fin g) (c : Fin m) (i j : Fin g), coeff (N (freeAlgebraLetter K (.w k))) [.xi c, .u i, .u j] =
        coeff (β (Fin.last m)) [.u i, .u j, .u k] - coeff (β c.castSucc) [.u i, .u j, .u k] := by
      intro k c i j
      have e := hDeq (.xi c) rfl i j k
      simp [hXxi] at e
      linear_combination -e
    have hl : ∀ (c : Fin m) (i j k : Fin g), coeff (β (Fin.last m)) [.u i, .u j, .u k]
        - coeff (β c.castSucc) [.u i, .u j, .u k] = 0 := by
      intro c i j k
      have e1 := hd (.w j) (.xi c) k i
      rw [hxi, hxi] at e1
      have s1 := (isLie_ids (hβlie (Fin.last m))).2.2 (.u k) (.u i) (.u j)
      have s2 := (isLie_ids (hβlie c.castSucc)).2.2 (.u k) (.u i) (.u j)
      linear_combination s1 - s2 - e1
    intro k h hh i j
    cases h with
    | xi c => rw [hxi]; exact hl c i j k
    | w j' => exact hw k j' i j
    | u _ => simp [Gen.wt] at hh
  have hD : ∀ k (v : List (Gen m g)), v.length = 3 → coeff (N (freeAlgebraLetter K (.w k))) v = 0 := by
    intro k v hv
    obtain ⟨-, -, hsh⟩ := isLie_ids (hNlie (.w k))
    have hmid : ∀ (h : Gen m g), h.wt = 1 → ∀ a b,
        coeff (N (freeAlgebraLetter K (.w k))) [.u a, h, .u b] = 0 := by
      intro h hh a b
      have e := hsh (.u a) h (.u b)
      rw [hD1 k h hh a b, hD1 k h hh b a] at e
      simpa using e
    have hend : ∀ (h : Gen m g), h.wt = 1 → ∀ a b,
        coeff (N (freeAlgebraLetter K (.w k))) [.u a, .u b, h] = 0 := by
      intro h hh a b
      have e := hsh h (.u a) (.u b)
      rw [hD1 k h hh a b, hmid h hh a b] at e
      simpa using e
    rcases v with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hv
    cases x <;> cases y <;> cases z <;>
      first
      | exact hD1 k _ rfl _ _
      | exact hmid _ rfl _ _
      | exact hend _ rfl _ _
      | (apply of_wt (hNwt _); simp [wordWt, Gen.wt]; done)
  refine ⟨fun a v hv => ?_, hB⟩
  cases a with
  | xi c => exact hNxi4 c v (by omega)
  | w k => exact hD k v hv
  | u i => exact hC i v hv

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie
