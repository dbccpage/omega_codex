import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.Defs

open Complex Matrix

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

def towerEvaluation (X : Tow Φ K N) (τ : Φ.T) : X.S →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp X.S.subtype

theorem rootOfUnity_pow_eq_of_towerEvaluation_eq (X : Tow Φ K N) (τ : Φ.T) {u v : ℕ}
    (h : towerEvaluation X τ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ u) = towerEvaluation X τ (⟨_, X.rootOfUnity_mem₃⟩ ^ v)) :
    (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ u = ⟨_, X.rootOfUnity_mem₃⟩ ^ v := by
  rw [map_pow, map_pow] at h
  apply Subtype.ext; funext τ'
  simp only [SubmonoidClass.coe_pow, Pi.pow_apply]
  exact h

theorem rootOfUnity_pow_eq_one_of_aut_fixes (X : Tow Φ K N) (hT : Φ.T.Nonempty) (σ : X.G) (u : Fin (g + g) → ℤ) (e : ℕ)
    (h : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = ⟨_, X.fibreDerivative_mem u i 0⟩)
    (he : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e * ⟨_, X.fibreDerivative_mem u i 0⟩) :
    (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e = 1 := by
  obtain ⟨τ, hτ⟩ := hT
  obtain ⟨i, hi⟩ := ((X.sep ℂ (towerEvaluation X ⟨τ, hτ⟩)).2.2 u).1
  have h2 : towerEvaluation X ⟨τ, hτ⟩ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e) * towerEvaluation X ⟨τ, hτ⟩ ⟨_, X.fibreDerivative_mem u i 0⟩ =
      towerEvaluation X ⟨τ, hτ⟩ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ 0) * towerEvaluation X ⟨τ, hτ⟩ ⟨_, X.fibreDerivative_mem u i 0⟩ := by
    rw [← map_mul, ← map_mul, ← he i, h i, pow_zero, one_mul]
  have h3 := rootOfUnity_pow_eq_of_towerEvaluation_eq X ⟨τ, hτ⟩ (mul_right_cancel₀ hi h2)
  rwa [pow_zero] at h3

theorem eq_one_of_mul_eq_sq_recurrence {M : Type} [CommMonoid M] (f : ℤ → M) (h0 : f 0 = 1) (h1 : f 1 = 1)
    (hr : ∀ k, f (k + 1) * f (k - 1) = f k ^ 2) : ∀ k, f k = 1 := by
  have hp : ∀ k : ℕ, f k = 1 ∧ f ((k : ℤ) + 1) = 1 := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero, zero_add]; exact ⟨h0, h1⟩
    | succ k ih =>
      push_cast
      refine ⟨ih.2, ?_⟩
      have := hr ((k : ℤ) + 1)
      rw [add_sub_cancel_right, ih.1, ih.2, one_pow, mul_one] at this
      exact this
  have hn : ∀ k : ℕ, f (-(k : ℤ)) = 1 ∧ f (-(k : ℤ) + 1) = 1 := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero, neg_zero, zero_add]; exact ⟨h0, h1⟩
    | succ k ih =>
      push_cast
      have e1 : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      have e2 : -(k : ℤ) - 1 = -((k : ℤ) + 1) := by ring
      refine ⟨?_, by rw [e1]; exact ih.1⟩
      have := hr (-(k : ℤ))
      rw [e2, ih.2, ih.1, one_mul, one_pow] at this
      exact this
  intro k
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact (hp m).1
  · exact (hn m).1

theorem eq_one_of_mul_eq_sq_recurrence_pi {M : Type} [CommMonoid M] {d : ℕ} (η : (Fin d → ℤ) → M)
    (h01 : ∀ u, (∀ t, u t = 0 ∨ u t = 1) → η u = 1)
    (hr : ∀ u s, η (u + Pi.single s 1) * η (u - Pi.single s 1) = η u ^ 2) : ∀ u, η u = 1 := by
  have key : ∀ F : Finset (Fin d), ∀ u, (∀ t ∉ F, u t = 0 ∨ u t = 1) → η u = 1 := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · exact fun u hu => h01 u fun t => hu t (by simp)
    · intro s F hs ih u hu
      have hb : ∀ c : ℤ, (c = 0 ∨ c = 1) → η (Function.update u s c) = 1 := by
        intro c hc
        apply ih
        intro t ht
        by_cases hts : t = s
        · subst hts; simpa using hc
        · rw [Function.update_of_ne hts]; exact hu t (by simp [hts, ht])
      have hf := eq_one_of_mul_eq_sq_recurrence (fun k => η (Function.update u s k)) (hb 0 (.inl rfl)) (hb 1 (.inr rfl)) ?_ (u s)
      · simpa using hf
      · intro k
        have e1 : Function.update u s (k + 1) = Function.update u s k + Pi.single s 1 := by
          funext t
          by_cases hts : t = s
          · subst hts; simp
          · simp [Function.update_of_ne hts, hts]
        have e2 : Function.update u s (k - 1) = Function.update u s k - Pi.single s 1 := by
          funext t
          by_cases hts : t = s
          · subst hts; simp
          · simp [Function.update_of_ne hts, hts]
        show η (Function.update u s (k + 1)) * η (Function.update u s (k - 1)) = η (Function.update u s k) ^ 2
        rw [e1, e2]
        exact hr _ s
  exact fun u => key Finset.univ u (by simp)

theorem Tow.zeta_pow₂ (X : Tow Φ K N) (hN : N ≠ 0) : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ N = 1 := by
  apply Subtype.ext; funext τ
  simp only [SubmonoidClass.coe_pow, Pi.pow_apply, OneMemClass.coe_one, Pi.one_apply]
  unfold MumfordTateTateForms.ee
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have : (N : ℂ) * (2 * ↑Real.pi * I * ((1 / N : ℝ) : ℂ)) = 2 * Real.pi * I := by
    push_cast; field_simp
  rw [this, Complex.exp_two_pi_mul_I]

theorem Tow.fix_r (X : Tow Φ K N) (hT : Φ.T.Nonempty) (σ : X.G) (m : Fin (g + g) → ℤ)
    (h : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem m i 0⟩ = ⟨_, X.fibreDerivative_mem m i 0⟩) : X.r σ *ᵥ (fun s => (m s : ZMod N)) = fun s => (m s : ZMod N) := by
  obtain ⟨τ, hτ⟩ := hT
  have hm' : (fun s => ((((X.r σ *ᵥ fun s => (m s : ZMod N)) s).cast : ℤ) : ZMod N)) = X.r σ *ᵥ fun s => (m s : ZMod N) := by
    funext s; exact ZMod.intCast_zmod_cast _
  obtain ⟨e, he⟩ := X.law σ m _ hm'
  have key := ((X.sep ℂ (towerEvaluation X ⟨τ, hτ⟩)).2.2 m).2 _ (towerEvaluation X ⟨τ, hτ⟩ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e)) fun i => by
    rw [← map_mul, ← he i 0, h i]
  funext s
  exact (congrFun hm' s).symm.trans (key s).symm

theorem Tow.phase (X : Tow Φ K N) (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hN : N ≠ 0) (σ : X.G) (m m' : Fin (g + g) → ℤ) (a b c d : ℕ)
    (ha : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem (m + m') i 0⟩ = ⟨_, X.rootOfUnity_mem₃⟩ ^ a * ⟨_, X.fibreDerivative_mem (m + m') i 0⟩)
    (hb : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem (m - m') i 0⟩ = ⟨_, X.rootOfUnity_mem₃⟩ ^ b * ⟨_, X.fibreDerivative_mem (m - m') i 0⟩)
    (hc : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem m i 0⟩ = ⟨_, X.rootOfUnity_mem₃⟩ ^ c * ⟨_, X.fibreDerivative_mem m i 0⟩)
    (hd : ∀ i, σ.1 ⟨_, X.fibreDerivative_mem m' i 0⟩ = ⟨_, X.rootOfUnity_mem₃⟩ ^ d * ⟨_, X.fibreDerivative_mem m' i 0⟩) :
    (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (a + b) = ⟨_, X.rootOfUnity_mem₃⟩ ^ (2 * c + 2 * d) := by
  obtain ⟨τ, hτ⟩ := hT
  obtain ⟨cf, hcf, hrel⟩ := hR
  have hA := (hrel N hN).add m m'
  obtain ⟨i, hi⟩ := ((X.sep ℂ (towerEvaluation X ⟨τ, hτ⟩)).2.2 (m + m')).1
  obtain ⟨j, hj⟩ := ((X.sep ℂ (towerEvaluation X ⟨τ, hτ⟩)).2.2 (m - m')).1
  have hfix : ∀ p, σ.1 ⟨cf.ad i j p, X.le (hcf.2.2.2.1 i j p)⟩ = ⟨cf.ad i j p, X.le (hcf.2.2.2.1 i j p)⟩ :=
    fun p => (X.fixed _).2 (hcf.2.2.2.1 i j p) σ.1 σ.2
  have hS : (⟨_, X.fibreDerivative_mem (m + m') i 0⟩ : X.S) * ⟨_, X.fibreDerivative_mem (m - m') j 0⟩ =
      ∑ p, ⟨cf.ad i j p, X.le (hcf.2.2.2.1 i j p)⟩ * (⟨_, X.fibreDerivative_mem m p.1 0⟩ * ⟨_, X.fibreDerivative_mem m p.2.1 0⟩ *
        (⟨_, X.fibreDerivative_mem m' p.2.2.1 0⟩ * ⟨_, X.fibreDerivative_mem m' p.2.2.2 0⟩)) := by
    apply Subtype.ext
    push_cast
    exact hA i j
  have h3 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (a + b) * ((⟨_, X.fibreDerivative_mem (m + m') i 0⟩ : X.S) * ⟨_, X.fibreDerivative_mem (m - m') j 0⟩) =
      (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (2 * c + 2 * d) * ((⟨_, X.fibreDerivative_mem (m + m') i 0⟩ : X.S) * ⟨_, X.fibreDerivative_mem (m - m') j 0⟩) := by
    calc _ = σ.1 ((⟨_, X.fibreDerivative_mem (m + m') i 0⟩ : X.S) * ⟨_, X.fibreDerivative_mem (m - m') j 0⟩) := by
            rw [map_mul, ha i, hb j]; ring
      _ = _ := by rw [hS]
      _ = ∑ p, ⟨cf.ad i j p, X.le (hcf.2.2.2.1 i j p)⟩ * ((⟨_, X.rootOfUnity_mem₃⟩ ^ c * ⟨_, X.fibreDerivative_mem m p.1 0⟩) *
            (⟨_, X.rootOfUnity_mem₃⟩ ^ c * ⟨_, X.fibreDerivative_mem m p.2.1 0⟩) * ((⟨_, X.rootOfUnity_mem₃⟩ ^ d * ⟨_, X.fibreDerivative_mem m' p.2.2.1 0⟩) *
            (⟨_, X.rootOfUnity_mem₃⟩ ^ d * ⟨_, X.fibreDerivative_mem m' p.2.2.2 0⟩))) := by
            simp only [map_sum, map_mul, hfix, hc, hd]
      _ = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (2 * c + 2 * d) * ∑ p, ⟨cf.ad i j p, X.le (hcf.2.2.2.1 i j p)⟩ *
            (⟨_, X.fibreDerivative_mem m p.1 0⟩ * ⟨_, X.fibreDerivative_mem m p.2.1 0⟩ * (⟨_, X.fibreDerivative_mem m' p.2.2.1 0⟩ * ⟨_, X.fibreDerivative_mem m' p.2.2.2 0⟩)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by rw [hS]
  have h4 := congrArg (towerEvaluation X ⟨τ, hτ⟩) h3
  simp only [map_mul] at h4
  exact rootOfUnity_pow_eq_of_towerEvaluation_eq X ⟨τ, hτ⟩ (mul_right_cancel₀ (mul_ne_zero hi hj) h4)

theorem Tow.fix_top (X : Tow Φ K N) (hR : RelAll Φ K) (hN : N ≠ 0) (σ : X.G) : X.Fix N σ := by
  obtain ⟨cf, hcf, hrel⟩ := hR
  rintro (_ | ⟨x, i⟩)
  · simp only [Tow.W]
    rw [X.zeta_pow₂ hN, map_one]
  · refine (X.fixed _).2 ?_ σ.1 σ.2
    show dz Φ N _ i 0 ∈ RegK Φ K
    have key : dz Φ N ((N : ℤ) • fun s => ((x s : ℕ) : ℤ)) i 0 ∈ RegK Φ K := by
      rw [congrFun (congrFun ((hrel N hN).top _) i) 0, (hrel N hN).zero.1 i]
      exact hcf.1 i
    convert key using 2

theorem aut_fixes_thetaJet_of_zero_or_one (X : Tow Φ K N) (σ : X.G) (h : X.Fix 1 σ) (u : Fin (g + g) → ℤ) (hu : ∀ t, u t = 0 ∨ u t = 1)
    (i : Φ.ι) : σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = ⟨_, X.fibreDerivative_mem u i 0⟩ := by
  have hx := h (some (fun t => if u t = 0 then 0 else 1, i))
  have hW : X.W 1 (some (fun t => if u t = 0 then 0 else 1, i)) = ⟨_, X.fibreDerivative_mem u i 0⟩ := by
    apply Subtype.ext
    show dz Φ N _ i 0 = dz Φ N u i 0
    congr 1
    funext s
    rcases hu s with h' | h' <;> simp [h']
  rw [hW] at hx
  exact hx

theorem towerRep_eq_one_of_fix_one (X : Tow Φ K N) (hT : Φ.T.Nonempty) (σ : X.G) (h : X.Fix 1 σ) : X.r σ = 1 := by
  ext a b
  have hb := X.fix_r hT σ (Pi.single b 1) (aut_fixes_thetaJet_of_zero_or_one X σ h _ fun t => by by_cases htb : t = b <;> simp [htb])
  have hcast : (fun s => (((Pi.single b (1 : ℤ) : Fin (g + g) → ℤ) s : ℤ) : ZMod N)) = Pi.single b 1 := by
    funext s; by_cases hsb : s = b <;> simp [hsb]
  rw [hcast, Matrix.mulVec_single_one] at hb
  have := congrFun hb a
  simpa [Matrix.one_apply, Pi.single_apply] using this

theorem aut_fixes_thetaJet_of_fix_one (X : Tow Φ K N) (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hN : N ≠ 0) (σ : X.G)
    (h : X.Fix 1 σ) (u : Fin (g + g) → ℤ) (i : Φ.ι) : σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = ⟨_, X.fibreDerivative_mem u i 0⟩ := by
  have hr1 := towerRep_eq_one_of_fix_one X hT σ h
  have hlaw : ∀ u : Fin (g + g) → ℤ, ∃ e : ℕ, ∀ i,
      σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e * ⟨_, X.fibreDerivative_mem u i 0⟩ := by
    intro u
    obtain ⟨e, he⟩ := X.law σ u u (by rw [hr1, Matrix.one_mulVec])
    exact ⟨e, fun i => he i 0⟩
  choose e he using hlaw
  have hall : ∀ u, (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e u = 1 := by
    refine eq_one_of_mul_eq_sq_recurrence_pi (fun u => (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e u)
      (fun u hu => rootOfUnity_pow_eq_one_of_aut_fixes X hT σ u _ (aut_fixes_thetaJet_of_zero_or_one X σ h u hu) (he u)) ?_
    intro u s
    have hd1 := rootOfUnity_pow_eq_one_of_aut_fixes X hT σ (Pi.single s 1) _
      (aut_fixes_thetaJet_of_zero_or_one X σ h _ fun t => by by_cases hts : t = s <;> simp [hts]) (he _)
    have hph := X.phase hT hR hN σ u (Pi.single s 1) _ _ _ _ (he _) (he _) (he _) (he _)
    show (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e (u + Pi.single s 1) * (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e (u - Pi.single s 1) =
      ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e u) ^ 2
    rw [← pow_add, hph, pow_add, pow_mul', pow_mul', hd1, one_pow, mul_one]
  rw [he u i, hall u, one_mul]

theorem aut_apply_eq_self_of_fixes_generators (X : Tow Φ K N) (hS : X.S = LevelRing Φ K N) (σ : X.G)
    (hz : σ.1 ⟨_, X.rootOfUnity_mem₃⟩ = ⟨_, X.rootOfUnity_mem₃⟩) (hY : ∀ u i, σ.1 ⟨_, X.fibreDerivative_mem u i 0⟩ = ⟨_, X.fibreDerivative_mem u i 0⟩)
    (f : X.S) : σ.1 f = f := by
  obtain ⟨x, hx⟩ := f
  have hx' : x ∈ LevelRing Φ K N := hS ▸ hx
  unfold LevelRing at hx'
  induction hx' using Subring.closure_induction with
  | mem x hm =>
    rcases hm with hm | rfl | ⟨m, i, rfl⟩
    · exact (X.fixed _).2 hm σ.1 σ.2
    · exact hz
    · exact hY m i
  | zero => exact map_zero σ.1
  | one => exact map_one σ.1
  | add x y hx1 hy1 ihx ihy =>
    have ha : x ∈ X.S := hS ▸ hx1
    have hb : y ∈ X.S := hS ▸ hy1
    have e : (⟨x + y, hx⟩ : X.S) = ⟨x, ha⟩ + ⟨y, hb⟩ := rfl
    rw [e, map_add, ihx ha, ihy hb]
  | neg x hx1 ih =>
    have ha : x ∈ X.S := hS ▸ hx1
    have e : (⟨-x, hx⟩ : X.S) = -⟨x, ha⟩ := rfl
    rw [e, map_neg, ih ha]
  | mul x y hx1 hy1 ihx ihy =>
    have ha : x ∈ X.S := hS ▸ hx1
    have hb : y ∈ X.S := hS ▸ hy1
    have e : (⟨x * y, hx⟩ : X.S) = ⟨x, ha⟩ * ⟨y, hb⟩ := rfl
    rw [e, map_mul, ihx ha, ihy hb]

theorem Tow.fix_one (X : Tow Φ K N) (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hN : N ≠ 0) (hS : X.S = LevelRing Φ K N) (σ : X.G)
    (h : X.Fix 1 σ) : σ = 1 := by
  have hz : σ.1 ⟨_, X.rootOfUnity_mem₃⟩ = ⟨_, X.rootOfUnity_mem₃⟩ := by
    have := h none
    simp only [Tow.W, pow_one] at this
    exact this
  apply Subtype.ext
  apply RingEquiv.ext
  intro f
  rw [aut_apply_eq_self_of_fixes_generators X hS σ hz (aut_fixes_thetaJet_of_fix_one X hT hR hN σ h) f]
  rfl

end MumfordTateTateForms.LG
