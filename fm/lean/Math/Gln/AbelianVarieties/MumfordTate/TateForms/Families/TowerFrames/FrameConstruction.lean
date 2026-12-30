import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.AbstractFrame
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

theorem Tow.nice_one (X : Tow Φ K N) (h : Std Φ K l) (t : ℕ) : X.Nice t 0 1 := by
  simpa using Tow.Nice.prod (X := X) h (∅ : Finset Unit) (fun _ => 0) (fun _ => 1) t 0 (by simp) (by simp)

theorem tower_nice_isSizePredicate (X : Tow Φ K N) (h : Std Φ K l) (t s : ℕ) (hs : 1 ≤ s) : WSz fun m x => X.Nice (t + m) (m * s) x where
  mono hf e := hf.mono h (by omega) (Nat.mul_le_mul_right _ e)
  zero := by
    simpa using Tow.Nice.sum (X := X) h (∅ : Finset Unit) (fun _ => 0) (fun _ => 1) t 0 0 (by simp) (by simp)
  one := by simpa using X.nice_one h t
  sub {m f f'} a b := by
    have := Tow.Nice.sum h (Finset.univ : Finset Bool) (fun j => cond j 1 (-1)) (fun j => cond j f f') (t + m) (m * s) 1
      (by rintro (_ | _) _; exacts [b, a]) (by simp)
    simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_smul, ← sub_eq_add_neg] at this
    exact this.mono h (by omega) (by rw [add_mul]; omega)
  mul {m m' f f'} a b := by
    have := Tow.Nice.prod h (Finset.univ : Finset Bool) (fun j => cond j (m * s) (m' * s)) (fun j => cond j f f') (t + m + m') 1
      (by rintro (_ | _) _; exacts [b.mono h (by omega) le_rfl, a.mono h (by omega) le_rfl]) (by simp)
    simp only [Fintype.sum_bool, Fintype.prod_bool, cond_true, cond_false] at this
    exact this.mono h (by omega) (by rw [add_mul, add_mul]; omega)

theorem sizeFiltration_norm_le_two_pow {S F : Type} [CommRing S] [NormedField F] (φ : S →+* F) (s : ℕ) (hs : 1 ≤ s) :
    WSz fun m x => ‖φ x‖ ≤ (2 : ℝ) ^ (m * s) where
  mono hf e := hf.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ e))
  zero := by simp
  one := by simp
  sub {m f f'} a b := by
    rw [map_sub]
    have : (2 : ℝ) ^ (m * s + 1) ≤ 2 ^ ((m + 1) * s) := pow_le_pow_right₀ one_le_two (by rw [add_mul]; omega)
    rw [pow_succ] at this
    linarith [norm_sub_le (φ f) (φ f')]
  mul {m m' f f'} a b := by
    rw [map_mul, norm_mul]
    refine (mul_le_mul a b (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by rw [add_mul, add_mul]; omega)

theorem pow_card_le_norm_map_multiset_prod {S F : Type} [CommRing S] [NormedField F] (φ : S →+* F) (c : ℝ) (hc : 0 ≤ c) (h : Multiset S) (e : ∀ x ∈ h, c ≤ ‖φ x‖) :
    c ^ h.card ≤ ‖φ h.prod‖ := by
  induction h using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, map_mul, norm_mul, pow_succ']
    exact mul_le_mul (e a (Multiset.mem_cons_self _ _)) (ih fun x hx => e x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hc _)
      (norm_nonneg _)

theorem frameOf (X : Tow Φ K N) (h : Std Φ K l) (L κ s t' s' : ℕ) (w : ℕ → X.S) (hs : 1 ≤ s)
    (orb : ∀ k < L, Set.ncard {v | ∃ σ : X.G, (∀ j < k, σ.1 (w j) = w j) ∧ v = σ.1 (w k)} ≤ κ)
    (fa : ∀ σ : X.G, (∀ j < L, σ.1 (w j) = w j) → σ = 1) (ni : ∀ k < L, X.Nice s s (w k)) (cd : Fintype.card X.G ≤ 2 ^ s)
    (ht : s + L * (3 * κ + 1) ≤ t') (hs' : (2 * (L * (3 * κ + 1)) + 1) * s ≤ s') : ∃ B : X.Frame t' s',
    ∀ (F : Type) [NormedField F] (φ : X.S →+* F), (∀ τ : X.G, ∀ k < L, ‖φ (τ.1 (w k))‖ ≤ 2 ^ s ∧ ∀ σ : X.G,
      (∀ j < k, σ.1 (w j) = w j) → σ.1 (w k) ≠ w k → (2 ^ s : ℝ)⁻¹ ≤ ‖φ (τ.1 (w k - σ.1 (w k)))‖) → B.Tame X φ := by
  classical
  obtain ⟨b, d, H, e1, e0, hc, hm, hQ⟩ := frameAbs X.G L κ w orb fa
  have hle : H.card ≤ L * (3 * κ + 1) := hc.trans (Nat.mul_le_mul_left _ (by omega))
  generalize L * (3 * κ + 1) = m at *
  have s1 : m * s + m * s + s ≤ s' := by rw [add_mul, mul_assoc] at hs'; omega
  obtain ⟨nh, nb⟩ := hQ _ (tower_nice_isSizePredicate X h s s hs) fun k hk σ => ((ni k hk).smul h σ).mono h (by omega) (by omega)
  have key (τ σ : X.G) : ∑ a, τ.1 (b a) * σ.1 (d a) = if τ = σ then τ.1 H.prod else 0 := by
    have : ∑ a, τ.1 (b a) * σ.1 (d a) = τ.1 (∑ a, (τ⁻¹ * σ).1 (d a) * b a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, mul_comm]
      congr 1
      exact (congrArg (fun ρ : X.G => ρ.1 (d a)) (mul_inv_cancel_left τ σ)).symm
    rw [this]
    split_ifs with e
    · subst e; rw [inv_mul_cancel, ← e1]; rfl
    · rw [e0 _ (fun c => e (inv_mul_eq_one.1 c)), map_zero]
  refine ⟨⟨b, H.prod, AddMonoidHom.mk' (fun f a => ∑ σ : X.G, σ.1 (f * d a)) ?_, ⟨fun a => (nb a).1.mono h ht (by omega),
    nh.mono h ht (by omega)⟩, fun f a => ?_, fun f => ?_, fun u f a hf => ?_⟩, fun F _ φ hφ => ?_⟩
  · intro f f'; funext a; simp [add_mul, Finset.sum_add_distrib]
  · refine (X.fixed _).1 fun τ hτ => ?_
    show τ (∑ σ : X.G, σ.1 (f * d a)) = ∑ σ : X.G, σ.1 (f * d a)
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : X.G)) _ _ fun σ => rfl
  · show _ = ∑ a, (∑ σ : X.G, σ.1 (f * d a)) * b a
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have (σ : X.G) : ∑ a, σ.1 (f * d a) * b a = if 1 = σ then H.prod * f else 0 := by
      have := key 1 σ
      have e : ∑ a, σ.1 (f * d a) * b a = σ.1 f * ∑ a, (1 : X.G).1 (b a) * σ.1 (d a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, mul_assoc, mul_comm (σ.1 (d a))]; rfl
      rw [e, this]
      split_ifs with c
      · subst c; exact mul_comm _ _
      · exact mul_zero _
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · exact (X.isSz h).mono ((X.isSz h).sum' Finset.univ (fun σ : X.G => σ.1 (f * d a)) _ s
      (fun σ _ => ((X.isSz h).mul hf ((nb a).2.sz h)).smul h σ) cd) (by omega)
  · have lo (σ : X.G) : ((2 : ℝ) ^ (m * s))⁻¹ ≤ ‖φ (σ.1 H.prod)‖ := by
      refine le_trans ?_ (pow_card_le_norm_map_multiset_prod (φ.comp σ.1.toRingHom) (2 ^ s : ℝ)⁻¹ (by positivity) H fun x hx => ?_)
      · rw [inv_pow, ← pow_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle))
      · obtain ⟨k, hk, ρ, a, c, rfl⟩ := hm x hx
        exact (hφ σ k hk).2 ρ a c
    have nz (σ : X.G) : φ (σ.1 H.prod) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (lo σ))
    have iv (σ : X.G) : ‖φ (σ.1 H.prod)‖⁻¹ ≤ (2 : ℝ) ^ (m * s) := inv_le_of_inv_le₀ (by positivity) (lo σ)
    have up (σ : X.G) (a) : ‖φ (σ.1 (d a))‖ ≤ (2 : ℝ) ^ (m * s) :=
      ((hQ _ (sizeFiltration_norm_le_two_pow (φ.comp σ.1.toRingHom) s hs) fun k hk ρ => by rw [one_mul]; exact (hφ (σ * ρ) k hk).1).2 a).2
    refine ⟨fun σ => ⟨(iv σ).trans (pow_le_pow_right₀ one_le_two (by omega)), nz σ⟩,
      Matrix.of fun a σ => φ (σ.1 (d a)) * (φ (σ.1 H.prod))⁻¹, mul_eq_one_comm.1 ?_, fun a σ => ?_⟩
    · ext τ σ
      simp only [Matrix.mul_apply, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, key, Matrix.one_apply]
      split_ifs with c
      · subst c; exact mul_inv_cancel₀ (nz τ)
      · simp
    · rw [Matrix.of_apply, norm_mul, norm_inv]
      refine (mul_le_mul (up σ a) (iv σ) (by positivity) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)

end MumfordTateTateForms.LG
