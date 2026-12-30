import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part12

noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem two_dvd_intCast_profinite_iff (n : ℤ) : ((2 : ℕ) : ProfiniteIntegerRing₂) ∣ n ↔ (2 : ℤ) ∣ n := by
  refine ⟨fun ⟨a, h⟩ => ?_, fun ⟨a, h⟩ => ⟨a, by rw [h]; push_cast; ring⟩⟩
  have h1 : (n : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) * a ⟨2, Nat.prime_two⟩ := congrFun h ⟨2, Nat.prime_two⟩
  have h2 := congrArg (PadicInt.toZMod (p := 2)) h1
  rw [map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 h2

theorem signedTranslation_one_zero : oo 1 0 = 1 := by simp [oo, aff]; exact fromBlocks_one

theorem signedTranslation_mul_inverse (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂) : oo s t * oo s (-((s : ℤ) • t)) = 1 := by
  rw [signedTranslation_mul, Int.units_mul_self, add_neg_cancel, signedTranslation_one_zero]

theorem signedTranslation_inverse_mul (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂) : oo s (-((s : ℤ) • t)) * oo s t = 1 :=
  mul_eq_one_comm.1 (signedTranslation_mul_inverse s t)

theorem signedTranslation_inj {s s' : ℤˣ} {t t' : Fin 2 → ProfiniteIntegerRing₂} (h : oo s t = oo s' t') : s = s' ∧ t = t' := by
  constructor
  · have b := congrArg (fun g : M3 => g (.inl 0) (.inl 0) ⟨2, Nat.prime_two⟩) h
    simp only [oo, aff, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq] at b
    simp only [zsmul_eq_mul, mul_one] at b
    exact Units.ext (Int.cast_injective (α := ℤ_[2]) b)
  · funext k p
    have b := congrArg (fun g : M3 => g (.inr ()) (.inl k)) h
    simp only [signedTranslation_entry] at b
    exact mul_left_cancel₀ (two_ne_zero (α := ℤ_[p])) (congrFun b p)

theorem lattice_two_intVector_sub_iff (a b : Fin 2 → ℤ) : Lat 2 (rv a - rv b) ↔ ∀ k, (2 : ℤ) ∣ a k - b k :=
  forall_congr' fun k => exists_congr fun m => by
    simp only [rv, Pi.sub_apply]; rw [← Int.cast_sub, Int.cast_inj]

theorem exists_isLatticeClassLabel_iff_of_cusp {K : Type} {w : Option (Fin 3 ⊕ K)} (h : Cusp w) :
    ∃ b : Fin 2 → ℤ, ∀ a, IsLatticeClassLabel (rv a) w ↔ ∀ k, (2 : ℤ) ∣ a k - b k := by
  rcases h with rfl | ⟨k, rfl⟩
  · refine ⟨![0, 1], fun a => ?_⟩
    rw [← lattice_two_intVector_sub_iff, show rv ![0, 1] = ![0, 1] by ext k; fin_cases k <;> simp [rv]]
    simp [IsLatticeClassLabel, Pole]
  · refine ⟨![![0, 0], ![1, 0], ![1, 1]] k, fun a => ?_⟩
    rw [← lattice_two_intVector_sub_iff, show rv (![![0, 0], ![1, 0], ![1, 1]] k) = ep k by
      ext i; fin_cases k <;> fin_cases i <;> simp [rv, ep]]
    simp [IsLatticeClassLabel]

theorem forget_pointPushingLoop_eq_one {I : Type} {a : M I} {u : I} {p : I → Prop} (hp : ∀ i, p i → i ≠ u) {c}
    (hc : IsPointPushingLoop a u c) : profinitePathMap (fg (.subtype p)) c = 1 := by
  have : (Function.Embedding.subtype p) = (Subtype.impEmbedding p _ hp).trans
    (.subtype fun i => i ≠ u) := rfl
  rw [this, fg_trans, profinitePathMap_comp, hc.2, map_one]

theorem diagonalTwist_conj_pointPushing (hK4 : K4) (e : El) {K : Type} [Finite K] {x : X K} {u j : K} {m d c}
    (h : e.IsDiagonalTwist x u j m d) (hc : IsPointPushingLoop (e.Wm K x) (.inr u) c) :
    e.IsDiagonalTwist x u j (c⁻¹ * m * c) (d * e.om x u c) := by
  have hi : IsPointPushingLoop (e.Wm K x) (.inr u) c⁻¹ := ⟨inv_mem hc.1, by rw [map_inv, hc.2, inv_one]⟩
  refine ⟨h.1, by simpa using isClusterTwist_conj_loop h.2.1 hi.1, fun z hz h1 h2 => ?_⟩
  have hz' := mul_mem (mul_mem hc.1 hz) hi.1
  have := h.2.2 _ hz' (by simp [h1]) (by
    have := h2.eq
    change _ = _
    calc c * z * c⁻¹ * m = c * (z * (c⁻¹ * m * c)) * c⁻¹ := by group
      _ = _ := by rw [this]; group)
  rw [(e.omega_compatibility K x j).2 _ (mul_mem hc.1 hz) _ hi.1, (e.omega_compatibility K x j).2 _ hc.1 _ hz,
    (hK4 e K x j c hc.1).2.1 u h.1.symm hc, (hK4 e K x j _ hi.1).2.1 u h.1.symm hi,
    one_mul, mul_one] at this
  rw [← mul_assoc, ← this, mul_assoc, mul_assoc, ← (e.omega_compatibility K x u).2 _ hc.1 _ hz,
    ← (e.omega_compatibility K x u).2 _ hz' _ hc.1, inv_mul_cancel_right]

theorem qn2_of_c1_c2_qn1_k4_rk_co (l : BaseFacts) (hC1 : C1) (hC2 : C2) (hQN1 : TwistNameFact1) (hK4 : K4) (hRK : ForgetTransportLiftCompatibility) (hCO : UniformizationAuxStatement) :
    TwistNamesExistUnique := by
  intro e K _ x u m
  refine ⟨fun w hw hm => ?_, fun j => ⟨fun hj hm => ?_,
    fun s t h => ⟨fun s' t' h' => ?_, fun c hc => diagonalTwist_conj_pointPushing hK4 e h hc⟩⟩⟩
  · obtain ⟨b, hb⟩ := exists_isLatticeClassLabel_iff_of_cusp hw
    obtain ⟨-, ⟨m0, hm0⟩, a, -⟩ := hC1 e K x u b
    have h0 := a m0 w hm0 ((hb b).2 fun k => by simp)
    have hw' : w ≠ some (.inr u) := by
      rcases hw with rfl | ⟨k, rfl⟩ <;> simp
    have ec : cuspCondition₂ (.inr u) w = w.elim {.inr u}ᶜ fun w => {.inr u, w} := by cases w <;> rfl
    have cu := (l.p3.cu _ (e.Wm K x) (.inr u) w hw').1
    obtain ⟨p0, h2, -⟩ := cu m0 (ec ▸ h0.2.1)
    obtain ⟨c, hc, e0⟩ := h2 m (ec ▸ hm)
    have p1 := (cu m (ec ▸ hm)).1
    obtain ⟨s, r, hr⟩ := exists_monodromy_eq_signedTranslation e hRK (x := x) (u := u) (c := c) hc
    have mul := (e.omega_compatibility K x u).2
    have a1 : m * c = c * m0 := by rw [e0]; group
    have a2 := congrArg (fun g => e.om x u g * oo s (-((s : ℤ) • r))) a1
    simp only [mul _ p1.1 _ hc.1, mul _ hc.1 _ p0.1, hr, h0.2.2] at a2
    rw [mul_assoc, signedTranslation_mul_inverse, mul_one, signedTranslation_mul, signedTranslation_mul,
      show s * -1 * s = -1 by rw [mul_right_comm, Int.units_mul_self, one_mul]] at a2
    refine ⟨_, ⟨hw, hm, a2⟩, fun q0 => (forall_congr' fun k => ?_).trans (hb q0).symm⟩
    rw [← two_dvd_intCast_profinite_iff, ← dvd_neg]
    apply dvd_iff_dvd_of_dvd_sub
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨r k, by simp [zv]; ring⟩
    · exact ⟨b k - r k, by simp [zv]; ring⟩
  · obtain ⟨m0, hm0⟩ := (hC2 e K x u j 1 0 hj).1
    have h0 := hQN1 e K x u j 1 0 m0 hj hm0
    obtain ⟨-, h2, -⟩ := (l.p3.cu _ (e.Wm K x) (.inr u) (some (.inr j)) (by simpa using hj)).1 m hm
    obtain ⟨c, hc, e0⟩ := h2 m0 h0.2.1
    obtain ⟨s, r, hr⟩ := exists_monodromy_eq_signedTranslation e hRK (x := x) (u := u) (c := c) hc
    have := diagonalTwist_conj_pointPushing hK4 e h0 (c := c) hc
    rw [hr, signedTranslation_mul, show c⁻¹ * m0 * c = m by rw [e0]; group] at this
    exact ⟨_, _, this⟩
  · obtain ⟨-, h2, -⟩ :=
      (l.p3.cu _ (e.Wm K x) (.inr u) (some (.inr j)) (by simpa using h.1)).1 m h.2.1
    have key : ∀ σ r, Commute (oo s t * oo s' (-((s' : ℤ) • t'))) (oo σ r) := fun σ r => by
      have : oo σ r ∈ e.om x j '' {y | IsPointPushingLoop (e.Wm K x) (.inr j) y} := by
        rw [(hRK e K x j).2.1]; exact ⟨σ, r, rfl⟩
      obtain ⟨g, hg, og⟩ := this
      obtain ⟨c, hc, e0⟩ := h2 _ (isClusterTwist_conj_loop h.2.1 hg.1)
      have hi : IsPointPushingLoop (e.Wm K x) (.inr u) c⁻¹ := (inv_mem hc : c⁻¹ ∈ GrothendieckTeichmullerTheory.PointPushingSubgroup _ _)
      have hz := mul_mem hi.1 hg.1
      have z1 : profinitePathMap (fg (.subtype fun i => i ≠ .inr u ∧ i ≠ .inr j)) (c⁻¹ * g) = 1 := by
        rw [map_mul, forget_pointPushingLoop_eq_one (fun _ h => h.1) hi, forget_pointPushingLoop_eq_one (fun _ h => h.2) hg, one_mul]
      have z2 : Commute (c⁻¹ * g) m := by
        change _ = _
        calc c⁻¹ * g * m = c⁻¹ * (g * m * g⁻¹) * g := by group
          _ = _ := by rw [e0]; group
      have b := h.2.2 _ hz z1 z2
      have b' := h'.2.2 _ hz z1 z2
      rw [(e.omega_compatibility K x j).2 _ hi.1 _ hg.1, (hK4 e K x j _ hi.1).2.1 u h.1.symm hi, one_mul, og] at b b'
      change _ = _
      rw [← mul_assoc, ← b, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_one (oo σ r), ← signedTranslation_mul_inverse s' t', ← mul_assoc (oo σ r), ← b', ← mul_assoc,
        ← mul_assoc, signedTranslation_inverse_mul, one_mul]
    have k1 : oo s t * oo s' (-((s' : ℤ) • t')) = 1 := by
      rw [signedTranslation_mul] at key ⊢
      exact hCO.2.2.2 _ _ key
    apply signedTranslation_inj
    rw [← mul_one (oo s t), ← signedTranslation_inverse_mul s' t', ← mul_assoc, k1, one_mul]

end PadicSections.GrothendieckTeichmullerTheory.R
