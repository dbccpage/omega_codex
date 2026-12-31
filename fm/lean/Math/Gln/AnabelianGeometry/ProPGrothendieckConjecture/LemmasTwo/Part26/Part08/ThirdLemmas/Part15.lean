import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {w w' : AbsoluteValue X.T.KK ℝ}

def translatedValueOnLayer (M : IntermediateField (Qb p) X.T.KK) (w : AbsoluteValue X.T.KK ℝ) (d : X.P) : AbsoluteValue M ℝ :=
  w.comp (f := ((X.T.af d : X.T.KK ≃+* X.T.KK) : X.T.KK →+* X.T.KK).comp (algebraMap M X.T.KK)) (RingHom.injective _)

theorem translatedValueOnLayer_apply (M : IntermediateField (Qb p) X.T.KK) (w : AbsoluteValue X.T.KK ℝ) (d : X.P) (z : M) :
    translatedValueOnLayer X M w d z = w (X.T.af d z) := rfl

theorem isLocallyConstant_translatedValueOnLayer (O : OpenSubgroup X.P) (w : AbsoluteValue X.T.KK ℝ) :
    IsLocallyConstant (translatedValueOnLayer X (fx (Qb p) X.T.af O) w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro d₀
  have ho : IsOpen {d : X.P | d₀⁻¹ * d ∈ O} := O.isOpen.preimage (continuous_const_mul d₀⁻¹)
  filter_upwards [ho.mem_nhds (by simp [one_mem])] with d hd
  ext z
  rw [translatedValueOnLayer_apply, translatedValueOnLayer_apply]
  have hz := (T.B.mem_fixedField_iff_forall_action X.T.lin O.toSubgroup z.1).1 z.2 _ hd
  have e : X.T.af d z.1 = X.T.af d₀ (X.T.af (d₀⁻¹ * d) z.1) := by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [e, hz]

theorem conjugate_on_layer_of_values_agree (nv : NormalizedValueCondition p w) (nv' : NormalizedValueCondition p w') (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a)
    (vg' : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w' a) (hL : ∀ a ∈ fx (Qb p) X.T.af ⊤, w' a = w a)
    (O : OpenSubgroup X.P) : ∃ d, ∀ z ∈ fx (Qb p) X.T.af O, w' z = w (X.T.af d z) := by
  classical
  by_contra hcon
  have hcon' : ∀ d, ∃ z ∈ fx (Qb p) X.T.af O, w' z ≠ w (X.T.af d z) := by
    intro d
    by_contra h
    exact hcon ⟨d, fun z hz => by
      by_contra h'
      exact h ⟨z, hz, h'⟩⟩
  let S : Set (AbsoluteValue (fx (Qb p) X.T.af O) ℝ) :=
    Set.range (translatedValueOnLayer X (fx (Qb p) X.T.af O) w') ∪ Set.range (translatedValueOnLayer X (fx (Qb p) X.T.af O) w)
  have hS : S.Finite := (isLocallyConstant_translatedValueOnLayer X O w').range_finite.union (isLocallyConstant_translatedValueOnLayer X O w).range_finite
  have : Finite S := hS
  have hgen : ∀ u : AbsoluteValue X.T.KK ℝ, NormalizedValueCondition p u → (∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) u a) → ∀ d,
      (∀ c : Qb p, translatedValueOnLayer X (fx (Qb p) X.T.af O) u d (algebraMap _ _ c) = ‖c‖) ∧
      ∀ z : fx (Qb p) X.T.af O, z ≠ 0 → ∃ c : Qb p, translatedValueOnLayer X (fx (Qb p) X.T.af O) u d z = ‖c‖ := by
    intro u nu vu d
    refine ⟨fun c => ?_, fun z z0 => ?_⟩
    · show u (X.T.af d (algebraMap _ _ c)) = _
      rw [X.T.lin.1, nu.2]
    · obtain ⟨c, -, e⟩ := vu (X.T.af d z) (by
        rw [Ne, EmbeddingLike.map_eq_zero_iff]
        exact fun h => z0 (Subtype.ext h))
      exact ⟨c, e⟩
  have hmem : ∀ i : S, (∀ c : Qb p, i.1 (algebraMap _ _ c) = ‖c‖) ∧
      ∀ z : fx (Qb p) X.T.af O, z ≠ 0 → ∃ c : Qb p, i.1 z = ‖c‖ := by
    rintro ⟨i, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩
    · exact hgen w' nv' vg' d
    · exact hgen w nv vg d
  have hp1 : ‖(p : Qb p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hnt : ∀ i : S, (i.1).IsNontrivial := fun i =>
    ⟨algebraMap _ _ (p : Qb p), (map_ne_zero _).2 hp0, by rw [(hmem i).1]; exact hp1.ne⟩
  have hpw : Pairwise fun i j : S => ¬ (i.1).IsEquiv j.1 := by
    intro i j ij he
    apply ij
    apply Subtype.ext
    ext z
    by_cases z0 : z = 0
    · simp [z0]
    obtain ⟨c, e⟩ := (hmem i).2 z z0
    have e1 : i.1 z = i.1 (algebraMap _ _ c) := by rw [e, (hmem i).1]
    have h1 := (he z (algebraMap _ _ c)).1 e1.le
    have h2 := (he (algebraMap _ _ c) z).1 e1.ge
    rw [e, le_antisymm h1 h2, (hmem j).1]
  obtain ⟨a, ha1, ha2⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun i : S => i.1) hnt hpw
    ⟨translatedValueOnLayer X _ w' 1, Or.inl ⟨1, rfl⟩⟩
  have ha1' : 1 < w' a.1 := by
    have : translatedValueOnLayer X (fx (Qb p) X.T.af O) w' 1 a = w' a.1 := by rw [translatedValueOnLayer_apply, map_one]; rfl
    rw [← this]
    exact ha1
  have H1 : ∀ d, w (X.T.af d a.1) < 1 := fun d =>
    ha2 ⟨translatedValueOnLayer X _ w d, Or.inr ⟨d, rfl⟩⟩ fun e => by
      obtain ⟨z, hz, hne⟩ := hcon' d
      apply hne
      have := congrArg (fun v : S => v.1 ⟨z, hz⟩) e
      simp only [translatedValueOnLayer_apply, map_one] at this
      exact this.symm
  have H2 : ∀ d, 1 ≤ w' (1 + X.T.af d a.1) := by
    intro d
    by_cases e : (⟨translatedValueOnLayer X _ w' d, Or.inl ⟨d, rfl⟩⟩ : S) = ⟨translatedValueOnLayer X _ w' 1, Or.inl ⟨1, rfl⟩⟩
    · have := congrArg (fun v : S => v.1 a) e
      simp only [translatedValueOnLayer_apply, map_one] at this
      have h3 : w' (X.T.af d a.1) = w' a.1 := this
      rw [add_comm, nonarchimedean_add_eq_left_of_lt nv'.1 (by rw [map_one, h3]; exact ha1'), h3]
      exact ha1'.le
    · have h3 : w' (X.T.af d a.1) < 1 := ha2 _ e
      rw [nonarchimedean_add_eq_left_of_lt nv'.1 (by rw [map_one]; exact h3), map_one]
  have hfin := (isLocallyConstant_orbit_map₃ X.T.lin (1 + a.1)).range_finite
  have hΩ : ∀ b, b ∈ hfin.toFinset ↔ ∃ d, X.T.af d (1 + a.1) = b := fun b => by simp
  have hN : ∏ b ∈ hfin.toFinset, b ∈ fx (Qb p) X.T.af ⊤ := (T.B.mem_fixedField_iff_forall_action X.T.lin ⊤ _).2 fun d _ => by
    have him : hfin.toFinset.image (X.T.af d) = hfin.toFinset := by
      ext b
      rw [Finset.mem_image, hΩ]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨e, rfl⟩ := (hΩ _).1 hb'
        exact ⟨d * e, by rw [map_mul]; rfl⟩
      · rintro ⟨e, rfl⟩
        exact ⟨X.T.af (d⁻¹ * e) (1 + a.1), (hΩ _).2 ⟨_, rfl⟩, by
          rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
    rw [map_prod]
    conv_rhs => rw [← him]
    rw [Finset.prod_image fun x _ y _ h => (X.T.af d).injective h]
  have wN : w (∏ b ∈ hfin.toFinset, b) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun b hb => ?_
    obtain ⟨d, rfl⟩ := (hΩ _).1 hb
    rw [map_add, map_one, nonarchimedean_add_eq_left_of_lt nv.1 (by rw [map_one]; exact H1 d), map_one]
  have h0 : 1 + a.1 ∈ hfin.toFinset := (hΩ _).2 ⟨1, by rw [map_one]; rfl⟩
  have w'N : 1 < w' (∏ b ∈ hfin.toFinset, b) := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ h0]
    have h5 : 1 ≤ ∏ b ∈ hfin.toFinset.erase (1 + a.1), w' b :=
      Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun b hb => by
        obtain ⟨d, rfl⟩ := (hΩ _).1 (Finset.mem_of_mem_erase hb)
        rw [map_add, map_one]
        exact H2 d
    have h6 : 1 < w' (1 + a.1) := by
      rw [add_comm, nonarchimedean_add_eq_left_of_lt nv'.1 (by rw [map_one]; exact ha1')]
      exact ha1'
    calc (1 : ℝ) < w' (1 + a.1) := h6
      _ = w' (1 + a.1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (w'.nonneg _)
  rw [hL _ hN, wN] at w'N
  exact lt_irrefl _ w'N
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
