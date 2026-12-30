import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Approximation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.GluingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ap_not_isUnit_p {E : PField p} (B : Dom E) : ¬ IsUnit (p : B) := by
  intro h
  rw [← map_natCast (algebraMap (IntegerSubring₂ E) B) p] at h
  have h' : IsUnit ((p : IntegerSubring₂ E)) := IsUnit.of_map (algebraMap (IntegerSubring₂ E) B) _ h
  obtain ⟨u, hu⟩ := h'
  have h1 : ((u : IntegerSubring₂ E) : PadicAlgCl p) * ((↑u⁻¹ : IntegerSubring₂ E) : PadicAlgCl p) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have h2 : ‖((u : IntegerSubring₂ E) : PadicAlgCl p)‖ * ‖((↑u⁻¹ : IntegerSubring₂ E) : PadicAlgCl p)‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  have h3 : ‖((↑u⁻¹ : IntegerSubring₂ E) : PadicAlgCl p)‖ ≤ 1 := (↑u⁻¹ : IntegerSubring₂ E).2.2
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h4 : ((u : IntegerSubring₂ E) : PadicAlgCl p) = (p : PadicAlgCl p) := by rw [hu]; simp
  rw [h4] at h2
  have := mul_le_of_le_one_right (norm_nonneg (p : PadicAlgCl p)) h3
  linarith

theorem ap_not_isUnit_X {E : PField p} (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) :
    ¬ IsUnit (e PowerSeries.X) := by
  intro h
  have := h.map (PowerSeries.constantCoeff.comp (e.symm : B →+* PowerSeries (IntegerSubring₂ E)))
  simp at this

def constantCoeffViaEquiv {E : PField p} {B : Dom E} (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) : B →+* IntegerSubring₂ E :=
  PowerSeries.constantCoeff.comp (e.symm : B →+* PowerSeries (IntegerSubring₂ E))

theorem constantCoeffViaEquiv_X {E : PField p} {B : Dom E} (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) : constantCoeffViaEquiv e (e PowerSeries.X) = 0 := by
  simp [constantCoeffViaEquiv]

theorem constantCoeffViaEquiv_algebraMap {E : PField p} {B : Dom E} (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (a : IntegerSubring₂ E) :
    constantCoeffViaEquiv e (algebraMap (IntegerSubring₂ E) B a) = a := by
  simp [constantCoeffViaEquiv, PowerSeries.algebraMap_eq]

theorem ap_sub_cc {E : PField p} {B : Dom E} (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (b : B) :
    e PowerSeries.X ∣ b - algebraMap (IntegerSubring₂ E) B (constantCoeffViaEquiv e b) := by
  have h : PowerSeries.X ∣ e.symm b - algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E)) (constantCoeffViaEquiv e b) :=
    PowerSeries.X_dvd_iff.2 (by simp [constantCoeffViaEquiv, PowerSeries.algebraMap_eq])
  simpa only [map_sub, AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using map_dvd e h

theorem ap_X_inj {E : PField p} (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (N : ℕ) :
    ∀ b ∈ aIdeal B e, e PowerSeries.X * b ∈ Ideal.span {(p : B) ^ N} * aIdeal B e →
      b ∈ Ideal.span {(p : B) ^ N} * aIdeal B e := by
  intro b hb h
  obtain ⟨c, hc, hcb⟩ := Ideal.mem_span_singleton_mul.1 h
  let J : Ideal B := Ideal.span {z | ∃ a : IntegerSubring₂ E, ¬ IsUnit a ∧ z = algebraMap (IntegerSubring₂ E) B a}
  have hX : ∀ z ∈ aIdeal B e, ∃ z₁ ∈ J, z = e PowerSeries.X * z₁ := by
    intro z hz
    unfold aIdeal at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨_, Ideal.subset_span ⟨a, ha, rfl⟩, mul_comm _ _⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x₁, hx₁, rfl⟩ := hx
      obtain ⟨y₁, hy₁, rfl⟩ := hy
      exact ⟨x₁ + y₁, J.add_mem hx₁ hy₁, by ring⟩
    | smul s x _ hx =>
      obtain ⟨x₁, hx₁, rfl⟩ := hx
      exact ⟨s * x₁, J.mul_mem_left _ hx₁, by simp only [smul_eq_mul]; ring⟩
  have hJ : ∀ z ∈ J, ∀ s : B, s * z - algebraMap (IntegerSubring₂ E) B (constantCoeffViaEquiv e (s * z)) ∈ aIdeal B e := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      intro s
      obtain ⟨t, ht⟩ := ap_sub_cc e s
      have h' : s * algebraMap (IntegerSubring₂ E) B a - algebraMap (IntegerSubring₂ E) B (constantCoeffViaEquiv e (s * algebraMap (IntegerSubring₂ E) B a)) =
          t * (algebraMap (IntegerSubring₂ E) B a * e PowerSeries.X) := by
        rw [map_mul, constantCoeffViaEquiv_algebraMap, map_mul]
        linear_combination algebraMap (IntegerSubring₂ E) B a * ht
      rw [h']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
    | zero => intro s; simp
    | add x y _ _ hx hy =>
      intro s
      have h' := add_mem (hx s) (hy s)
      rw [mul_add, map_add, map_add]
      convert h' using 1
      ring
    | smul t x _ hx =>
      intro s
      have h' := hx (s * t)
      rw [mul_assoc] at h'
      simpa using h'
  obtain ⟨c₁, hc₁, rfl⟩ := hX c hc
  obtain ⟨b₁, -, hb₁⟩ := hX b hb
  have hX0 : e PowerSeries.X ≠ 0 := (map_ne_zero_iff e e.injective).2 PowerSeries.X_ne_zero
  have hbc : b = (p : B) ^ N * c₁ := mul_left_cancel₀ hX0 (by rw [← hcb]; ring)
  have h0 : constantCoeffViaEquiv e c₁ = 0 := by
    have h1 : constantCoeffViaEquiv e b = 0 := by rw [hb₁, map_mul, constantCoeffViaEquiv_X, zero_mul]
    rw [hbc, map_mul, map_pow, map_natCast] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      have h3 := congrArg Subtype.val h2
      simp [(Fact.out : p.Prime).ne_zero] at h3
    · exact h2
  have h4 := hJ c₁ hc₁ 1
  rw [one_mul, h0, map_zero, sub_zero] at h4
  exact Ideal.mem_span_singleton_mul.2 ⟨c₁, h4, hbc.symm⟩

theorem ap_pν_inj {E : PField p} (B : Dom E) (ν : ℕ) (𝔟 : Ideal B) :
    ∀ b ∈ 𝔟, (p : B) ^ ν * b ∈ (⊥ : Ideal B) → b ∈ (⊥ : Ideal B) := by
  intro b _ h
  rw [Ideal.mem_bot] at h ⊢
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem matrixCongruent_trans₂ {R : Type} [CommRing R] {I : Ideal R} {a b c : Mat n R} (h : MatrixCongruent I a b) (h' : MatrixCongruent I b c) :
    MatrixCongruent I a c := fun i k => by
  have := I.add_mem (h i k) (h' i k)
  simpa using this

theorem ap_solCong_trans {R : Type} [CommRing R] {E₁ : ImagQuad p} {F : Fld E₁} {I : Ideal R} {P Q Q' : Sol F n R}
    (h : SolCong I P Q) (h' : SolCong I Q Q') : SolCong I P Q' where
  x g := matrixCongruent_trans₂ (h.x g) (h'.x g)
  η v i := by
    have := I.add_mem (h.η v i) (h'.η v i)
    simpa using this
  j v := matrixCongruent_trans₂ (h.j v) (h'.j v)
  c := h.c.trans h'.c

theorem ap_solCong_mono {R : Type} [CommRing R] {E₁ : ImagQuad p} {F : Fld E₁} {I I' : Ideal R} (hI : I ≤ I')
    {P Q : Sol F n R} (h : SolCong I P Q) : SolCong I' P Q where
  x g i k := hI (h.x g i k)
  η v i := hI (h.η v i)
  j v i k := hI (h.j v i k)
  c := h.c

theorem ap_solCong_refl {R : Type} [CommRing R] {E₁ : ImagQuad p} {F : Fld E₁} (I : Ideal R) (P : Sol F n R) :
    SolCong I P P where
  x g i k := by simp
  η v i := by simp
  j v i k := by simp
  c := rfl

theorem mcong_bot {R : Type} [CommRing R] {a b : Mat n R} (h : MatrixCongruent (⊥ : Ideal R) a b) : a = b := by
  ext i k
  exact sub_eq_zero.1 (Ideal.mem_bot.1 (h i k))

theorem apply_twice (E : PField p) [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (hN : ¬ p ∣ n + 1) (ν : ℕ) (hν : 1 ≤ ν) (D : Setting p) (A : D.Cls) (S₀ : A.Level)
    (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (hr : IsLift fun g : D.K.G => r g) (P₀ : Sol D.K n B)
    (h₀ : IsSolMod S₀.1 (Ideal.span {(p : B) ^ (7 * ν)} * aIdeal B e ⊔ Ideal.span {e PowerSeries.X ^ 7} * aIdeal B e) P₀)
    (hd : ∀ g, (P₀.x g).det = (rB B r g).det)
    (hδu : ∀ g ∈ inertiaOff D.K.G S₀.1.set, (rB B r g).det = 1) (hδc : ∀ (v : WildPrime D.K) (g : Dec v.1), (P₀.c v g).det = (rB B r g).det)
    (hspan : ∀ Q : Sol D.K n B, SolCong (aIdeal B e) Q P₀ → ∀ m : Mat n B,
      e PowerSeries.X • m ∈ Submodule.span B (Q.x '' {g | (g : 𝔾 p) ∈ D.Γ}) ∧
        (p : B) ^ ν • m ∈ Submodule.span B (Q.x '' {g | (g : 𝔾 p) ∈ D.Γ})) :
    ∃ T : A.Level, S₀ ≤ T ∧ ∃ P : Sol D.K n B, IsSol T.1 P ∧ SolCong (aIdeal B e) P P₀ := by
  set 𝔞 := aIdeal B e
  have hδm : ∀ g h : D.K.G, (rB B r ((g * h : D.K.G) : 𝔾 p)).det = (rB B r g).det * (rB B r h).det := fun g h => by
    have h' := hr.mul g h
    simp only [rB] at h' ⊢
    rw [h', Matrix.map_mul, Matrix.det_mul]
  have hsup : Ideal.span {e PowerSeries.X ^ 7} * 𝔞 ⊔ Ideal.span {(p : B) ^ (7 * ν)} * 𝔞 ≤ 𝔞 :=
    sup_le Ideal.mul_le_right Ideal.mul_le_right
  have h₁ : IsSolMod S₀.1 (Ideal.span {e PowerSeries.X ^ 7} * 𝔞 ⊔ Ideal.span {(p : B) ^ (7 * ν)} * 𝔞) P₀ := by
    rwa [sup_comm]
  obtain ⟨T₁, hT₁, P₁, hP₁, hd₁, hc₁⟩ := lemma4 A hN (ap_not_isUnit_p B) (ap_not_isUnit_X B e)
    (le_trans le_sup_right hsup) (ap_X_inj B e (7 * ν)) S₀ h₁ (δ := fun g => (rB B r g).det) hδm hd
    (fun g hg => by simp [hδu g hg]) (fun v g => by simp [hδc v g])
    (fun m => (hspan P₀ (ap_solCong_refl _ _) m).1)
  have hc₁' : SolCong 𝔞 P₁ P₀ := ap_solCong_mono (sup_le Ideal.mul_le_right Ideal.mul_le_right) hc₁
  have h₂ : IsSolMod T₁.1 (Ideal.span {((p : B) ^ ν) ^ 7} * 𝔞 ⊔ ⊥) P₁ := by
    rwa [sup_bot_eq, ← pow_mul, mul_comm ν 7]
  have hu : ¬ IsUnit ((p : B) ^ ν) := fun h => ap_not_isUnit_p B ((isUnit_pow_iff (by omega)).1 h)
  obtain ⟨T₂, hT₂, P₂, hP₂, hd₂, hc₂⟩ := lemma4 A hN (ap_not_isUnit_p B) hu
    (bot_le : (⊥ : Ideal B) ≤ 𝔞) (ap_pν_inj B ν 𝔞) T₁ h₂ (δ := fun g => (rB B r g).det) hδm hd₁
    (fun g ⟨w, hw, hg⟩ => by simp [hδu g ⟨w, fun h => hw (hT₁ h), hg⟩]) (fun v g => by simp [hc₁.c, hδc v g])
    (fun m => (hspan P₁ hc₁' m).2)
  refine ⟨T₂, hT₁.trans hT₂, P₂, ?_, ap_solCong_trans (ap_solCong_mono (sup_le Ideal.mul_le_right bot_le) hc₂) hc₁'⟩
  exact
    { rep := ⟨fun g h => mcong_bot (hP₂.mul g h), hP₂.cont, hP₂.res⟩
      comp := hP₂.comp
      unr := fun g hg => mcong_bot (hP₂.unr g hg)
      chart := fun v => mcong_bot (hP₂.chart v)
      η_res := hP₂.η_res
      η_zero := hP₂.η_zero
      j_res := hP₂.j_res
      frame := fun v g => mcong_bot (hP₂.frame v g) }


end ArtinAllFieldsProofs.NewtonLifting
