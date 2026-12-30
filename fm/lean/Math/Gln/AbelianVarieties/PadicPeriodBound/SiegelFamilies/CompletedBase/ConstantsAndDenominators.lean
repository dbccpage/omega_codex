import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.EquivariantQuotients

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {K₀ K₁ : IntermediateField ℚ ℂ} {n g b : ℕ} {Φ : Raw K₀ n g}

theorem aeval_smul {σ R : Type} [Fintype σ] [CommRing R] [Algebra R ℂ] {Q : MP σ R} {e} (h : Q.IsHomogeneous e) (κ : ℂ) (x : σ → ℂ) :
    MvPolynomial.aeval (κ • x) Q = κ ^ e * MvPolynomial.aeval x Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (MvPolynomial.mem_support_iff.mp hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem localisedIntegers_mono (hK : K₀ ≤ K₁) (hb : b ≠ 0) {a : ℕ} (h : a ∣ b) : IntegersAwayFrom₂ K₀ a ≤ IntegersAwayFrom₂ K₁ b := Subring.closure_le.2 (by
  rintro x (rfl | h)
  · obtain ⟨k, rfl⟩ := h
    have : (a : ℂ)⁻¹ = k * ((a * k : ℕ) : ℂ)⁻¹ := by
      have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hb)
      push_cast; field_simp
    rw [this]
    exact mul_mem (natCast_mem _ k) (Subring.subset_closure (.inl rfl))
  · exact Subring.subset_closure (.inr ⟨hK h.1, h.2⟩))

theorem aeval_incl {σ : Type} {S S' : Subring ℂ} (h : S ≤ S') (x : σ → ℂ) (P : MP σ S) :
    MvPolynomial.aeval x (MvPolynomial.map (Subring.inclusion h) P) = MvPolynomial.aeval x P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl

theorem regK_le (hb : Φ.b ≠ 0) (S : Subring (BaseFunction Φ)) (hc : ∀ c ∈ IntegersAwayFrom₂ K₀ Φ.b, (fun _ => c) ∈ S) (hy : ∀ i, yy Φ i ∈ S)
    (ha : (fun τ : Φ.T => Φ.a τ) ∈ S) (hd : bd Φ ∈ S → (bd Φ)⁻¹ ∈ S) : RegK Φ K₀ ≤ S := Subring.closure_le.2 (by
  rintro f (hf | rfl | rfl | rfl)
  · refine Subring.closure_le.2 ?_ hf
    rintro _ (⟨c, h, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc c (localisedIntegers_mono le_rfl hb (one_dvd _) h), hy i]
  · exact ha
  · have : ∀ P : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b), (fun τ : Φ.T => MvPolynomial.aeval (Φ.y τ) P) ∈ S := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C]; exact hc a a.2
      | add p q a b => simp only [map_add]; exact add_mem a b
      | mul_X p i a => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem a (hy i)
    exact hd (mul_mem (pow_mem (natCast_mem S Φ.b) (cc Φ)) (this _))
  · exact hc _ (Subring.subset_closure (.inl rfl)))

theorem inv_mem_regularFunctions : (bd Φ)⁻¹ ∈ RegK Φ K₁ := Subring.subset_closure (.inr (.inr (.inl rfl)))

def Quo {T σ : Type} (K : IntermediateField ℚ ℂ) (c : T → σ → ℂ) (τ₀ : T) : Subring (T → ℂ) where
  carrier := {f | ∃ (e : ℕ) (F H : MP σ K), F.IsHomogeneous e ∧ H.IsHomogeneous e ∧ MvPolynomial.aeval (c τ₀) H ≠ 0 ∧
    ∀ τ, f τ * MvPolynomial.aeval (c τ) H = MvPolynomial.aeval (c τ) F}
  mul_mem' := by
    rintro f f' ⟨e, F, H, a, b, c, d⟩ ⟨e', F', H', a', b', c', d'⟩
    exact ⟨_, _, _, a.mul a', b.mul b', by rw [map_mul]; exact mul_ne_zero c c', fun τ => by
      rw [map_mul, map_mul, ← d, ← d', Pi.mul_apply]; ring⟩
  add_mem' := by
    rintro f f' ⟨e, F, H, a, b, c, d⟩ ⟨e', F', H', a', b', c', d'⟩
    exact ⟨_, _, _, (a.mul b').add (b.mul a'), b.mul b', by rw [map_mul]; exact mul_ne_zero c c', fun τ => by
      rw [map_add, map_mul, map_mul, map_mul, ← d, ← d', Pi.add_apply]; ring⟩
  neg_mem' := by
    rintro f ⟨e, F, H, a, b, c, d⟩
    exact ⟨_, _, _, a.neg, b, c, fun τ => by rw [map_neg, ← d, Pi.neg_apply]; ring⟩
  one_mem' := ⟨0, 1, 1, MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_one _ _, by simp, by simp⟩
  zero_mem' := ⟨0, 0, 1, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_one _ _, by simp, by simp⟩

theorem sat_y {Z c} (s : Std Φ Z c) {τ τ' : Φ.T} {a : ℂ} (h : nul (Z τ') = a • nul (Z τ)) (f : RegK Φ K₀) : f.1 τ' = f.1 τ := by
  obtain ⟨e, F, H, a1, a2, a3, a4⟩ := s.gen f τ'
  refine mul_right_cancel₀ a3 ((a4 τ').trans ?_)
  rw [h, aeval_smul a1, aeval_smul a2, ← a4]; ring

variable {d e : MP (Fin n) (IntegersAwayFrom₂ K₁ b)}

theorem rel_grow {R R' : Set (Fn n)} (h : ∀ f ∈ R, ∃ f' ∈ R', ∀ τ ∈ (grow Φ K₁ b d).T, f' τ = f τ) (H : Rel Φ R) :
    Rel (grow Φ K₁ b d) R' := by
  choose L m e using h
  obtain ⟨⟨c, r, a⟩, b, d⟩ := H
  refine ⟨⟨fun i => ⟨_, m _ (c i).2⟩, fun i => ⟨_, m _ (r i).2⟩, fun y hy => ?_⟩, fun i => ?_, fun i j => ?_⟩
  · simp only [e _ _ y hy]; exact a y hy.1
  · obtain ⟨c, a⟩ := b i
    refine ⟨fun s => ⟨_, m _ (c s).2⟩, fun y hy => ?_⟩
    simp only [e _ _ y hy]; exact a y hy.1
  · obtain ⟨c, a⟩ := d i j
    refine ⟨fun s => ⟨_, m _ (c s).2⟩, fun y hy => ?_⟩
    simp only [e _ _ y hy]; exact a y hy.1

variable (hK : K₀ ≤ K₁) (hb : b ≠ 0) (hd : Φ.b ∣ b)
  (h : ∀ x : Fin n → ℂ, MvPolynomial.aeval x d = MvPolynomial.aeval x Φ.d * MvPolynomial.aeval x e)
include hK hb hd h

theorem lift : ∀ f ∈ Φ.Reg, ∃ f' ∈ (grow Φ K₁ b d).Reg, ∀ τ ∈ (grow Φ K₁ b d).T, f' τ = f τ := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨_, Algebra.subset_adjoin (.inl rfl), fun _ _ => rfl⟩
    · refine ⟨_, mul_mem (pol_reg (Φ := grow Φ K₁ b d) e) (Algebra.subset_adjoin (.inr (.inl rfl))), fun τ hτ => ?_⟩
      have := right_ne_zero_of_mul (h _ ▸ hτ.2)
      change MvPolynomial.aeval (Φ.y τ) e * (MvPolynomial.aeval (Φ.y τ) d)⁻¹ = (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹
      rw [h]; field_simp
    · exact ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)), fun _ _ => rfl⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ ⟨r, localisedIntegers_mono hK hb hd r.2⟩, fun _ _ => rfl⟩
  | add f g _ _ a b =>
    obtain ⟨f', a, a'⟩ := a
    obtain ⟨g', b, b'⟩ := b
    exact ⟨_, add_mem a b, fun τ hτ => by simp only [Pi.add_apply, a' τ hτ, b' τ hτ]⟩
  | mul f g _ _ a b =>
    obtain ⟨f', a, a'⟩ := a
    obtain ⟨g', b, b'⟩ := b
    exact ⟨_, mul_mem a b, fun τ hτ => by simp only [Pi.mul_apply, a' τ hτ, b' τ hτ]⟩

theorem lift' (f) (hf : f ∈ Φ.Reg) (m : ℕ) :
    ∃ f' ∈ (grow Φ K₁ b d).Reg, ∀ τ ∈ (grow Φ K₁ b d).T, f' τ = f τ / MvPolynomial.aeval (Φ.y τ) e ^ m := by
  obtain ⟨f', a, a'⟩ := lift hK hb hd h f hf
  obtain ⟨g', b, b'⟩ := lift hK hb hd h _ (pol_reg Φ.d)
  refine ⟨_, mul_mem a (pow_mem (mul_mem b (Algebra.subset_adjoin (.inr (.inl rfl)))) m), fun τ hτ => ?_⟩
  have := left_ne_zero_of_mul (h _ ▸ hτ.2)
  change f' τ * (g' τ * (MvPolynomial.aeval (Φ.y τ) d)⁻¹) ^ m = _
  rw [a' τ hτ, b' τ hτ, h, mul_inv, mul_inv_cancel_left₀ this, inv_pow, div_eq_mul_inv]

theorem pre_grow (H : Pre Φ) (he : e ≠ 0) : Pre (grow Φ K₁ b d) := by
  have s : (grow Φ K₁ b d).T ⊆ Φ.T := fun _ h => h.1
  obtain ⟨τ, hτ, k⟩ := y_free H he
  refine ⟨hb, ⟨open_ne' H.dom.1 (analyticOnNhd_mvPolynomial_aeval H.chart.1 d), ⟨⟨τ, hτ, h _ ▸ mul_ne_zero (H.dom.2.2 τ hτ).1 k⟩,
    conn H.dom.1 H.dom.2.1.isPreconnected (analyticOnNhd_mvPolynomial_aeval H.chart.1 d)⟩, fun y hy => ⟨hy.2, (H.dom.2.2 y hy.1).2⟩⟩,
    ⟨H.chart.1.mono s, fun z hz => H.chart.2 z hz.1⟩, ⟨H.an.1.mono s, fun i j => (H.an.2.1 i j).mono s,
      fun i => (H.an.2.2 i).mono (Set.prod_mono s le_rfl)⟩, ?_⟩
  obtain ⟨A, u, w, m, q, r⟩ := H.etale
  have o := localisedIntegers_mono hK hb hd
  let j := MvPolynomial.map (σ := Fin n) (Subring.inclusion o)
  have : d = e * j Φ.d := sub_eq_zero.1 (poly_zero (x₀ := 0) (.of_forall fun x => by
    rw [map_sub, map_mul, aeval_incl, h]; ring))
  refine ⟨A.map j, C e * u.map j, C e * w.map j, m.map j, ?_, fun y hy => ?_⟩
  · change C e * u.map j * A.map j + C e * w.map j * derivative (A.map j) = C d
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
      q, map_C, ← C_mul, ← this]
  · refine (eval₂_map _ _ _).trans (Eq.trans ?_ (r y hy.1))
    congr 1
    exact RingHom.ext (aeval_incl o _)

theorem std_grow (hB : BrgRow) {Z c} (s : Std Φ Z c) (h0 : Φ.b ≠ 0) (fin : FiniteDimensional ℚ K₁) : Std (grow Φ K₁ b d) Z c := by
  set Φ' := grow Φ K₁ b d with hΦ
  have bn : ∀ τ, bd Φ' τ ≠ 0 := fun τ => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hb)) τ.2.2
  refine ⟨fin, s.E_eq, s.rng, fun τ hτ => s.sieg τ hτ.1, s.th.imp fun β a τ hτ => a τ hτ.1, fun φ hφ => ?_,
    fun τ hτ τ' a h1 h2 => ⟨s.sat τ hτ.1 τ' a h1 h2, ?_⟩, fun f τ₀ => ?_⟩
  · let res : RegK Φ K₀ →+* RegK Φ' K₁ := RingHom.codRestrict (Pi.ringHom fun τ : Φ'.T =>
      (Pi.evalRingHom _ (⟨τ.1, τ.2.1⟩ : Φ.T)).comp (RegK Φ K₀).subtype) _ fun f => by
        obtain ⟨r, a, a'⟩ := (hB K₀ n g Φ h0 f.1).1 f.2
        obtain ⟨r', b, b'⟩ := lift hK hb hd h r a
        exact (hB K₁ n g Φ' hb _).2 ⟨r', b, fun τ => (a' _).trans (b' τ τ.2).symm⟩
    obtain ⟨τ, hτ⟩ := s.full (φ.comp res) fun f a ha e => hφ _ a (hK ha) (funext fun τ => congrFun e _)
    let pm : MP (Fin n) (IntegersAwayFrom₂ K₁ b) →+* RegK Φ' K₁ := RingHom.codRestrict (Pi.ringHom fun τ : Φ'.T =>
      (MvPolynomial.aeval (Φ.y τ)).toRingHom) _ fun P => (hB K₁ n g Φ' hb _).2 ⟨_, pol_reg (Φ := Φ') P, fun _ => rfl⟩
    have e1 : φ.comp pm = (MvPolynomial.aeval (Φ.y τ)).toRingHom := MvPolynomial.ringHom_ext
      (fun a => (hφ _ a (localisedIntegers_le_toSubring a.2) (funext fun _ => MvPolynomial.aeval_C _ _)).trans (MvPolynomial.aeval_C (Φ.y τ) a).symm)
      fun i => ((congrArg φ (Subtype.ext (funext fun _ => MvPolynomial.aeval_X _ _))).trans (hτ ⟨_, y_mem i⟩)).trans
        (MvPolynomial.aeval_X (R := IntegersAwayFrom₂ K₁ b) (Φ.y τ) i).symm
    have e2 : ((b : RegK Φ' K₁) ^ cc Φ' * pm d) * ⟨_, inv_mem_regularFunctions⟩ = 1 := Subtype.ext (funext fun z => mul_inv_cancel₀ (bn z))
    have e3 := congrArg φ e2
    rw [map_mul, map_mul, map_pow, map_natCast, map_one, show φ (pm d) = MvPolynomial.aeval (Φ.y τ) d from
      RingHom.congr_fun e1 d] at e3
    let τ' : Φ'.T := ⟨τ, τ.2, right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one e3)⟩
    refine ⟨τ', fun f => ?_⟩
    obtain ⟨f', a, a'⟩ := regK_le (Φ := Φ') hb ((φ.eqLocus ((Pi.evalRingHom _ τ').comp (RegK Φ' K₁).subtype)).map (RegK Φ' K₁).subtype)
      (fun c hc => ⟨pm (MvPolynomial.C ⟨c, hc⟩), RingHom.congr_fun e1 _, funext fun _ => MvPolynomial.aeval_C _ _⟩)
      (fun i => ⟨⟨_, y_mem i⟩, hτ ⟨_, y_mem i⟩, rfl⟩) ⟨⟨_, a_mem⟩, hτ ⟨_, a_mem⟩, rfl⟩
      (fun _ => ⟨⟨_, inv_mem_regularFunctions⟩, eq_inv_of_mul_eq_one_right e3, rfl⟩) f.2
    obtain rfl : f' = f := Subtype.ext a'
    exact a
  · have : Φ.y τ' = Φ.y τ := funext fun i =>
      sat_y s (τ := ⟨τ, hτ.1⟩) (τ' := ⟨τ', s.sat τ hτ.1 τ' a h1 h2⟩) h2 ⟨_, y_mem i⟩
    rw [this]; exact hτ.2
  · have up : ∀ r : RegK Φ K₀, (fun τ : Φ'.T => r.1 ⟨τ, τ.2.1⟩) ∈ Quo K₁ (fun τ : Φ'.T => nul (Z τ)) τ₀ := fun r => by
      obtain ⟨k, F, H, a1, a2, a3, a4⟩ := s.gen r ⟨τ₀, τ₀.2.1⟩
      have q : ∀ (x : CharacteristicVector₂ (g + g) → ℂ) (P : MP _ K₀), MvPolynomial.aeval x (MvPolynomial.map
          (IntermediateField.inclusion hK).toRingHom P) = MvPolynomial.aeval x P := fun x P => by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
      exact ⟨k, _, _, a1.map _, a2.map _, (q _ H).symm ▸ a3, fun τ => by rw [q, q]; exact a4 ⟨τ, τ.2.1⟩⟩
    refine regK_le (Φ := Φ') hb (Quo K₁ (fun τ : Φ'.T => nul (Z τ)) τ₀) (fun c hc => ?_) (fun i => up ⟨_, y_mem i⟩)
      (up ⟨_, a_mem⟩) ?_ f.2
    · refine ⟨0, MvPolynomial.C ⟨c, localisedIntegers_le_toSubring hc⟩, 1, MvPolynomial.isHomogeneous_C _ _, MvPolynomial.isHomogeneous_one _ _,
        by simp, fun τ => ?_⟩
      rw [map_one, mul_one, MvPolynomial.aeval_C]; rfl
    · rintro ⟨k, F, H, a1, a2, a3, a4⟩
      exact ⟨k, H, F, a2, a1, a4 τ₀ ▸ mul_ne_zero (bn τ₀) a3, fun τ => by
        rw [← a4, Pi.inv_apply, inv_mul_cancel_left₀ (bn τ)]⟩

end MumfordTateTateForms.LG.LevelRing.K

namespace MumfordTateTateForms.LG.LevelRing
open K

theorem growRow_of (hB : BrgRow) : GrowRow := by
  intro K₀ n g Φ Z c l s H K₁ hK fin b hb hd d e he h
  have P := pre_grow hK hb hd h H.pre he
  have L := lift hK hb hd h
  refine ⟨std_grow hK hb hd h hB s H.b_dvd.2.1 fin, ⟨⟨H.b_dvd.1, hb, H.b_dvd.2.2.1.trans hd, hK H.b_dvd.2.2.2⟩, P.dom, P.chart,
    P.an, P.etale⟩, lift' hK hb hd h, rel_grow L, ?_, fun p _ io w S => ⟨rel_grow (fun f hf => ?_) S.1, fun τ hτ => ?_⟩⟩
  · rintro ⟨⟨r, v, a⟩, a'⟩
    obtain ⟨v', m, q⟩ := L _ v.2
    refine ⟨⟨fun j i => IntermediateField.inclusion hK (r j i), ⟨v', m⟩, fun y hy => ?_⟩, fun i k k' => ?_⟩
    · have := a y hy.1
      rw [← q y hy] at this
      exact this
    · obtain ⟨u, u', a⟩ := a' i k k'
      obtain ⟨x, m, q⟩ := L _ u.2
      obtain ⟨x', m', q'⟩ := L _ u'.2
      exact ⟨⟨x, m⟩, ⟨x', m'⟩, fun y hy => ⟨(a y hy.1).1.trans (q y hy).symm, (a y hy.1).2.trans (q' y hy).symm⟩⟩
  · obtain ⟨f', m, q⟩ := L f hf.1
    exact ⟨f', ⟨m, fun τ hτ => q τ hτ.1 ▸ hf.2 τ ⟨hτ.1.1, hτ.2⟩⟩, q⟩
  · exact ⟨(S.2 τ ⟨hτ.1.1, hτ.2⟩).1, fun τ' h' => (S.2 τ ⟨hτ.1.1, hτ.2⟩).2 τ' ⟨h'.1.1, h'.2⟩⟩

end MumfordTateTateForms.LG.LevelRing
