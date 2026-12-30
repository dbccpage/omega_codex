import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {k : Type} [Field k] [CharP k p] (d : Derivation ℤ k k)

omit hp in
theorem derivation_pow_prime_eq_zero (c : k) : d (c ^ p) = 0 := by
  rw [d.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit hp in
theorem derivation_iterate_pow_prime_mul (c x : k) (m : ℕ) : ((d : Module.End ℤ k) ^ m) (c ^ p * x) = c ^ p * ((d : Module.End ℤ k) ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' _ m, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp only [Derivation.coeFn_coe]
    rw [d.leibniz, derivation_pow_prime_eq_zero, smul_zero, add_zero, smul_eq_mul]

omit hp [CharP k p] in
theorem derivation_iterate_pow_eq_descFactorial_mul {s : k} (h : d s = 1) (i m : ℕ) : ((d : Module.End ℤ k) ^ m) (s ^ i) = i.descFactorial m * s ^ (i - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' _ m, Module.End.mul_apply, ih, ← nsmul_eq_mul, map_nsmul]
    simp only [Derivation.coeFn_coe]
    rw [d.leibniz_pow, h, Nat.descFactorial_succ, Nat.sub_sub]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring

theorem iterate_logDeriv_eq_neg_pow {s : k} (h : d s = 1) (hs : ∀ x : k, ∃ b : Fin p → k, x = ∑ i, s ^ i.1 * b i ^ p)
    (hx : ∀ x y : k, ∃ r, (x + y) ^ (p - 1) * d (x + y) = x ^ (p - 1) * d x + y ^ (p - 1) * d y + d r) (f : k) :
    ((d : Module.End ℤ k) ^ (p - 1)) (d f / f) = -(d f / f) ^ p := by
  have p1 : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.out.pos
  have z : ∀ r, ((d : Module.End ℤ k) ^ (p - 1)) (d r) = 0 := fun r => by
    obtain ⟨b, rfl⟩ := hs r
    rw [← Derivation.coeFn_coe, ← Module.End.mul_apply, ← pow_succ, p1, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_comm, derivation_iterate_pow_prime_mul, derivation_iterate_pow_eq_descFactorial_mul d h, Nat.descFactorial_of_lt i.2]; simp
  have w : (((p - 1).factorial : ℕ) : k) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.wilsons_lemma p)
    rwa [map_natCast, map_neg, map_one] at this
  have key : ((d : Module.End ℤ k) ^ (p - 1)) (f ^ (p - 1) * d f) = -(d f) ^ p := by
    obtain ⟨b, rfl⟩ := hs f
    refine Finset.sum_induction _ (fun f => ((d : Module.End ℤ k) ^ (p - 1)) (f ^ (p - 1) * d f) = -(d f) ^ p) (fun x y a b => ?_) (by simp [hp.out.ne_zero]) fun i _ => ?_
    · obtain ⟨r, hr⟩ := hx x y
      rw [hr, map_add, map_add, a, b, z, map_add, add_pow_char]; ring
    · rw [d.leibniz, derivation_pow_prime_eq_zero, smul_zero, zero_add, d.leibniz_pow, h]
      rcases i with ⟨_ | i, hi⟩
      · simp [hp.out.ne_zero]
      · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, mul_one]
        generalize b _ ^ p = c
        have n : ((i + 1 : ℕ) : k) ^ p = (i + 1 : ℕ) := map_natCast (frobenius k p) _
        have e : (s ^ (i + 1) * c) ^ (p - 1) * (c * ((i + 1 : ℕ) * s ^ i)) = (c * ((i + 1 : ℕ) * s ^ i)) ^ p * s ^ (p - 1) := by
          rw [mul_pow c, mul_pow _ (s ^ i), n]
          generalize p - 1 = q at p1
          rw [← p1]; ring
        rw [e, derivation_iterate_pow_prime_mul, derivation_iterate_pow_eq_descFactorial_mul d h, Nat.descFactorial_self, w, Nat.sub_self]; ring
  by_cases f0 : f = 0
  · simp [f0, hp.out.ne_zero]
  have e : d f / f = f⁻¹ ^ p * (f ^ (p - 1) * d f) := by
    generalize p - 1 = q at p1
    rw [← p1, inv_pow, pow_succ]; field_simp
  conv_lhs => rw [e, derivation_iterate_pow_prime_mul, key]
  rw [div_eq_mul_inv]; ring

theorem coeff_eq_zero_of_sum_mul_eq_zero_of_perfect {n : ℕ} (h : Fin n → k) (hh : ∀ i, ((d : Module.End ℤ k) ^ (p - 1)) (h i) = -h i ^ p)
    (hi : ∀ c : Fin n → ℤ, ∑ i, c i * h i = 0 → ∀ i, (p : ℤ) ∣ c i) (T : Finset (Fin n)) :
    ∀ c : Fin n → k, (∀ i m, ∃ x, x ^ p ^ m = c i) → (∀ i ∉ T, c i = 0) → ∑ i, c i * h i = 0 → ∀ i, c i = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun c _ h _ i => h i (by simp)
  | insert a T ha ih =>
    intro c hc hT h0
    by_cases ca : c a = 0
    · refine ih c hc (fun i hi => ?_) h0
      by_cases ia : i = a
      · rw [ia, ca]
      · exact hT i (by simp [ia, hi])
    exfalso
    choose x hx using hc
    let e := fun i => x i 1 / x a 1
    have he : ∀ i, e i ^ p = c i / c a := fun i => by
      rw [div_pow, ← hx i 1, ← hx a 1, pow_one]
    have inj : ∀ y z : k, y ^ p = z ^ p → y = z := fun y z h => frobenius_inj k p h
    have ea : e a = 1 := inj _ _ (by rw [he, div_self ca, one_pow])
    have r1 : ∑ i, e i ^ p * h i = 0 := by
      simp only [he, div_mul_eq_mul_div, ← Finset.sum_div, h0, zero_div]
    have r2 : ∑ i, e i * h i = 0 := by
      have := congrArg ((d : Module.End ℤ k) ^ (p - 1)) r1
      simp only [map_sum, derivation_iterate_pow_prime_mul, hh, map_zero, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, ← mul_pow] at this
      rw [← sum_pow_char] at this
      exact pow_eq_zero_iff hp.out.ne_zero |>.1 this
    have r3 := ih (fun i => e i ^ p - e i) (fun i m => by
      refine ⟨x i m / x a m - x i (m + 1) / x a (m + 1), ?_⟩
      rw [sub_pow_char_pow, div_pow, hx, hx, he]
      congr 1
      refine inj _ _ ?_
      rw [he, ← pow_mul, ← pow_succ, div_pow, hx, hx]) (fun i hi => by
      by_cases ia : i = a
      · simp [ia, ea]
      · have : e i = 0 := inj _ _ (by rw [he, hT i (by simp [ia, hi]), zero_div, zero_pow hp.out.ne_zero])
        simp [this, hp.out.ne_zero]) (by simp only [sub_mul, Finset.sum_sub_distrib, r1, r2, sub_self])
    choose z hz using fun i => (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self k p).2 (sub_eq_zero.1 (r3 i)))
    have := (CharP.intCast_eq_zero_iff k p _).2 (hi z (by simp only [hz, r2]) a)
    rw [hz, ea] at this
    exact one_ne_zero this
end

theorem exists_residue_derivation_logDeriv_iterate {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} (h : IsSmoothWithCoordinate v D L s) (h1 : D s = 1) :
    ∃ (O : Subring F) (k : Type) (_ : Field k) (_ : CharP k p) (π : O →+* k) (d : Derivation ℤ k k), (∀ x, x ∈ O ↔ x ∈ L ∧ v x ≤ 1) ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ v x < 1) ∧
      (∀ x ∈ O, D x ∈ O) ∧ (∀ x y : O, D x = y → d (π x) = π y) ∧ ∀ f, ((d : Module.End ℤ k) ^ (p - 1)) (d f / f) = -(d f / f) ^ p := by
  have hp1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  have hp0 : (p : F) ≠ 0 := v.pos_iff.1 (by rw [s0_nat hc]; exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero))
  obtain ⟨O, k, _, _, π, hO, hπ, h0⟩ := s0_res hv hp1 L.toSubfield
  have hD : ∀ a ∈ L, D a ∈ L ∧ v (D a) ≤ v a := fun a ha => by simpa [h1] using h.2.2.2.2 a ha
  have hm : ∀ x ∈ O, D x ∈ O := fun x hx => (hO _).2 ⟨(hD x ((hO _).1 hx).1).1, (hD x ((hO _).1 hx).1).2.trans ((hO _).1 hx).2⟩
  let E : O → O := fun x => ⟨D x, hm _ x.2⟩
  choose σ hσ using hπ
  have a : ∀ x : O, π (E (σ (π x))) = π (E x) := fun x => by
    have := (h0 (σ (π x) - x)).1 (by rw [map_sub, hσ, sub_self])
    rw [← sub_eq_zero, ← map_sub, h0]
    refine lt_of_le_of_lt ?_ this
    simpa [E] using (hD _ ((hO _).1 (σ (π x) - x).2).1).2
  let d0 : k →+ k := AddMonoidHom.mk' (fun y => π (E (σ y))) fun y z => by
    rw [← map_add, ← congrArg₂ (· + ·) (hσ y) (hσ z), ← map_add, a]
    congr 1; ext; simp [E]
  let d : Derivation ℤ k k := Derivation.mk' d0.toIntLinearMap fun y z => by
    show π (E (σ (y * z))) = y * π (E (σ z)) + z * π (E (σ y))
    have : π (E (σ (π (σ y * σ z)))) = π (σ y * E (σ z) + σ z * E (σ y)) := by
      rw [a]; congr 1; ext; simp [E]
    simpa only [map_add, map_mul, hσ] using this
  have b : ∀ x y : O, D x = y → d (π x) = π y := fun x y e => (a x).trans (congrArg π (Subtype.ext e))
  let s' : O := ⟨s, (hO _).2 ⟨h.1.1, h.1.2.1⟩⟩
  refine ⟨O, k, _, ‹_›, π, d, hO, fun y => ⟨_, hσ y⟩, h0, hm, b, iterate_logDeriv_eq_neg_pow d (s := π s') (by rw [b s' 1 h1, map_one]) (fun y => ?_) fun y z => ?_⟩
  · rw [← hσ y]
    generalize σ y = y
    obtain ⟨b, hb⟩ := s0_exp hv hc h y ((hO _).1 y.2).1
    replace hb := hb.trans_lt (mul_lt_one_of_nonneg_of_lt_one_right ((hO _).1 y.2).2 (v.nonneg _) hp1)
    have hb1 : ∀ j, v (b j) ≤ 1 := fun j => by
      refine (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s0_one hv hp1 L.toSubfield h.1.1 h.1.2.1 h.1.2.2 (fun i => (b i).1) (fun i => (b i).2) j).trans ?_)
      have := s0_sub hv y.1 (y.1 - ∑ i, s ^ i.1 * (b i).1 ^ p)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le ((hO _).1 y.2).2 hb.le)
    refine ⟨fun i => π ⟨b i, (hO _).2 ⟨(b i).2, hb1 i⟩⟩, ?_⟩
    rw [← sub_eq_zero]
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_sub]
    rw [h0]
    simpa [s'] using hb
  · rw [← hσ y, ← hσ z]
    generalize σ y = y, σ z = z
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out y z
    refine ⟨π (y * z * r), ?_⟩
    rw [← map_add π, b _ (E _) rfl, b _ (E _) rfl, b _ (E _) rfl, b _ (E _) rfl]
    simp only [← map_pow, ← map_mul, ← map_add]
    congr 1; ext
    have e : (y.1 + z) ^ p = y.1 ^ p + z.1 ^ p + p • (y.1 * z * r) := by
      have := congrArg Subtype.val hr
      push_cast at this; rw [this, nsmul_eq_mul]; ring
    have e := congrArg D e
    rw [map_add D (_ + _), map_add D (_ ^ _), map_nsmul, D.leibniz_pow, D.leibniz_pow, D.leibniz_pow] at e
    simp only [nsmul_eq_mul, smul_eq_mul, ← mul_add] at e
    exact mul_left_cancel₀ hp0 e

theorem logarithmicFormsLemma_holds : LogarithmicFormsLemma := by
  intro p hp F _ _ v D L _ hv hc s n f h h1 hf hi c j
  obtain ⟨O, k, _, _, π, d, hO, hπ, h0, hm, hd, hC⟩ := exists_residue_derivation_logDeriv_iterate hv hc h h1
  have lg : ∀ f ∈ L, ∃ (x : O) (g : k), x.1 = D f / f ∧ π x = d g / g := fun f hf => by
    by_cases f0 : f = 0
    · exact ⟨0, 0, by simp [f0], by simp⟩
    obtain ⟨N, ϖ, -, hA, -, hx⟩ := h.2.1 {⟨f, hf⟩}
    obtain ⟨m, e⟩ := (hx f (hA ⟨f, hf⟩ (by simp))).1 f0
    rw [← norm_zpow] at e
    generalize ϖ ^ m = u at e
    have u0 : u ≠ 0 := norm_pos_iff.1 (e ▸ v.pos f0)
    have g1 : v (u⁻¹ • f) = 1 := by rw [Algebra.smul_def, map_mul, hc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
    have e2 : D (u⁻¹ • f) * (u⁻¹ • f)⁻¹ = D f / f := by
      rw [D.map_smul, ← div_eq_mul_inv, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simpa using u0)]
    have gL : u⁻¹ • f ∈ L := L.smul_mem hf
    generalize u⁻¹ • f = g at g1 e2 gL
    have g0 : g ≠ 0 := v.pos_iff.1 (g1 ▸ one_pos)
    let y : O := ⟨g, (hO _).2 ⟨gL, g1.le⟩⟩
    let y' : O := ⟨g⁻¹, (hO _).2 ⟨inv_mem gL, by rw [map_inv₀, g1, inv_one]⟩⟩
    refine ⟨⟨D g, hm _ y.2⟩ * y', π y, e2, ?_⟩
    rw [map_mul, hd y ⟨D g, hm _ y.2⟩ rfl, div_eq_mul_inv]
    congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one π]
    exact congrArg π (Subtype.ext (inv_mul_cancel₀ g0))
  choose x g hx hg using fun i => lg (f i) (hf i)
  simp only [← hx] at hi ⊢
  obtain ⟨m, -, hM⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨j, Finset.mem_univ _⟩
  refine (hM j (Finset.mem_univ _)).trans (not_lt.1 fun lt => ?_)
  have cp : 0 < ‖c m‖ := (v.nonneg _).trans_lt lt
  have c0 := norm_pos_iff.1 cp
  have mk : ∀ u : Qb p, ‖u‖ ≤ 1 → algebraMap _ F u ∈ O := fun u hu => (hO _).2 ⟨L.algebraMap_mem u, by rwa [hc]⟩
  have n1 : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one cp]; exact hM i (Finset.mem_univ _)
  have := coeff_eq_zero_of_sum_mul_eq_zero_of_perfect (p := p) d (fun i => π (x i)) (fun i => by rw [hg, hC]) (fun z hz => hi z (by
      have := (h0 (∑ i, z i * x i)).1 (by simpa using hz)
      simpa using this)) Finset.univ (fun i => π ⟨_, mk _ (n1 i)⟩) (fun i q => by
      have q0 : 0 < p ^ q := pow_pos hp.out.pos q
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c i / c m) q0
      refine ⟨π ⟨_, mk w ((pow_le_one_iff_of_nonneg (norm_nonneg _) q0.ne').1 (by rw [← norm_pow, hw]; exact n1 i))⟩, ?_⟩
      rw [← map_pow]; congr 1; ext
      simp only [SubmonoidClass.mk_pow, ← map_pow, hw]) (by simp) (by
      simp only [← map_mul, ← map_sum]
      rw [h0]
      have : ((∑ i, (⟨_, mk _ (n1 i)⟩ : O) * x i : O) : F) = (∑ i, c i • (x i).1) / algebraMap _ F (c m) := by
        simp [Finset.sum_div, Algebra.smul_def, div_mul_eq_mul_div]
      rwa [this, map_div₀, hc, div_lt_one cp]) m
  rw [h0] at this
  simp [c0] at this
end ProPGrothendieck.CurveTowers.G
