import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

private theorem exists_pos_norm_bound_lt (B : Multiset ℂ) (q : ℝ) (hq : 0 < q) (h : ∀ b ∈ B, ‖b‖ < q) :
    ∃ θ, 0 < θ ∧ θ < q ∧ ∀ b ∈ B, ‖b‖ ≤ θ := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨q / 2, by positivity, by linarith, by simp⟩
  | cons b B ih =>
    obtain ⟨θ, h0, h1, h2⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    refine ⟨max θ ‖b‖, lt_max_of_lt_left h0, max_lt h1 (h b (Multiset.mem_cons_self _ _)), fun c hc => ?_⟩
    rcases Multiset.mem_cons.1 hc with rfl | hc
    exacts [le_max_right _ _, le_max_of_le_left (h2 c hc)]

private theorem exists_norm_powerSum_le_card_mul_rpow (B : Multiset ℂ) (r : ℝ) (hr : 1 < r) (h : ∀ b ∈ B, ‖b‖ < r ^ 2) :
    ∃ de : ℝ, 0 < de ∧ ∀ n : ℕ, ‖(B.map (· ^ n)).sum‖ ≤ B.card * r ^ (2 * n * (1 - de)) := by
  have r0 : 0 < r := by linarith
  obtain ⟨θ, h0, h1, h2⟩ := exists_pos_norm_bound_lt B _ (by positivity) h
  have : Real.logb r θ < 2 := (Real.logb_lt_iff_lt_rpow hr h0).2 (by rwa [Real.rpow_two])
  refine ⟨1 - Real.logb r θ / 2, by linarith, fun n => ?_⟩
  rw [show 2 * (n : ℝ) * (1 - (1 - Real.logb r θ / 2)) = Real.logb r θ * n by ring, Real.rpow_mul_natCast r0.le,
    Real.rpow_logb r0 hr.ne' h0]
  exact norm_powerSum_le_card_mul_pow B θ h2 n

private theorem mem_iff_pow_card_eq_one_of_mul_mem {F : Type} [Field F] (T : Finset F) (h1 : 1 ∈ T) (h0 : 0 ∉ T)
    (hm : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T) (u : F) : u ∈ T ↔ u ^ T.card = 1 := by
  have hc : 0 < T.card := Finset.card_pos.2 ⟨1, h1⟩
  have a : ∀ u ∈ T, u ^ T.card = 1 := fun u hu => by
    have u0 : u ≠ 0 := fun e => h0 (e ▸ hu)
    have e : T.image (u * ·) = T := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 (hm u hu)) (Finset.card_image_of_injective _ (mul_right_injective₀ u0)).ge
    have p : ∏ x ∈ T.image (u * ·), x = ∏ x ∈ T, u * x := Finset.prod_image (mul_right_injective₀ u0).injOn
    rw [e, Finset.prod_mul_distrib, Finset.prod_const] at p
    exact (mul_eq_right₀ (Finset.prod_ne_zero_iff.2 fun x hx e => h0 (e ▸ hx))).1 p.symm
  have e : T = (Polynomial.nthRoots T.card (1 : F)).toFinset := Finset.eq_of_subset_of_card_le
    (fun x hx => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hc).2 (a x hx)))
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  exact ⟨a u, fun h => by rw [e]; exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hc).2 h)⟩

private theorem map_powerSum_bind_inv_eq_mul_conj {Om : Type} [Field Om] (io : Om →+* ℂ) (A A' : Multiset Om) (m : ℕ)
    (hA : A'.map (fun a => (starRingEnd ℂ) (io a)) = A'.map fun a => io a⁻¹) :
    io (psm (A.bind fun a => (A'.map (·⁻¹)).map (a * ·)) m) = io (psm A m) * (starRingEnd ℂ) (io (psm A' m)) := by
  have e : (starRingEnd ℂ) (io (psm A' m)) = io (psm (A'.map (·⁻¹)) m) := by
    have := congrArg (fun M : Multiset ℂ => (M.map (· ^ m)).sum) hA
    simpa [psm, map_multiset_sum] using this
  rw [e, ← map_mul]
  congr 1
  generalize A'.map (·⁻¹) = D
  simp [psm, Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

private theorem multiset_map_pow_mul_map_pow_mul {Om : Type} [Field Om] (A : Multiset Om) (u v : Om) (d : ℕ) :
    (A.map (v ^ d * ·)).map (u ^ d * ·) = A.map ((u * v) ^ d * ·) := by
  simp [mul_pow, mul_assoc]

theorem orthogonality_implication_holds : Orth2Of := by
  intro wd hav xp r0 r3 hor l _ ka K _ _ _ C _ S j sq ok hl hsq k k' A A' io hA hA'
  obtain ⟨⟨V₀, hV₀⟩, pl, hpl, hx⟩ := xp l ka K C S j sq ok hl hsq
  obtain ⟨-, -, hsn, -⟩ := hav l ka K C S j sq ok hl hsq
  obtain ⟨hp, hc, hf, ff, hS, -⟩ := ok
  obtain ⟨g, K0, om, w⟩ := wd ka K ff
  obtain ⟨ψ, hψ⟩ := ConstantExtensionBaseChange.exists_addChar_ne_one ka (PadicAlgCl l)
  have fr : IsGlobalCharacterFrame ka K (PadicAlgCl l) g K0 om ψ := ⟨hf, ff, inferInstance, inferInstance, w, hψ⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (P ka K), ∀ V, V ∈ T ↔ V.1 ∈ S :=
    ⟨(hS.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).toFinset, fun V => Set.Finite.mem_toFinset _⟩
  have hs : ∀ V : P ka K, V.1 ∈ sS T ↔ V.1 ∈ S := fun V => ⟨fun ⟨z, a, b⟩ => b ▸ (hT z).1 a, fun h => ⟨V, (hT V).2 h, rfl⟩⟩
  have ne : T.Nonempty := ⟨V₀, (hT _).2 hV₀⟩
  rw [← hc] at hsq
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have q0 : sq ^ 2 ≠ 0 := by rw [hsq]; exact Nat.cast_ne_zero.2 (by omega)
  have cu : ∀ {k A}, Cusp (ka := ka) k sq S A → Cusp k sq (sS T) A :=
    fun ⟨a, φ, N, b, c, d⟩ => ⟨a, φ, N, b, c, fun V h => d V (mt (hs V).2 h)⟩
  obtain ⟨_, -, hE⟩ := (r0 ka K _ g K0 om ψ k' fr sq T A' hsq ne (cu hA')).2
  obtain ⟨B, B', hB⟩ := r3 ka K _ g K0 om ψ k fr sq T A hsq ne (cu hA) k' A' (cu hA')
  obtain ⟨o1, o2⟩ := hor ka K _ g K0 om ψ k fr sq T A hsq ne (cu hA) k' A' B B' io (cu hA') hB
  obtain ⟨⟨-, hL⟩, nd, -, htw⟩ := hB
  simp only [hs] at htw
  have e4 : (Nat.card ka : ℝ) = ‖io sq‖ ^ 2 := by rw [← norm_pow, ← map_pow, hsq]; simp
  have r1 : 1 < ‖io sq‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [← e4, one_pow]; exact_mod_cast hq)
  obtain ⟨de, d0, hde⟩ := exists_norm_powerSum_le_card_mul_rpow (B.map io) _ r1 fun b hb => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    exact e4 ▸ o1 y hy
  have b0 : 0 ∉ B' := fun h => by
    have := o2 0 h
    rw [map_zero, norm_zero] at this
    have : 0 = Nat.card ka := by exact_mod_cast this
    omega
  have dv : ∀ b, ∃ c, b = sq ^ 2 * c := fun b => ⟨b / sq ^ 2, (mul_div_cancel₀ _ q0).symm⟩
  have av : ∀ (M : Sat ka K (PadicAlgCl l)) n, ∀ z ∈ RationalChartPoints C S n, M.av C n z = psm (M (pl z)) (n / (pl z).deg) := fun M n z hz => by
    obtain ⟨s, a, -⟩ := hz.1
    have h : ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ HE.below s = V.1 := ⟨_, s, a, hpl z s a⟩
    obtain ⟨s', a', b'⟩ := h.choose_spec
    have e : h.choose = pl z := Subtype.ext (b'.symm.trans (hpl z s' a'))
    rw [Sat.av, dif_pos h, e]
  have c1 : ¬ A.IsUnramifiedTwist₂ S A' → B' = 0 := fun h => Multiset.eq_zero_of_forall_notMem fun b hb => by
    obtain ⟨c, rfl⟩ := dv b
    have c0 : c ≠ 0 := fun e => b0 (by simpa [e] using hb)
    refine h ⟨c⁻¹, fun V hV => ?_⟩
    rw [Sat.tw, (htw c).1 hb V hV, Sat.tw, multiset_map_pow_mul_map_pow_mul, inv_mul_cancel₀ c0]
    simp
  have c2 : A = A' → 1 ≤ B'.card ∧ ∀ u, sq ^ 2 * u ∈ B' ↔ u ^ B'.card = 1 := by
    rintro rfl
    have m : ∀ u, u ∈ B'.toFinset.image (· / sq ^ 2) ↔ sq ^ 2 * u ∈ B' := fun u => by
      simp only [Finset.mem_image, Multiset.mem_toFinset]
      exact ⟨fun ⟨b, hb, e⟩ => by rwa [← e, mul_div_cancel₀ _ q0], fun h => ⟨_, h, mul_div_cancel_left₀ _ q0⟩⟩
    have h1 : sq ^ 2 * 1 ∈ B' := (htw 1).2 fun V _ => by simp [Sat.tw]
    refine ⟨Multiset.card_pos_iff_exists_mem.2 ⟨_, h1⟩, fun u => ?_⟩
    rw [← m, mem_iff_pow_card_eq_one_of_mul_mem _ ((m 1).2 h1) (by rwa [m, mul_zero]) ?_,
      Finset.card_image_of_injective _ (fun x y e => (div_left_inj' q0).1 e), Multiset.toFinset_card_of_nodup nd]
    intro u hu v hv
    rw [m, htw] at hu hv ⊢
    intro V hV
    rw [Sat.tw, ← multiset_map_pow_mul_map_pow_mul]
    exact (hu V hV).trans (congrArg _ (hv V hV))
  refine ⟨B'.card, (B.map io).card, de, d0, fun h => by simp [c1 h], fun h => ?_, fun h n hn he => ?_⟩
  · obtain ⟨p, q⟩ := c2 h
    subst h
    refine ⟨p, fun u => (htw u).symm.trans (q u), fun n hn z hz => ?_⟩
    have n1 : 1 ≤ n := Nat.pos_of_ne_zero fun e => hn (e ▸ dvd_zero _)
    have : NeZero (B'.card : PadicAlgCl l) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) B'.card
    obtain ⟨a, b, -⟩ := (hx n n1).2.1 z hz
    have e := congrArg (psm · (n / (pl z).deg)) ((htw u).1 ((q u).2 hu.pow_eq_one) _ a)
    have e2 : psm (A.tw u (pl z)) (n / (pl z).deg) = u ^ n * psm (A (pl z)) (n / (pl z).deg) := by
      simp [psm, Sat.tw, mul_pow, Multiset.sum_map_mul_left, ← pow_mul, Nat.mul_div_cancel' b]
    rw [av A n z hz]
    by_contra H
    exact hn (hu.dvd_of_pow_eq_one n ((mul_eq_right₀ H).1 (e.trans e2).symm))
  · have s1 : psm B' n = B'.card * sq ^ (2 * n) := by
      rw [psm, Multiset.map_congr rfl (g := fun _ => sq ^ (2 * n)) fun b hb => ?_]
      · simp
      · rcases h with h | h
        · simp [c1 h] at hb
        · obtain ⟨c, rfl⟩ := dv b
          obtain ⟨i, hi⟩ := he h
          have : c ^ n = 1 := by rw [hi, pow_mul, ((c2 h).2 c).1 hb, one_pow]
          simp only [mul_pow, this, mul_one, pow_mul]
    have s2 : (A.mul A'.inv).sn (sS T) n = (A.mul A'.inv).sn S n := by simp only [Sat.sn, hs]
    have s3 := congrArg io (hL n hn)
    rw [s2, hsn _ n hn, finsum_mem_eq_finite_toFinset_sum _ (hx n hn).1, map_sum, s1] at s3
    rw [finsum_mem_eq_finite_toFinset_sum _ (hx n hn).1, Finset.sum_congr rfl (g := fun z => io ((A.mul A'.inv).av C n z)) fun z hz => ?_, s3]
    · refine le_of_eq_of_le ?_ (hde n)
      simp [psm, map_multiset_sum]
    · have hz := (Set.Finite.mem_toFinset _).1 hz
      simp only [av _ n z hz]
      exact (map_powerSum_bind_inv_eq_mul_conj io _ _ _ ((hE _ (mt (hT _).1 ((hx n hn).2.1 z hz).1)).2.2.2 io)).symm
end PadicSections.G.FunctionFieldLanglands.B2
