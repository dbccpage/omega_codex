import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.PrimeDegreeEstimate
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

private theorem val_mem_sS_iff (S : Finset (P ka K)) (V : P ka K) : V.1 ∈ sS S ↔ V ∈ S :=
  ⟨fun ⟨_, hz, h⟩ => (Subtype.ext h : _ = V) ▸ hz, fun h => ⟨V, h, rfl⟩⟩

private theorem map_psm_eq_sum_map_pow (io : Om →+* ℂ) (B : Multiset Om) (m : ℕ) :
    io (psm B m) = ((B.map io).map (· ^ m)).sum := by
  simp [psm, map_multiset_sum]

private theorem map_psm_bind_eq_norm_sq_mul (io : Om →+* ℂ) (A : Multiset Om) (u : Om) (m : ℕ)
    (hA : A.map (fun a => (starRingEnd ℂ) (io a)) = A.map fun a => io a⁻¹) :
    io (psm ((A.map (u * ·)).bind fun a => (A.map (·⁻¹)).map (a * ·)) m) =
      ((‖io (psm A m)‖ ^ 2 : ℝ) : ℂ) * io (u ^ m) := by
  have h1 : psm ((A.map (u * ·)).bind fun a => (A.map (·⁻¹)).map (a * ·)) m =
      u ^ m * psm A m * psm (A.map (·⁻¹)) m := by
    simp only [psm, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  have h2 : io (psm (A.map (·⁻¹)) m) = (starRingEnd ℂ) (io (psm A m)) := by
    rw [map_psm_eq_sum_map_pow, map_psm_eq_sum_map_pow, Multiset.map_map io, Function.comp_def, ← hA, map_multiset_sum]
    simp
  rw [h1, map_mul, map_mul, h2, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

private theorem finsum_cond_eq_finset_sum {X R : Type} [AddCommMonoid R] (T : Finset X) (p : X → Prop) (h : ∀ x, x ∈ T ↔ p x)
    (f : X → R) : ∑ᶠ (x) (_ : p x), f x = ∑ x ∈ T, f x := by
  rw [← finsum_mem_coe_finset]; simp only [Finset.mem_coe, h]

private theorem map_sn_eq_sum_deg_mul_norm_sq (io : Om →+* ℂ) (S T : Finset (P ka K)) (n : ℕ) (A : Sat ka K Om) (u : P ka K → Om)
    (hT : ∀ V, V ∈ T ↔ V ∉ S ∧ V.deg ∣ n)
    (hA : ∀ V, V ∉ S → (A V).map (fun a => (starRingEnd ℂ) (io a)) = (A V).map fun a => io a⁻¹) :
    io ((Sat.mul (fun V => (A V).map (u V * ·)) A.inv).sn (sS S) n) =
      ∑ V ∈ T, (((V.deg : ℝ) * ‖io (psm (A V) (n / V.deg))‖ ^ 2 : ℝ) : ℂ) * io (u V ^ (n / V.deg)) := by
  rw [Sat.sn, finsum_cond_eq_finset_sum T _ (fun V => by rw [hT, val_mem_sS_iff]), map_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [map_mul, Sat.mul, Sat.inv, map_psm_bind_eq_norm_sq_mul io _ _ _ (hA V ((hT V).1 hV).1)]
  push_cast; simp [mul_assoc]

theorem twistAverage_of_lemmas : R0 → RayCharacterTwistNoSelfTwist → ExistsAuxiliaryCommGroup → RankinSelbergZerosPolesLocation → JacquetShalikaBound₄ → R3 → CuspidalLargePrimeEstimate := by
  intro h0 hNT hRG hOR hJS h3 ka K Om _ _ _ _ gen K0 om ψ k fr sq S A hsq hS hA io n₀ ε hn hε
  obtain ⟨hfin, hF, hch, hal, hW, -⟩ := id fr
  obtain ⟨_, hpl⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF).2.2
  have hq : (0 : ℝ) < Nat.card ka := by exact_mod_cast Nat.card_pos
  have hr2 : ‖io sq‖ ^ 2 = Nat.card ka := by rw [← norm_pow, ← map_pow, hsq]; simp
  have hr : 0 < ‖io sq‖ := by
    rcases (norm_nonneg (io sq)).eq_or_lt with h | h
    · rw [← h] at hr2; linarith
    · exact h
  have hsq0 : sq ≠ 0 := by rintro rfl; simp at hr
  have hTex : ∀ (S : Finset (P ka K)) (n : ℕ), ∃ T : Finset (P ka K), ∀ V, 1 ≤ n →
      (V ∈ T ↔ V ∉ S ∧ V.deg ∣ n) := by
    intro S n
    refine ⟨(n.divisors.biUnion fun d => (hpl d).1.toFinset) \ S, fun V h1 => ?_⟩
    have : n ≠ 0 := by omega
    simp [this, and_comm]
  choose T hT using hTex
  obtain ⟨E, -, hE⟩ := (h0 ka K Om gen K0 om ψ k fr sq S A hsq hS hA).2
  have hU := fun V hV => (hE V hV).2.2.2 io
  choose t ht using hW.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h])
  obtain ⟨B, B', hB⟩ := h3 ka K Om gen K0 om ψ k fr sq S A hsq hS hA k A hA
  obtain ⟨o1, o2⟩ := hOR ka K Om gen K0 om ψ k fr sq S A hsq hS hA k A B B' io hA hB
  obtain ⟨h, hG⟩ := hRG ka K Om gen K0 om ψ k fr
  set C : ℝ := (B'.map io).card + (B.map io).card with hC
  obtain ⟨M, hM⟩ := exists_nat_gt ((n₀ : ℝ) * (h * C) / (ε / 2))
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  obtain ⟨G, _, _, N, cl, hN, hcl, hh, hMG, hi⟩ := hG S n₀ M hn
  refine Exists.elim (card_bound_of_prime_power_image io (fun V : P ka K => V.deg) T hT S N.support
    (fun n V => (V.deg : ℝ) * ‖io (psm (A V) (n / V.deg))‖ ^ 2) (fun _ _ => by positivity)
    (fun n => (Nat.card ka : ℝ) ^ n) (fun _ => by positivity) C ?_ ?_
    (fun V => cl (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1))) _ h hh ?_ n₀ M hn (by exact_mod_cast hM0) hMG hi ε hε
    (by rw [div_lt_iff₀ (by positivity)] at hM; rw [div_mul_eq_mul_div, div_le_iff₀ hM0]; linarith))
    fun e₀ he₀ => ?_
  rotate_right
  · refine ⟨e₀, fun e he hee => ?_⟩
    obtain ⟨a1, a2⟩ := he₀ e he hee
    have hn1 : 1 ≤ n₀ * e := Nat.mul_pos hn he.pos
    refine ⟨le_of_eq_of_le (finsum_cond_eq_finset_sum _ _ (fun V => ?_) _) a1, fun V hV hd => ?_⟩
    · rw [Finset.mem_filter, hT _ _ _ hn1, and_assoc]
    · have := a2 V hV hd
      have h1 : n₀ * e / V.deg = 1 := by rw [hd]; exact Nat.div_self hn1
      simpa only [h1] using this
  · intro n h1
    have s := map_sn_eq_sum_deg_mul_norm_sq io S (T S n) n A (fun _ => 1) (fun V => hT S n V h1) hU
    simp only [one_mul, Multiset.map_id', one_pow, map_one, mul_one] at s
    rw [hB.1.2 n h1, ← Complex.ofReal_sum, map_sub, map_psm_eq_sum_map_pow, map_psm_eq_sum_map_pow] at s
    refine (Real.le_norm_self _).trans ?_
    rw [← Complex.norm_real, ← s, hC, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (norm_powerSum_le_card_mul_pow _ _ ?_ _) (norm_powerSum_le_card_mul_pow _ _ ?_ _))
    · intro b hb
      obtain ⟨b, hb2, rfl⟩ := Multiset.mem_map.1 hb
      exact (o2 b hb2).le
    · intro b hb
      obtain ⟨b, hb2, rfl⟩ := Multiset.mem_map.1 hb
      exact (o1 b hb2).le
  · intro V hV δ hδ
    rcases Nat.eq_zero_or_pos V.deg with hd | hd
    · refine Eventually.of_forall fun n _ => ?_
      simp only [hd, Nat.cast_zero, zero_mul]; positivity
    have hd' : (0 : ℝ) < V.deg := by exact_mod_cast hd
    have e1 := eventually_norm_powerSum_le_mul_pow ((A V).map io) (‖io sq‖ ^ V.deg) (by positivity) (fun b hb => by
      obtain ⟨b, hb2, rfl⟩ := Multiset.mem_map.1 hb
      exact hJS ka K Om gen K0 om ψ k fr sq S A hsq hS hA io V hV b hb2) (√(δ / V.deg)) (by positivity)
    filter_upwards [(Nat.tendsto_div_const_atTop hd.ne').eventually e1] with n e1 hdv
    rw [← map_psm_eq_sum_map_pow, ← pow_mul, Nat.mul_div_cancel' hdv] at e1
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul, hr2,
      div_mul_eq_mul_div, le_div_iff₀ hd'] at e2
    linarith
  · intro χ hu δ hδ
    have hfo : IsOfFinOrder (χ.comp cl) := isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card G, Nat.card_pos, by
      ext x; simp [← map_pow χ]⟩
    obtain ⟨c1, c2⟩ := hNT ka K Om gen K0 om ψ k fr sq S A hsq hS hA pi N (χ.comp cl) ht hN
      ⟨fun x hx => by simp [hcl.1 x hx], fun x hx hx' => by simp [hcl.2 x hx hx']⟩ hfo
    have hS' : (S ∪ N.support).Nonempty := hS.mono Finset.subset_union_left
    have hA' : Cusp k sq (sS (S ∪ N.support)) A := by
      obtain ⟨k1, φ, N', a1, a2, a3⟩ := hA
      exact ⟨k1, φ, N', a1, a2, fun V hV => a3 V fun h => hV
        ((val_mem_sS_iff _ _).2 (Finset.mem_union_left _ ((val_mem_sS_iff _ _).1 h)))⟩
    obtain ⟨D, D', hD⟩ := h3 ka K Om gen K0 om ψ k fr sq _ _ hsq hS' c1 k A hA'
    obtain ⟨p1, -⟩ := hOR ka K Om gen K0 om ψ k fr sq _ _ hsq hS' c1 k A D D' io hA' hD
    have hD' : D' = 0 := Multiset.eq_zero_of_forall_notMem fun b hb =>
      hu (c2 ⟨b / sq ^ 2, (hD.2.2.2 _).1 (by rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hsq0)])⟩)
    have e1 := eventually_norm_powerSum_le_mul_pow (D.map io) _ hq (fun b hb => by
      obtain ⟨b, hb2, rfl⟩ := Multiset.mem_map.1 hb
      exact p1 b hb2) δ hδ
    filter_upwards [e1, eventually_ge_atTop 1] with n e1 h1
    have s := map_sn_eq_sum_deg_mul_norm_sq io _ (T (S ∪ N.support) n) n A
      (fun V => ((χ.comp cl) (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om)) (fun V => hT _ n V h1)
      (fun V hV => hU V fun h => hV (Finset.mem_union_left _ h))
    have s2 := hD.1.2 n h1
    rw [hD'] at s2
    have s3 := s.symm.trans (congrArg io s2)
    simp only [map_pow χ, Units.val_pow_eq_pow_val]
    simp only [MonoidHom.comp_apply] at s3
    rw [s3, ← map_psm_eq_sum_map_pow] at *
    simpa [psm] using e1
end PadicSections.G.FunctionFieldLanglands.B2
