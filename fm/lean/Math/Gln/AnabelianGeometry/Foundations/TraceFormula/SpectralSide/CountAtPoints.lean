import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SpectralExpansion
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RationalSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem UrCpCntP_main : E0 → BaseChangeHypotheses₂ → CuspidalTypeRealization → UntwistedSideTraceAsSum → BaseChangeSecondAuxiliaryStatement → CuspidalPointCountForAll := by
  intro h0 hKt cp pu rt l _ ka K _ _ _ C _ S j sq ok hl hs k A hA
  obtain ⟨wd, -, -, -, pt, we, wl, -, -, -, ir, -, s1, tw, -, -, mp⟩ := id hKt
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hA.1; omega⟩
  have := ok.2.2.1
  have hF := ok.2.2.2.1
  have h1 := trivialExtension_ok hF
  have av := fun n (_ : 1 ≤ n) z => frobenius_mem_rationalChartPoints ok (n := n) (z := z)
  rw [← ok.2.1] at hs
  have q : (Nat.card ka : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have q' : (Nat.card ka : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) ok.2.2.2.2.1
  obtain ⟨gen, K0, om, ψ, pi, f0, f1, un, hK⟩ := exists_compatible_globalCharacterFrames j wd hF T
  obtain ⟨M, m₀, hM, hc⟩ := cp ka K _ gen K0 om _ k f1 pi T un hK sq A hs (cusp_mono₂ (fun V e => ⟨V, (hT _).2 e, rfl⟩) hA)
  obtain ⟨z₀, hz₀⟩ := (pt ka K C S T ok hT).1
  obtain ⟨D, hD, rfl, hDM, ty⟩ := (we ka K _ gen K0 om ψ k f0 pi T un hK z₀ hz₀ M (m₀ + k + 2) hM (by omega)).1
  obtain ⟨Φ, hΦ⟩ := (wl ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _)).2 0
  obtain ⟨hD', mp⟩ := mp ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _) _ j (WeightDataMap j D) rfl
  have hΦ' := (mp 0 [] Φ 0 hΦ).1
  have ty' := tyP_weightDataMap j ty
  have hb : 0 < D.b := period_pos₂ h1 (by omega) hD
  obtain ⟨e, e0, he⟩ := isOfFinOrder_iff_pow_eq_one.1 (hc _ (by omega) _ _ hD' rfl hDM ty' hΦ')
  obtain ⟨t, ht⟩ : ∃ t, t = fun A => trc (one ka K) (HeckeEigenspace (one ka K) (WeightDataMap j D) D.N sq A) (Rop (one ka K) D.N (j ∘ Φ)) := ⟨_, rfl⟩
  obtain ⟨n, A1, cu, uq, cl, sp⟩ := trace_kr_eq_spectral_sum s1 tw hF (by omega) hD' hT hs hΦ' t ht
  replace he : t A ^ e = 1 := ht ▸ he
  have t0 : t A ≠ 0 := fun z => by rw [z, zero_pow e0.ne'] at he; exact zero_ne_one he
  obtain ⟨ζ, hζ⟩ := exists_ringHom_eq_of_isIntegral j (x := (t A)⁻¹) (IsIntegral.of_pow e0 (by rw [inv_pow, he, inv_one]; exact isIntegral_one))
  obtain ⟨c1, c2⟩ := cl A t0
  obtain ⟨M2, A2, c, cu2, hpu⟩ := pu ka K _ gen K0 om _ k f1 pi D.T un hK sq _ _ _ hs hD' rfl ty' hΦ'
  have hr : (∑ i, if ![true, false] i then 1 else -1) = (D.b : ℤ) * 0 := by simp
  have L2 : ∀ (α : Type) (V : Fin 2 → α) e, SignedLegs ![true, false] V e = [(V 0, (e 0 : ℤ)), (V 1, -(e 1 : ℤ))] := fun _ V e => by simp [SignedLegs, List.finRange_succ]
  obtain ⟨h, rp, H⟩ := twisted_trace_eq_sum_period_rotation (Om := PadicAlgCl l) hKt rt ok av (by omega) hD hT hr fun X V Φ hX lg b =>
    ir ka K _ gen K0 om ψ k f0 pi D.T un hK X _ D 0 _ Φ hX hD rfl lg b (Or.inl ⟨ty, rfl, V 0, V 1, 1, one_pos, L2 _ _ _⟩)
  have it : ∀ n, 1 ≤ n → ∀ z : Fin 2 → ClosureCoordinateTuple C, (∀ i, z i ∈ RationalChartPoints C S n) → ∀ i d (m : ℕ), (∀ i', update z i (th C m (z i)) i' ∈ RationalChartPoints C S n) ∧
      h (d + (if ![true, false] i then 1 else -1) * m) n (update z i (th C m (z i))) = h d n z := fun n hn z hz i d m => by
    induction m with
    | zero => rw [show th C 0 (z i) = z i by ext; simp [th]]; simpa using hz
    | succ m ih =>
      have e : th C (m + 1) (z i) = th C 1 (th C m (z i)) := by ext; simp only [th]; rw [← pow_mul, ← pow_add]; congr 2; ring
      have := ((H n hn _ ih.1).1 (d + (if ![true, false] i then 1 else -1) * m)).2 i
      rw [update_idem, update_self, ← e, ih.2, add_assoc, ← mul_add_one] at this
      refine ⟨fun i' => ?_, by exact_mod_cast this⟩
      by_cases u : i' = i
      · subst u; rw [update_self, e]; exact av n hn _ (by simpa using ih.1 i')
      · simpa [u] using hz i'
  let E := (Fintype.equivFin {i // ¬ A.IsUnramifiedTwist₂ S (A1 i)}).symm
  refine ⟨D.b, _, M2, (Finset.univ.filter fun i => A.IsUnramifiedTwist₂ S (A1 i)).card, _, fun i => A1 (E i), fun i => (t A)⁻¹ * t (A1 (E i)), A2,
    fun n i i' => (t A)⁻¹ * ((Nat.card ka : PadicAlgCl l) ^ k)⁻¹ ^ n * c n i i', hb, ?_,
    rp_mul_geometric ok (rp 0) (a := ζ) (Subring.subset_closure ⟨e, e0, j.injective (by rw [map_pow, hζ, inv_pow, he, inv_one, map_one])⟩) (inv_ne_zero (pow_ne_zero k q)),
    fun ns => ?_, fun n hn z hz i => ?_, fun i => ⟨cu _, (E i).2⟩, fun i => ?_, fun n hn x hx y hy pr ap => ?_⟩
  · obtain ⟨i, hi⟩ := c1 1 (one_pow _)
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, hi⟩⟩
  · haveI : NeZero ((D.b : ℕ) : PadicAlgCl l) := ⟨Nat.cast_ne_zero.2 hb.ne'⟩
    obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) D.b
    choose σ hσ using c1
    have mem := fun c => Polynomial.mem_nthRootsFinset (x := c) hb (1 : PadicAlgCl l)
    refine (Finset.card_bij (fun c hc => σ c ((mem c).1 hc)) (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hσ _ _⟩) (fun a ha b hb' e => ?_) fun i hi => ?_).symm.trans hμ.card_nthRootsFinset
    · have a0 : a ≠ 0 := fun z => by have := (mem a).1 ha; rw [z, zero_pow hb.ne'] at this; exact zero_ne_one this
      refine (inv_mul_eq_one₀ a0).1 (ns _ fun V hV => ?_)
      have := (hσ a _ V hV).symm.trans (e ▸ hσ b _ V hV)
      rw [← satake_twist_twist₂, Sat.tw, ← this, ← Sat.tw, satake_twist_twist₂, inv_mul_cancel₀ a0]; simp [Sat.tw]
    · obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨a, (mem a).2 (c2 i a ha).1, uq _ _ fun V hV => (hσ _ _ V hV).trans (ha V hV).symm⟩
  · congr 1
    have := (it n hn z hz i (-((if ![true, false] i then 1 else -1) * D.b)) D.b).2
    rw [neg_add_cancel] at this
    rw [this]
    split_ifs
    · rw [← ((H n hn z hz).1 _).1]; simp
    · rw [← ((H n hn z hz).1 0).1]; simp
  · obtain ⟨a, b, d⟩ := cu2 i
    exact ⟨a, by omega, cusp_mono₂ (S := Pl' D.T) (fun V ⟨z, hz, e⟩ => e ▸ (hT z).1 hz) d⟩
  · have hz : ∀ i, ![x, y] i ∈ RationalChartPoints C S n := Fin.forall_fin_two.2 ⟨hx, hy⟩
    obtain ⟨per, p, e, hp, cn⟩ := H n hn _ hz
    have ne := (hp 0).2.2.2.2 1 ap
    have e1 := (hp 1).2.2.1 pr
    have d1 : (p 1).deg = n := by simpa [e1] using (hp 1).2.1
    have e0 : 0 < e 0 := Nat.pos_of_ne_zero fun z => by have := (hp 0).2.1; rw [z] at this; omega
    have lg := lg_signedLegs (X := one ka K) (D := D) hr hn (fun i => (hp i).2.1) fun i x hx e => (hp i).1 ((show p i = x from Subtype.ext e) ▸ hx)
    have L : SignedLegs ![true, false] p e = [(p 0, (e 0 : ℤ)), (p 1, -1)] := by simp [L2, e1]
    rw [mul_zero] at lg cn
    replace cn := cn (fun a b u => by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd u ne | exact absurd u.symm ne) Φ hΦ
      (ir ka K _ gen K0 om ψ k f0 pi D.T un hK _ _ D 0 _ Φ h1 hD rfl lg hΦ (Or.inl ⟨ty, rfl, _, _, _, Nat.cast_pos.2 e0, L⟩)).2
    have s : ∑ i ∈ Finset.range D.b, h 0 n ![th C i x, y] = ∑ d ∈ Finset.range D.b, h d n ![x, y] := by
      rw [← Finset.sum_range_reflect, ← sum_range_shift_of_periodic₂ (f := fun d => h d n ![x, y]) (fun d => (per d).1) (1 - D.b)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [← (it n hn _ hz 0 _ (D.b - 1 - i)).2]
      congr 1
      · simp only [cons_val_zero, if_true]; omega
      · ext1 a; fin_cases a <;> rfl
    have u := hpu _ (hp 0).1 _ (hp 1).1 (e 0) ne (by rw [d1, ← (hp 0).2.1]; simp)
    have a0 : ∀ B : Sat ka K (PadicAlgCl l), B.av C n x = _ := (hp 0).2.2.2.1
    have a1 : ∀ B : Sat ka K (PadicAlgCl l), B.av C n y = _ := (hp 1).2.2.2.1
    have pr : ∀ B : Sat ka K (PadicAlgCl l), ((SignedLegs ![true, false] p e).map (ev (k + 1) sq B)).prod = ((Nat.card ka : PadicAlgCl l) ^ k) ^ n * (B.av C n x * B.inv.av C n y) := fun B => by
      rw [prod_map_ev_eq_pow_mul_prod_psm B _ fun i => (hp i).2.1, mul_comm k, pow_mul, hs, a0, a1]; simp
    have v0 : ∀ B : Sat ka K (PadicAlgCl l), ev 1 sq B (p 0, (e 0 : ℤ)) = B.av C n x := fun B => by simp [a0, ev, psm]
    have v1 : ∀ B : Sat ka K (PadicAlgCl l), ev 1 sq B (p 1, -1) = B.inv.av C n y := fun B => by simp [a1, ev, psm, e1, Sat.inv]
    rw [← L, sp 0 _ _ lg hΦ', ← Finset.sum_filter_add_sum_filter_not _ fun i => A.IsUnramifiedTwist₂ S (A1 i), Finset.sum_congr (s₁ := Finset.univ.filter fun i => A.IsUnramifiedTwist₂ S (A1 i)) (g := fun _ => t A * ((SignedLegs ![true, false] p e).map (ev (k + 1) sq A)).prod) rfl fun i hi => by
      obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hi).2
      rw [(c2 i a ha).2.1, (c2 i a ha).2.2 0 _ lg], Finset.sum_const, Finset.sum_subtype (p := fun i => ¬ A.IsUnramifiedTwist₂ S (A1 i)) _ (by simp), ← E.sum_comp] at u
    rw [← map_sum, ← Finset.mul_sum, s, cn, map_mul, map_sum, Finset.sum_congr rfl fun (d : ℕ) _ => (mp 0 (SignedLegs ![true, false] p e) Φ d hΦ).2.symm]
    refine (congrArg _ u).trans ?_
    simp only [pr, v0, v1, d1, map_mul, map_pow, map_inv₀, map_natCast, hζ, mul_add, Finset.mul_sum, nsmul_eq_mul, inv_pow]
    have q2 := pow_ne_zero n (pow_ne_zero k q')
    congr 1
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun i _ => by field_simp
    · simp only [mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
