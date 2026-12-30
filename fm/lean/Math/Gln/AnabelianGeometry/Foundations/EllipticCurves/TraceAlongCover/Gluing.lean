import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.DivisorSum
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem traceAlongCoverReduction_holds : TraceAlongCoverReduction := by
  intro h0c hg hr _hAP hM0 hM1 hM2 hM3 _hM7 hG0 hL0 hL2 hG1
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q c ε i u' x' y' hSs ht' hL'
  have hac : IsAlgClosed Ω := b.ok.1.1
  have hcz : CharZero Ω := ModelPlaceValues.charZero b
  obtain ⟨F'', iF, iA, q₀, d, e, hd, hF'', he, hinj, hall, hfix⟩ := h0c Ω F F' q M.ff.1 M'.ff.1
  obtain ⟨M'', hM''t, hMn⟩ := ((hM0 l Ω F'').2 κ b).2.2 (q₀ M.t) hF'' (DivisorPointSums.transc q₀ M.ff.2.1)
  obtain ⟨x₁, y₁, x, y, m, u, cx, cy, hLu, hL1, hJ⟩ :=
    hr l Ω κ F b M F' M' q F'' M'' q₀ d e c ε i u' x' y' hSs ht' hM''t he hinj hall hfix hL'
  have hev := discValues_of hM2 hM3
  have hsm := reductionZeroUniformlySmall_of hM1 hev
  have hh := approxAdditionReduction_of_discValues hev hsm
  have hdd := apd_of_discValues_of_uniformlySmall hev hsm
  have hOk : IsLegendreParameter (b.r c) := hSs.1
  obtain ⟨ha0, ha1⟩ := ReductionOfConstants.j_ne c hOk
  have hn0 : ‖b.j c‖ = 1 := DivisorPointSums.norm_one_of_r b c hOk.2.1
  have hn1 : ‖b.j c - 1‖ = 1 := by
    have := DivisorPointSums.norm_one_of_r b (c - 1) (by rw [map_sub, map_one]; exact sub_ne_zero.2 hOk.2.2)
    simpa using this
  have h2n : ‖(2 : ℂ_[l])‖ = 1 := by
    have := DivisorPointSums.norm_one_of_r b (1 + 1) (by rw [map_add, map_one, one_add_one_eq_two]; exact hOk.1)
    have e : ((1 + 1 : b.O) : Ω) = 1 + 1 := rfl
    rwa [e, map_add, map_one, one_add_one_eq_two] at this
  have hE := LegendreBallCoordinates.legendre_ball_coord_of hG0 hL0 hL2 hG1 (b.j c) hn0 hn1 h2n
  obtain ⟨v0, C0, -, hC0, -⟩ := hJ ⟨0, hMn⟩
  obtain ⟨-, -, hyp99⟩ := hC0
  have rc : ∀ z : b.O, M''.red ⟨0, hMn⟩ (algebraMap Ω F'' z) = algebraMap κ _ (b.r z) := fun z => by
    rw [show algebraMap Ω F'' z = ((⟨_, ReductionOfConstants.const_mem M'' ⟨0, hMn⟩ z⟩ : M''.V ⟨0, hMn⟩) : F'') from rfl,
      ReductionOfConstants.red_coe, ReductionOfConstants.red_const]
  rw [rc, rc] at hyp99
  have hEq := (APCl.eq_iff _ _ _).1 hyp99.1.1
  have hEqk : (b.r cy) ^ 2 = (b.r cx) ^ 3 - (1 + b.r c) * (b.r cx) ^ 2 + b.r c * b.r cx := by
    apply (algebraMap κ (M''.Fb ⟨0, hMn⟩)).injective
    simpa only [map_pow, map_sub, map_add, map_mul, map_one] using hEq
  have hD0 : b.r (cy ^ 2 - (cx ^ 3 - (1 + c) * cx ^ 2 + c * cx)) = 0 := by
    simp only [map_sub, map_pow, map_add, map_mul, map_one]; rw [hEqk]; ring
  have hρ := DivisorPointSums.small_of_r b _ hD0
  set ρ0 := Real.sqrt ‖b.j ((cy ^ 2 - (cx ^ 3 - (1 + c) * cx ^ 2 + c * cx) : b.O) : Ω)‖ with hρ0d
  have hρ0 : ρ0 < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hρ)
  have hdef : (b.j cy) ^ 2 - APCl.f (b.j c) (b.j cx) = b.j ((cy ^ 2 - (cx ^ 3 - (1 + c) * cx ^ 2 + c * cx) : b.O) : Ω) := by
    simp only [APCl.f]; push_cast; simp only [map_sub, map_pow, map_add, map_mul, map_one]
  obtain ⟨P0, yP0, hyp239, hP0n⟩ := APCl.hensel_pt (K := ℂ_[l]) (ρ := ρ0) two_ne_zero ha0 ha1 (b.j cx) (b.j cy)
    (Real.sqrt_nonneg _) (by rw [hdef, hρ0d, Real.sq_sqrt (norm_nonneg _)])
  have hL : 0 < l ^ m := pow_pos (Fact.out : l.Prime).pos m
  let r0 : Fin (l ^ m) := ⟨0, hL⟩
  let XF : (Fin d × Fin (l ^ m)) ⊕ Unit → F'' := Sum.elim (fun kr => e kr.1 x₁) (fun _ => algebraMap Ω F'' cx)
  let YF : (Fin d × Fin (l ^ m)) ⊕ Unit → F'' := Sum.elim (fun kr => e kr.1 y₁) (fun _ => algebraMap Ω F'' cy)
  have hJ' := hJ
  choose v C hv hC hS using hJ'
  have hA : ∀ j : Fin M''.n, ∃ δ₀ < (1 : ℝ), ∀ δ, δ₀ ≤ δ → δ < 1 → ∀ᶠ W in cofinite, ∀ R, M''.PlaceReducesTo₂ R ⟨j, W⟩ →
      ∃ p : (Fin d × Fin (l ^ m)) ⊕ Unit → Pt (b.j c), (∀ s ∈ Finset.univ, IsNearValues b R (XF s) (YF s) δ (p s)) ∧
        IsNearValues b R (q₀ x) (q₀ y) δ (∑ s ∈ Finset.univ, p s) := by
    intro j
    refine ApproximateAdditionPoints.main hev hsm hh hdd M'' c j hOk Finset.univ (Sum.elim (fun kr => v j kr.1) (fun _ => C j)) XF YF
      (q₀ x) (q₀ y) ?_ ?_
    · rintro (⟨k, r⟩ | ⟨⟩) -
      · exact hv j k
      · exact hC j
    · rw [DivisorPointSums.sum_fam (v j) (C j)]; exact hS j
  choose δA hδA HA using hA
  have hB := fun i' => ApproximateAdditionPoints.close hev hsm M' c i' (u' i') x₁ y₁ (x' i') (y' i') (hL1 i') (hL' i')
  choose δB hδB HB using hB
  obtain ⟨δ, hδ1, hδ0, hδk⟩ := DivisorPointSums.exists_bound_lt_one_of_fintype (Sum.elim δA (Sum.elim δB fun _ : Unit => ρ0))
    (by rintro (j | i' | _); exacts [hδA j, hδB i', hρ0])
  have hAδ : ∀ j, δA j ≤ δ := fun j => hδk (Sum.inl j)
  have hBδ : ∀ i', δB i' ≤ δ := fun i' => hδk (Sum.inr (Sum.inl i'))
  have hρδ : ρ0 ≤ δ := hδk (Sum.inr (Sum.inr ()))
  have hAj := fun j => HA j δ (hAδ j) hδ1
  have hBj := fun i' => HB i' δ (hBδ i')
  have hG := hg Ω F F' F'' q q₀ d e hd M.ff.1 M'.ff.1 hF'' he hinj hall hfix
  set A2 : Set M''.SpecialFibrePlace := {w | ¬ ∀ R, M''.PlaceReducesTo₂ R ⟨w.1, w.2⟩ → ∃ p : (Fin d × Fin (l ^ m)) ⊕ Unit → Pt (b.j c),
      (∀ s ∈ Finset.univ, IsNearValues b R (XF s) (YF s) δ (p s)) ∧ IsNearValues b R (q₀ x) (q₀ y) δ (∑ s ∈ Finset.univ, p s)} with hA2
  have hA2f : A2.Finite := by
    refine (Set.finite_iUnion fun j => (Filter.eventually_cofinite.1 (hAj j)).image (Sigma.mk j)).subset ?_
    rintro ⟨j, W⟩ hw
    exact Set.mem_iUnion.2 ⟨j, W, hw, rfl⟩
  set A1 : Set M'.SpecialFibrePlace := {w | ¬ ∀ Q, M'.PlaceReducesTo₂ Q ⟨w.1, w.2⟩ → ∀ p : Pt (b.j c), IsNearValues b Q x₁ y₁ δ p →
      IsNearValues b Q (x' w.1) (y' w.1) δ p} with hA1
  have hA1f : A1.Finite := by
    refine (Set.finite_iUnion fun j => (Filter.eventually_cofinite.1 (hBj j)).image (Sigma.mk j)).subset ?_
    rintro ⟨j, W⟩ hw
    exact Set.mem_iUnion.2 ⟨j, W, hw, rfl⟩
  have hBf := Filter.eventually_cofinite.1 hG
  have f1 := ModelPlaceValues.fin_pole M i
  have f2 := DivisorPointSums.fin_anchor M i _ hBf (fun Q e0 => ∃ τ : b.O, ArtinSchreierPicard.Val Q M.t τ ∧ b.r τ = e0) (by
    rintro Q e1 e2 ⟨τ1, h1, rfl⟩ ⟨τ2, h2, rfl⟩
    rw [Subtype.ext (APEv.val_unique h1 h2)])
  have f3 := DivisorPointSums.fin_anchor M i A2 hA2f (fun w e0 => ArtinSchreierPicard.Val w.2 (M''.red w.1 M''.t) e0)
    (fun w e1 e2 h1 h2 => APEv.val_unique h1 h2)
  have f4 := DivisorPointSums.fin_anchor M i A1 hA1f (fun w e0 => ArtinSchreierPicard.Val w.2 (M'.red w.1 M'.t) e0)
    (fun w e1 e2 h1 h2 => APEv.val_unique h1 h2)
  refine ⟨u, x, y, m, P0, δ, hδ1, hLu, ?_⟩
  rw [Filter.eventually_cofinite]
  refine (((f1.union f2).union f3).union f4).subset fun W hW => ?_
  by_contra hn
  apply hW
  have hreg : M.red i M.t ∈ W.1 := by
    by_contra h; exact hn (Or.inl (Or.inl (Or.inl h)))
  intro Q E hQ hEpu
  obtain ⟨τ, hτQ, hτW⟩ := ModelPlaceValues.exists_chart_value_lift M hQ hreg
  have hQB : ¬ ¬ _ := fun hq => hn (Or.inl (Or.inl (Or.inr ⟨Q, hq, b.r τ, ⟨τ, hτQ, rfl⟩, hτW⟩)))
  obtain ⟨R, hRQ, hRinj, hRE⟩ := not_not.1 hQB
  have hτR : ArtinSchreierPicard.Val R M''.t τ := by rw [hM''t]; exact (ModelPlaceValues.val_comap q₀ hRQ.symm).2 hτQ
  obtain ⟨w2, hw2⟩ := (hM2 l Ω κ F'' b M'').2.1 R
  obtain ⟨-, hW2⟩ := ModelPlaceValues.val_reduction_of_lies_over M'' hw2 hτR
  have hPA : w2 ∉ A2 := fun hm => hn (Or.inl (Or.inr ⟨w2, hm, b.r τ, hW2, hτW⟩))
  rw [hA2, Set.mem_setOf_eq, not_not] at hPA
  obtain ⟨pA, hpA1, hpA2⟩ := hPA R hw2
  let Qk : Fin d → HPlace Ω F' := fun k => ModelPlaceValues.cmp R (e k) (ModelPlaceValues.comap_ne_top q (e k) q₀ (he k) R Q hRQ)
  have hQk : Function.Injective Qk := fun k1 k2 h => hRinj (congrArg Subtype.val h)
  let p : HPlace Ω F' → Pt (b.j c) := fun Q' =>
    if h : ∃ k, R.1.comap (e k).toRingHom = Q'.1 then pA (Sum.inl (h.choose, r0)) else 0
  have hpk : ∀ k, p (Qk k) = pA (Sum.inl (k, r0)) := by
    intro k
    have h : ∃ k', R.1.comap (e k').toRingHom = (Qk k).1 := ⟨k, rfl⟩
    simp only [p, dif_pos h]
    rw [hRinj h.choose_spec]
  have hEk : ∀ Q', E Q' = ((Finset.univ.filter fun k => Qk k = Q').card : ℤ) := by
    intro Q'
    rw [hRE E hEpu Q']
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨p, ?_, ?_⟩
  · intro Q' hQ' w hw
    have hE0 := Finsupp.mem_support_iff.1 hQ'
    rw [hEk Q'] at hE0
    obtain ⟨k, hk⟩ : (Finset.univ.filter fun k => Qk k = Q').Nonempty := by
      rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero (by exact_mod_cast hE0)
    have hk' : Qk k = Q' := (Finset.mem_filter.1 hk).2
    subst hk'
    rw [hpk]
    have hN := hpA1 (Sum.inl (k, r0)) (Finset.mem_univ _)
    have hN' : IsNearValues b (Qk k) x₁ y₁ δ (pA (Sum.inl (k, r0))) := DivisorPointSums.isNearValues_comap b (e k) rfl hN
    have hτQ' : ArtinSchreierPicard.Val (Qk k) M'.t τ := by
      rw [ht']
      have e1 : e k (q M.t) = q₀ M.t := by rw [← AlgHom.comp_apply, he k]
      exact (ModelPlaceValues.val_comap (e k) rfl).1 (e1 ▸ (ModelPlaceValues.val_comap q₀ hRQ.symm).2 hτQ)
    obtain ⟨-, hW'⟩ := ModelPlaceValues.val_reduction_of_lies_over M' hw hτQ'
    have hPB : w ∉ A1 := fun hm => hn (Or.inr ⟨w, hm, b.r τ, hW', hτW⟩)
    rw [hA1, Set.mem_setOf_eq, not_not] at hPB
    exact hPB (Qk k) hw _ hN'
  · rw [DivisorPointSums.sum_divisor_eq_sum_points Qk hQk p E hEk]
    simp only [hpk]
    obtain ⟨c1, c2, X3, Y3, v1, v2, co3, d1, d2⟩ := hpA2
    let p' : (Fin d × Fin (l ^ m)) ⊕ Unit → Pt (b.j c) := Sum.elim (fun kr => pA (Sum.inl (kr.1, r0))) (fun _ => P0)
    have hp's : ∑ s ∈ Finset.univ, p' s = l ^ m • (∑ k, pA (Sum.inl (k, r0))) + P0 :=
      DivisorPointSums.sum_fam (fun k => pA (Sum.inl (k, r0))) P0
    have hpp : ∀ s ∈ Finset.univ, pA s - p' s ∈ NearOriginSubgroup (b.j c) δ := by
      rintro (⟨k, r⟩ | ⟨⟩) -
      · obtain ⟨a1, a2, xa, ya, va1, va2, ca, da1, da2⟩ := hpA1 (Sum.inl (k, r)) (Finset.mem_univ _)
        obtain ⟨a1', a2', xa', ya', va1', va2', ca', da1', da2'⟩ := hpA1 (Sum.inl (k, r0)) (Finset.mem_univ _)
        rw [APEv.val_unique va1' va1] at da1'
        rw [APEv.val_unique va2' va2] at da2'
        exact LegendreBallCoordinates.near_sub hE hδ1 hδ0 (ReductionOfConstants.j_le a1) ca ca' da1 da2 da1' da2'
      · obtain ⟨a1, a2, xa, ya, va1, va2, ca, da1, da2⟩ := hpA1 (Sum.inr ()) (Finset.mem_univ _)
        have e1 : (a1 : Ω) = cx := APEv.val_unique va1 (APEv.val_const R _)
        have e2 : (a2 : Ω) = cy := APEv.val_unique va2 (APEv.val_const R _)
        rw [e1] at da1
        rw [e2] at da2
        exact LegendreBallCoordinates.near_sub hE hδ1 hδ0 (ReductionOfConstants.j_le cx) ca hyp239 da1 da2 (by rw [sub_self, norm_zero]; exact hδ0)
          (hP0n.trans hρδ)
    obtain ⟨x4, y4, co4, n4, n4'⟩ := LegendreBallCoordinates.repl hE ha0 ha1 hn0 hn1 h2n hδ1 hδ0 Finset.univ pA p' (ReductionOfConstants.j_le c1) co3 d1 d2 hpp
    rw [hp's] at co4
    exact DivisorPointSums.isNearValues_comap b q₀ hRQ.symm ⟨c1, c2, x4, y4, v1, v2, co4, n4, n4'⟩
end PadicSections.G.LocalCurveModels
