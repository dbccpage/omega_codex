import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.Chart

namespace AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
open AbsoluteGrothendieck.SecondMomentDistributions
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem invPrimePow_succ_lt_one (n : ℕ) : InvPrimePow₂ p (n + 1) < 1 :=
  zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by push_cast; omega)

theorem gc_unit_norm {b : ℤ_[p]} (hb : b ∈ U2 p) : ‖b‖ = 1 := by
  have h1 : ‖b - 1‖ < 1 := lt_of_le_of_lt hb (invPrimePow_succ_lt_one (p := p) 1)
  refine le_antisymm (PadicInt.norm_le_one b) ?_
  have h2 : ‖(1 : ℤ_[p])‖ ≤ max ‖b‖ ‖b - 1‖ := by
    have := PadicInt.nonarchimedean b (-(b - 1)); rw [norm_neg] at this
    rwa [show b + -(b - 1) = (1 : ℤ_[p]) by ring] at this
  rw [norm_one] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · exact absurd h (not_le.2 h1)

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {h : ℕ} {W : Subgroup F} {π : F → Lat p (Fin h)}
variable (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y)
include hadd

theorem gc_sc_cell (hW : IsOpen (W : Set F)) (hπc : ContinuousOn π W)
    (hsurj : ∀ a, ∃ x ∈ W, π x = a) (Q : Dist p F) (hPow : HypPow p Q) {b : ℤ_[p]}
    (hb : b ∈ U2 p) (n : ℕ) (a : Lat p (Fin h)) (e e' : LocallyConstant (Lat p (Fin h)) ℂ_[p])
    (he : IsInd p e (cell p n a)) (he' : ∀ x, e' x = e (b • x)) :
    Q (gc_ext W hW π hπc e') = Q (gc_ext W hW π hπc e) := by
  have hb1 := gc_unit_norm hb
  obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.2 hb1
  obtain ⟨c, hac⟩ : ∃ c : Lat p (Fin h), ∀ i, a i = b * c i :=
    ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • a, fun i => by simp [← hu]⟩
  obtain ⟨d, hd, hdc⟩ := hsurj c
  set b' : ℕ := b.appr (n + 1) with hb'
  have hbb : ‖b - (b' : ℤ_[p])‖ ≤ InvPrimePow₂ p (n + 1) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec _ _)
  have hcop : b'.Coprime p := by
    refine ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 fun hdvd => ?_).symm
    have h1 : ‖(b' : ℤ_[p])‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd _).2 (by exact_mod_cast Nat.cast_dvd_cast hdvd)
    have h2 : ‖b‖ ≤ max ‖(b' : ℤ_[p])‖ ‖b - (b' : ℤ_[p])‖ := by
      have e2 : b = (b' : ℤ_[p]) + (b - (b' : ℤ_[p])) := by ring
      conv_lhs => rw [e2]
      exact PadicInt.nonarchimedean _ _
    rw [hb1] at h2
    rcases le_max_iff.1 h2 with h | h
    · exact absurd h (not_le.2 h1)
    · exact absurd (h.trans hbb) (not_le.2 (invPrimePow_succ_lt_one n))
  refine (hPow (gc_lev hadd n) (gc_lev_open hadd hW hπc n) d (gc_lev_norm hadd n hd) b' hcop
    (gc_ext W hW π hπc e') (gc_ext W hW π hπc e) ?_ ?_).symm
  · have h0 : IsInd p e' {y | b • y ∈ cell p n a} := by
      intro y; rw [he' y]; exact he (b • y)
    refine gc_ind_congr (fun x => ?_) (gc_ind (gc_ext_apply W hW π hπc e') h0)
    show (x ∈ W ∧ ∀ i, ‖(b • π x) i - a i‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ↔ d⁻¹ * x ∈ gc_lev hadd n
    rw [gc_coset hadd n hd, hdc]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, hac i, ← mul_sub, norm_mul, hb1, one_mul]
  · refine gc_ind_congr (fun x => ?_) (gc_ind (gc_ext_apply W hW π hπc e) he)
    show (x ∈ W ∧ ∀ i, ‖π x i - a i‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ↔ (d ^ b')⁻¹ * x ∈ gc_lev hadd n
    rw [gc_coset hadd n (W.pow_mem hd _), gc_pi_pow hadd hd, hdc]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    apply padicInt_norm_sub_le_iff_of_norm_sub_le
    rw [hac i, ← sub_mul, norm_mul]
    calc ‖b - (b' : ℤ_[p])‖ * ‖c i‖ ≤ InvPrimePow₂ p (n + 1) * 1 :=
          mul_le_mul hbb (PadicInt.norm_le_one _) (norm_nonneg _) (zero_lt_invPrimePow _).le
      _ ≤ InvPrimePow₂ p n := by rw [mul_one]; exact invPrimePow_succ_le n

theorem gc_sc (hW : IsOpen (W : Set F)) (hπc : ContinuousOn π W)
    (hsurj : ∀ a, ∃ x ∈ W, π x = a) (Q : Dist p F) (hPow : HypPow p Q) :
    Sc p ((W.index : ℂ_[p]) • (Q ∘ₗ gc_ext W hW π hπc)) := by
  intro b hb f g hg
  obtain ⟨n, hn⟩ := gc_level f
  let T : C(Lat p (Fin h), Lat p (Fin h)) := ⟨fun x => b • x, continuous_const_smul b⟩
  have hf' : f = ∑ a ∈ gc_reps (p := p) n, f (gc_emb a) • cellIndicator n (gc_emb a) :=
    LocallyConstant.ext fun x => by rw [gc_sum_apply]; exact gc_decomp n f hn x
  have hg' : g = ∑ a ∈ gc_reps (p := p) n,
      f (gc_emb a) • LocallyConstant.comap T (cellIndicator n (gc_emb a)) :=
    LocallyConstant.ext fun x => by
      rw [gc_sum_apply, hg x, gc_decomp n f hn (b • x)]
      rfl
  rw [hg']
  conv_rhs => rw [hf']
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul]
  congr 1
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [gc_sc_cell hadd hW hπc hsurj Q hPow hb n (gc_emb a) (cellIndicator n (gc_emb a))
    (LocallyConstant.comap T (cellIndicator n (gc_emb a))) (cellIndicator_ind n (gc_emb a)) (fun x => rfl)]

end Group

theorem existsAbelianisationChart_holds : ExistsAbelianisationChart p := by
  intro F _ _ _ _ _ _ Q W hW hRat hPow hAb hA hF
  obtain ⟨⟨h, πc, hπ, hsurj, hspan⟩, -⟩ := hAb
  let π : F → Lat p (Fin h) := fun x i => πc i x
  have hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y := fun x hx y hy =>
    funext fun i => (hπ i).2 x hx y hy
  have hπc : ContinuousOn π W := continuousOn_pi.2 fun i => (hπ i).1
  have hsurj' : ∀ a, ∃ x ∈ W, π x = a := fun a => by
    obtain ⟨x, hx, hxa⟩ := hsurj a; exact ⟨x, hx, funext hxa⟩
  have hNN : ∀ n x, x ∈ NN p n W ↔ x ∈ gc_lev hadd n := by
    intro n x
    rw [gc_mem_lev]
    show (x ∈ W ∧ ∀ lam, IsHom p W lam → ‖lam x‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ↔ _
    constructor
    · rintro ⟨hx, h2⟩; exact ⟨hx, fun i => h2 _ (hπ i)⟩
    · rintro ⟨hx, h2⟩
      refine ⟨hx, fun lam hlam => ?_⟩
      obtain ⟨c, hc⟩ := hspan lam hlam
      rw [hc x hx]
      refine Finset.sum_induction _ (fun y => ‖y‖ ≤ (p : ℝ) ^ (-(n : ℤ)))
        (fun a b ha hb => padicInt_norm_add_le_of_le ha hb) (by simpa using (zero_lt_invPrimePow (p := p) n).le) fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (h2 i)
  let E := gc_ext W hW π hπc
  have hμ : ∀ f, ((W.index : ℂ_[p]) • (Q ∘ₗ E)) f = (W.index : ℂ_[p]) * Q (E f) :=
    fun f => rfl
  refine ⟨h, π, (W.index : ℂ_[p]) • (Q ∘ₗ E), hadd, hsurj', fun i => hπ i, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, gc_sc hadd hW hπc hsurj' Q hPow, ?_⟩
  · intro lam hlam
    obtain ⟨c, hc⟩ := hspan lam hlam
    refine ⟨∑ i, c i • (LinearMap.proj i : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]), fun x hx => ?_⟩
    rw [hc x hx]
    simp [π]
  · exact fun n x => (hNN n x).trans (gc_mem_lev hadd n x)
  · exact fun f => ⟨E f, fun x => rfl⟩
  · intro f g hg
    have e : g = E f := LocallyConstant.ext fun x => by rw [hg x]; rfl
    rw [e, hμ]
  · obtain ⟨c, hc⟩ := hA
    refine ⟨c, fun n a f hf => ?_⟩
    obtain ⟨d, hd, hda⟩ := hsurj' a
    have h1 : IsInd p (E f) {x | d⁻¹ * x ∈ NN p n W} := by
      refine gc_ind_congr (fun x => ?_) (gc_ind (gc_ext_apply W hW π hπc f) hf)
      show (x ∈ W ∧ π x ∈ cell p n a) ↔ d⁻¹ * x ∈ NN p n W
      rw [hNN, gc_coset hadd n hd, hda]
      all_goals rfl
    rw [hμ]; exact hc n d hd (E f) h1
  · intro ψ h0 hmul
    rw [hμ]
    refine hF (E ψ) (fun x hx => by rw [gc_ext_apply]; exact if_neg hx) ?_ ?_
    · rw [gc_ext_apply, if_pos W.one_mem, gc_pi_one hadd, h0]
    · intro x hx y hy
      rw [gc_ext_apply, gc_ext_apply, gc_ext_apply, if_pos (W.mul_mem hx hy), if_pos hx,
        if_pos hy, hadd x hx y hy, hmul]
  · intro f S hf
    obtain ⟨q, hq⟩ := hRat (E f) _ (gc_ind (gc_ext_apply W hW π hπc f) hf)
    refine ⟨(W.index : ℚ_[p]) * q, ?_⟩
    rw [hμ, map_mul, map_natCast, hq]
  · intro T Φ hT hK hTΦ f g hg
    rw [hμ, hμ]
    congr 1
    apply hT
    intro x
    rw [gc_ext_apply, gc_ext_apply]
    by_cases hx : x ∈ W
    · rw [if_pos hx, if_pos ((hK x).2 hx), hg, hTΦ x hx]
    · rw [if_neg hx, if_neg fun h => hx ((hK x).1 h)]

end
end AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
