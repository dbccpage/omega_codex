import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.CellBoundLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem groupCellBound_of_sharpPrincipalUnitMassBound (hCH : ExistsAbelianisationChart p) (hDY : ChartPowersCongruentOne p) (hL4 : SharpPrincipalUnitMassBound p) (hU1 : U1_Cut p)
    (hIND : TopologicalExistenceClaim p) (hPoly : chartAnnihilatingPolynomial p) (hRho : chartConjugationThroughQuotient p) (hSum : cosetUnionMassFormula p) :
    groupCellBound p := by
  classical
  intro F _ _ _ _ _ _ φ Q hφ hPP hV hRat hPow hInvφ hConj V z j lam lam' u u' hVo hzV hzP hK
    hlam hlam' hel hel' hu hu' huu hz hz'
  obtain ⟨hAb, hFr, hA, hF, hO⟩ := hV V hVo
  obtain ⟨h, π, μ, hc⟩ := hCH F Q V hVo hRat hPow hAb hA hF
  obtain ⟨cD, hdy⟩ := hDY F φ Q V h π μ hφ hVo hc hO
  obtain ⟨cO, hOall⟩ := hO
  have hNN := hc.2.2.2.2.1
  obtain ⟨l, hl⟩ := hc.2.2.2.1 lam hlam
  obtain ⟨l', hl'⟩ := hc.2.2.2.1 lam' hlam'
  obtain ⟨i0, hi0⟩ : ∃ i0, InvPrimePow₂ p 1 < ‖π z i0‖ := by
    by_contra hcon
    push_neg at hcon
    exact hzP ((hNN 1 z).2 ⟨hzV, hcon⟩)
  have hzi0 : ‖π z i0‖ = 1 := norm_gt_one p hi0
  set c0 := max (lam z).valuation (lam' z).valuation with hc0
  set K₀ := (u - u').valuation with hK₀
  have hK0 : ‖u - u'‖ = InvPrimePow₂ p K₀ := norm_eq_invPrimePow_valuation p _ (sub_ne_zero.mpr huu)
  have hlz : InvPrimePow₂ p c0 ≤ ‖l (π z)‖ := by
    rw [← hl z hzV, norm_eq_invPrimePow_valuation p _ hz]; exact Pn_le_Pn_of_le p (le_max_left _ _)
  have hlz' : InvPrimePow₂ p c0 ≤ ‖l' (π z)‖ := by
    rw [← hl' z hzV, norm_eq_invPrimePow_valuation p _ hz']; exact Pn_le_Pn_of_le p (le_max_right _ _)
  refine ⟨2 * c0 + 3, 1 + K₀ + cD + cO + 2 * c0, ?_⟩
  intro w hw k hk g hg
  have hwV : w ∈ V := by simpa using V.mul_mem hzV ((hNN _ _).1 hw).1
  have hπw : ∀ i, ‖(π w - π z) i‖ ≤ InvPrimePow₂ p (2 * c0 + 3) := by
    intro i
    have := ((hNN _ _).1 hw).2 i
    rwa [abelianisationChart_inv_mul p Q V h π μ hc hzV hwV] at this
  have hkeep : ∀ lm : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], InvPrimePow₂ p c0 ≤ ‖lm (π z)‖ →
      ‖lm (π w)‖ = ‖lm (π z)‖ := by
    intro lm hlm
    have hd : ‖lm (π w - π z)‖ ≤ InvPrimePow₂ p (2 * c0 + 3) := norm_linearForm_le_invPrimePow p lm _ _ hπw
    have hlt : ‖lm (π w - π z)‖ < ‖lm (π z)‖ :=
      hd.trans_lt ((Pn_lt_Pn_of_lt p (by omega)).trans_le hlm)
    have e : lm (π w) = lm (π z) + lm (π w - π z) := by rw [map_sub]; ring
    rw [e]; exact norm_add_small p hlt
  have hlw : InvPrimePow₂ p c0 ≤ ‖lam w‖ := by rw [hl w hwV, hkeep l hlz]; exact hlz
  have hlw' : InvPrimePow₂ p c0 ≤ ‖lam' w‖ := by rw [hl' w hwV, hkeep l' hlz']; exact hlz'
  have hlw0 : lam w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hlw; exact absurd hlw (not_le.2 (Pn_pos₂ p c0))
  have hlw0' : lam' w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hlw'; exact absurd hlw' (not_le.2 (Pn_pos₂ p c0))
  have hwi0 : ‖π w i0‖ = 1 := by
    have e : π w i0 = π z i0 + (π w - π z) i0 := by simp
    rw [e, norm_add_small p, hzi0]
    rw [hzi0]
    exact (hπw i0).trans_lt (by
      have := Pn_lt_Pn_of_lt p (m := 0) (n := 2 * c0 + 3) (by omega)
      simpa [InvPrimePow₂] using this)
  set V' := Subgroup.closure ({w} ∪ NN p k V) with hV'def
  have hV'iff : ∀ x, x ∈ V' ↔ x ∈ V ∧ ∃ β : ℤ_[p], ∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k :=
    mem_closure_singleton_union_iff_chart p hc k hwV
  have hNNV' : ∀ x ∈ NN p k V, x ∈ V' := fun x hx => Subgroup.subset_closure (Or.inr hx)
  have hV'le : V' ≤ V := fun x hx => ((hV'iff x).1 hx).1
  have hπcont : ContinuousOn π V := continuousOn_pi.2 fun i => (hc.2.2.1 i).1
  have hNNopen : IsOpen (NN p k V) := by
    have e : NN p k V = (V : Set F) ∩ π ⁻¹' cell p k 0 := by
      ext x; rw [hNN]; simp [cell, InvPrimePow₂]
    rw [e]; exact hπcont.isOpen_inter_preimage hVo (cell_clopen p k 0).isOpen
  have h1NN : (1 : F) ∈ NN p k V :=
    (hNN k 1).2 ⟨V.one_mem, fun i => by simp [abelianisationChart_one p hc, (Pn_pos₂ p k).le]⟩
  have hV'o : IsOpen (V' : Set F) :=
    Subgroup.isOpen_of_mem_nhds V' (g := 1)
      (Filter.mem_of_superset (hNNopen.mem_nhds h1NN) hNNV')
  obtain ⟨hAb', hFr', hA', hF', hO'⟩ := hV V' hV'o
  obtain ⟨h', π', μ', hc'⟩ := hCH F Q V' hV'o hRat hPow hAb' hA' hF'
  have hconjV' : ∀ g ∈ V, ∀ x, x ∈ V' ↔ g * x * g⁻¹ ∈ V' := by
    intro g hgV x
    rw [hV'iff, hV'iff]
    constructor
    · rintro ⟨hx, β, hβ⟩
      exact ⟨V.mul_mem (V.mul_mem hgV hx) (V.inv_mem hgV), β, by
        rwa [abelianisationChart_conj p hc hgV hx]⟩
    · rintro ⟨hx, β, hβ⟩
      have hxV : x ∈ V := by
        have := V.mul_mem (V.mul_mem (V.inv_mem hgV) hx) hgV
        simpa [mul_assoc] using this
      exact ⟨hxV, β, by rwa [abelianisationChart_conj p hc hgV hxV] at hβ⟩
  haveI hNorm : (V'.subgroupOf V).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using (hconjV' g g.2 n).1 hn⟩
  obtain ⟨ρ, hρ⟩ := hRho F Q V V' h' π' μ' hc' hV'le
  haveI : Finite (↥V ⧸ V'.subgroupOf V) :=
    Subgroup.quotient_finite_of_isOpen' V (V'.subgroupOf V) hVo (by
      rw [Subgroup.coe_subgroupOf]; exact hV'o.preimage continuous_subtype_val)
  set m := k + cD + j with hm
  set a := k + cD + cO with ha
  obtain ⟨hKT, S, hSU, hSpoly⟩ := hOall m
  obtain ⟨hKT2, Ψ, hπΨ, hΨ1⟩ := hdy (k + j + cO)
  have hexp : k + j + cO + cD = m + cO := by omega
  rw [hexp] at hKT2 hπΨ
  set T : MulAut F := φ ^ p ^ (m + cO) with hT
  have hTeq : T = (φ ^ p ^ j) ^ p ^ a := by
    have e : m + cO = j + a := by omega
    rw [hT, e, pow_add, pow_mul]
  have hTc : Continuous T := (continuous_and_invariant_mulAut_pow p Q φ hφ hInvφ _).1
  have hTinv : Inv p Q T := (continuous_and_invariant_mulAut_pow p Q φ hφ hInvφ _).2
  have hTπ : ∀ x ∈ V, ∀ i, ‖π (T x) i - π x i‖ ≤ InvPrimePow₂ p k := fun x hx i => by
    rw [hπΨ x hx]; exact (hΨ1 _ i).trans (Pn_le_Pn_of_le p (by omega))
  have hKT' : Keeps T V' := by
    intro x
    by_cases hx : x ∈ V
    · rw [hV'iff, hV'iff]
      have hTx : T x ∈ V := (hKT x).2 hx
      constructor
      · rintro ⟨_, β, hβ⟩
        refine ⟨hx, β, fun i => ?_⟩
        have e : π x i - β * π w i = -(π (T x) i - π x i) + (π (T x) i - β * π w i) := by ring
        rw [e]
        exact (PadicInt.nonarchimedean _ _).trans
          (max_le (by rw [norm_neg]; exact hTπ x hx i) (hβ i))
      · rintro ⟨_, β, hβ⟩
        refine ⟨hTx, β, fun i => ?_⟩
        have e : π (T x) i - β * π w i = (π (T x) i - π x i) + (π x i - β * π w i) := by ring
        rw [e]
        exact (PadicInt.nonarchimedean _ _).trans (max_le (hTπ x hx i) (hβ i))
    · have h1 : T x ∉ V' := fun h0 => hx ((hKT x).1 (hV'le h0))
      have h2 : x ∉ V' := fun h0 => hx (hV'le h0)
      exact iff_of_false h1 h2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Module.End ℤ_[p] (Lat p (Fin h')), ∀ x ∈ V', π' (T x) = Φ (π' x) := by
    have hcoordT : ∀ i, IsHom p V' (fun x => π' (T x) i) := by
      intro i
      refine ⟨((hc'.2.2.1 i).1).comp hTc.continuousOn (fun x hx => (hKT' x).2 hx), ?_⟩
      intro x hx y hy
      show π' (T (x * y)) i = π' (T x) i + π' (T y) i
      rw [map_mul]
      exact (hc'.2.2.1 i).2 _ ((hKT' x).2 hx) _ ((hKT' y).2 hy)
    choose lT hlT using fun i => hc'.2.2.2.1 _ (hcoordT i)
    exact ⟨LinearMap.pi lT, fun x hx => funext fun i => by
      rw [LinearMap.pi_apply, ← hlT i x hx]⟩
  have hdecomp : ∀ (lm : F → ℤ_[p]) (ll : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]),
      (∀ x ∈ V, lm x = ll (π x)) → ∀ x ∈ V, ∀ β : ℤ_[p],
      (∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k) → ‖lm x - β * lm w‖ ≤ InvPrimePow₂ p k := by
    intro lm ll hll x hx β hβ
    rw [hll x hx, hll w hwV, ← smul_eq_mul, ← map_smul, ← map_sub]
    exact norm_linearForm_le_invPrimePow p ll _ _ (fun i => by simpa using hβ i)
  have hdv : ∀ (lm : F → ℤ_[p]) (ll : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]),
      (∀ x ∈ V, lm x = ll (π x)) → lm w ≠ 0 → InvPrimePow₂ p c0 ≤ ‖lm w‖ → ∀ x ∈ V', lm w ∣ lm x := by
    intro lm ll hll hne hge x hx
    obtain ⟨hxV, β, hβ⟩ := (hV'iff x).1 hx
    have e : lm x = β * lm w + (lm x - β * lm w) := by ring
    rw [e]
    exact dvd_add (dvd_mul_left _ _) (padicInt_dvd_of_norm_le₂ p hne ((hdecomp lm ll hll x hxV β hβ).trans
      ((Pn_le_Pn_of_le p (by omega)).trans hge)))
  have hmk : ∀ lm : F → ℤ_[p], IsHom p V lm → lm w ≠ 0 → (∀ x ∈ V', lm w ∣ lm x) →
      ∃ sl : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p], (∀ x ∈ V', lm x = lm w * sl (π' x)) ∧
        Continuous sl := by
    intro lm hlm hne hdvx
    obtain ⟨lk, hlk⟩ := hc'.2.2.2.1 lm (ishom_mono p hlm hV'le)
    have hd : ∀ i, ∃ d, lk (fun j => if i = j then 1 else 0) = lm w * d := by
      intro i
      obtain ⟨x, hx, hxe⟩ := hc'.2.1 (fun j => if i = j then 1 else 0)
      rw [← hxe, ← hlk x hx]; exact hdvx x hx
    choose d hd using hd
    let sl : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p] := ∑ i, d i • LinearMap.proj i
    have hsl : ∀ y, sl y = ∑ i, d i * y i := fun y => by simp [sl]
    refine ⟨sl, fun x hx => ?_, ?_⟩
    · rw [hlk x hx, LinearMap.pi_apply_eq_sum_univ lk (π' x), hsl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd i, smul_eq_mul]; ring
    · have : (sl : Lat p (Fin h') → ℤ_[p]) = fun y => ∑ i, d i * y i := funext hsl
      rw [this]
      exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨s, hs, hscont⟩ := hmk lam hlam hlw0 (hdv lam l hl hlw0 hlw)
  obtain ⟨s', hs', hs'cont⟩ := hmk lam' hlam' hlw0' (hdv lam' l' hl' hlw0' hlw')
  set κ := k - 2 * c0 with hκ
  have hss' : ∀ y, ‖s y - s' y‖ ≤ InvPrimePow₂ p κ := by
    intro y
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    obtain ⟨hxV, β, hβ⟩ := (hV'iff x).1 hx
    have h1 := hdecomp lam l hl x hxV β hβ
    have h2 := hdecomp lam' l' hl' x hxV β hβ
    have e : lam w * lam' w * (s (π' x) - s' (π' x)) =
        lam' w * (lam x - β * lam w) + -(lam w * (lam' x - β * lam' w)) := by
      rw [hs x hx, hs' x hx]; ring
    have hb : ‖lam w * lam' w * (s (π' x) - s' (π' x))‖ ≤ InvPrimePow₂ p k := by
      rw [e]
      refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _) |>.trans h1
      · rw [norm_neg, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _) |>.trans h2
    rw [norm_mul, norm_mul] at hb
    have hk2 : k = 2 * c0 + κ := by omega
    rw [hk2, Pn_add, two_mul, Pn_add] at hb
    have hpos := Pn_pos₂ p c0
    have h3 : InvPrimePow₂ p c0 * InvPrimePow₂ p c0 * ‖s (π' x) - s' (π' x)‖ ≤ InvPrimePow₂ p c0 * InvPrimePow₂ p c0 * InvPrimePow₂ p κ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hlw hlw' hpos.le (norm_nonneg _))
        (norm_nonneg _)).trans hb
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hsΦ : ∀ y, s (Φ y) = u ^ p ^ a * s y := by
    intro y
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    apply mul_left_cancel₀ hlw0
    rw [← hΦ x hx, ← hs _ ((hKT' x).2 hx), hTeq, eigenform_mulAut_pow p _ V hK lam u hel _ x (hV'le hx),
      hs x hx]
    ring
  have hs'Φ : ∀ y, s' (Φ y) = u' ^ p ^ a * s' y := by
    intro y
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    apply mul_left_cancel₀ hlw0'
    rw [← hΦ x hx, ← hs' _ ((hKT' x).2 hx), hTeq,
      eigenform_mulAut_pow p _ V hK lam' u' hel' _ x (hV'le hx), hs' x hx]
    ring
  have monoidHom_eq_of_eq_conj : ∀ n ∈ V', ∀ y ∈ V', π' (n * y * n⁻¹) = π' y := fun n hn y hy =>
    abelianisationChart_conj p hc' hn hy
  have hcomm : ∀ g, ρ g * Φ = Φ * ρ g := by
    intro g
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    apply LinearMap.ext
    intro y
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    have hTx : T x ∈ V' := (hKT' x).2 hx
    have hgx : (g0 : F) * x * (g0 : F)⁻¹ ∈ V' := (hconjV' g0 g0.2 x).1 hx
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hΦ x hx, hρ g0 _ hTx, hρ g0 x hx,
      ← hΦ _ hgx]
    set n := (g0 : F)⁻¹ * T g0 with hn
    have hg0V : (g0 : F) ∈ V := g0.2
    have hnV' : n ∈ V' := by
      apply hNNV'
      rw [hNN]
      refine ⟨V.mul_mem (V.inv_mem hg0V) ((hKT _).2 hg0V), fun i => ?_⟩
      rw [hn, abelianisationChart_inv_mul p Q V h π μ hc hg0V ((hKT _).2 hg0V), Pi.sub_apply]
      exact hTπ _ hg0V i
    have hTg : T g0 = g0 * n := by rw [hn, mul_inv_cancel_left]
    have e : T ((g0 : F) * x * (g0 : F)⁻¹) = (g0 : F) * (n * T x * n⁻¹) * (g0 : F)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hTg]; group
    have hny : n * T x * n⁻¹ ∈ V' := V'.mul_mem (V'.mul_mem hnV' hTx) (V'.inv_mem hnV')
    rw [e, ← hρ g0 _ hny, monoidHom_eq_of_eq_conj n hnV' _ hTx, hρ g0 _ hTx]
  have hsρ : ∀ (g : ↥V ⧸ V'.subgroupOf V) y, s (ρ g y) = s y := by
    intro g y
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    have hgx : (g0 : F) * x * (g0 : F)⁻¹ ∈ V' := (hconjV' g0 g0.2 x).1 hx
    apply mul_left_cancel₀ hlw0
    rw [hρ g0 x hx, ← hs _ hgx, ← hs x hx, hl _ (hV'le hgx), hl x (hV'le hx),
      abelianisationChart_conj p hc g0.2 (hV'le hx)]
  have hs'ρ : ∀ (g : ↥V ⧸ V'.subgroupOf V) y, s' (ρ g y) = s' y := by
    intro g y
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    have hgx : (g0 : F) * x * (g0 : F)⁻¹ ∈ V' := (hconjV' g0 g0.2 x).1 hx
    apply mul_left_cancel₀ hlw0'
    rw [hρ g0 x hx, ← hs' _ hgx, ← hs' x hx, hl' _ (hV'le hgx), hl' x (hV'le hx),
      abelianisationChart_conj p hc g0.2 (hV'le hx)]
  have hInvρ : ∀ g : ↥V ⧸ V'.subgroupOf V, Inv p μ' (ρ g) := by
    intro g
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    exact hc'.2.2.2.2.2.2.2.2.2.2.2 (fun x => (g0 : F) * x * (g0 : F)⁻¹) _ (hConj g0)
      (fun x => (hconjV' g0 g0.2 x).symm) (fun x hx => (hρ g0 x hx).symm)
  have hs'β : ∀ x ∈ V', ∀ β : ℤ_[p], (∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k) →
      ‖s' (π' x) - β‖ ≤ InvPrimePow₂ p (k - c0) := by
    intro x hx β hβ
    have h1 := hdecomp lam' l' hl' x (hV'le hx) β hβ
    have e : lam' x - β * lam' w = lam' w * (s' (π' x) - β) := by rw [hs' x hx]; ring
    rw [e, norm_mul] at h1
    have hk2 : k = c0 + (k - c0) := by omega
    rw [hk2, Pn_add] at h1
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hlw' (norm_nonneg _)).trans h1)
      (Pn_pos₂ p c0)
  have hfree : ∀ (g : ↥V ⧸ V'.subgroupOf V) y, s' y ∈ U2 p →
      aeval Φ ((X - C (u ^ p ^ a)) * (X - C (u' ^ p ^ a))) y = 0 → ρ g y = y → g = 1 := by
    intro g y hyU _ hfix
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨x, hx, rfl⟩ := hc'.2.1 y
    rw [hρ g0 x hx] at hfix
    obtain ⟨hxV, β, hβ⟩ := (hV'iff x).1 hx
    have hsβ := hs'β x hx β hβ
    have hs'1 : ‖s' (π' x)‖ = 1 := U2_unit p hyU
    have hβ1 : ‖β‖ = 1 := by
      have e : β = s' (π' x) + -(s' (π' x) - β) := by ring
      rw [e, norm_add_small p, hs'1]
      rw [norm_neg, hs'1]
      exact hsβ.trans_lt (by
        have := Pn_lt_Pn_of_lt p (m := 0) (n := k - c0) (by omega)
        simpa [InvPrimePow₂] using this)
    have hxi0 : ‖π x i0‖ = 1 := by
      have e : π x i0 = β * π w i0 + (π x i0 - β * π w i0) := by ring
      rw [e, norm_add_small p, norm_mul, hβ1, hwi0, one_mul]
      rw [norm_mul, hβ1, hwi0, one_mul]
      exact (hβ i0).trans_lt (by
        have := Pn_lt_Pn_of_lt p (m := 0) (n := k) (by omega)
        simpa [InvPrimePow₂] using this)
    have hxP : x ∉ NN p 1 V := fun hN => by
      have h1 := ((hNN 1 x).1 hN).2 i0
      rw [hxi0] at h1
      exact absurd h1 (not_le.2 (by
        have := Pn_lt_Pn_of_lt p (m := 0) (n := 1) (by omega)
        simpa [InvPrimePow₂] using this))
    have hβu : β * β.inv = 1 := PadicInt.mul_inv hβ1
    have hβin : ‖β.inv‖ = 1 := by
      have := congrArg norm hβu
      rw [norm_mul, hβ1, one_mul, norm_one] at this
      exact this
    have hcl : Subgroup.closure ({x} ∪ NN p k V) = V' := by
      ext y
      rw [mem_closure_singleton_union_iff_chart p hc k hxV, hV'iff]
      constructor
      · rintro ⟨hyV, γ, hγ⟩
        refine ⟨hyV, γ * β, fun i => ?_⟩
        have e : π y i - γ * β * π w i = (π y i - γ * π x i) + γ * (π x i - β * π w i) := by
          ring
        rw [e]
        refine (PadicInt.nonarchimedean _ _).trans (max_le (hγ i) ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _) |>.trans (hβ i)
      · rintro ⟨hyV, γ, hγ⟩
        refine ⟨hyV, γ * β.inv, fun i => ?_⟩
        have e : π y i - γ * β.inv * π x i =
            (π y i - γ * π w i) + -(γ * β.inv * (π x i - β * π w i)) := by
          linear_combination (-(γ * π w i)) * hβu
        rw [e]
        refine (PadicInt.nonarchimedean _ _).trans (max_le (hγ i) ?_)
        rw [norm_neg, norm_mul, norm_mul, hβin, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _) |>.trans (hβ i)
    have hgxV' : (g0 : F) * x * (g0 : F)⁻¹ ∈ V' := (hconjV' g0 g0.2 x).1 hx
    have hmem := hFr k x hxV hxP g0 g0.2 (fun lm hlm => by
      rw [hcl] at hlm
      obtain ⟨lk, hlk⟩ := hc'.2.2.2.1 lm hlm
      rw [hlk _ hgxV', hlk x hx, hfix])
    rw [hcl] at hmem
    exact (QuotientGroup.eq_one_iff g0).2 (Subgroup.mem_subgroupOf.2 hmem)
  have hpolyS : aeval Φ (∏ v ∈ S, (X - C v)) = 0 :=
    hPoly F φ Q V h π μ V' h' π' μ' w k m cO S Φ hφ hc hc' hwV rfl (by omega) hKT hKT' hSpoly hΦ
  set S' := insert (u ^ p ^ a) (insert (u' ^ p ^ a) S) with hS'
  have hpolyS' : aeval Φ (∏ v ∈ S', (X - C v)) = 0 :=
    poly_insert p Φ _ _ (poly_insert p Φ _ _ hpolyS)
  have hS'U : ∀ v ∈ S', v ∈ U2 p := by
    intro v hv
    rw [hS', Finset.mem_insert, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact U2_pow p hU1 hu _
    · exact U2_pow p hU1 hu' _
    · exact hSU v hv
  have hKK := norm_pow_prime_pow_sub_eq_invPrimePow p hU1 hu hu' hK0 a
  have hUclopen : IsClopen {y : Lat p (Fin h') | s' y ∈ U2 p} := by
    have e : {y : Lat p (Fin h') | s' y ∈ U2 p} = s' ⁻¹' Metric.closedBall 1 (InvPrimePow₂ p 2) := by
      ext y; simp [U2, Metric.mem_closedBall, dist_eq_norm, InvPrimePow₂]
    rw [e]
    exact (IsUltrametricDist.isClopen_closedBall (1 : ℤ_[p]) (Pn_pos₂ p 2).ne').preimage
      hs'cont
  obtain ⟨fU, hfU⟩ := hIND (Lat p (Fin h')) _ hUclopen
  have hL := hL4 (Fin h') μ' Φ S' (u ^ p ^ a) (u' ^ p ^ a) (K₀ + a) κ s s'
    (↥V ⧸ V'.subgroupOf V) ρ hS'U hpolyS' (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hKK (by omega) (by omega)
    hsΦ hs'Φ hss' hcomm hsρ hs'ρ hInvρ hfree hc'.2.2.2.2.2.2.2.1 hc'.2.2.2.2.2.2.2.2.1
    hc'.2.2.2.2.2.2.2.2.2.1 (hc'.2.2.2.2.2.2.2.2.2.2.2 T Φ hTinv hKT' hΦ)
    hc'.2.2.2.2.2.2.2.2.2.2.1 fU hfU
  obtain ⟨gU, hgU⟩ := hc'.2.2.2.2.2.1 fU
  have hμ'U := hc'.2.2.2.2.2.2.1 fU gU hgU
  have hgUind : IsInd p gU {x | x ∈ V ∧ ∃ β ∈ U2 p, ∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k} := by
    have hiff : ∀ x, (x ∈ V' ∧ s' (π' x) ∈ U2 p) ↔
        (x ∈ V ∧ ∃ β ∈ U2 p, ∀ i, ‖π x i - β * π w i‖ ≤ InvPrimePow₂ p k) := by
      intro x
      constructor
      · rintro ⟨hx, hxU⟩
        obtain ⟨hxV, β, hβ⟩ := (hV'iff x).1 hx
        refine ⟨hxV, β, ?_, hβ⟩
        have hsβ := hs'β x hx β hβ
        rw [U2_iff] at hxU ⊢
        have e : β - 1 = -(s' (π' x) - β) + (s' (π' x) - 1) := by ring
        rw [e]
        refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ hxU)
        rw [norm_neg]; exact hsβ.trans (Pn_le_Pn_of_le p (by omega))
      · rintro ⟨hxV, β, hβU, hβ⟩
        have hx : x ∈ V' := (hV'iff x).2 ⟨hxV, β, hβ⟩
        refine ⟨hx, ?_⟩
        have hsβ := hs'β x hx β hβ
        rw [U2_iff] at hβU ⊢
        have e : s' (π' x) - 1 = (s' (π' x) - β) + (β - 1) := by ring
        rw [e]
        exact (PadicInt.nonarchimedean _ _).trans
          (max_le (hsβ.trans (Pn_le_Pn_of_le p (by omega))) hβU)
    intro x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := (hiff x).2 hx
      rw [hgU x, if_pos hx1, (hfU _).1 hx2]
    · intro hx
      rw [hgU x]
      split_ifs with hx1
      · exact (hfU _).2 fun hx2 => hx ((hiff x).1 ⟨hx1, hx2⟩)
      · rfl
  have hsum := hSum F Q V h π μ hPow hVo hc k w (by omega) hwV ⟨i0, hwi0⟩ gU g hgUind hg
  have hidx : V'.index = V'.relIndex V * V.index := (Subgroup.relIndex_mul_index hV'le).symm
  have hcard : Nat.card (↥V ⧸ V'.subgroupOf V) = V'.relIndex V := rfl
  rw [hμ'U, hsum, hidx, hcard] at hL
  have hrel0 : (V'.relIndex V : ℚ_[p]) ≠ 0 := by
    have : V'.relIndex V ≠ 0 := by
      rw [Subgroup.relIndex]; exact Subgroup.index_ne_zero_of_finite
    exact_mod_cast this
  have hrelpos : 0 < ‖(V'.relIndex V : ℚ_[p])‖ := norm_pos_iff.2 hrel0
  have e1 : ‖((V'.relIndex V * V.index : ℕ) : ℂ_[p]) * ((p : ℂ_[p]) ^ (k - 2) * Q g)‖ =
      ‖(V'.relIndex V : ℚ_[p])‖ * (InvPrimePow₂ p (k - 2) * ‖(V.index : ℂ_[p]) * Q g‖) := by
    push_cast
    rw [show ((V'.relIndex V : ℂ_[p]) * V.index) * ((p : ℂ_[p]) ^ (k - 2) * Q g) =
      (V'.relIndex V : ℂ_[p]) * ((p : ℂ_[p]) ^ (k - 2) * ((V.index : ℂ_[p]) * Q g)) by ring]
    rw [norm_mul, norm_mul, norm_pow, normC_p, normC_nat]
    congr 2
    simp [InvPrimePow₂, zpow_neg, zpow_natCast]
  rw [e1, mul_comm _ ‖(V'.relIndex V : ℚ_[p])‖] at hL
  have h2 := le_of_mul_le_mul_left hL hrelpos
  have hk2 : (p : ℝ) ^ (k + (1 + K₀ + cD + cO + 2 * c0)) =
      (p : ℝ) ^ (3 + (K₀ + a) - κ) * (p : ℝ) ^ (k - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hk2]
  have hpk : InvPrimePow₂ p (k - 2) * (p : ℝ) ^ (k - 2) = 1 := by
    have : (p : ℝ) ≠ 0 := by have := one_lt_prime_real₅ p; positivity
    simp [InvPrimePow₂, zpow_neg, zpow_natCast, this]
  calc ‖(V.index : ℂ_[p]) * Q g‖
      = (InvPrimePow₂ p (k - 2) * ‖(V.index : ℂ_[p]) * Q g‖) * (p : ℝ) ^ (k - 2) := by
        rw [mul_comm (InvPrimePow₂ p (k - 2)), mul_assoc, hpk, mul_one]
    _ ≤ (p : ℝ) ^ (3 + (K₀ + a) - κ) * (p : ℝ) ^ (k - 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
