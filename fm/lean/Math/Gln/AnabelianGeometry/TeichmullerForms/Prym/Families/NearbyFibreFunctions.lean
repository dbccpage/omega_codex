import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.FibrePoints
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.ParametricIntegral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
open Moduli Series Polynomial Topology Filter
open AbcNumberFields.Torelli (dz dzBar)
open scoped Real ContDiff

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {A : Type} [CommRing A] {W : Cover G n A} {Δ : A[X]}
  (S : Separator (lineMap W Δ)) {K : Set ℂ} {c : ℂ}

private theorem finsum_cond_eq_zero {ι : Type} {P : ι → Prop} {F : ι → ℂ} (h : ∀ i, P i → F i = 0) :
    ∑ᶠ (i) (_ : P i), F i = 0 :=
  finsum_mem_of_eqOn_zero (s := {i | P i}) h

section values
variable {M : Type} {t₀ t : A →+* ℂ}

def extend (v : M) (α : Point (W.map t₀) (Δ.map t₀) → M) : (etaleRing W Δ →+* ℂ) → M :=
  Function.extend (ofFibre t₀) α fun _ => v

variable (t) in
def carry (v : M) (α : Point (W.map t₀) (Δ.map t₀) → M) (φ : Point (W.map t) (Δ.map t)) : M :=
  extend v α (S.retract t₀ (ofFibre t φ))

variable {v : M} {α : Point (W.map t₀) (Δ.map t₀) → M}

theorem extend_ofFibre (hΔ : Δ.Monic) (φ) : extend v α (ofFibre t₀ φ) = α φ :=
  (ofFibre_injective hΔ).extend_apply ..

theorem carry_self (hΔ : Δ.Monic) : carry S t₀ v α = α := by
  ext φ
  rw [carry, S.retract_eq_self (over_ofFibre.2 rfl), extend_ofFibre hΔ]

theorem carry_induction (P : M → Prop) {φ : Point (W.map t) (Δ.map t)} (hv : P v)
    (h : ∀ φ₀, value φ₀ coord = value φ coord → P (α φ₀)) : P (carry S t v α φ) := by
  unfold carry extend Function.extend
  split_ifs with e
  · exact h _ (by rw [← ofFibre_X, Classical.choose_spec e, S.retract_apply_X, ofFibre_X])
  · exact hv

theorem carry_of_notMem (h : ∀ φ, value φ coord ∉ K → α φ = v) {φ : Point (W.map t) (Δ.map t)}
    (hφ : value φ coord ∉ K) : carry S t v α φ = v :=
  carry_induction S (· = v) rfl fun _ e => h _ (e ▸ hφ)

theorem carry_add [AddZeroClass M] (α β : Point (W.map t₀) (Δ.map t₀) → M) :
    carry S t 0 (α + β) = carry S t 0 α + carry S t 0 β := by
  ext φ
  simp only [Pi.add_apply, carry, extend, Function.extend]
  split_ifs <;> simp

end values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {t : E → A →+* ℂ} {z₀ : E}
  [Algebra ℚ A] {a : Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ} {α : Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ × ℂ}
  (hW : W.IsAdmissible Δ)
include hW

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem continuousAt_extend (h : IsLogDerivative a α) {σ : ℂ → etaleRing W Δ →+* ℂ}
    (hσ : IsSection (lineMap W Δ) (t z₀) σ c) : ContinuousAt (fun y => (extend 0 α (σ y)).2) c := by
  obtain ⟨s, hs, e⟩ := hσ.exists_isSheet hW.monic
  have h₁ := (h.sheet s c hs).1
  have h₂ := (h₁.fderiv_right (m := 0) (by simp)).continuousAt
  have h₃ : ContinuousAt (dzBar fun y => a (s y)) c :=
    ((h₂.clm_apply continuousAt_const).add (continuousAt_const.mul (h₂.clm_apply continuousAt_const))).div_const 2
  have h₀ (y) : π * a (s y) ≠ 0 := mul_ne_zero (by simp) (h.ne_zero _)
  refine (h₃.div (g := fun y => π * a (s y)) (continuousAt_const.mul h₁.continuousAt) (h₀ c)).congr ?_
  filter_upwards [e, (hσ.congr e).eventually_isSection (etale_lineMap hW)] with y e hy
  rw [e, extend_ofFibre hW.monic, Pi.div_apply, (h.sheet s y ((isSection_ofFibre hW.monic).1 hy)).2.2,
    mul_div_cancel_left₀ _ (h₀ y)]

omit [FiniteDimensional ℂ E] [Algebra ℚ A] in
variable {S} in
theorem Sheets.finsum_retract (L : Sheets c S t z₀) (F : (etaleRing W Δ →+* ℂ) → (etaleRing W Δ →+* ℂ) → ℂ) :
    ∀ᶠ q : E × ℂ in 𝓝 (z₀, c), ∑ᶠ (φ : Point (W.map (t q.1)) (Δ.map (t q.1))) (_ : value φ coord = q.2),
      F (S.retract (t z₀) (ofFibre (t q.1) φ)) (ofFibre (t q.1) φ) = ∑ i, F (L.σ i (z₀, q.2)) (L.σ i q) := by
  filter_upwards [L.finsum_eq, L.retract_eq] with q h h'
  rw [finsum_ofFibre hW.monic fun ψ => F (S.retract (t z₀) ψ) ψ, h]
  simp only [h']

variable (ht : ∀ a, AnalyticAt ℂ (t · a) z₀)
include ht

theorem nonempty_sheets_of_ne (hc : (Δ.map (t z₀)).eval c ≠ 0) : Nonempty (Sheets c S t z₀) :=
  have := FiniteDimensional.complete ℂ E
  nonempty_sheets S (etale_lineMap hW) exists_isIntegralElem ht (by rwa [← eval_map])

theorem eventually_forall (hK : IsCompact K) (hΔ : ∀ c ∈ K, (Δ.map (t z₀)).eval c ≠ 0) {P : E → ℂ → Prop}
    (h₀ : ∀ z, ∀ c ∉ K, P z c) (h : ∀ c, Sheets c S t z₀ → ∀ᶠ q in 𝓝 (z₀, c), P q.1 q.2) :
    ∀ᶠ z in 𝓝 z₀, ∀ c, P z c :=
  (hK.eventually_forall_of_forall_eventually fun c hc => h c (nonempty_sheets_of_ne S hW ht (hΔ c hc)).some).mono
    fun z hz c => (em (c ∈ K)).elim (hz c) (h₀ z c)

theorem isLogDerivative_carry (h : IsLogDerivative a α) :
    ∀ᶠ z in 𝓝 z₀, IsLogDerivative (carry S (t z) 1 a) (carry S (t z) 0 α) := by
  obtain ⟨K, hK, hΔ, h₀⟩ := h.support
  have h₁ : ∀ᶠ z in 𝓝 z₀, ∀ c ∈ K, (Δ.map (t z)).eval c ≠ 0 := by
    simp only [eval_map] at hΔ ⊢
    exact hK.eventually_forall_of_forall_eventually fun c hc =>
      (analyticAt_eval₂_snd ht c Δ).continuousAt.eventually_ne (hΔ c hc)
  have h₂ {z} {φ} (hφ : value φ coord ∉ K) : carry S (t z) 1 a φ = 1 ∧ carry S (t z) 0 α φ = 0 :=
    ⟨carry_of_notMem S (fun φ h => (h₀ φ h).1) hφ, carry_of_notMem S (fun φ h => (h₀ φ h).2) hφ⟩
  suffices ∀ᶠ z in 𝓝 z₀, ∀ c s, IsSheet s c → ∃ b : ℂ → ℂ, (fun y => carry S (t z) 1 a (s y)) =ᶠ[𝓝 c] b ∧
      ContDiffAt ℝ ∞ b c ∧ dz b c = π * b c * (carry S (t z) 0 α (s c)).1 ∧
        dzBar b c = π * b c * (carry S (t z) 0 α (s c)).2 by
    filter_upwards [h₁, this] with z h₁ H
    refine ⟨fun φ => carry_induction S (· ≠ (0 : ℂ)) one_ne_zero fun _ _ => h.ne_zero _,
      ⟨K, hK, h₁, fun _ => h₂⟩, fun s c hs => ?_⟩
    obtain ⟨b, e, hb, H⟩ := H c s hs
    exact ⟨hb.congr_of_eventuallyEq e, by simpa only [dz, dzBar, ← e.fderiv_eq, ← e.eq_of_nhds] using H⟩
  refine eventually_forall S hW ht hK hΔ (fun z c hc s hs => ?_) fun c L => ?_
  · have : ∀ᶠ y in 𝓝 c, value (s y) coord ∉ K := by
      filter_upwards [hs.1, hK.isClosed.isOpen_compl.mem_nhds hc] with y e hy
      rwa [e]
    exact ⟨fun _ => 1, this.mono fun _ h => (h₂ h).1, contDiffAt_const, by simp [dz, dzBar, (h₂ this.self_of_nhds).2]⟩
  · filter_upwards [L.isSection_retract (etale_lineMap hW)] with q hq s hs
    obtain ⟨s₀, hs₀, e⟩ := (hq _ ((isSection_ofFibre hW.monic).2 hs)).exists_isSheet hW.monic
    refine ⟨fun y => a (s₀ y), e.mono fun y e => by simp only [carry, e, extend_ofFibre hW.monic], ?_⟩
    rw [carry, e.self_of_nhds, extend_ofFibre hW.monic]
    exact h.sheet s₀ _ hs₀

theorem carry_deck (h : IsLogDerivative a α) (γ : G) :
    ∀ᶠ z in 𝓝 z₀, carry S (t z) 0 (α ∘ deck γ) = carry S (t z) 0 α ∘ deck γ := by
  obtain ⟨K, hK, hΔ, h₀⟩ := h.support
  suffices ∀ᶠ z in 𝓝 z₀, ∀ c φ, value φ coord = c → carry S (t z) 0 (α ∘ deck γ) φ = carry S (t z) 0 α (deck γ φ) from
    this.mono fun z h => funext fun φ => h _ φ rfl
  refine eventually_forall S hW ht hK hΔ ?_ fun c L => ?_
  · rintro z _ hc φ rfl
    rw [carry_of_notMem S (α := α ∘ deck γ) (fun φ h => (h₀ _ (by rwa [value_deck_coord])).2) hc,
      carry_of_notMem S (fun φ h => (h₀ φ h).2) (by rwa [value_deck_coord])]
  · filter_upwards [L.near_iff_retract, L.retract_comp _ (deckMap_comp W Δ γ)] with q h₁ h₂ φ hφ
    obtain ⟨φ₀, e⟩ := ((h₁ _ (over_ofFibre.2 hφ) _).2 rfl).1.exists_ofFibre hW.monic
    rw [carry, carry, ofFibre_deck, h₂ _ (over_ofFibre.2 hφ), ← e, ← ofFibre_deck, extend_ofFibre hW.monic,
      extend_ofFibre hW.monic, Function.comp_apply]

theorem cup_carry (h : IsLogDerivative a α) (β : Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ × ℂ) :
    ∀ᶠ z in 𝓝 z₀, cup (carry S (t z) 0 α) (carry S (t z) 0 β) = cup α β := by
  obtain ⟨K, hK, hΔ, h₀⟩ := h.support
  let F (z : E) (c : ℂ) := ∑ᶠ (φ : Point (W.map (t z)) (Δ.map (t z))) (_ : value φ coord = c),
    ((carry S (t z) 0 α φ).1 * (carry S (t z) 0 β φ).2 - (carry S (t z) 0 α φ).2 * (carry S (t z) 0 β φ).1)
  suffices ∀ᶠ z in 𝓝 z₀, ∀ c, F z c = F z₀ c by
    filter_upwards [this] with z hz
    simp only [F, carry_self S hW.monic] at hz
    simp only [cup, integral, hz]
  refine eventually_forall S hW ht hK hΔ (fun z c hc => ?_) fun c L => ?_
  · have e (z) : F z c = 0 := finsum_cond_eq_zero fun φ e => by
      simp [carry_of_notMem S (φ := φ) (fun φ h => (h₀ φ h).2) (e ▸ hc)]
    rw [e, e]
  · have := L.finsum_retract hW fun ψ _ =>
      (extend 0 α ψ).1 * (extend 0 β ψ).2 - (extend 0 α ψ).2 * (extend 0 β ψ).1
    filter_upwards [this, tendsto_centre.eventually this] with q h h' using h.trans h'.symm

omit hW [FiniteDimensional ℂ E] [Algebra ℚ A] in
theorem leibniz_of_fderiv {ζ : E} {δ : A →+ ℂ} (hδ : ∀ a, δ a = fderiv ℂ (t · a) z₀ ζ) (a b : A) :
    δ (a * b) = δ a * t z₀ b + t z₀ a * δ b := by
  simp only [hδ, map_mul, fderiv_fun_mul (ht a).differentiableAt (ht b).differentiableAt]
  simp
  ring

omit [FiniteDimensional ℂ E] in
theorem fderiv_eq_value {ζ : E} {δ : A →+ ℂ} (hδ : ∀ a, δ a = fderiv ℂ (t · a) z₀ ζ) {σ : E → etaleRing W Δ →+* ℂ}
    (hσ : ∀ b, AnalyticAt ℂ (σ · b) z₀) (h : ∀ᶠ z in 𝓝 z₀, Over (lineMap W Δ) (t z) c (σ z)) {φ}
    (e : ofFibre (t z₀) φ = σ z₀) (b : etaleRing W Δ) : fderiv ℂ (σ · b) z₀ ζ = value φ (mapCoeff δ b.1) := by
  let d : etaleRing W Δ →+ ℂ := .mk' (fun b => fderiv ℂ (σ · b) z₀ ζ) fun a b => by
    simp only [map_add, fderiv_fun_add (hσ a).differentiableAt (hσ b).differentiableAt]
    rfl
  refine eq_value_mapCoeff hW (leibniz_of_fderiv ht hδ) φ d (e ▸ leibniz_of_fderiv hσ fun _ => rfl) (fun m a => ?_) b
  have : (σ · (lineMap W Δ (monomial m a))) =ᶠ[𝓝 z₀] fun z => t z a * c ^ m :=
    h.mono fun z h => by simpa using RingHom.congr_fun h (monomial m a)
  change fderiv ℂ _ z₀ ζ = _
  rw [this.fderiv_eq, fderiv_mul_const (ht a).differentiableAt, hδ, over_ofFibre.1 (e ▸ h.self_of_nhds), mul_comm]
  rfl

theorem analyticAt_period (h : IsLogDerivative a α) (u : etaleRing W Δ) :
    AnalyticAt ℂ (fun z => period (carry S (t z) 0 α) (Series.map (t z) u)) z₀ ∧
      ∀ (ζ : E) (δ : A →+ ℂ), (∀ a, δ a = fderiv ℂ (t · a) z₀ ζ) →
        fderiv ℂ (fun z => period (carry S (t z) 0 α) (Series.map (t z) u)) z₀ ζ = period α (mapCoeff δ u.1) := by
  obtain ⟨K, hK, hΔ, h₀⟩ := h.support
  obtain ⟨F, hF⟩ : ∃ F : E × ℂ → ℂ, ∀ q : E × ℂ, F q =
    ∑ᶠ (φ : Point (W.map (t q.1)) (Δ.map (t q.1))) (_ : value φ coord = q.2),
      (carry S (t q.1) 0 α φ).2 * ofFibre (t q.1) φ u := ⟨_, fun _ => rfl⟩
  have e (z) : period (carry S (t z) 0 α) (Series.map (t z) u) = -∫ c, F (z, c) := by
    simp only [period, integral, hF, ofFibre_apply]
  have h₁ (z c) (hc : c ∉ K) : F (z, c) = 0 :=
    (hF _).trans <| finsum_cond_eq_zero fun φ e => by
      simp [carry_of_notMem S (φ := φ) (fun φ h => (h₀ φ h).2) (by rwa [e])]
  have h₂ {c} (L : Sheets c S t z₀) : F =ᶠ[𝓝 (z₀, c)] fun q => ∑ i, (extend 0 α (L.σ i (z₀, q.2))).2 * L.σ i q u :=
    (L.finsum_retract hW fun ψ ψ' => (extend 0 α ψ).2 * ψ' u).mono fun q => (hF q).trans
  obtain ⟨H, H'⟩ := analyticAt_integral hK (z₀ := z₀) h₁ fun c hc => by
    obtain ⟨L⟩ := nonempty_sheets_of_ne S hW ht (hΔ c hc)
    exact isHolomorphicInFst_of_sum (k := fun i y => (extend 0 α (L.σ i (z₀, y))).2)
      (fun i => ((L.isSection i).eventually_isSection (etale_lineMap hW)).mono fun _ => continuousAt_extend hW h)
      (fun i => L.analyticAt i u) (h₂ L)
  simp only [e]
  refine ⟨H.neg, fun ζ δ hδ => ?_⟩
  rw [fderiv_fun_neg]
  refine congrArg Neg.neg ((H' ζ).trans (congrArg _ (funext fun c => ?_)))
  by_cases hc : c ∈ K
  swap
  · rw [finsum_cond_eq_zero fun φ e => by
      simp [h₀ φ (by rwa [e])]]
    simp [h₁ _ c hc]
  obtain ⟨L⟩ := nonempty_sheets_of_ne S hW ht (hΔ c hc)
  have hz := (Continuous.prodMk_left c).tendsto z₀
  have ha (i b) : AnalyticAt ℂ (fun z => L.σ i (z, c) b) z₀ :=
    (L.analyticAt i b).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have d : HasFDerivAt (fun z => F (z, c)) _ z₀ := (HasFDerivAt.fun_sum (u := .univ) fun i _ =>
    (ha i u).differentiableAt.hasFDerivAt.const_mul (extend 0 α (L.σ i (z₀, c))).2).congr_of_eventuallyEq
      (hz.eventually (h₂ L))
  have s := (finsum_ofFibre hW.monic _).trans
    (L.finsum_eq.self_of_nhds (extend 0 fun φ => (α φ).2 * value φ (mapCoeff δ u.1)))
  simp only [extend_ofFibre hW.monic] at s
  rw [d.fderiv, s, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨φ, e⟩ := (L.eventually_over i).self_of_nhds.exists_ofFibre hW.monic
  rw [← e, extend_ofFibre hW.monic, extend_ofFibre hW.monic,
    ← fderiv_eq_value hW ht hδ (ha i) (hz.eventually (L.eventually_over i)) e]
  rfl

end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
