import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
open Polynomial Topology Filter

variable {A B : Type} [CommRing A] [CommRing B] (f : A[X] →+* B)

def Over (t : A →+* ℂ) (c : ℂ) (φ : B →+* ℂ) : Prop := φ.comp f = eval₂RingHom t c

structure IsSection (t : A →+* ℂ) (s : ℂ → B →+* ℂ) (c : ℂ) : Prop where
  eventually : ∀ᶠ y in 𝓝 c, Over f t y (s y)
  converges : Converges s (𝓝 c) (s c)

variable {f} {t₀ : A →+* ℂ} {c : ℂ} {φ : B →+* ℂ}

theorem Over.apply_X (h : Over f t₀ c φ) : φ (f X) = c := by simpa using RingHom.congr_fun h X

theorem IsSection.congr {s s' : ℂ → B →+* ℂ} (h : IsSection f t₀ s c) (e : s =ᶠ[𝓝 c] s') : IsSection f t₀ s' c :=
  ⟨by filter_upwards [h.1, e] with y h e using e ▸ h,
    fun b => e.eq_of_nhds ▸ (h.2 b).congr' (e.mono fun _ e => RingHom.congr_fun e b)⟩

theorem Over.exists_isSection (hf : f.Etale) (h : Over f t₀ c φ) :
    ∃ s, s c = φ ∧ IsSection f t₀ s c ∧ ∀ b, AnalyticAt ℂ (s · b) c := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_section (T := eval₂RingHom t₀) hf
    (analyticAt_eval₂ (T := fun _ => t₀) (fun _ => analyticAt_const) analyticAt_id) h
  exact ⟨s, h₁, ⟨h₃, fun b => (h₂ b).continuousAt⟩, h₂⟩

theorem IsSection.eventually_isSection (hf : f.Etale) {s : ℂ → B →+* ℂ} (h : IsSection f t₀ s c) :
    ∀ᶠ y in 𝓝 c, IsSection f t₀ s y := by
  obtain ⟨S⟩ := nonempty_separator hf
  obtain ⟨σ, e, h₁, h₂⟩ := h.1.self_of_nhds.exists_isSection hf
  have e := h₁.2.eventually_eq hf (e ▸ h.2) ((h₁.1.and h.1).mono fun _ h => Eq.trans h.1 h.2.symm)
  have a (b) : AnalyticAt ℂ (s · b) c := (h₂ b).congr (e.mono fun _ e => RingHom.congr_fun e b)
  filter_upwards [h.1.eventually_nhds, (eventually_all_finset S.terms).2 fun e _ => (a e.2).eventually_analyticAt]
    with y hy ha
  obtain ⟨σ, e, hσ, -⟩ := hy.self_of_nhds.exists_isSection hf
  have : Tendsto (fun y => S.pair (σ y) (s y)) (𝓝 y) (𝓝 (S.pair (σ y) (s y))) :=
    tendsto_finsetSum _ fun e he => (hσ.2 _).mul (ha e he).continuousAt
  refine hσ.congr ?_
  filter_upwards [hy, hσ.1, this.eventually_ne (b₂ := 0) (by simp [e])] with y h h' using S.eq _ _ (Eq.trans h' h.symm)

namespace Separator
variable (S : Separator f)

open Classical in
def retract (t₀ : A →+* ℂ) (φ : B →+* ℂ) : B →+* ℂ :=
  if h : ∃ ψ, Over f t₀ (φ (f X)) ψ ∧ 2⁻¹ < ‖S.pair φ ψ‖ then h.choose else φ

@[simp] theorem retract_apply_X : S.retract t₀ φ (f X) = φ (f X) := by
  unfold retract
  split_ifs with h
  exacts [h.choose_spec.1.apply_X, rfl]

theorem retract_eq_self (hφ : Over f t₀ c φ) : S.retract t₀ φ = φ := by
  obtain rfl := hφ.apply_X
  unfold retract
  split_ifs with h
  · exact (S.eq _ _ (Eq.trans hφ h.choose_spec.1.symm) (norm_pos_iff.1 (lt_trans (by norm_num) h.choose_spec.2))).symm
  · rfl

end Separator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Separator f) (t : E → A →+* ℂ) (z₀ : E) (c)

structure Sheets where
  ι : Type
  [fintype : Fintype ι]
  σ : ι → E × ℂ → B →+* ℂ
  analyticAt : ∀ i b, AnalyticAt ℂ (σ i · b) (z₀, c)
  injective : ∀ᶠ q in 𝓝 (z₀, c), Function.Injective (σ · q)
  over_iff : ∀ᶠ q in 𝓝 (z₀, c), ∀ φ, Over f (t q.1) q.2 φ ↔ ∃ i, σ i q = φ
  near_iff : ∀ᶠ q in 𝓝 (z₀, c), ∀ i ψ, Over f (t z₀) q.2 ψ ∧ 2⁻¹ < ‖S.pair (σ i q) ψ‖ ↔ ψ = σ i (z₀, q.2)

attribute [instance] Sheets.fintype

variable {t z₀ c}

omit [NormedSpace ℂ E] in
theorem tendsto_centre : Tendsto (fun q : E × ℂ => (z₀, q.2)) (𝓝 (z₀, c)) (𝓝 (z₀, c)) :=
  (continuous_const.prodMk continuous_snd).tendsto (z₀, c)

theorem nonempty_sheets [CompleteSpace E] (hf : f.Etale) {Δ : A[X]}
    (hΔ : ∀ b, ∃ m : ℕ, f.IsIntegralElem (f Δ ^ m * b)) (ht : ∀ a, AnalyticAt ℂ (t · a) z₀)
    (hc : Δ.eval₂ (t z₀) c ≠ 0) : Nonempty (Sheets c S t z₀) := by
  obtain ⟨ι, _, σ, ha, h⟩ := exists_trivialization (T := fun q : E × ℂ => eval₂RingHom (t q.1) q.2) hf hΔ
    (analyticAt_eval₂_snd ht c) hc
  refine ⟨⟨ι, σ, ha, h.mono fun _ => And.left, h.mono fun _ => And.right, ?_⟩⟩
  have this (i j) : ∀ᶠ q in 𝓝 (z₀, c), 2⁻¹ < ‖S.pair (σ i q) (σ j (z₀, q.2))‖ ↔ i = j := by
    have := (S.tendsto (φ := σ i) (ψ := fun q => σ j (z₀, q.2)) (fun b => (ha i b).continuousAt)
      fun b => (ha j b).continuousAt.tendsto.comp tendsto_centre).norm
    by_cases e : i = j
    · exact (this.eventually_const_lt (u := 2⁻¹) (by norm_num [e])).mono fun _ h => iff_of_true h e
    have h₀ : S.pair (σ i (z₀, c)) (σ j (z₀, c)) = 0 := by_contra fun h' => e <| h.self_of_nhds.1 <|
      S.eq _ _ (((h.self_of_nhds.2 _).2 ⟨i, rfl⟩).trans ((h.self_of_nhds.2 _).2 ⟨j, rfl⟩).symm) h'
    exact (this.eventually_lt_const (u := 2⁻¹) (by simp [h₀])).mono fun _ h => iff_of_false h.not_gt e
  filter_upwards [tendsto_centre.eventually h, eventually_all.2 fun i => eventually_all.2 (this i)] with q h₁ h₂ i ψ
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨j, rfl⟩ := (h₁.2 ψ).1 h
    rw [(h₂ i j).1 h']
  · rintro rfl
    exact ⟨(h₁.2 _).2 ⟨i, rfl⟩, (h₂ i i).2 rfl⟩

namespace Sheets
variable {S} (L : Sheets c S t z₀)

theorem eventually_over (i) : ∀ᶠ q in 𝓝 (z₀, c), Over f (t q.1) q.2 (L.σ i q) :=
  L.over_iff.mono fun _ h => (h _).2 ⟨i, rfl⟩

theorem isSection (i) : IsSection f (t z₀) (fun y => L.σ i (z₀, y)) c :=
  have := (Continuous.prodMk_right z₀).tendsto c
  ⟨this.eventually (L.eventually_over i), fun b => (L.analyticAt i b).continuousAt.tendsto.comp this⟩

theorem retract_eq : ∀ᶠ q in 𝓝 (z₀, c), ∀ i, S.retract (t z₀) (L.σ i q) = L.σ i (z₀, q.2) := by
  filter_upwards [L.over_iff, L.near_iff] with q h h' i
  have e (ψ) : Over f (t z₀) (L.σ i q (f X)) ψ ∧ 2⁻¹ < ‖S.pair (L.σ i q) ψ‖ ↔ ψ = L.σ i (z₀, q.2) := by
    rw [((h _).2 ⟨i, rfl⟩).apply_X, h']
  unfold Separator.retract
  split_ifs with h
  exacts [(e _).1 h.choose_spec, (h ⟨_, (e _).2 rfl⟩).elim]

theorem finsum_eq : ∀ᶠ q in 𝓝 (z₀, c), ∀ F : (B →+* ℂ) → ℂ,
    ∑ᶠ (φ) (_ : Over f (t q.1) q.2 φ), F φ = ∑ i, F (L.σ i q) := by
  filter_upwards [L.over_iff, L.injective] with q h h' F
  simp only [h]
  exact (finsum_mem_range h').trans (finsum_eq_sum_of_fintype _)

include L

theorem near_iff_retract : ∀ᶠ q in 𝓝 (z₀, c), ∀ φ, Over f (t q.1) q.2 φ →
    ∀ ψ, Over f (t z₀) q.2 ψ ∧ 2⁻¹ < ‖S.pair φ ψ‖ ↔ ψ = S.retract (t z₀) φ := by
  filter_upwards [L.over_iff, L.near_iff, L.retract_eq] with q h₁ h₂ h₃ φ hφ
  obtain ⟨i, rfl⟩ := (h₁ φ).1 hφ
  exact h₃ i ▸ h₂ i

theorem retract_comp (γ : B →+* B) (hγ : γ.comp f = f) : ∀ᶠ q in 𝓝 (z₀, c), ∀ φ, Over f (t q.1) q.2 φ →
    S.retract (t z₀) (φ.comp γ) = (S.retract (t z₀) φ).comp γ := by
  have this (i) : ∀ᶠ q in 𝓝 (z₀, c), 2⁻¹ < ‖S.pair ((L.σ i q).comp γ) ((L.σ i (z₀, q.2)).comp γ)‖ :=
    (S.tendsto (φ := fun q => (L.σ i q).comp γ) (ψ := fun q : E × ℂ => (L.σ i (z₀, q.2)).comp γ)
      (φ₀ := (L.σ i (z₀, c)).comp γ) (ψ₀ := (L.σ i (z₀, c)).comp γ) (fun b => (L.analyticAt i (γ b)).continuousAt)
      fun b => (L.analyticAt i (γ b)).continuousAt.tendsto.comp tendsto_centre).norm.eventually_const_lt (by norm_num)
  have o {t y φ} (h : Over f t y φ) : Over f t y (φ.comp γ) := by rwa [Over, RingHom.comp_assoc, hγ]
  filter_upwards [L.over_iff, L.near_iff_retract, L.retract_eq, eventually_all.2 this] with q h₁ h₂ h₃ h₄ φ hφ
  obtain ⟨i, rfl⟩ := (h₁ φ).1 hφ
  exact ((h₂ _ (o hφ) _).1 ⟨o ((h₂ _ hφ _).2 rfl).1, h₃ i ▸ h₄ i⟩).symm

theorem isSection_retract (hf : f.Etale) : ∀ᶠ q in 𝓝 (z₀, c), ∀ s, IsSection f (t q.1) s q.2 →
    IsSection f (t z₀) (fun y => S.retract (t z₀) (s y)) q.2 := by
  filter_upwards [L.near_iff_retract.eventually_nhds] with q h s hs
  obtain ⟨h₁, h₂⟩ := (h.self_of_nhds _ hs.1.self_of_nhds _).2 rfl
  obtain ⟨σ, e, hσ, -⟩ := h₁.exists_isSection hf
  refine hσ.congr ?_
  filter_upwards [((Continuous.prodMk_right q.1).tendsto q.2).eventually h, hs.1, hσ.1,
    (S.tendsto hs.2 hσ.2).norm.eventually_const_lt (e ▸ h₂)] with y h h₁ h₂ h₃ using (h _ h₁ _).1 ⟨h₂, h₃⟩

end Sheets
end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
