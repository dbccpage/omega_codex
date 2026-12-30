import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ComplexManifold
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Markings
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ThetaAnalytic
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Periods
open SiegelZilberPink Filter Topology Matrix Markings ComplexPoint
open Siegel (HasPeriod theta)
open Transfer (chart)
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ}
  (A : Transfer.PeriodMap p F)

def IsPeriod (x' : ComplexPoint ι ⊤ A.t) (τ : Pt A.genus) (u : Mat A.genus ℤ_[p]) : Prop :=
  ∀ s, x'.InChart s → HasPeriod (ι ∘ A.ψ) (fun y => x' (A.θ y / s)) τ u

theorem isLinearSystem_top : Transfer.IsLinearSystem ⊤ A.t := A.isLinearSystem.mono le_top

theorem reduce_rho (σ : F ≃ₐ[A.X] F) : reduce 2 (A.ρ σ) = 1 :=
  (reduce_eq_iff.2 (A.congruent σ)).trans (map_one _)

variable {A} {x : ComplexPoint ι A.X A.t} {x' y' : ComplexPoint ι ⊤ A.t} {τ τ' : Pt A.genus}
  {u u' : Mat A.genus ℤ_[p]} {s f : F}

theorem map_theta_div (σ : F ≃ₐ[A.X] F) (hs : s ∈ A.t) (y) : σ (A.θ y / s) = A.θ (Siegel.act (A.ρ σ) y) / s := by
  rw [map_div₀, A.map_θ, show σ s = s from σ.commutes ⟨s, A.isLinearSystem.subset hs⟩]

theorem thetaNull_ne_zero (h : x'.InChart s) : (fun y => x' (A.θ y / s)) ≠ 0 := fun e => by
  obtain ⟨y, rfl⟩ := A.subset_range h.1
  simpa [A.isLinearSystem.ne_zero h.1] using congrFun e y

theorem isThetaNull (h : x'.InChart s) : Siegel.IsThetaNull (ι ∘ A.ψ) fun y => x' (A.θ y / s) := by
  rw [← funext x'.value_algebraMap]
  exact A.isThetaFamily s h.1 (x'.evalOn h.2)

theorem isPeriod_of_hasPeriod (hs : x'.InChart s) (h : HasPeriod (ι ∘ A.ψ) (fun y => x' (A.θ y / s)) τ u) :
    IsPeriod A x' τ u := fun s' hs' => by
  obtain ⟨κ, e⟩ := h.eq
  refine ⟨h.mem, h.marking, x' (s / s') * κ, fun y => ?_⟩
  rw [mul_assoc, ← e, ← x'.value_mul _ (hs'.div_mem (isLinearSystem_top A) hs.1) _ (hs.2 (A.θ_mem s hs.1 y)),
    div_mul_div_cancel₀' (A.isLinearSystem.ne_zero hs.1)]

theorem exists_isPeriod (x' : ComplexPoint ι ⊤ A.t) : ∃ τ u, IsPeriod A x' τ u :=
  x'.exists_inChart.elim fun _ h => (isThetaNull h).imp fun _ => .imp fun _ => isPeriod_of_hasPeriod h

namespace IsPeriod

theorem mem (h : IsPeriod A x' τ u) : τ ∈ siegel A.genus := x'.exists_inChart.elim fun s hs => (h s hs).mem

theorem isUnit (h : IsPeriod A x' τ u) : IsUnit u := x'.exists_inChart.elim fun s hs => isUnit_of_hasPeriod (h s hs)

theorem conj (h : IsPeriod A x' τ u) (σ : F ≃ₐ[A.X] F) : IsPeriod A (x'.conj A.isLinearSystem σ) τ (u * A.ρ σ) := by
  obtain ⟨s, hs⟩ := x'.exists_inChart
  refine isPeriod_of_hasPeriod (hs.conj _ σ) ?_
  simpa only [conj_apply, map_theta_div σ hs.1] using hasPeriod_comp (h s hs) (A.isSimilitude σ)

theorem ratio (h : IsPeriod A x' τ u) {w} (hw : x'.InChart (A.θ w)) : theta τ (Siegel.act u w) ≠ 0 ∧
    ∀ y, x' (A.θ y / A.θ w) = theta τ (Siegel.act u y) / theta τ (Siegel.act u w) := by
  obtain ⟨κ, e⟩ := (h _ hw).eq
  have : κ * theta τ (Siegel.act u w) = 1 := by simp [← e, A.isLinearSystem.ne_zero hw.1]
  exact ⟨right_ne_zero_of_mul_eq_one this, fun y => by rw [e, eq_inv_of_mul_eq_one_left this, inv_mul_eq_div]⟩

theorem eventually (H : ThetaInputs p) (h : IsPeriod A x' τ u) {V} (hV : V ∈ 𝓝 τ) {Q : _ → Prop}
    (hQ : ∀ᶠ u' in 𝓝 u, Q u') : ∀ᶠ y' in 𝓝 x', ∃ τ' ∈ V, ∃ u', Q u' ∧ IsPeriod A y' τ' u' := by
  obtain ⟨s, hs⟩ := x'.exists_inChart
  have hc : ContinuousAt (fun (y' : ComplexPoint ι ⊤ A.t) y => y' (A.θ y / s)) x' :=
    continuousAt_pi.2 fun y => continuousAt_value (hs.2 (A.θ_mem s hs.1 y))
  filter_upwards [hc.eventually (H.continuity _ _ _ τ u (thetaNull_ne_zero hs) (h s hs) _ (prod_mem_nhds hV hQ)),
    hs.eventually (isLinearSystem_top A)] with y' h hs
  obtain ⟨q, hq, h⟩ := h (isThetaNull hs)
  exact ⟨_, hq.1, _, hq.2, isPeriod_of_hasPeriod hs h⟩

theorem rho_eq_one (H : ThetaInputs p) (h : IsPeriod A x' τ u) {σ : F ≃ₐ[A.X] F}
    (e : x'.conj A.isLinearSystem σ = x') : A.ρ σ = 1 := by
  obtain ⟨s, hs⟩ := x'.exists_inChart
  obtain ⟨V, -, hV, hu⟩ := exists_open_unique H h.mem
  have h' := h.conj σ
  rw [e] at h'
  exact h.isUnit.mul_eq_left.1 (hu _ hV _ hV _ _ _ _ (thetaNull_ne_zero hs) (h s hs) (h' s hs) (by simp [reduce_rho])).2

end IsPeriod

theorem exists_open (H : ThetaInputs p) (ι : Qbar →+* ℂ) {τ₀ : Pt A.genus} (h₀ : τ₀ ∈ siegel A.genus) :
    ∃ V, IsOpen V ∧ τ₀ ∈ V ∧ ∀ {x : ComplexPoint ι A.X A.t} {x' y' τ τ' u u'}, τ ∈ V → τ' ∈ V →
      IsPeriod A x' τ u → IsPeriod A y' τ' u' → LiesOver x' x → LiesOver y' x → reduce 2 u' = reduce 2 u →
      ∃ σ, y' = conj A.isLinearSystem σ x' ∧ τ' = τ ∧ u' = u * A.ρ σ := by
  have := A.isGalois
  obtain ⟨V, hV, hV₀, hu⟩ := exists_open_unique H h₀
  refine ⟨V, hV, hV₀, fun {x x' y' τ τ' u u'} hτ hτ' h h' hx hy e => ?_⟩
  obtain ⟨s, hs⟩ := y'.exists_inChart
  obtain ⟨σ, rfl⟩ := hx.exists_conj A.isLinearSystem hy
  exact ⟨σ, rfl, hu _ hτ _ hτ' _ _ _ _ (thetaNull_ne_zero hs) (h.conj σ s hs) (h' s hs) (by simp [e, reduce_rho])⟩

theorem exists_isRetraction (x : ComplexPoint ι A.X A.t) : ∃ (m : ℕ) (w : _) (y : Fin m → _) (r : _),
    x.InChart (A.θ w) ∧ IsRetraction x (fun i => A.θ (y i) / A.θ w) r := by
  obtain ⟨s, hs⟩ := x.exists_inChart
  have := A.smooth s hs.1
  have h₀ := A.isLinearSystem.ne_zero hs.1
  obtain ⟨m, a, r, ha, hr, -⟩ := hs.exists_coordinates A.isLinearSystem
    (A.isLinearSystem.finite.preimage ((mul_left_injective₀ h₀).comp Subtype.val_injective).injOn) (A.unramified s hs.1)
  choose y hy using fun i => A.subset_range (ha i)
  obtain ⟨w, rfl⟩ := A.subset_range hs.1
  exact ⟨m, w, y, r, hs, by simpa [hy, h₀] using hr⟩

theorem IsPeriod.eventually_exists (H : ThetaInputs p) (h : IsPeriod A x' τ u) (hx : x'.LiesOver x) {W}
    (hW : W ∈ 𝓝 τ) : ∀ᶠ y in 𝓝 x, ∃ τ' ∈ W, ∃ y', IsPeriod A y' τ' u ∧ LiesOver y' y := by
  have := A.isGalois
  obtain ⟨V, hV, hV₀, hu⟩ := exists_open H ι h.mem
  let S (n : ℕ) (u : Mat A.genus ℤ_[p]) : Set (ComplexPoint ι A.X A.t) := {y | ∃ y',
    (∃ τ' ∈ V ∩ interior W, ∃ u', reduce (n + 2) u' = reduce (n + 2) u ∧ IsPeriod A y' τ' u') ∧ LiesOver y' y}
  have ho (n u) : IsOpen (S n u) := isOpen_iff_eventually.2 fun y ⟨y', ⟨τ', hτ, u', e, h⟩, hy⟩ =>
    hy.eventually A.isLinearSystem (h.eventually H ((hV.inter isOpen_interior).mem_nhds hτ)
      ((eventually_reduce_eq _ u').mono fun _ h => h.trans e))
  have hxS (n) : x ∈ S n u := ⟨x', ⟨τ, ⟨hV₀, mem_interior_iff_mem_nhds.2 hW⟩, u, rfl, h⟩, hx⟩
  obtain ⟨_, _, _, _, -, hr⟩ := exists_isRetraction x
  obtain ⟨N, hN, hc, hNS⟩ := hr.exists_isPreconnected ((ho 0 u).mem_nhds (hxS 0))
  have hall (n) : N ⊆ S n u := by
    refine hc.subset_of_closure_inter_subset (ho n u) ⟨x, mem_of_mem_nhds hN, hxS n⟩ fun y hy => ?_
    obtain ⟨y', ⟨τ₀, hτ₀, u₀, e₀, h₀⟩, hy'⟩ := hNS hy.2
    obtain ⟨z, ⟨z₁, ⟨τ₁, hτ₁, u₁, e₁, h₁⟩, hz₁⟩, z₂, ⟨τ₂, hτ₂, u₂, e₂, h₂⟩, hz₂⟩ :=
      mem_closure_iff.1 hy.1 _ (ho n u₀) ⟨y', ⟨τ₀, hτ₀, u₀, rfl, h₀⟩, hy'⟩
    obtain ⟨σ, -, -, rfl⟩ := hu hτ₁.1 hτ₂.1 h₁ h₂ hz₁ hz₂ ((reduce_two e₂).trans ((reduce_two e₁).trans e₀).symm)
    exact ⟨_, ⟨τ₀, hτ₀, _, by rw [← e₂, map_mul, map_mul, e₁], h₀.conj σ⟩, hy'.conj _ σ⟩
  filter_upwards [hN] with y hy
  have (n : ℕ) := (hall n hy).out
  choose y' h' hy' using this
  choose τ' hτ' u' e h' using h'
  obtain ⟨σ, rfl⟩ : u ∈ Set.range fun σ => u' 0 * A.ρ σ :=
    (isCompact_range (continuous_const.mul A.continuous)).isClosed.mem_of_tendsto (tendsto_of_reduce e) <|
      .of_forall fun n => (hu (hτ' 0).1 (hτ' n).1 (h' 0) (h' n) (hy' 0) (hy' n)
        ((reduce_two (e n)).trans (e 0).symm)).imp fun _ h => h.2.2.symm
  exact ⟨_, interior_subset (hτ' 0).2, _, (h' 0).conj σ, (hy' 0).conj _ σ⟩

variable (A) in
def IsMarkedLift (x : ComplexPoint ι A.X A.t) (ℓ : ComplexPoint ι A.X A.t → ComplexPoint ι ⊤ A.t)
    (T : ComplexPoint ι A.X A.t → Pt A.genus) (u : Mat A.genus ℤ_[p]) : Prop :=
  ∀ᶠ y in 𝓝 x, IsPeriod A (ℓ y) (T y) u ∧ (ℓ y).LiesOver y ∧ ContinuousAt T y

theorem IsPeriod.exists_isMarkedLift (H : ThetaInputs p) (h : IsPeriod A x' τ u) (hx : x'.LiesOver x) :
    ∃ ℓ T, IsMarkedLift A x ℓ T u ∧ ℓ x = x' ∧ T x = τ := by
  obtain ⟨V, hV, hV₀, hu⟩ := exists_open H ι h.mem
  have : ∀ᶠ y in 𝓝 x, ∃ y' τ', τ' ∈ V ∧ IsPeriod A y' τ' u ∧ LiesOver y' y ∧ (y = x → y' = x' ∧ τ' = τ) := by
    filter_upwards [h.eventually_exists H hx (hV.mem_nhds hV₀)] with y ⟨τ', hτ', y', h', hy⟩
    rcases eq_or_ne y x with rfl | hne
    exacts [⟨x', τ, hV₀, h, hx, by simp⟩, ⟨y', τ', hτ', h', hy, by simp [hne]⟩]
  obtain ⟨ℓ, hℓ⟩ := this.choice
  obtain ⟨T, hT⟩ := hℓ.choice
  refine ⟨ℓ, T, hT.eventually_nhds.mono fun y hy => ?_, hT.self_of_nhds.2.2.2 rfl⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := hy.self_of_nhds
  refine ⟨h₂, h₃, tendsto_def.2 fun W hW => ?_⟩
  filter_upwards [hy, h₂.eventually_exists H h₃ (inter_mem hW (hV.mem_nhds h₁))] with z ⟨h₁, h₂, h₃, _⟩ ⟨τ', hτ', z', h', hz⟩
  obtain ⟨-, -, rfl, -⟩ := hu h₁ hτ'.2 h₂ h' h₃ hz rfl
  exact hτ'.1

namespace IsMarkedLift
variable {ℓ : ComplexPoint ι A.X A.t → ComplexPoint ι ⊤ A.t} {T : ComplexPoint ι A.X A.t → Pt A.genus}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : E → ComplexPoint ι A.X A.t} {z : E}

theorem eventually (h : IsMarkedLift A x ℓ T u) : ∀ᶠ y in 𝓝 x, IsMarkedLift A y ℓ T u := h.eventually_nhds

theorem inChart (h : IsMarkedLift A x ℓ T u) (hs : x.InChart s) : ∀ᶠ y in 𝓝 x, (ℓ y).InChart s :=
  (h.and (hs.eventually A.isLinearSystem)).mono fun _ h => (h.1.2.1.inChart_congr A.isLinearSystem le_top).2 h.2

theorem continuousAt_value (H : ThetaInputs p) (h : IsMarkedLift A x ℓ T u) (hf : f ∈ (ℓ x).ring)
    (hρ : ∀ σ, A.ρ σ = 1 → σ f = f) : ContinuousAt (fun y => ℓ y f) x := by
  have := A.isGalois
  obtain ⟨h₁, h₂, h₃⟩ := h.self_of_nhds
  obtain ⟨V, hV, hV₀, hu⟩ := exists_open H ι h₁.mem
  have hQ : ∀ᶠ u' in 𝓝 u, u' ∉ (fun σ => u * A.ρ σ) '' {σ | σ f ≠ f} :=
    ((stabilizer_isOpen_of_isIntegral (K := A.X) f).isClosed_compl.isCompact.image
      (continuous_const.mul A.continuous)).isClosed.compl_mem_nhds fun ⟨σ, hσ, e⟩ => hσ (hρ σ (h₁.isUnit.mul_eq_left.1 e))
  refine tendsto_def.2 fun O hO => ?_
  filter_upwards [h, h₃.eventually_mem (hV.mem_nhds hV₀), h₂.eventually A.isLinearSystem
    (((ComplexPoint.continuousAt_value hf).eventually_mem hO).and
      (h₁.eventually H (hV.mem_nhds hV₀) (hQ.and (eventually_reduce_eq 2 u))))]
  rintro y h hy ⟨y', ⟨hO, τ', hτ', u', ⟨hQ, e⟩, h'⟩, hy'⟩
  obtain ⟨σ, rfl, -, rfl⟩ := hu hy hτ' h.1 h' h.2.1 hy' e
  rwa [conj_apply, not_not.1 fun h : σ f ≠ f => hQ ⟨σ, h, rfl⟩] at hO

theorem analyticAt_value (H : ThetaInputs p) (h : IsMarkedLift A (Φ z) ℓ T u) (hΦ : IsAnalyticAt Φ z)
    (hs : (Φ z).InChart s) (hf : f ∈ chart ⊤ A.t s) (hρ : ∀ σ, A.ρ σ = 1 → σ f = f) :
    AnalyticAt ℂ (fun w => ℓ (Φ w) f) z :=
  have := A.isGalois
  hΦ.analyticAt_lift A.isLinearSystem ((hΦ.1.eventually h).mono fun _ h => h.2.1) hs hf
    (fun σ e => hρ σ (h.self_of_nhds.1.rho_eq_one H e)) fun _ hb e =>
      (h.continuousAt_value H ((h.inChart hs).self_of_nhds.2 hb) fun σ h => e σ (hρ σ h)).comp hΦ.1

theorem analyticAt (H : ThetaInputs p) (h : IsMarkedLift A (Φ z) ℓ T u) (hΦ : IsAnalyticAt Φ z) :
    AnalyticAt ℂ (T ∘ Φ) z := by
  obtain ⟨s, hs⟩ := (Φ z).exists_inChart
  obtain ⟨w, rfl⟩ := A.subset_range hs.1
  obtain ⟨h₁, -, h₃⟩ := h.self_of_nhds
  have hr := (hΦ.1.eventually (h.and (h.inChart hs))).mono fun _ h => h.1.1.ratio h.2
  have hθ := analyticAt_theta (p := p) h₁.mem
  refine SmoothPoints.analyticAt_of_implicit (h₃.comp hΦ.1) fun Δ hΔ => ?_
  have hd (y : SymplecticIndex A.genus → ℚ_[p]) : DifferentiableAt ℂ (fun t : ℂ => theta (T (Φ z) + t • Δ) y) 0 :=
    (hθ y).differentiableAt.lineDifferentiableAt
  refine H.immersion _ _ h₁.mem Δ
    (deriv (fun t : ℂ => theta (T (Φ z) + t • Δ) (Siegel.act u w)) 0 / theta (T (Φ z)) (Siegel.act u w))
    (.ext fun i j => ?_) ((act_surjective h₁.isUnit).forall.2 fun y => ?_)
  · have := hΔ (fun q => q.2 j i - q.2 i j)
      ((analyticAt_matrix.1 analyticAt_snd j i).sub (analyticAt_matrix.1 analyticAt_snd i j))
      ((hΦ.1.eventually h).mono fun _ h => sub_eq_zero.2 (h.1.mem.1.apply i j))
    exact sub_eq_zero.1 ((((hasDerivAt_mul_const (Δ j i)).const_add (T (Φ z) j i)).sub
      ((hasDerivAt_mul_const (Δ i j)).const_add (T (Φ z) i j))).unique this)
  have ha := h.analyticAt_value H hΦ hs (A.θ_mem _ hs.1 y) fun σ e => by
    rw [map_theta_div σ hs.1, e, ← (toPadic p).map_one, act_toPadic]
    simp
  have := hΔ (fun q => theta q.2 (Siegel.act u y) - ℓ (Φ q.1) (A.θ y / A.θ w) * theta q.2 (Siegel.act u w))
    (((hθ _).comp_of_eq analyticAt_snd rfl).sub
      ((ha.comp_of_eq analyticAt_fst rfl).mul ((hθ _).comp_of_eq analyticAt_snd rfl)))
    (hr.mono fun _ h => by simp [h.1, h.2])
  have e := ((hd _).hasDerivAt.sub ((hd _).hasDerivAt.const_mul (ℓ (Φ z) (A.θ y / A.θ w)))).unique this
  rw [hr.self_of_nhds.2] at e
  linear_combination e

theorem isHolomorphicAt (H : ThetaInputs p) (h : IsMarkedLift A x ℓ T u) : IsHolomorphicAt T x := by
  obtain ⟨_, _, _, _, -, hr⟩ := exists_isRetraction x
  exact hr.isHolomorphicAt fun z hz e => analyticAt H (e ▸ h) hz

theorem exists_retraction (h : IsMarkedLift A x ℓ T u) :
    ∃ r : Pt A.genus → ComplexPoint ι A.X A.t, ∀ᶠ y in 𝓝 x, r (T y) = y ∧ IsAnalyticAt r (T y) := by
  obtain ⟨m, w, v, r, hs, hr⟩ := exists_isRetraction x
  let G (τ : Pt A.genus) (i : Fin m) := theta τ (Siegel.act u (v i)) / theta τ (Siegel.act u w)
  refine ⟨r ∘ G, ?_⟩
  filter_upwards [h, h.inChart hs, hr.left_inv, hr.continuousAt.eventually hr.isAnalyticAt,
    eventually_all.2 fun i => (isOpen_mem_ring _).eventually_mem (hr.mem i)] with y h hs h₁ h₂ h₃
  have e : (fun i => y (A.θ (v i) / A.θ w)) = G (T y) :=
    funext fun i => (h.2.1 _ (h₃ i)).2.symm.trans ((h.1.ratio hs).2 _)
  rw [e] at h₁ h₂
  exact ⟨h₁, h₂.comp (.pi fun i => (analyticAt_theta h.1.mem _).div (analyticAt_theta h.1.mem _) (h.1.ratio hs).1)⟩

theorem isImmersionAt (H : ThetaInputs p) (h : IsMarkedLift A x ℓ T u) : IsImmersionAt T x := by
  obtain ⟨r, hr⟩ := h.exists_retraction
  refine ⟨r, ?_⟩
  filter_upwards [hr, h.eventually] with y ⟨e, hr⟩ h
  exact ⟨h.self_of_nhds.2.2, e, hr.1, IsHolomorphicAt.analyticAt_comp (by rw [e]; exact h.isHolomorphicAt H) hr⟩

end IsMarkedLift
end MainClauses.AnabelianReciprocity.Forms.Hecke.Periods
