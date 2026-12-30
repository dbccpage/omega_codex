import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Periods

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ}

structure IsAnalytification (A : Transfer.PeriodMap p F) (P : PeriodMap (ComplexPoint ι A.X A.t) A.genus) :
    Prop where
  holomorphicAt : ∀ x : ComplexPoint ι A.X A.t, ∀ f ∈ x.ring, P.HolomorphicAt (fun y => y f) x
  exists_analyticAt : ∀ x f, P.HolomorphicAt f x → ∃ (m : ℕ) (a : Fin m → F) (G : (Fin m → ℂ) → ℂ),
    (∀ i, a i ∈ x.ring) ∧ AnalyticAt ℂ G (fun i => x (a i)) ∧ ∀ᶠ y in 𝓝 x, f y = G fun i => y (a i)
  hasPeriod : ∀ (x' : ComplexPoint ι ⊤ A.t) x s, x'.LiesOver x → x'.InChart s → ∀ τ ∈ P.periods x,
    ∃ u, Siegel.HasPeriod (ι ∘ A.ψ) (fun y => x' (A.θ y / s)) τ u

namespace Periods
open Markings ComplexPoint

variable (p) in
theorem exists_normalisation (g : ℕ) : ∃ N : Set (Mat g (ZMod (p ^ 2))),
    (∀ u, ∃ γ ∈ thetaGroup g, reduce 2 (toPadic p γ) * u ∈ N) ∧
    ∀ u ∈ N, ∀ γ ∈ thetaGroup g, reduce 2 (toPadic p γ) * u ∈ N → reduce 2 (toPadic p γ) * u = u := by
  let a : MulAction (thetaGroup g) (Mat g (ZMod (p ^ 2))) :=
    .compHom _ (((reduce 2).toMonoidHom.comp (toPadic p)).comp (thetaGroup g).subtype)
  let S := @MulAction.orbitRel _ _ _ a
  refine ⟨{u | (Quotient.mk S u).out = u}, fun u => ?_, fun u hu γ hγ h => ?_⟩
  · obtain ⟨γ, e : reduce 2 (toPadic p γ.1) * u = _⟩ := Quotient.mk_out (s := S) u
    exact ⟨γ, γ.2, by rw [e]; exact congrArg Quotient.out (Quotient.out_eq _)⟩
  · exact h.symm.trans ((congrArg Quotient.out (Quotient.sound (s := S) ⟨⟨γ, hγ⟩, rfl⟩)).trans hu)

theorem exists_periodMap (H : ThetaInputs p) (ι : Qbar →+* ℂ) (A : Transfer.PeriodMap p F) :
    ∃ (P : PeriodMap (ComplexPoint ι A.X A.t) A.genus) (N : Set (Mat A.genus ℤ_[p])),
      ∀ x τ, τ ∈ P.periods x ↔ ∃ u ∈ N, ∃ x', IsPeriod A x' τ u ∧ LiesOver x' x := by
  have := A.isGalois
  obtain ⟨N, hN, hN'⟩ := exists_normalisation p A.genus
  have hact {x' : ComplexPoint ι ⊤ A.t} {τ u γ} (h : IsPeriod A x' τ u) (hγ : γ ∈ thetaGroup A.genus) :
      IsPeriod A x' (act γ.1 τ) (toPadic p γ * u) := fun s hs => hasPeriod_act H (h s hs) hγ
  have hex (x : ComplexPoint ι A.X A.t) : ∃ τ u x', reduce 2 u ∈ N ∧ IsPeriod A x' τ u ∧ LiesOver x' x := by
    obtain ⟨x', hx⟩ := x.exists_liesOver A.isLinearSystem le_top
    obtain ⟨τ, u, h⟩ := exists_isPeriod x'
    obtain ⟨γ, hγ, hu⟩ := hN (reduce 2 u)
    exact ⟨_, _, x', by rwa [map_mul], hact h hγ, hx⟩
  refine ⟨{
    Γ := thetaGroup A.genus ⊓ ((reduce 2).toMonoidHom.comp (toPadic p)).ker
    periods := fun x => {τ | ∃ u, reduce 2 u ∈ N ∧ ∃ x', IsPeriod A x' τ u ∧ LiesOver x' x}
    free := fun x γ hγ τ ⟨_, _, _, h, _⟩ e => eq_one_of_act_eq h.mem e hγ.2
    orbit := fun x => ?_
    immersion := fun x => ?_ }, reduce 2 ⁻¹' N, fun _ _ => .rfl⟩
  all_goals obtain ⟨τ, u, x', hu, h, hx⟩ := hex x
  · refine ⟨τ, h.mem, Set.ext fun τ' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', hu', y', h', hy⟩
      obtain ⟨s, hs⟩ := y'.exists_inChart
      obtain ⟨σ, rfl⟩ := hx.exists_conj A.isLinearSystem hy
      obtain ⟨γ, hγ, e, rfl⟩ := exists_act_of_hasPeriod H (thetaNull_ne_zero hs) (h.conj σ s hs) (h' s hs)
      rw [map_mul, map_mul, reduce_rho, mul_one] at hu'
      exact ⟨γ, ⟨hγ, (h.isUnit.map (reduce 2)).mul_eq_right.1 (hN' _ hu γ hγ hu')⟩, τ, rfl, e⟩
    · rintro ⟨γ, ⟨hγ, e : reduce 2 (toPadic p γ) = 1⟩, _, rfl, rfl⟩
      exact ⟨_, by rwa [map_mul, e, one_mul], x', hact h hγ, hx⟩
  · obtain ⟨ℓ, T, h, -⟩ := h.exists_isMarkedLift H hx
    exact ⟨T, h.mono fun y h => ⟨u, hu, _, h.1, h.2.1⟩, h.isImmersionAt H⟩

end Periods

open Periods in
theorem exists_isAnalytification (h : ThetaInputs p) (ι : Qbar →+* ℂ) (A : Transfer.PeriodMap p F) :
    ∃ P, IsAnalytification (ι := ι) A P := by
  have := A.isGalois
  obtain ⟨P, N, hP⟩ := exists_periodMap h ι A
  have hex (x : ComplexPoint ι A.X A.t) : ∃ ℓ T u, IsMarkedLift A x ℓ T u ∧ P.IsBranch x T := by
    obtain ⟨τ, hτ, -⟩ := P.immersion x
    obtain ⟨u, hu, x', h', hx⟩ := (hP _ _).1 hτ.self_of_nhds
    obtain ⟨ℓ, T, hT, -⟩ := h'.exists_isMarkedLift h hx
    exact ⟨ℓ, T, u, hT, hT.mono fun y h => (hP _ _).2 ⟨u, hu, _, h.1, h.2.1⟩, hT.isImmersionAt h⟩
  refine ⟨P, fun x f hf => ?_, fun x f hf => ?_, fun x' x s hx hs τ hτ => ?_⟩
  · obtain ⟨ℓ, T, u, hT, hb⟩ := hex x
    obtain ⟨r, hr⟩ := hT.exists_retraction
    exact ⟨T, _, hb, hr.self_of_nhds.2.2 f (by rwa [hr.self_of_nhds.1]), hr.mono fun y e => by simp [e.1]⟩
  · obtain ⟨ℓ, T, u, hT, hb⟩ := hex x
    obtain ⟨Φ, hΦ, e⟩ := hf.exists_eq hb
    obtain ⟨m, a, G, ha, hG, e'⟩ := hT.isHolomorphicAt h
    exact ⟨m, a, _, ha, hΦ.comp_of_eq hG e'.self_of_nhds.symm, e.trans (EventuallyEq.fun_comp e' Φ)⟩
  · obtain ⟨u, -, y', h', hy⟩ := (hP _ _).1 hτ
    obtain ⟨σ, rfl⟩ := hy.exists_conj A.isLinearSystem hx
    exact ⟨_, h'.conj σ s hs⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
