import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem pw_comp_of_continuous {p : ℕ} [Fact p.Prime] {Ω Γ Γ' H : Type} [Field Ω] [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] [AddCommGroup H] [Module ℂ_[p] H] {ϖ : Γ → Ω → Ω} {η : Γ →* End ℂ_[p] H}
    (f : Γ' →* Γ) (c : Continuous f) : PowerIsIdempotentImage ϖ η → PowerIsIdempotentImage (fun e => ϖ (f e)) (η.comp f) := by
  rintro ⟨Ω', _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, h1, h2, h3⟩, i⟩
  exact ⟨Ω', _, _, ‹_›, r, C, ε, d, T, ⟨σ.comp f, fun e => a (f e), fun e => ρ (f e), fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage c,
    fun e e' => by simpa only [map_mul, MonoidHom.comp_apply] using ((h1 i).2 z m).2 (f e) (f e')⟩⟩, fun e => h2 (f e), h3⟩, i⟩
theorem auxiliary_lemma_of (mq : QuotientCurves) : LL := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _
  constructor
  · intro ln O N Δ _ H ϖ η hN hΔ hH hϖ hη ne
    have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
    have cl : IsClosed (Set.range fun x : O => X.j x) := (isCompact_range (X.j.continuous.comp continuous_subtype_val)).isClosed
    have cN : IsClosed (N : Set E) := by
      rw [show (N : Set E) = ⋂ x : O, (fun e => e * X.j x * e⁻¹) ⁻¹' Set.range fun x : O => X.j x from Set.ext fun e => by rw [Set.mem_iInter]; exact hN e]
      exact isClosed_iInter fun x => cl.preimage (by fun_prop)
    have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
    have : Pf N := {}
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have := IsAlgClosure.isAlgClosed K (K := Ω)
    have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
    refine mq p Ω N H Δ ϖ η ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p).toRingHom⟩ ?_ ((hϖ 1).trans (by rw [OneMemClass.coe_one, map_one]; rfl)) ?_
    · rw [show (Δ : Set N) = Subtype.val ⁻¹' Set.range fun x : O => X.j x from Set.ext hΔ]
      exact cl.preimage continuous_subtype_val
    · rw [funext hϖ]
      exact ln O N H _ hN hH hη ne
  · intro lm O N H η hN hH hη ne
    let Δ : Subgroup N := (O.toSubgroup.map X.j.toMonoidHom).subgroupOf N
    have hΔ : ∀ e, e ∈ Δ ↔ ∃ x : O, X.j.toMonoidHom x = e.1 := fun e => ⟨fun ⟨x, m, q⟩ => ⟨⟨x, m⟩, q⟩, fun ⟨x, q⟩ => ⟨x, x.2, q⟩⟩
    have : Δ.Normal := ⟨fun d m e => by
      obtain ⟨x, q⟩ := (hΔ d).1 m
      obtain ⟨y, w⟩ := (hN e).1 e.2 x
      exact (hΔ _).2 ⟨y, by rw [w, q]; rfl⟩⟩
    have k1 : Δ ≤ η.ker := fun e m => by
      obtain ⟨x, q⟩ := (hΔ e).1 m
      refine MonoidHom.mem_ker.2 (LinearMap.ext fun l => Subtype.ext (funext fun y => ?_))
      have a := (hH.le l.2).2.1
      have b := a x (x⁻¹ * y * x)
      rw [show x * (x⁻¹ * y * x) = y * x by group, a, add_comm] at b
      refine (hη e l (x⁻¹ * y * x) y ?_).trans (add_left_cancel b).symm
      rw [← q, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg _ (show y.1 = x.1 * (x.1⁻¹ * y.1 * x.1) * x.1⁻¹ by group)
    have k2 : Δ ≤ (X.π.toMonoidHom.comp N.subtype).ker := fun e m => by
      obtain ⟨x, q⟩ := (hΔ e).1 m
      exact MonoidHom.mem_ker.2 ((X.ex _).2 ⟨x, q⟩)
    exact pw_comp_of_continuous (ϖ := fun q => QuotientGroup.lift Δ _ k2 q) (η := QuotientGroup.lift Δ η k1) (QuotientGroup.mk' Δ) QuotientGroup.continuous_mk
      (lm O N Δ H _ _ hN hΔ hH (fun _ => rfl) hη ne)
end ProPGrothendieck.MotivicMarkedExtensions
