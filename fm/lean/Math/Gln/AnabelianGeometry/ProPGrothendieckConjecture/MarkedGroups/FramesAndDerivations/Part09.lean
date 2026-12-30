import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem eventually_nhds_one_section_mem {E G H : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group G] [TopologicalSpace G] [T2Space G] [Group H] [TopologicalSpace H] {pr : E →* G} {s : H →* G}
    (c : Continuous pr) (d : Continuous s) {K : Subgroup E} (k : IsClosed (K : Set E)) (A : Subgroup G) (h : ∀ᶠ e in 𝓝 (1 : E), e ∈ K → pr e ∈ A) (l : ∀ t, ∃ e, pr e = s t ∧ e ∈ K) : ∀ᶠ t in 𝓝 (1 : H), s t ∈ A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 k.isCompact
  have o : IsOpen (A.comap (pr.comp K.subtype) : Set K) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
    filter_upwards [continuous_subtype_val.tendsto' (1 : K) 1 rfl h] with e a using a e.2)
  have := (o.isClosed_compl.isCompact.image (c.comp continuous_subtype_val)).isClosed.isOpen_compl.mem_nhds (x := 1) fun ⟨e, a, b⟩ => a (show pr e ∈ A from (show pr e = 1 from b) ▸ A.one_mem)
  filter_upwards [d.tendsto' 1 1 (map_one _) this] with t a
  obtain ⟨e, b, m⟩ := l t
  exact by_contra fun n => a ⟨⟨e, m⟩, fun o => n (b ▸ o), b⟩
theorem cappedWeightsCriterion_holds : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CappedWeightsCriterion := by
  intro p _ X Γ E _ _ _ _ _ _ _ _ _ r B In pr π rb D N H s Θ P hs W c T O F op st kc ho z
  obtain ⟨d, ρ, φ, tf, hm⟩ := unipotent_ha_holds.1 p X O st
  have hc := (unipotent_ha_holds.2 p X _ ρ φ O tf hm).2.2.1
  let L : (Fin d → ℂ_[p]) →ₗ[ℂ_[p]] X.F := ⟨⟨cb φ, fun a b => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩, fun a b => funext fun q => by simp [cb, Finset.mul_sum]⟩
  have e : ∀ v, T (L v) = L (Θ _ ρ *ᵥ v) := op _ ρ φ tf
  suffices ∃ v, F = L v ∧ L (Θ _ ρ *ᵥ Θ _ ρ *ᵥ v) = -L (Θ _ ρ *ᵥ v) by
    obtain ⟨v, rfl, a⟩ := this
    rw [e, e, a]
  have := W c ⟨O, st.1⟩ F kc ho z
  clear ho z
  induction this using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨v, rfl, a⟩ := a; obtain ⟨w, rfl, b⟩ := b; exact ⟨v + w, (map_add ..).symm, by rw [mulVec_add, mulVec_add, map_add, map_add, a, b, neg_add]⟩
  | smul x _ _ a => obtain ⟨v, rfl, a⟩ := a; exact ⟨x • v, (map_smul ..).symm, by rw [mulVec_smul, mulVec_smul, map_smul, map_smul, a, smul_neg]⟩
  | mem ψ a =>
    obtain ⟨a, m, l, b⟩ := a
    have fx : ∀ (σ : padicAbsGaloisGroup p) x, σ • zC p x = zC p x := fun σ x => padicAbsGalois_smul_algebraMap σ (x : ℚ_[p])
    have fm : ∀ (σ : padicAbsGaloisGroup p) x (y : ℂ_[p]), σ • (zC p x ^ m * y) = zC p x ^ m * σ • y := fun σ x y => by
      rw [← map_pow]
      exact (smul_mul' σ _ y).trans (congrArg (· * σ • y) (fx σ _))
    have o1 : ∀ y : ℂ_[p], (1 : padicAbsGaloisGroup p) • y = y := fun y => one_smul _ y
    have ms : ∀ (σ τ : padicAbsGaloisGroup p) (y : ℂ_[p]), (σ * τ) • y = σ • τ • y := fun σ τ y => mul_smul σ τ y
    let A : Subgroup X.E :=
      { carrier := {g | ∀ y, ψ (X.κ g y) = zC p (padicCyclotomicChar (rb g) : ℤ_[p]ˣ) ^ m * rb g • ψ y}
        one_mem' := fun y => by simp [o1]
        mul_mem' := fun {g h} u v y => by
          rw [map_mul, MulAut.mul_apply, u, v, fm, map_mul, map_mul, Units.val_mul, map_mul, mul_pow, ms, mul_assoc]
        inv_mem' := fun {g} u y => by
          have := u (X.κ g⁻¹ y)
          rw [map_inv, MulAut.apply_inv_self] at this
          rw [map_inv, this, fm, map_inv, ← ms, inv_mul_cancel, o1, map_inv, ← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul] }
    have := (unipotent_sf_holds p X H s Θ P T O 2 op st.1).1 ψ (-m) (unipotent_two_of_extendedHom _ _ a) ((eventually_nhds_one_section_mem D.2.1 P.2.1 (K := B.comap π) (D.1.cl.preimage D.2.2.1) A
      (b.mono fun e u v y => by rw [D.2.2.2.2.2.2.1]; exact u v y) fun t => (hs t).2).mono fun t u => funext fun q => by
        have := u (X.κ (s t)⁻¹ q)
        rw [map_inv, MulAut.apply_inv_self, (hs t).1, ← map_inv] at this
        rw [Pi.smul_apply, this, _root_.zpow_neg, zpow_natCast, smul_eq_mul]
        exact (inv_mul_cancel_left₀ (pow_ne_zero _ ((Units.isUnit _).map _).ne_zero) _).symm)
    obtain ⟨v, rfl⟩ : ∃ v, ψ = L v := (hc ψ).2 a
    refine ⟨v, rfl, ?_⟩
    rw [← e, ← e, this, ← map_smul, e, mulVec_smul, map_smul, map_smul, ← e, this]
    interval_cases m <;> simp
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
