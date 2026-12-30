import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.StandardBoundary
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open ArtinSoluble.Z.K (Af Pl cob prism)
variable {p g : ℕ} [Fact p.Prime] {E k J : Type} [Field E] [NumberField E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [Fintype J] [DecidableEq J] [Nonempty J] {P : Set (Pl E)} {χ : Eˣ →* k} {D : Kernel p E (half P) (half Pᶜ) k} {o : Fin g ≃ J} {κ : Kron p 1 P χ}

theorem IsPrim.eq_abs {a μ c} (h : IsPrim χ D o a) (hD : D.IsOf κ) (one : Kron.HasSymbol P μ fun s => κ.c Unit (s.map (·, 0)))
    (hc : (Kron.lin J P χ).IsCocycle g c) (sy : Kron.HasSymbol P μ c) :
    ∃ (u : k) (b : _), u ≠ 0 ∧ (absSite J P χ).IsCochain b ∧ (∀ s : List _, s.length + 1 ≠ g → b s = 0) ∧
      ∀ (s : List _) U, s.length = g → Kron.IsTest (absSite J P χ).dom U → ∀ m, ps m = a [] s (ind U) →
        Meas.mass m = u * prism (·, ⊥) (·, ⊤) (c · U) s + cob (b · U) s := by
  obtain ⟨b, hb, edge, M, l, eM, mM⟩ := PerfectRingPrimitives.exists_dbl hc o
  obtain ⟨u₁, n₁, e₁⟩ := PerfectRingPrimitives.cube_pi one finOneEquiv
  obtain ⟨u₂, n₂, e₂⟩ := PerfectRingPrimitives.cube_pi sy o
  obtain ⟨F, ε, hF, ε0, top⟩ := h.top
  have val {A B} (s : PerfectRingPrimitives.Small k A B) : D.μ (fun y => A.indicator 1 y.1 * B.indicator 1 y.2) = u₁ * μ (FayIdentity.sp P ⁻¹' A ×ˢ B) := by
    refine .trans (congrArg _ (funext fun y => ?_)) ((hD _ (Kron.IsTest.pi fun _ => s.test).univ).trans ?_)
    · rw [← Set.indicator_prod_one]
      exact Set.indicator_eq_indicator (by simp [show FayIdentity.sp P (y.1.1 + y.2.1) = y from (FayIdentity.sp P).apply_symm_apply y]) rfl
    have t : (E ∙ (Pi.single () 1 : Unit → E)) = ⊤ := top_unique fun v _ => Submodule.mem_span_singleton.2 ⟨v (), by ext; simp⟩
    simpa [Kron.cube, Kron.kuhn, show ∀ i, finOneEquiv i = () from fun _ => rfl, t] using e₁ _ fun _ => s.test
  obtain ⟨v, v0, e⟩ := PerfectRingPrimitives.top_eq hF l (div_ne_zero (pow_ne_zero (Fintype.card J) n₁) n₂) fun A B s m => by
    rw [mM _ ((Kron.IsTest.pi fun i => (s i).test).mono (Kron.Lin.pi_punct P)) m, e₂ _ fun i => (s i).test, Finset.prod_congr rfl fun i _ => val (s i)]
    simp [Finset.prod_mul_distrib, ← mul_assoc, n₂]
  obtain ⟨w, x, y, z⟩ := ((PerfectRingPrimitives.isDbl h).sub hb (ε * v)).exact D o fun U t m => by
    rw [PerfectRingPrimitives.cob₂_lin (a := fun t s U => a t s (ind U)), top _ (PerfectRingPrimitives.isSchwartz_ind_of_isTest t) (PerfectRingPrimitives.ind_zero t), e U t m, eM, mul_smul, sub_self]
  refine ⟨ε * v, w, mul_ne_zero ε0 v0, x, y, fun s U l t m e => ?_⟩
  obtain ⟨n, e', f⟩ := edge s U ((t.mono PerfectRingPrimitives.dom_subset_generalPositionLocus).mono PerfectRingPrimitives.Om_subset_punct)
  rw [← z s U l (t.mono PerfectRingPrimitives.dom_subset_generalPositionLocus) (m - (ε * v) • n) (by rw [map_sub, map_smul, e, e']), ← f]; simp

end ArtinAllFields.SphereSpectrum.PerfectRings
