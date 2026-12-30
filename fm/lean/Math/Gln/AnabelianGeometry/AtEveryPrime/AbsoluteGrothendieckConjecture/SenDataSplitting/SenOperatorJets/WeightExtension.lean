import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.WeightExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_of_weight_modulo_weight_vectors_atEveryPrime (hp : 2 ≤ p) {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (Z : Submodule ℂ_[p] V)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (ρ : padicInertiaSubgroup p → V →+ V)
    (hρs : ∀ σ ∈ H, ∀ (a : ℂ_[p]) (x : V), ρ σ (a • x) = (σ • a) • ρ σ x)
    (hρZ : ∀ σ ∈ H, ∀ x ∈ Z, ρ σ x ∈ Z) (Θ : V →ₗ[ℂ_[p]] V) (hΘZ : ∀ x ∈ Z, Θ x ∈ Z)
    {N : ℕ} (e : Fin N → V) (wt : Fin N → ℕ)
    (he : ∀ σ ∈ H, ∀ l, ρ σ (e l) - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt l) • e l ∈ Z)
    (hΘ : ∀ l, Θ (e l) - (wt l : ℂ_[p]) • e l ∈ Z)
    (hspan : ∀ x : V, ∃ a : Fin N → ℂ_[p], x - ∑ l, a l • e l ∈ Z) (w : ℤ) (x : V)
    (hx : ∀ σ ∈ H, Θ (ρ σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) -
      (w : ℂ_[p]) • (ρ σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) ∈ Z) :
    Θ x - (w : ℂ_[p]) • x ∈ Z := by
  classical
  have hZ : ∀ y y' : V, y - y' ∈ Z ↔ Z.mkQ y = Z.mkQ y' := fun y y' => (Submodule.Quotient.eq Z).symm
  obtain ⟨κ, a, ha, hsp, hli⟩ : ∃ (κ : Type) (a : κ → Fin N), Function.Injective a ∧
      Submodule.span ℂ_[p] (Set.range ((fun l => Z.mkQ (e l)) ∘ a)) =
        Submodule.span ℂ_[p] (Set.range fun l => Z.mkQ (e l)) ∧
      LinearIndependent ℂ_[p] ((fun l => Z.mkQ (e l)) ∘ a) :=
    exists_linearIndependent' ℂ_[p] _
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨cv, hcv⟩ : ∃ cv : κ → ℂ_[p], ∑ t, cv t • Z.mkQ (e (a t)) = Z.mkQ x := by
    refine (Submodule.mem_span_range_iff_exists_fun ℂ_[p] (v := (fun l => Z.mkQ (e l)) ∘ a)).1 ?_
    obtain ⟨b, hb⟩ := hspan x
    rw [hsp, (hZ _ _).1 hb, map_sum]
    exact Submodule.sum_mem _ fun l _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hD : ∀ (y : V) (b : κ → ℂ_[p]), ∑ t, b t • Z.mkQ (e (a t)) = Z.mkQ y →
      Z.mkQ (Θ y - (w : ℂ_[p]) • y) = ∑ t, (b t * ((wt (a t) : ℂ_[p]) - w)) • Z.mkQ (e (a t)) := by
    intro y b hb
    have h1 : y - ∑ t, b t • e (a t) ∈ Z := by
      rw [hZ, ← hb, map_sum]; simp only [map_smul]
    have h2 := hΘZ _ h1
    rw [map_sub, hZ, map_sum, map_sum] at h2
    rw [map_sub, h2, map_smul, ← hb, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, (hZ _ _).1 (hΘ (a t)), map_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hkill : ∀ t, (wt (a t) : ℤ) ≠ w → cv t = 0 := by
    intro t ht
    refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hp H ((wt (a t) : ℤ) - w) (cv t) hH (sub_ne_zero.mpr ht) ?_
    intro σ hσ
    have hχ : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
      have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_ne (p := p) σ 1
      rwa [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_one] at this
    have h1 : x - ∑ t, cv t • e (a t) ∈ Z := by
      rw [hZ, ← hcv, map_sum]; simp only [map_smul]
    have h2 := hρZ σ hσ _ h1
    rw [map_sub, hZ, map_sum, map_sum] at h2
    have h3 : ∑ t, ((σ • cv t) * (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt (a t) -
        (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w * cv t) • Z.mkQ (e (a t)) =
        Z.mkQ (ρ σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) := by
      rw [map_sub, h2, map_smul, ← hcv, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hρs σ hσ, map_smul, (hZ _ _).1 (he σ hσ (a t)), map_smul, smul_smul, smul_smul, ← sub_smul]
    have h4 := hD _ _ h3
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).2 (hx σ hσ)] at h4
    have h5 := (Fintype.linearIndependent_iff.mp hli) _ h4.symm t
    have h6 : (wt (a t) : ℂ_[p]) - w ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast ht
    have h7 := sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right h6)
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_sub₀ hχ, zpow_natCast]
    field_simp
    rw [mul_comm, h7]
  rw [← Submodule.Quotient.mk_eq_zero Z, ← Submodule.mkQ_apply, hD x cv hcv]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : (wt (a t) : ℤ) = w
  · rw [← ht, Int.cast_natCast, sub_self, mul_zero, zero_smul]
  · rw [hkill t ht, zero_mul, zero_smul]

end

end AbsoluteGrothendieck.W71.Sn
