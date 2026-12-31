import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


theorem exists_theta (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O) (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1)
    (ι : O →+* ℂ_[p]) (hι : IsPoint ι) :
    ∃ θ : Chars G ℂ_[p], (∀ g, (θ g : ℂ_[p]) = ι (η g)) ∧ IsLocallyConstant θ ∧ ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1 := by
  obtain ⟨n, hn, hpow⟩ := hfin
  obtain ⟨M, ρ, hρ0, hρ1, hM⟩ := hι
  let f : G →* ℂ_[p]ˣ := (Units.map ι.toMonoidHom).comp η
  have hf : ∀ g, (f g : ℂ_[p]) = ι (η g) := fun g => rfl
  have hsmall : ∀ a ∈ maximalIdeal O, ‖ι a‖ ≤ ρ := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ρ ∨ ρ = 0 := hρ0.lt_or_eq.imp id Eq.symm
    have h1 : ∀ k : ℕ, ‖ι a‖ ^ k ≤ M * ρ ^ k := fun k => by
      rw [← norm_pow, ← map_pow]; exact hM k _ (Ideal.pow_mem_pow ha k)
    have hq : 1 < ‖ι a‖ / ρ ∨ ρ = 0 := hpos.imp (fun h => (one_lt_div h).2 hlt) id
    rcases hq with hq | hq
    · obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop M).exists
      have hρk : 0 < ρ ^ k := pow_pos (hpos.resolve_right (by intro h; rw [h, div_zero] at hq; linarith)) k
      rw [div_pow, lt_div_iff₀ hρk] at hk
      linarith [h1 k]
    · subst hq
      have := h1 1
      rw [pow_one, pow_one, mul_zero] at this
      linarith
  let R : Finset ℂ_[p] := (Polynomial.nthRoots n (1 : ℂ_[p])).toFinset.filter (· ≠ 1)
  have hev : ∀ᶠ e : ℕ in Filter.atTop, ∀ z ∈ R, M * ρ ^ e < ‖z - 1‖ := by
    refine (Filter.eventually_all_finset R).2 fun z hz => ?_
    have hz1 : z ≠ 1 := (Finset.mem_filter.1 hz).2
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M
    rw [mul_zero] at t
    exact t.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hz1)))
  obtain ⟨e, he⟩ := hev.exists
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (J := maximalIdeal O) (PComplete.mem_maximalIdeal p O) hη e
  have hone : ∀ g ∈ U, f g = 1 := by
    intro g hg
    by_contra hne
    have hroot : (f g : ℂ_[p]) ∈ R := by
      refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hn).2 ?_), fun h => hne (Units.ext h)⟩
      have h3 : f g ^ n = 1 := by simp only [f, MonoidHom.comp_apply, ← map_pow, hpow g, map_one]
      rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
    have h1 := he _ hroot
    have h2 : ‖(f g : ℂ_[p]) - 1‖ ≤ M * ρ ^ e := by
      rw [hf, ← map_one ι, ← map_sub]; exact hM e _ (hU g hg)
    linarith
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc := (continuous_mul_left x⁻¹).tendsto x
    rw [inv_mul_cancel] at hc
    filter_upwards [hc.eventually (U.isOpen.mem_nhds U.one_mem)] with y hy
    have := hone _ hy
    calc f y = f x * f (x⁻¹ * y) := by rw [← map_mul, mul_inv_cancel_left]
      _ = f x := by rw [this, mul_one]
  refine ⟨⟨f, hlc.continuous⟩, fun g => rfl, hlc, fun g => ?_⟩
  show ‖(f g : ℂ_[p]) - 1‖ < 1
  rw [hf, ← map_one ι, ← map_sub]
  exact (hsmall _ (hη g)).trans_lt hρ1

end ArtinAllFieldsProofs.CentralActionTwist
