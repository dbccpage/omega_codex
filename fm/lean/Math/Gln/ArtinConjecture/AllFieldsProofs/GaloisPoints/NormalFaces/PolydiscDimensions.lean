import Gln.ArtinConjecture.AllFields.GaloisPoints.JacobianCriterion
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R}

theorem isCNL_mvPowerSeries₃ (a : ℕ) : IsCNL (MvPowerSeries (Fin a) ℤ_[p]) := by
  have : IsCNL ℤ_[p] := {}
  exact {}

theorem isRegular_pow (a : ℕ) : IsRegularLocalRing (MvPowerSeries (Fin a) ℤ_[p]) := RegularLocalRings.mvPowerSeries _ _

theorem isCM_mvPowerSeries_padicInt (a : ℕ) : IsCM (MvPowerSeries (Fin a) ℤ_[p]) :=
  have := isRegular_pow (p := p) a
  RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _

theorem dim_pow (a : ℕ) : ringKrullDim (MvPowerSeries (Fin a) ℤ_[p]) = (a + 1 : ℕ) := by
  rw [ringKrullDim_mvPowerSeries, IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _),
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_comm]

theorem isCNL_of_isCut {d : ℕ} (h : IsCut p I d) [Nontrivial R] : IsCNL R := by
  obtain ⟨a, π, s, hπ, -, -⟩ := h
  have := isCNL_mvPowerSeries₃ (p := p) a
  exact isCNL_of_surjective_of_nontrivial π hπ

theorem resFin_of_cut {d : ℕ} (h : IsCut p I d) [Nontrivial R] : ResFin p R := by
  obtain ⟨a, π, s, hπ, -, -⟩ := h
  have := isCNL_mvPowerSeries₃ (p := p) a
  have : IsLocalRing R := IsLocalRing.of_surjective' π hπ
  have hl : IsLocalHom π := IsLocalHom.of_surjective π hπ
  refine ⟨?_, ?_⟩
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    let g : MvPowerSeries (Fin a) ℤ_[p] →+* R ⧸ maximalIdeal R := (Ideal.Quotient.mk _).comp π
    have key : ∀ x, MvPowerSeries.constantCoeff x ∈ maximalIdeal ℤ_[p] → g x = 0 := fun x hx => by
      refine Ideal.Quotient.eq_zero_iff_mem.2 fun u => hx ?_
      exact MvPowerSeries.isUnit_iff_constantCoeff.1 (isUnit_of_map_unit π x u)
    have hs : Function.Surjective (g.comp MvPowerSeries.C) := fun y => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, rfl⟩ := hπ r
      refine ⟨MvPowerSeries.constantCoeff x, sub_eq_zero.1 ?_⟩
      rw [RingHom.comp_apply, show Ideal.Quotient.mk (maximalIdeal R) (π x) = g x from rfl, ← map_sub]
      exact key _ (by simp)
    have : Finite (ResidueField ℤ_[p]) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
    refine Finite.of_surjective (α := ResidueField ℤ_[p])
      (Ideal.Quotient.lift (maximalIdeal ℤ_[p]) (g.comp MvPowerSeries.C) fun x hx => key _ (by simpa using hx))
      (Ideal.Quotient.lift_surjective_of_surjective _ _ hs)
  · have hm : (p : MvPowerSeries (Fin a) ℤ_[p]) ∈ nonunits _ := fun u =>
      PadicInt.p_nonunit (p := p) (by simpa using u.map (MvPowerSeries.constantCoeff (σ := Fin a) (R := ℤ_[p])))
    intro u
    exact hm (isUnit_of_map_unit π _ (by rwa [map_natCast]))

theorem height_comap {a : ℕ} (π : MvPowerSeries (Fin a) ℤ_[p] →+* R) (hπ : Function.Surjective π) (z : Point R) :
    (z.ker.comap π).height + (z.dim : ℕ) = (a + 1 : ℕ) := by
  have := isCNL_mvPowerSeries₃ (p := p) a
  have := isCM_mvPowerSeries_padicInt (p := p) a
  have h := IsCM.height_add_dim (I := (z.comap π).ker) (Ideal.IsPrime.ne_top')
  rw [Point.coe_dim, Point.dim_comap hπ, dim_pow, Point.ker_comap] at h
  exact WithBot.coe_injective h

theorem le_dim {d : ℕ} (h : IsCut p I d) (s : Finset R) {z : Point R} (hz : z.ker ∈ (I ⊔ .span s).minimalPrimes) :
    d + 1 ≤ z.dim + s.card := by
  classical
  obtain ⟨a, π, s₀, hπ, hI, hc⟩ := h
  have := isCNL_mvPowerSeries₃ (p := p) a
  choose σ hσ using hπ
  have hπ : Function.Surjective π := fun r => ⟨σ r, hσ r⟩
  have e : (I ⊔ Ideal.span (s : Set R)).comap π = Ideal.span ((s₀ ∪ s.image σ : Finset _) : Set _) := by
    have h1 : I ⊔ Ideal.span (s : Set R) = (I.comap π ⊔ Ideal.span (σ '' s)).map π := by
      rw [Ideal.map_sup, Ideal.map_comap_of_surjective π hπ, Ideal.map_span, Set.image_image]
      simp [hσ]
    rw [h1, Ideal.comap_map_of_surjective π hπ, sup_eq_left.2 (le_sup_of_le_left (Ideal.comap_mono bot_le)), hI,
      Finset.coe_union, Finset.coe_image, Ideal.span_union]
  have hm : z.ker.comap π ∈ (Ideal.span ((s₀ ∪ s.image σ : Finset _) : Set _)).minimalPrimes := by
    rw [← e, Ideal.comap_minimalPrimes_eq_of_surjective hπ]
    exact ⟨_, hz, rfl⟩
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  have h2 := height_comap π hπ z
  have h3 : (s₀ ∪ s.image σ).card ≤ s₀.card + s.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have h4 : ((a + 1 : ℕ) : ℕ∞) ≤ ((s₀.card + s.card + z.dim : ℕ) : ℕ∞) := by
    rw [← h2, Nat.cast_add _ z.dim]; gcongr; exact h1.trans (by exact_mod_cast h3)
  have := Nat.cast_le.1 h4
  omega

end ArtinAllFieldsProofs.YNice
