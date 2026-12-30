import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing PowerSeries MC.Annihilation
variable {p : ℕ} [Fact p.Prime] (O : Type) {Λ : Type} [CommRing O] [IsScal p O] [CommRing Λ] [Algebra O Λ] {E : ImagQuad p} (F : Fld E)

theorem dvd_epow (g : F.G) (k : ℕ) (j : ℤ) : (p : Λ) ^ (k + 1) ∣ epow O g (p ^ k * j) - 1 := by
  have := map_dvd ((algebraMap O Λ).comp (padicIntHom p O)) (dvd_sub_pow_of_dvd_sub (show (p : ℤ_[p]) ∣ F.ε (g ^ j) - 1 from F.mu _ (g ^ j).2) k)
  rw [epow, ← Nat.cast_pow (α := ℤ), zpow_mul', zpow_natCast]
  simpa using this

theorem exists_char [IsCNL Λ] (hp : (p : Λ) ∈ maximalIdeal Λ) : ∃ (χ : F.G →* Λ⟦X⟧) (γ : F.G), (∀ i, IsCont Λ fun g => coeff i (χ g)) ∧ (∀ g, constantCoeff (χ g) = 1) ∧
    (∀ v, ∀ g ∈ Tors v, χ g = 1) ∧ ∀ (h : Λ⟦X⟧ →ₐ[Λ] Λ) (j), h X = epow O γ j - 1 → ∀ g, h (χ g) = epow O g j := by
  have : PComplete p Λ := .of_mem _ hp
  obtain ⟨c, hc, o, -, z, -⟩ := F.exists_cyc
  obtain ⟨mul, cc, -⟩ := (wildLev F).mem_homs_padic.1 (hc _)
  obtain ⟨γ, hγ⟩ := o 1
  let ψ : F.G →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (c g)) mul
  have pow (g) (m : ℕ) : c (g ^ m) = m • c g := map_pow ψ g m
  obtain ⟨χ, hχ⟩ : ∃ χ : F.G →* Λ⟦X⟧, ∀ g, χ g = MC.onePow Λ (.ofAdd (c g)) := ⟨(Units.coeHom _).comp ((MC.onePow Λ).comp ψ), fun _ => rfl⟩
  refine ⟨χ, γ, ?_⟩
  simp only [hχ]
  refine ⟨fun i => (isCont_coeff i).comp cc, fun _ => const_onePow _, fun v g h => ?_, fun h j e g => ?_⟩
  · obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
    replace e := congrArg (Cl.map (show v.D ≤ F.G from inf_le_right) (Set.subset_univ (wildLev F).set)) e
    rw [map_pow, Cl.map_cl _ _ (show g.1 ∈ v.D from ⟨h.1, g.2⟩), cl_coe, ← map_pow, map_one] at e
    simp [show c g = 0 by simpa [pow, m0.ne'] using (hc (wildLev F)).2 _ ((QuotientGroup.eq_one_iff _).1 e)]
  have mx : h X ∈ maximalIdeal Λ := Ideal.mem_of_dvd _ (by simpa [e] using dvd_epow (Λ := Λ) O F γ 0 j) hp
  have : IsLocalHom h.toRingHom := ⟨fun G (u : IsUnit (h G)) => isUnit_iff_constantCoeff.2 (by
    rw [G.eq_X_mul_shift_add_const, map_add, map_mul, show h (C (constantCoeff G)) = _ from h.commutes _] at u
    exact (isUnit_or_isUnit_of_isUnit_add u).resolve_left (Ideal.mul_mem_right _ _ mx))⟩
  have cl : IsClosed {g | h (MC.onePow Λ (.ofAdd (c g))) = epow O g j} := ((isCont_onePow.comp cc).localHom h.toRingHom).isClosed_eq
    (.padic hp ((algebraMap O Λ).comp (padicIntHom p O)) (Units.continuous_val.comp (((eps p).continuous.comp continuous_subtype_val).zpow j)))
  obtain ⟨a, ha, k⟩ := (cl.isCompact.image cc).isClosed.closure_subset_iff.2 (Set.range_subset_iff.2 fun m : ℕ => ⟨γ ^ m, by
    rw [Set.mem_setOf, pow, hγ, nsmul_one, onePow_nat, map_pow, map_add, map_one, e, add_sub_cancel, epow, epow, map_pow, ← zpow_natCast (F.ε γ), zpow_comm]; simp,
    by simp [pow, hγ]⟩) (PadicInt.denseRange_natCast (c g))
  obtain ⟨b, rfl⟩ := mul_left_surjective g a
  rw [← k, ha, epow, map_mul, (z b).1 (by simpa [mul] using k), mul_one, epow]
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
