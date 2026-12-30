import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Valuations
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {κ : Type} [Fintype κ] {E₀ : Fld}

namespace GoodPlaces₂
lemma div_fin {M : ℕ} (hM : 0 < M) : {w : Pl k | (M : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(M : 𝓞 k)} ≠ ⊥ := by simp [hM.ne']
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  exact Ideal.dvd_span_singleton.2 hw

lemma lat_of_nsmul (e : Module.Basis κ k B) {u : Pl k} {M : ℕ} (hu : (M : 𝓞 k) ∉ u.asIdeal) {x : LocalAlgebraAt B u}
    (h : M • x ∈ localBasisLattice e u) : x ∈ localBasisLattice e u := by
  intro i
  have h1 : Valued.v ((M : Ew k u)) = 1 := by
    have := v_int u (M : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    rw [this]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
      (not_lt.1 fun h' => hu ((HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).1 h'))
  have := h i
  rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, map_mul, h1, one_mul] at this
  exact this

lemma cpt_int (e : Module.Basis κ k B) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) :
    ∃ M : ℕ, 0 < M ∧ ∀ δ ∈ K, ∀ u : Pl k, (M : 𝓞 k) ∉ u.asIdeal →
      pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val ∈ localBasisLattice e u := by
  have hcont : Continuous fun x : UnitarySimilitudeGroupType B C => (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val :=
    Units.continuous_val.comp continuous_subtype_val
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (hc.image hcont)
  refine ⟨M, hM, fun δ hδ u hu => lat_of_nsmul e hu ?_⟩
  have := (HeckeEigenvectors.mem_adelicLattice_iff₂ e).1 (hM' _ ⟨δ, hδ, rfl⟩) u
  rwa [map_nsmul] at this

def ZZ (e : Module.Basis κ k B) : Set (Pl k) := {u | (1 : Ew k u) ⊗ₜ[k] (1 : B) ∉ localBasisLattice e u}

lemma finite_placesOneNotInLattice (e : Module.Basis κ k B) : (ZZ e).Finite := lat_ae e 1

lemma Sm_zO_tmul_sub_one (e : Module.Basis κ k B) (F : Finset (Pl k)) {w : Pl k} {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hw : w ∉ PlacesOverPrimesBelow ((F : Set (Pl k)) ∪ ZZ e)) {a : ℚ}
    (hv : Valued.v ((a : Ew k w)) = 1) : IsIntegralVanishingOn e F (zO E₀ w hp hpw a ⊗ₜ[k] (1 : B) - 1) := by
  intro u i
  rw [coord_tmul_one_sub_one, zO_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · have hu := opp_notin hw ho
    simp only [Set.mem_union, not_or, Finset.mem_coe] at hu
    rw [if_pos ho]
    refine ⟨?_, fun h => absurd h hu.1⟩
    obtain ⟨⟨q, hq, hqw, hqu⟩, -⟩ := ho
    obtain rfl : q = p := prime_uniq hp hq hpw hqw
    have h1 : Valued.v ((a : Ew k u)) = 1 := rat_unit_same hq hqu hqw hv
    have h2 : Valued.v (algebraMap k (Ew k u) (e.repr 1 i)) ≤ 1 := by
      have : (1 : Ew k u) ⊗ₜ[k] (1 : B) ∈ localBasisLattice e u := not_not.1 hu.2
      have := this i
      rwa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] at this
    rw [map_mul]
    exact mul_le_one' h2 (Valuation.map_sub_le _ h1.le (map_one _).le)
  · rw [if_neg ho, sub_self, mul_zero]
    exact ⟨(map_zero _).le.trans zero_le_one, fun _ => rfl⟩

theorem good_one (e : Module.Basis κ k B) {K : Subgroup (UnitarySimilitudeGroupType B C)} (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C)))
    (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) : ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w →
      (∀ i, (1 : Ew k (conjPlace k w)) ⊗ₜ[k] star (e i) ∈ localBasisLattice e (conjPlace k w)) →
      ∀ ψ : Spl B N w, ordOf B ψ = localBasisLattice e w → GoodAt E₀ K ψ := by
  obtain ⟨M, hM, hM'⟩ := cpt_int e hc
  obtain ⟨F, hF⟩ := exists_finset_mem_of_isOpen_subgroup e K ho
  have hfin : ((F : Set (Pl k)) ∪ ZZ e).Finite := F.finite_toSet.union (finite_placesOneNotInLattice e)
  refine ⟨(div_fin (k := k) hM).toFinset ∪ (placesOverPrimesBelow_finite hfin).toFinset ∪ (finite_placesOneNotInLattice e).toFinset ∪ F ∪
    F.image (conjPlace k), fun w hw _ he ψ hψ => ?_⟩
  simp only [Finset.mem_union, not_or, Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have hcF : conjPlace k w ∉ F := fun h => w5 _ h (cPl_cPl w)
  have h0 : (1 : LocalAlgebraAt B w) ∈ localBasisLattice e w := by
    have : (1 : Ew k w) ⊗ₜ[k] (1 : B) ∈ localBasisLattice e w := not_not.1 w3
    rwa [← Algebra.TensorProduct.one_def] at this
  refine ⟨fun δ hδ i j => ?_, ?_, ?_⟩
  · have : pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val ∈ ordOf B ψ := hψ.symm ▸ hM' δ hδ w w1
    exact this i j
  · rintro δ ⟨g, hg, hgd⟩ i1 i2
    have e1 : (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 := by rw [hgd]
    have e2 : ((δ⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (g⁻¹).1.1 := by
      show ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = ((g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val
      rw [hgd]
    have p1 : pr B w g.1.1 ∈ localBasisLattice e w := by
      have : pr B w g.1.1 ∈ ordOf B ψ := by rw [← e1]; exact fun i j => i1 i j
      rw [hψ] at this; exact this
    have p2 : pr B w (g⁻¹).1.1 ∈ localBasisLattice e w := by
      have : pr B w (g⁻¹).1.1 ∈ ordOf B ψ := by rw [← e2]; exact fun i j => i2 i j
      rw [hψ] at this; exact this
    refine hF δ ?_ ?_
    · rw [e1]; exact Sm_sub_one_of_integral e F g hg h0 p1 p2 w4 hcF he
    · have : ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = (g⁻¹).1.1 := e2
      rw [this]
      exact Sm_sub_one_of_integral e F g⁻¹ (inv_mem hg) h0 p2 (by rwa [inv_inv]) w4 hcF he
  · rintro a δ hv ⟨z, hz, hzu⟩
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hv
    obtain ⟨p, hp, hpw⟩ := ex_prime w
    have ez : z = zO E₀ w hp hpw a := FiniteAdeleRing.ext _ fun u => by rw [hzu, zO_apply_eq_ite]
    have hv' : Valued.v (((a⁻¹ : ℚ) : Ew k w)) = 1 := by
      rw [Rat.cast_inv, map_inv₀, hv, inv_one]
    have hinv : ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = zO E₀ w hp hpw a⁻¹ ⊗ₜ[k] (1 : B) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hz, ez, Algebra.TensorProduct.tmul_mul_tmul, mul_one, zO_mul_zO_inv w hp hpw ha]
      rfl
    refine hF δ ?_ ?_
    · rw [hz, ez]; exact Sm_zO_tmul_sub_one e F hp hpw w2 hv
    · rw [hinv]; exact Sm_zO_tmul_sub_one e F hp hpw w2 hv'

end GoodPlaces₂

theorem good {S : Finset (Pl k)} (h : Hyp k E₀ B N C S) (K K' : Subgroup (UnitarySimilitudeGroupType B C))
    (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (ho' : IsOpen (K' : Set (UnitarySimilitudeGroupType B C))) (hc' : IsCompact (K' : Set (UnitarySimilitudeGroupType B C))) :
    ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ ψ : Spl B N w, GoodAt E₀ K ψ ∧ GoodAt E₀ K' ψ := by
  have hn : 0 < N := by have := h.one; omega
  let e := Module.finBasisOfFinrankEq k B h.dat.dim
  obtain ⟨T₀, hT₀, hg⟩ := good_ae (B := B) (n := N) hn e
  obtain ⟨R₁, h₁⟩ := GoodPlaces₂.good_one (E₀ := E₀) (N := N) e ho hc
  obtain ⟨R₂, h₂⟩ := GoodPlaces₂.good_one (E₀ := E₀) (N := N) e ho' hc'
  refine ⟨R₁ ∪ R₂ ∪ S ∪ hT₀.toFinset ∪ hT₀.toFinset.image (conjPlace k), fun w hw hs => ?_⟩
  simp only [Finset.mem_union, not_or, Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have w5' : conjPlace k w ∉ T₀ := fun h => w5 _ h (cPl_cPl w)
  obtain ⟨ψ, hψ⟩ := (hg w w4).2 (h.dat.split w w3).some
  exact ⟨ψ, h₁ w w1 hs (hg _ w5').1 ψ hψ, h₂ w w2 hs (hg _ w5').1 ψ hψ⟩
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
