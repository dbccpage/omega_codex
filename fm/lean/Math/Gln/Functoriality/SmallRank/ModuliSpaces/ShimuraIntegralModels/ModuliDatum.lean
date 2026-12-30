import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Existence
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
open UnitaryShimuraModels UnitaryShimuraModels.PELDatumExistence
def ExistsSaturatedStableDatum : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (φ₀ : Qb →+* ℂ), UnitarySimilitudeShimura.Base k E₀ → 1 < N → Datum B N C S →
  ∃ (D : Dat k) (b : Br (B := B) D C E₀ φ₀), D.N = N ∧ Sat b ∧ (∀ u, conjPlace k u ≠ u → Stab b u) ∧
    (∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → Nonempty (Spl B D.N w) → ∃ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ) ∧
    ∀ s ∈ S, ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
theorem existsSaturatedStableDatum_of (hD : PELDatumProperty) (hV : DivisionPlaceProperty) (hL : LocalDatumProperty) : ExistsSaturatedStableDatum := by
  intro k E₀ _ _ B _ _ _ _ _ N C S φ₀ hb hN hd
  obtain ⟨two, ω, t, n, ot, mem, tr, nm, ne, dis⟩ := omP_holds k E₀ hb
  obtain ⟨χ, hχ⟩ := ex_chi (k := k)
  have ne' : star (ω : k) ≠ ω := fun e => ne (by
    rw [e] at tr
    apply RingOfIntegers.coe_injective
    change (ω : k) = algebraMap (𝓞 k) k (t - ω)
    rw [map_sub, map_intCast, ← tr]; exact (add_sub_cancel_right _ _).symm)
  obtain ⟨ξ, x1, x2, x3⟩ := xiP_holds k (φ₀.comp (algebraMap k Qb)) ω ne'
  have H : Set' N B ξ χ := ⟨hd.central, by omega, hd.dim, x1, x2, hχ⟩
  obtain ⟨Λ, co, sd, st, lc, m, m0, m1, m2⟩ := pelLatticeProperty_holds k B N C ξ χ H
  have ns : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → (m : 𝓞 k) ∉ w.asIdeal := fun w hw h => by
    obtain ⟨p, hp, pm, pw⟩ := nat_mem w m m0 h
    obtain ⟨u, hu, pu⟩ := m1 p hp pm
    have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hb hw hp pw pu
    rw [hu] at this; tauto
  have om : Odd m := Nat.not_even_iff_odd.1 fun e => by
    obtain ⟨u, hu, pu⟩ := m1 2 Nat.prime_two e.two_dvd
    exact UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne (two u (by simpa using pu)) hu
  have mk : (m : k) ≠ 0 := by exact_mod_cast m0.ne'
  have cs : (((m : 𝓞 k) * ω : 𝓞 k) : k) = m * (ω : k) := by simp
  have fac : (m : 𝓞 k) * ω - (((m * t : ℤ) : 𝓞 k) - m * ω) = m * (ω - (t - ω)) := by push_cast; ring
  obtain ⟨D, b, e, sat, hΛ⟩ := hD k E₀ B N C φ₀ ξ χ Λ (m * ω) (m * t) (m * m * n) H co sd
    (om.natCast.mul ot) (by
      rw [cs]; push_cast; exact mul_mem (natCast_mem _ _) mem)
    (by rw [cs, star_mul', star_natCast, ← mul_add, tr]; simp)
    (by rw [cs, star_mul', star_natCast, mul_mul_mul_comm, nm]; simp)
    (fun h => by
      rw [← sub_eq_zero, fac, mul_eq_zero, sub_eq_zero] at h
      exact h.elim (by exact_mod_cast m0.ne') ne)
    (fun w hw h => by
      rw [fac] at h
      exact (w.isPrime.mem_or_mem h).elim (ns w hw) (dis w hw))
    (fun y hy => by
      have := m2 _ ((algebraMap_mem_finiteIntegralAdeles_iff (ω : k)).2 ω.2) y hy
      rwa [algebraMap_smul, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← cs] at this)
    (fun φ h h' => x3 φ (by
      replace h : φ (((m : 𝓞 k) * ω : 𝓞 k) : k) = (φ₀.comp (algebraMap k Qb)) (((m : 𝓞 k) * ω : 𝓞 k) : k) := h
      rw [cs, map_mul, map_mul, map_natCast, map_natCast] at h
      exact mul_left_cancel₀ (by exact_mod_cast m0.ne') h) h')
  subst e
  have stab : ∀ w, conjPlace k w ≠ w → Stab b w := fun w hw z hz y hy =>
    (hΛ _).2 (st w hw z hz _ ((hΛ _).1 (by simpa using hy)))
  refine ⟨D, b, rfl, sat, stab, fun w hw hs => ?_, fun s hs => hV k E₀ B C φ₀ D b s sat (stab s (hd.spl s hs).1) (hd.div s hs)⟩
  obtain ⟨ψ, c, c0, h⟩ := lc w (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hw) hs
  obtain ⟨l, hl⟩ := hL k E₀ B C φ₀ D b w ψ c hb sat (fun u hu => stab u (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hu)) hw c0
    fun y => (hΛ _).trans (h y)
  exact ⟨l, ψ, hl⟩
theorem existsSaturatedStableDatum₂ : ExistsSaturatedStableDatum := existsSaturatedStableDatum_of (UnitaryShimuraModels.pelDatumProperty_of_gFullP UnitaryShimuraModels.PELDatumExistence.gFullP_holds) UnitaryShimuraModels.PELDatumExistence.divisionPlaceProperty_holds UnitaryShimuraModels.PELDatumExistence.localDatumProperty_holds
end Crystallinity.ShimuraVarietyDatum
