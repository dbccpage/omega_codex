import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.CosetsAndCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem cuspCosetMap_bijective_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hM : MarkSys p α β x) (V : Subgroup F) (hV : IsOpen (V : Set F)) {g' n' : ℕ} {α' β' : Fin g' → V}
    {y : Fin n' → V} (hM' : MarkSys p α' β' y) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y)
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (ofAdd 1) = x c)
    (c : Fin n' → Fin n) (t : Fin n' → F) (k : Fin n' → ℕ)
    (h : ∀ d, cuspLiesOver V (e (c d)) (y d) (t d) (k d)) : Function.Bijective (cuspCosetMap V e c t k) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV
  have hy1 : ∀ d, y d ≠ 1 := fun d => (grp_cusp_max_atEveryPrime p hp hPV hM' d).1
  have hadd : ∀ c (a b : ℤ_[p]), e c (ofAdd (a + b)) = e c (ofAdd a) * e c (ofAdd b) := fun c a b => by
    rw [ofAdd_add, map_mul]
  have hneg : ∀ c (a : ℤ_[p]), e c (ofAdd (-a)) = (e c (ofAdd a))⁻¹ := fun c a => by
    rw [ofAdd_neg, map_inv]
  constructor
  · rintro ⟨d, j⟩ ⟨d', j'⟩ hh
    obtain ⟨h1, h2⟩ := Prod.mk.inj hh
    dsimp only at h1 h2
    rw [← h1] at h2
    have h3 := QuotientGroup.eq.1 h2
    have hd : d' = d := by
      obtain ⟨b, hb⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.cyc_range p (e (c d')) (he _) (t d') (y d')
        (((h d').cyc ▸ grp_self (y d' : F) : (y d' : F) ∈ _ ⊓ V).1)
      refine (cusp_malnormal₂_atEveryPrime p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hPV hM' d' d ⟨_, h3⟩ (y d') (hy1 d') (grp_self _)
        (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc _ _ ?_)).1
      rw [(h d).cyc]
      refine ⟨?_, Subtype.property _⟩
      have e1 : ((⟨_, h3⟩ * y d' * ⟨_, h3⟩⁻¹ : V) : F) = t d * e (c d) (ofAdd (-(j : ℕ) + (j' : ℕ) + b +
          -(-(j : ℕ) + (j' : ℕ)))) * (t d)⁻¹ := by
        simp only [hadd, hneg, Subgroup.coe_mul, Subgroup.coe_inv, hb, ← h1]
        group
      rw [e1]
      exact conj_mem_procyclic_conj₂ _ (padicInt_hom_mem_cyc p _ (he _) _)
    subst hd
    have h4 : t d' * e (c d') (ofAdd (-((j : ℕ) : ℤ_[p]) + (j' : ℕ))) * (t d')⁻¹ ∈ V := by
      rw [hadd, hneg]
      convert h3 using 1
      group
    have h5 := ((h d').mem _).1 h4
    have h6 : ((p : ℤ) ^ k d') ∣ (((j' : ℕ) : ℤ) - (j : ℕ)) := by
      rw [← PadicInt.pow_p_dvd_int_iff]
      convert h5 using 1
      push_cast; ring
    have h7 : (j : ℕ) ≡ j' [MOD p ^ k d'] := Nat.modEq_iff_dvd.2 (by exact_mod_cast h6)
    rw [Fin.ext (Nat.ModEq.eq_of_lt_of_lt h7 j.2 j'.2)]
  · rintro ⟨c0, q⟩
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨d, v, hv, hd⟩ := hC.2 c0 g0⁻¹
    have h1 := conj_mem_procyclic_conj₂ g0 (hd ▸ grp_self (v * y d * v⁻¹) : v * y d * v⁻¹ ∈ _ ⊓ V).1
    have h2 := conj_mem_procyclic_conj₂ (t d)⁻¹ (((h d).cyc ▸ grp_self (y d : F) : (y d : F) ∈ _ ⊓ V).1)
    rw [he1, show (t d)⁻¹ * (t d * x (c d) * (t d)⁻¹) * (t d)⁻¹⁻¹ = x (c d) by group] at h2
    rw [show g0 * (g0⁻¹ * x c0 * g0⁻¹⁻¹) * g0⁻¹ = x c0 by group] at h1
    obtain ⟨hc, hs⟩ := cusp_malnormal₂_atEveryPrime p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hP hM (c d) c0 (g0 * v * t d) _
      (fun h0 => hy1 d (Subtype.ext (by
        rw [show (y d : F) = t d * ((t d)⁻¹ * y d * (t d)⁻¹⁻¹) * (t d)⁻¹ by group, h0]; simp))) h2 (by convert h1 using 1; group)
    rw [← he1, ← one_mul (e (c d) (ofAdd 1)), ← mul_one (1 * e (c d) (ofAdd 1))] at hs
    obtain ⟨b, hb⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.cyc_range p (e (c d)) (he _) 1 _ (by rwa [inv_one])
    rw [one_mul, inv_one, mul_one] at hb
    refine ⟨⟨d, ⟨b.appr (k d), PadicInt.appr_lt b _⟩⟩, Prod.ext hc (QuotientGroup.eq.2 ?_)⟩
    have h3 := ((h d).mem (-((b.appr (k d) : ℕ) : ℤ_[p]) + b)).2 (by
      rw [neg_add_eq_sub, ← Ideal.mem_span_singleton]; exact PadicInt.appr_spec _ b)
    rw [hadd, hneg, ← hb] at h3
    convert V.mul_mem h3 (V.inv_mem hv) using 1
    group

end

end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
