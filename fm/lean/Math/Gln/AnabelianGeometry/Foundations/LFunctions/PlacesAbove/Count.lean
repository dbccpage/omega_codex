import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCard
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.ResidueDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem sumResidueDegreesEqIndex_holds : SumResidueDegreesEqIndex := by
  classical
  intro l p _ hp hlp ka K _ _ _ _ _ g0 K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hHk ka' _ hK'
    r hr hfin j pi' hpi' x
  have hK : B.IsFunField ka K := hEnv.1
  obtain ⟨u, hb⟩ := exists_valuationSubring_comap_eq₇ (algebraMap K (HE.Cl K)) x.1
  change HE.below u = x.1 at hb
  have hu0 : u ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb, h]; ext z; simp [HE.below]
  have hx := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK x
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hkn : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  have hxd : 0 < x.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK x
  have hcu : Nat.card (IsLocalRing.ResidueField (HE.below u)) = p ^ ((k : ℕ) * x.deg) := by
    rw [ResidueCardinalityDegree.card_res_congr hb, hx, hkn, ← pow_mul]
  have hd : HE.DegIs p u ((k : ℕ) * x.deg) := hcu
  have : Finite (IsLocalRing.ResidueField (HE.below u)) :=
    Nat.finite_of_card_ne_zero (by rw [hcu]; exact (pow_pos hp.pos _).ne')
  obtain ⟨g, hgs, hgv⟩ := exists_frobenius_algClosure_pow_card u 1
  have hg : HE.Fr p g u ((k : ℕ) * x.deg) :=
    ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k.ne_zero hxd.ne'), hgs,
      fun a ha => by have := hgv a ha; rwa [pow_one, hcu] at this⟩
  have hbq : ∀ σ : HE.GK K, HE.below (HE.act σ u) = x.1 := fun σ => by
    rw [GaloisActionOnPlaces₄.below_act, hb]
  let F : HE.GK K ⧸ N → B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) :=
    fun q => GaloisActionOnPlaces₄.IntermediatePlaceBelow _ ka' x (HE.act q.out u) (hbq q.out)
  have hFe : ∀ q q' : HE.GK K ⧸ N,
      F q = F q' ↔ ∃ c ∈ C, ∃ n : ℕ, q = c * q' * (QuotientGroup.mk g) ^ n := by
    intro q q'
    have := PlaceFibreFixedField.fib_iff hp hK N hNo C u hu0 (hNi u hu0) _ g hd hg q'.out q.out
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact ⟨fun h => (eq_comm.trans this).1 (congrArg Subtype.val h),
      fun h => Subtype.ext ((eq_comm.trans this).2 h)⟩
  have hSeq : {y | placeLiesOver₃ x y} = Set.range F := by
    ext y; constructor
    · intro hy
      obtain ⟨σ, hσ⟩ := GaloisActionOnPlaces₄.exists_eq_comap_act_Kp _ ka' x u hb y hy
      refine ⟨QuotientGroup.mk σ, ?_⟩
      apply Subtype.ext
      change (HE.act (QuotientGroup.mk σ : HE.GK K ⧸ N).out u).comap _ = y.1
      rw [hσ, PlaceFibreFixedField.fib_iff hp hK N hNo C u hu0 (hNi u hu0) _ g hd hg]
      exact ⟨1, C.one_mem, 0, by rw [QuotientGroup.out_eq']; simp⟩
    · rintro ⟨q, rfl⟩; exact GaloisActionOnPlaces₄.placeLiesOver_Yp _ ka' x _ _
  have hSfin : {y | placeLiesOver₃ x y}.Finite := hSeq ▸ Set.finite_range F
  refine ⟨hSfin, ?_⟩
  have hφ : ∀ q : HE.GK K ⧸ N, ∃ f, r * (F q).deg / x.deg = f ∧
      Nat.card {q' // ∃ c ∈ C, ∃ n : ℕ, q' = c * q * (QuotientGroup.mk g) ^ n} = f * Nat.card C := by
    intro q
    have hex : ∃ f, 1 ≤ f ∧ q * (QuotientGroup.mk g) ^ f * q⁻¹ ∈ C :=
      ⟨orderOf (QuotientGroup.mk g : HE.GK K ⧸ N), orderOf_pos _, by
        rw [pow_orderOf_eq_one, mul_one, mul_inv_cancel]; exact C.one_mem⟩
    have hf := Nat.find_spec hex
    have hmin : ∀ f', 1 ≤ f' → f' < Nat.find hex → q * (QuotientGroup.mk g) ^ f' * q⁻¹ ∉ C :=
      fun f' h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
    refine ⟨Nat.find hex, ?_, CyclicDoubleCosetCardinality.card_fib C q _ _ hf.1 hf.2 hmin⟩
    exact ResidueCardinalityDegree.deg_eq hp hK N hNo hNi C ka' hK' r hr x u hb _ hd g hg q.out _ hf.1
      (by rw [QuotientGroup.out_eq']; exact hf.2) (by rw [QuotientGroup.out_eq']; exact hmin)
  show ∑ᶠ (y) (_ : y ∈ {y | placeLiesOver₃ x y}), r * y.deg / x.deg = C.index
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin]
  have hmapsto : ∀ q ∈ (Finset.univ : Finset (HE.GK K ⧸ N)), F q ∈ hSfin.toFinset := fun q _ => by
    rw [Set.Finite.mem_toFinset, hSeq]; exact ⟨q, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmapsto
  have exists_place_above₆ : ∀ y ∈ hSfin.toFinset,
      (Finset.univ.filter (fun q => F q = y)).card = (r * y.deg / x.deg) * Nat.card C := by
    intro y hy
    rw [Set.Finite.mem_toFinset, hSeq] at hy
    obtain ⟨q0, rfl⟩ := hy
    obtain ⟨f, hdeg, hcardf⟩ := hφ q0
    rw [hdeg, ← hcardf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun q => hFe q q0))
  have hQ : Nat.card (HE.GK K ⧸ N) = C.index * Nat.card C := (Subgroup.index_mul_card C).symm
  rw [Finset.sum_congr rfl exists_place_above₆, ← Finset.sum_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    hQ] at hsum
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hsum).symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
