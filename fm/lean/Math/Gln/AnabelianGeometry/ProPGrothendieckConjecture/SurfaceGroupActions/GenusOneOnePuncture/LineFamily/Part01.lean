import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Involution
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem exists_conj_valuationSubring_of_eq_on_level {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) (N : OpenSubgroup Q)
    (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx k T.af N, z ∈ R' ↔ z ∈ R) : ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have key : ∀ E F : IntermediateField k T.KK, E ≤ F → IsGalois E T.KK → (∀ z ∈ F, z ∈ R' ↔ z ∈ R) →
      ∃ γ : T.KK ≃+* T.KK, (∀ z ∈ F, γ z = z) ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
    intro E F hEF hG hF
    let _ : Algebra E F := (inclusion hEF).toRingHom.toAlgebra
    have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun x => (coe_inclusion hEF x).symm
    have : IsGalois F T.KK := IsGalois.tower_top_of_isGalois E _ _
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) R R' (SetLike.ext fun z : F => (hF z z.2).symm)
    exact ⟨γ.toRingEquiv, fun z hz => γ.commutes ⟨z, hz⟩, hγ⟩
  obtain ⟨γ, hc, hγ⟩ := key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T) h
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ fun z hz => hc z ((tower_mem_fixedField_iff T _ z).2 hz)
  exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩
theorem oneVanishingCycle_holds : OneVanishingCycle := by
  intro k Q _ _ _ _ _ _ _ _ _ T p _ x ι κ hp pro hT hx h2 ov hy k₀ _ _ _ O π B R hπ eo me gs l m hlm
  have hiv := involutionInvertsCharacters_holds k Q T p x ι κ hp pro hT hx h2 ov hy
  have key : ∀ q q', (m.1 q').toAdd * (l.1 q).toAdd - (l.1 q').toAdd * (m.1 q).toAdd = 0 := fun q q' => padicInt_eq_zero_of_forall_prime_pow_dvd _ fun n => by
    let N := characterKerModPow l n ⊓ characterKerModPow m n
    have hN : ∀ d, d ∈ N ↔ (p : ℤ_[p]) ^ n ∣ (l.1 d).toAdd ∧ (p : ℤ_[p]) ^ n ∣ (m.1 d).toAdd := fun d =>
      OpenSubgroup.mem_inf.trans (and_congr (mem_characterKerModPow_iff l n d) (mem_characterKerModPow_iff m n d))
    have hn : N.toSubgroup.Normal := ⟨fun a ha g => (hN _).2 (by simpa [map_mul, mul_inv_cancel_comm] using (hN a).1 ha)⟩
    obtain ⟨M, i, hi, ix, hd, he, et⟩ := exists_level_deg_eq_index_mul_relfinrank T hx eo.1 N hn fun O d h => ⟨mem_characterKerModPow_of_eq_one (hT O d l h), mem_characterKerModPow_of_eq_one (hT O d m h)⟩
    rw [h2] at hd he
    obtain ⟨gal, φ, s, hφ, -, hk, -, h2, od⟩ := exists_punctured_level_over_line_index_two T hp pro hx ov hy N hn (fun d h => (hN _).2 (by simpa [hiv] using (hN _).1 h)) M i hi ix hd
    let R' := R.comap (i : M.F →+* T.KK)
    have hR : ∀ z, z ∈ R' ↔ i z ∈ R := fun z => Iff.rfl
    let H : Subgroup (M.F ≃ₐ[RatFunc k] M.F) :=
      { carrier := {γ | PreservesValuationSubring₃ γ R'}
        one_mem' := fun _ => Iff.rfl
        mul_mem' := fun ha hb z => (ha _).trans (hb z)
        inv_mem' := fun {a} ha z => (ha _).symm.trans (by simp) }
    have gs' : LiesOverGaussPoint O M.x R' := ⟨fun a => by rw [hR, AlgHom.commutes, gs.1], fun a ha => by
      have := (valuation_eq_one_iff_mem_and_inv_mem₈ _ _).1 (gs.2 a ha)
      rw [← ix, ← i.commutes, ← map_sub, ← map_inv₀, _root_.map_ne_zero] at this
      exact (valuation_eq_one_iff_mem_and_inv_mem₈ _ _).2 this⟩
    obtain ⟨a, a1, a2⟩ := exists_involution_of_index_two φ.range H h2 (by
      rintro _ hg ⟨d, rfl⟩
      obtain ⟨e, e1, e2⟩ := exists_conj_valuationSubring_of_eq_on_level T N R (R.comap (T.af d : T.KK →+* T.KK)) fun z hz => by
        obtain ⟨z, rfl⟩ : z ∈ i.fieldRange := hi ▸ hz
        exact (by rw [hR, hφ]; rfl : _ ↔ φ d z ∈ R').trans (hg z)
      have := hlm (d * e) fun z => by rw [map_mul]; exact e2 z
      have de : d * e ∈ N := (hN _).2 (by simp only [this.1, this.2, toAdd_one, dvd_zero, and_self])
      exact MonoidHom.mem_ker.1 (hk ▸ (mul_mem_cancel_right e1).1 de))
    obtain ⟨K, k1, k2⟩ := openImage_v_two_holds k k₀ O π hπ M B R' gal me (et B eo) (by exact_mod_cast he) gs' H (fun _ => Iff.rfl) (card_le_two_of_forall_eq_one_or_eq H a a2)
    obtain ⟨b, b1, b2⟩ := exists_involution_of_index_two φ.range K h2 fun g hg h => by
      have : g ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.1 ((Subgroup.orderOf_dvd_natCard _ hg).trans k1)
      exact od g h (od _ (mul_mem h h) (by rw [← this, ← sq, ← sq, ← pow_mul]))
    obtain ⟨j, hj⟩ := (Subgroup.le_zpowers_iff _ _).1 (fun g hg => (mem_zpowers_mul_or_mul_self_eq_one H K a b a1 b1 a2 b2 k2 g).elim id fun h => od g hg h ▸ one_mem _ :
      φ.range ≤ Subgroup.zpowers (a * b))
    obtain ⟨c, hc⟩ : (a * b) ^ j ∈ φ.range := hj ▸ Subgroup.mem_zpowers _
    have cy : ∀ q, ∃ (t : ℤ) (u v : ℤ_[p]), (l.1 q).toAdd = t * (l.1 c).toAdd + p ^ n * u ∧ (m.1 q).toAdd = t * (m.1 c).toAdd + p ^ n * v := fun q => by
      obtain ⟨t, ht⟩ : φ q ∈ Subgroup.zpowers (φ c) := by rw [hc, ← hj]; exact ⟨q, rfl⟩
      have : (c ^ t)⁻¹ * q ∈ N := by
        change _ ∈ N.toSubgroup
        rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one]; exact ht
      obtain ⟨⟨u, hu⟩, v, hv⟩ := (hN _).1 this
      simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, zsmul_eq_mul] at hu hv
      exact ⟨t, u, v, by linear_combination hu, by linear_combination hv⟩
    obtain ⟨t, u, v, h3, h4⟩ := cy q
    obtain ⟨t', u', v', h5, h6⟩ := cy q'
    refine ⟨t' * (m.1 c).toAdd * u + v' * t * (l.1 c).toAdd + p ^ n * v' * u - (t' * (l.1 c).toAdd * v + u' * t * (m.1 c).toAdd + p ^ n * u' * v), ?_⟩
    rw [h3, h4, h5, h6]; ring
  by_cases h : ∀ q, (l.1 q).toAdd = 0
  · exact ⟨1, 0, .inl one_ne_zero, fun q => by simp [h]⟩
  push Not at h
  obtain ⟨q', h⟩ := h
  exact ⟨(m.1 q').toAdd, -(l.1 q').toAdd, .inr (neg_ne_zero.2 h), fun q => by linear_combination key q q'⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
