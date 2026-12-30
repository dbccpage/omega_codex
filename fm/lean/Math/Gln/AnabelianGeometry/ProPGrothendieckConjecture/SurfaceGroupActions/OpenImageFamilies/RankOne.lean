import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.KernelModPrimePower

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical

theorem valuation_eq_one_iff_mem_and_inv_mem₈ {L : Type} [Field L] (R : ValuationSubring L) (z : L) : R.valuation z = 1 ↔ z ≠ 0 ∧ z ∈ R ∧ z⁻¹ ∈ R := by
  rw [← R.valuation_le_one_iff, ← R.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun e => by simp [e] at h, h.le, by simp [h]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 a))).1 c

theorem le_R1 : ProPGrothendieck.SurfaceActionWeightCriterion.V2 → ProPGrothendieck.SurfaceActionWeightCriterion.TowerLevelFields → ProPGrothendieck.SurfaceActionWeightCriterion.GaussPointExtension → ProPGrothendieck.SurfaceActionWeightCriterion.InvolutionInvertsHom → ProPGrothendieck.SurfaceActionWeightCriterion.R1 := by
  intro v2 lv gx iv p _ Y k _ _ _ T hT k₀ _ _ _ O π x hπ hx ι κ B R hy eo me gs l m hlm
  have hiv := iv p Y k T hT x ι κ hy
  have key : ∀ q q', (m.1 q').toAdd * (l.1 q).toAdd - (l.1 q').toAdd * (m.1 q).toAdd = 0 := fun q q' => padicInt_eq_zero_of_forall_prime_pow_dvd _ fun n => by
    let N := surfaceCharacterKerModPow l n ⊓ surfaceCharacterKerModPow m n
    have hN : ∀ d, d ∈ N ↔ (p : ℤ_[p]) ^ n ∣ (l.1 d).toAdd ∧ (p : ℤ_[p]) ^ n ∣ (m.1 d).toAdd := fun d =>
      OpenSubgroup.mem_inf.trans (and_congr (mem_surfaceCharacterKerModPow_iff l n d) (mem_surfaceCharacterKerModPow_iff m n d))
    have hn : N.toSubgroup.Normal := ⟨fun a ha g => (hN _).2 (by simpa [map_mul, mul_inv_cancel_comm] using (hN a).1 ha)⟩
    obtain ⟨M, i, hi, ix, -, hd, he, et⟩ := lv p Y k T hT x hx eo.1 N
    rw [hy.2.1] at hd he
    obtain ⟨gal, φ, s, hφ, -, hk, -, h2, od⟩ := exists_level_over_line_index_two T hy N hn (fun d h => (hN _).2 (by simpa [hiv] using (hN _).1 h)) M i hi ix hd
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
      obtain ⟨e, e1, e2⟩ := ((gx p Y k T hT k₀ O π x hπ hx).2 R gs).2.2.2 N (R.comap (T.af d : T.KK →+* T.KK)) fun z hz => by
        obtain ⟨z, rfl⟩ : z ∈ i.fieldRange := hi ▸ hz
        exact (by rw [hR, hφ]; rfl : _ ↔ φ d z ∈ R').trans (hg z)
      have := hlm (d * e) fun z => by rw [map_mul]; exact e2 z
      have de : d * e ∈ N := (hN _).2 (by simp only [this.1, this.2, toAdd_one, dvd_zero, and_self])
      exact MonoidHom.mem_ker.1 (hk ▸ (mul_mem_cancel_right e1).1 de))
    obtain ⟨K, k1, k2⟩ := v2 k k₀ O π hπ M B R' gal me (et B eo) (by exact_mod_cast he) gs' H (fun _ => Iff.rfl) (card_le_two_of_forall_eq_one_or_eq H a a2)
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
