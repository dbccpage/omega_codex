import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.Cusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {V : Subgroup X.F} {H3 : Subgroup (padicInertiaSubgroup p)} (hle : H3 ≤ X.H0)
  (ρ : H3 →* MulAut V) (hρ : ∀ (σ : H3) (v : V), ((ρ σ v : V) : X.F) = X.ρ ⟨σ, hle σ.2⟩ v)

include hρ in
theorem procyclic_condition_open_subgroup_atEveryPrime (hG : DeterminantFactorization.SurfaceSubgroupFirstProperty p) {n : ℕ} {y : Fin n → V} (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y)
    (hN : NoStableNoncuspidalClass p X.ρ X.x) : NoStableNoncuspidalClass p ρ y := by
  rintro c hc hcy ⟨H, hHo, hH3, hH⟩
  have hc1 : (c : X.F) ≠ 1 := fun h => hc.1 (Subtype.ext h)
  obtain ⟨-, c0, h1, -, h3⟩ := hG X.F ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ c hc1
  have hcc : (c : X.F) ∈ Cyc c0 := h1 ▸ Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hX : ∀ σ : X.H0, Continuous (X.ρ σ) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_cont X.ρ X.hyp.1.2.2.2.2.1
  refine hN c0 ⟨fun h => hc1 (CoordinateOnTheLine.eq_one_of_mem_cyc_one₃_atEveryPrime (h ▸ hcc)), fun a ha => h3 a (ha hcc)⟩ ?_
    ⟨H, hHo, hH3.trans hle, fun σ hσ => ?_⟩
  · rintro ⟨b, t, hb⟩
    obtain ⟨e, v, hv, he⟩ := hC.2 b t
    have h4 : (c : X.F) ∈ Cyc (t * X.x b * t⁻¹) ⊓ V := ⟨CoordinateOnTheLine.cyc_le_cyc_of_mem₃ hb hcc, c.2⟩
    rw [he] at h4
    exact hcy ⟨e, ⟨v, hv⟩, (mem_cyc_iff_coe_mem_cyc₂ _ _).2 h4⟩
  · obtain ⟨t, ht⟩ := hH ⟨σ, hH3 hσ⟩ hσ
    refine ⟨t, cyc_map_eq_cyc_conj_of_maximal (X.ρ σ) (hX σ) ?_ hcc h3 ?_⟩
    · have := hX σ⁻¹
      rw [map_inv] at this
      exact this
    · have e1 : X.ρ σ c = ((ρ ⟨σ, hH3 hσ⟩ c : V) : X.F) := (hρ ⟨σ, hH3 hσ⟩ c).symm
      rw [e1]
      exact le_antisymm (CoordinateOnTheLine.cyc_le_cyc_of_mem₃ ((mem_cyc_iff_coe_mem_cyc₂ _ (t * c * t⁻¹)).1 (ht ▸ CoordinateOnTheLine.self_mem_cyc₅ _)))
        (CoordinateOnTheLine.cyc_le_cyc_of_mem₃ ((mem_cyc_iff_coe_mem_cyc₂ (t * c * t⁻¹) _).1 (ht ▸ CoordinateOnTheLine.self_mem_cyc₅ _)))

include hρ in
theorem atCusp_of_continuous_padic_hom_atEveryPrime {z : X.F} (hAt : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ z) (y : V) (hy : (y : X.F) ∈ Cyc z)
    (ye : Multiplicative ℤ_[p] →* V) (hc : Continuous ye) (h1 : ye (Multiplicative.ofAdd 1) = y) :
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ y := by
  obtain ⟨e, hec, he1, heσ⟩ := hAt
  obtain ⟨a, ha⟩ := exists_padicHom_eq_of_mem_procyclic e hec _ he1 hy
  refine ⟨ye, hc, h1, fun τ => Subtype.ext ?_⟩
  have hX : ∀ σ : X.H0, Continuous (X.ρ σ) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_cont X.ρ X.hyp.1.2.2.2.2.1
  let τ' : X.H0 := ⟨τ, hle τ.2⟩
  have h2 := padicHom_eq_of_apply_one_eq ((X.ρ τ').toMonoidHom.comp e) (e.comp (GmDat.padicMulLeftHom (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))))
    ((hX τ').comp hec) (hec.comp (GmDat.continuous_padicMulLeftHom _)) (by
      show X.ρ τ' (e (Multiplicative.ofAdd 1)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * 1))
      rw [he1, heσ τ', mul_one]) a
  have h3 := padicHom_eq_of_apply_one_eq (V.subtype.comp ye) (e.comp (GmDat.padicMulLeftHom a)) (continuous_subtype_val.comp hc)
    (hec.comp (GmDat.continuous_padicMulLeftHom _)) (by
      show ((ye (Multiplicative.ofAdd 1) : V) : X.F) = e (Multiplicative.ofAdd (a * 1))
      rw [h1, mul_one, ha]) (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))
  have h4 : X.ρ τ' (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * a)) := h2
  have h5 : ((ye (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))) : V) : X.F) =
      e (Multiplicative.ofAdd (a * inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))) := h3
  rw [hρ, h5, mul_comm a, ← h4, ha]

theorem cusp_generator_ne_one₂_atEveryPrime (hG : DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hx : ∀ c, X.x c ≠ 1) (hV : IsOpen (V : Set X.F)) [V.Normal] {n : ℕ}
    {y : Fin n → V} (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) (e : Fin n) : (y e : X.F) ≠ 1 := by
  intro he
  obtain ⟨c, t, ht⟩ := hC.1 e
  have := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h0 : t * X.x c * t⁻¹ ≠ 1 := fun h => hx c (by simpa using h)
  refine (hG X.F ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ _ h0).1 V.index
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (CoordinateOnTheLine.eq_one_of_mem_cyc_one₃_atEveryPrime ?_)
  rw [← he, ht]
  exact ⟨pow_mem (CoordinateOnTheLine.self_mem_cyc₅ _) _, V.pow_index_mem _⟩

theorem two_le_card_cusps_atEveryPrime (A : ArithAtEveryPrime X) (hCus : Cus_Cut_atEveryPrime p) (hV : IsOpen (V : Set X.F)) {N : Subgroup X.F} (hN : V ≤ N)
    (hT : W83.T3AtEveryPrime X N) {n : ℕ} {y : Fin n → V} (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) (hne : ∀ e, (y e : X.F) ≠ 1) :
    2 ≤ n := by
  obtain ⟨c, s, hs⟩ := hT
  have hmal := (hCus X A V hV).1
  have hin : ∀ (e : Fin n) (b : Fin X.n) (r v : X.F),
      Cyc (r * X.x b * r⁻¹) ⊓ V = Cyc (v * y e * v⁻¹) → (y e : X.F) ∈ Cyc (v⁻¹ * r * X.x b * (v⁻¹ * r)⁻¹) := by
    intro e b r v h
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    simpa [mul_assoc] using cyc_conj_mem v⁻¹ this.1
  choose e v hv h using fun j => hC.2 (c j) (s j)
  have hinj : Function.Injective e := by
    intro j k hjk
    have b1 := hin _ _ _ _ (h j)
    have b2 := hin _ _ _ _ (h k)
    rw [← hjk] at b2
    obtain ⟨b3, b4⟩ := hmal _ _ _ _ _ (hne _) b1 b2
    exact hs j k b3 ⟨v k * (v j)⁻¹, hN (V.mul_mem (hv k) (V.inv_mem (hv j))), _, b4, by group⟩
  have := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_fin] at this
  omega

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
