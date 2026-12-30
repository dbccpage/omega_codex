import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.ArtinCoxeter.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part08

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem finset_fin_four_card_cases : ∀ s : Finset (Fin 4), (s.card = 2 ∨ s.card = 3) →
    (Finset.univ.filter fun i : Fin 3 => i.castSucc ∈ s).card ≠ 2 →
    (∀ i, i ∈ s ↔ i ≠ Fin.last 3) ∨
      ∃ p, p ≠ Fin.last 3 ∧ ∀ i, i ∈ s ↔ i = Fin.last 3 ∨ i = p := by decide

private theorem exists_eq_cusp_set_of_ncard_fin_four (A : Set (Fin 4)) (h : A.ncard = 2 ∨ A.ncard = 3)
    (h' : ((Fin.castSuccEmb : Fin 3 ↪ Fin 4) ⁻¹' A).ncard ≠ 2) :
    ∃ p, p ≠ some (Fin.last 3) ∧ A = cuspCondition₂ (Fin.last 3) p := by
  lift A to Finset (Fin 4) using A.toFinite
  have e : (Fin.castSuccEmb : Fin 3 ↪ Fin 4) ⁻¹' (A : Set (Fin 4)) =
      ((Finset.univ.filter fun i : Fin 3 => i.castSucc ∈ A : Finset _) : Set (Fin 3)) := by
    ext i; simp
  rw [e, Set.ncard_coe_finset] at h'
  rw [Set.ncard_coe_finset] at h
  rcases finset_fin_four_card_cases A h h' with h | ⟨p, hp, h⟩
  · exact ⟨none, by simp, Set.ext fun i => h i⟩
  · exact ⟨some p, fun e => hp (Option.some.inj e), Set.ext fun i => h i⟩

private theorem fx_ne_one : fx ≠ 1 := by
  intro h
  have := K.ev_x (Multiplicative.ofAdd (1 : ZMod 2)) 1
  rw [h, map_one] at this
  exact absurd this (by decide)

private theorem om_sq_two_three_eq_one : om (sq 2) 3 = 1 := by
  have h : QuotientGroup.mk' (Subgroup.normalClosure {om (sd 2) (2 + 1)}) (om (sd 2) (2 + 1)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have e : qq 2 (Hat.of (om (sd 2) 3)) = 1 := by
    rw [qq, Hat.lift_of, MonoidHom.comp_apply, h, map_one]
  simpa only [om, yy, sq, sb, map_mul, map_one] using e

private theorem mem_eraseStrandGraphQuotient_and_isConj (x : ProfiniteBraidModFullTwist 3) (hx : x = sq 3 2 ^ 2 ∨ x = om (sq 3) 3) :
    (x, 1) ∈ EraseStrandGraphQuotient 2 ∧ ∃ A : Set (Fin 4), (A.ncard = 2 ∨ A.ncard = 3) ∧
      IsConj (om (sq 3) A.ncard) x := by
  rcases hx with rfl | rfl
  · refine ⟨Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr rfl)),
      {0, 1}, ?_⟩
    rw [Set.ncard_pair (by decide)]
    refine ⟨Or.inl rfl, ?_⟩
    have c : ∀ i, i + 1 < 3 → IsConj (sq 3 i) (sq 3 (i + 1)) := fun i hi =>
      isConj_iff.2 ⟨sq 3 i * sq 3 (i + 1), by rw [(braid_relations_quotient_generators 3).1 i hi]; group⟩
    have := ((c 0 (by decide)).trans (c 1 (by decide))).pow 2
    simpa only [om, yy, pow_two, mul_one, one_mul] using this
  · have m : ∀ i < 2, (sq 3 i, sq 2 i) ∈ EraseStrandGraphQuotient 2 := fun i hi =>
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩))
    have m0 := m 0 (by decide)
    have m1 := m 1 (by decide)
    refine ⟨?_, {0, 1, 2}, ?_⟩
    · rw [← om_sq_two_three_eq_one]
      have := mul_mem (mul_mem m0 m0) (mul_mem (mul_mem m1 (mul_mem m0 m0)) m1)
      simpa only [om, yy, mul_one, one_mul, Prod.mk_mul_mk] using this
    · have : ({0, 1, 2} : Set (Fin 4)).ncard = 3 :=
        Set.ncard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
      rw [this]
      exact ⟨Or.inr rfl, IsConj.refl _⟩

private theorem gmap_fg_castSuccEmb_eq_one (eru : ErU) {ρ : AuxiliaryTeichmullerType} (hρ : ArtinModuliData ρ) {a : M (Fin 4)} {g : G (M (Fin 4))}
    (hg : g ∈ ProfiniteFundamentalGroup a) (h : (ρ 3 g, 1) ∈ EraseStrandGraphQuotient 2) : profinitePathMap (fg Fin.castSuccEmb) g = 1 := by
  obtain ⟨u, -, hu⟩ := hρ.forgetAux 2 a
  have h1 := mul_mem (hu g hg) (inv_mem h)
  simp only [Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel, inv_one, mul_one] at h1
  have h2 := eru 2 _ h1
  rw [mul_inv_eq_one, mul_eq_left] at h2
  exact (hρ.bij 2 _ _).injOn (P.map _ (mem_Pi.1 hg)) (P.one _) (by rw [h2, map_one])

private theorem mem_range_profinitePow_of_mem_closure {H : Type} [Group H] [TopologicalSpace H] [IsProfiniteGroup H] {t c : H}
    (h : c ∈ cl {t}) : c ∈ Set.range (zp t) := by
  refine Subgroup.topologicalClosure_minimal
    (t := (Hat.lift (zpowersHom H t)).toMonoidHom.range) _ ?_ ?_ h
  · rw [Subgroup.closure_le]
    rintro _ rfl
    exact ⟨K.o, K.zp_o_eq_self _⟩
  · exact (isCompact_range (K.continuous_profinitePow t)).isClosed

theorem fourthProfiniteImplication_holds : CoxeterFourOf := by
  intro p3 eru ρ hρ fr g x hx hg1 hg hc
  obtain ⟨hx1, A0, hA0, cx⟩ := mem_eraseStrandGraphQuotient_and_isConj x hx
  obtain ⟨t, ht⟩ := artinCoxeter_texof p3 (Fin 4) A0 (mk (e0 4))
  obtain ⟨b, hb⟩ := isConj_iff.1 ((hρ.tw 3 A0 _ t ht).symm.trans cx)
  obtain ⟨τ, u, hu, hτ⟩ := hρ.all 3 (mk (e0 4)) b
  have e1 := hτ t ht.mem
  have ht1 := ht.fg τ.toEmbedding
  have hA : (τ.toEmbedding ⁻¹' A0).ncard = A0.ncard :=
    Set.ncard_preimage_of_injective_subset_range τ.injective (by
      intro y _; exact τ.surjective y)
  rw [← hA] at hA0
  generalize τ.toEmbedding ⁻¹' A0 = A at ht1 hA0
  generalize fg τ.toEmbedding (mk (e0 4)) = a at ht1
  generalize profinitePathMap (fg τ.toEmbedding) t = t1 at ht1 e1
  have B := hρ.bij 3 a a
  obtain ⟨v, hv, rfl⟩ := B.surjOn hu
  have h0 := ht1.conj (P.inv hv)
  have e0 : ρ 3 (v⁻¹ * t1 * v⁻¹⁻¹) = x := by
    rw [map_mul, map_mul, inv_inv, map_inv, e1, ← hb]; group
  generalize v⁻¹ * t1 * v⁻¹⁻¹ = g0 at h0 e0
  obtain ⟨c, hcP, rfl⟩ := B.surjOn hg
  clear hb cx hx
  subst e0
  have f0 := gmap_fg_castSuccEmb_eq_one eru hρ h0.mem hx1
  have fc := gmap_fg_castSuccEmb_eq_one eru hρ (mem_Pi.2 hcP) hg1
  obtain ⟨p, hp, rfl⟩ := exists_eq_cusp_set_of_ncard_fin_four A hA0 (by
    intro h2
    have := hρ.tw 2 _ _ _ (h0.fg Fin.castSuccEmb)
    rw [h2, f0, map_one, isConj_one_left] at this
    refine fx_ne_one (fr.injOn trivial trivial ?_)
    rw [map_one, e3, K.ev_x]
    simpa only [om, yy, pow_two, mul_one, one_mul] using this)
  have kp := ((p3.on (Fin 4) a a).2 (Fin 3) Fin.castSuccEmb).2 (Fin.last 3) (by
    ext i
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    revert i; decide)
  have hcu : c ∈ PointPushingSubgroup (Fin.last 3) a := kp ▸ ⟨mem_Pi.2 hcP, fc⟩
  have h0P := mem_Pi.1 h0.mem
  have cm : c * g0 = g0 * c := B.injOn (P.mul hcP h0P) (P.mul h0P hcP) (by
    rw [map_mul, map_mul]; exact hc.eq)
  have := ((p3.cu (Fin 4) a _ p hp).1 g0 h0).2.2.1 1 one_pos c hcu (by
    rw [pow_one, cm, mul_inv_cancel_right]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  obtain ⟨m, rfl⟩ := mem_range_profinitePow_of_mem_closure this
  exact ⟨m, (K.map_profinitePow _ _ _).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
