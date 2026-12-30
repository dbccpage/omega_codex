import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.PlaceStabilizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Faithful
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnPlaces

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {T : PreAtEveryPrime A} {ac : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK}

theorem extended_mv_self_iff_mem_cyc_conj_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) {c : Fin X.n} {t : X.F}
    (hb : ∃! O : Place (Qb p) T.KK, ∃ d ∈ Cyc (t * X.x c * t⁻¹), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O)
    {O : Place (Qb p) T.KK} {d : X.F} (hdI : d ∈ Cyc (t * X.x c * t⁻¹)) (hd1 : d ≠ 1) (hd : T.MapsPlaceTo₃ d O O)
    (j : X.F) : e3_Mv_atEveryPrime T ac j O O ↔ j ∈ Cyc (t * X.x c * t⁻¹) := by
  have hd' := (mv_iff_mem_and_extended_mv_atEveryPrime h d O O).1 hd
  constructor
  · intro hj
    have hmal := (hC X A ⊤ isOpen_univ).1
    obtain ⟨m, hm, hmD⟩ := e3_pow_mem h.opn (j * d * j⁻¹)
    have hu1 : (j * d * j⁻¹) ^ m ≠ 1 := fun e => hd1 (by
      have := eq_one_of_pow_eq_one_surface_atEveryPrime hGi X hm e
      rwa [mul_inv_eq_one, mul_eq_left] at this)
    have hu : T.MapsPlaceTo₃ ((j * d * j⁻¹) ^ m) O O :=
      (mv_iff_mem_and_extended_mv_atEveryPrime h _ O O).2 ⟨hmD, e3_mv_pow_atEveryPrime (e3_mv_mul_atEveryPrime (e3_mv_mul_atEveryPrime hj hd'.2) (e3_mv_inv_atEveryPrime hj)) m⟩
    obtain ⟨c0, t0, h0⟩ := exists_cusp_mem_cyc_conj_of_mv_self_atEveryPrime O
    obtain ⟨rfl, k1⟩ := hmal c c0 t t0 d hd1 hdI (h0 d hd)
    have hu2 : (j * d * j⁻¹) ^ m ∈ Cyc ((j * t) * X.x c * (j * t)⁻¹) := by
      have := e3_cyc_conj_atEveryPrime j hdI
      rw [show j * (t * X.x c * t⁻¹) * j⁻¹ = (j * t) * X.x c * (j * t)⁻¹ by group] at this
      exact Subgroup.pow_mem _ this m
    obtain ⟨-, k2⟩ := hmal c c t0 (j * t) _ hu1 (h0 _ hu) hu2
    have k3 := e3_cyc_conj_atEveryPrime t (Subgroup.mul_mem _ k1 k2)
    rwa [show t * (t⁻¹ * t0 * (t0⁻¹ * (j * t))) * t⁻¹ = j by group] at k3
  · intro hj
    obtain ⟨O', hO'⟩ := e3_mv_ex_atEveryPrime h j O
    have k := e3_mv_mul_atEveryPrime (e3_mv_mul_atEveryPrime hO' hd'.2) (e3_mv_inv_atEveryPrime hO')
    rw [e3_cyc_comm_atEveryPrime hj hdI, mul_inv_cancel_right] at k
    have e : O' = O := hb.unique ⟨d, hdI, hd1, (mv_iff_mem_and_extended_mv_atEveryPrime h d _ _).2 ⟨hd'.1, k⟩⟩ ⟨d, hdI, hd1, hd⟩
    rwa [e] at hO'

def e3_B_atEveryPrime (T : PreAtEveryPrime A) : Prop := ∀ (c : Fin X.n) (t : X.F),
    ∃! O : Place (Qb p) T.KK, ∃ d ∈ Cyc (t * X.x c * t⁻¹), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O

theorem existsUnique_place_extended_stabilizer_eq_cyc_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T) (c : Fin X.n)
    (t : X.F) : ∃! O : Place (Qb p) T.KK, ∀ d, e3_Mv_atEveryPrime T ac d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨O, d, hdI, hd1, hd⟩ := (hb c t).exists
  refine ⟨O, extended_mv_self_iff_mem_cyc_conj_atEveryPrime hGi hC h (hb c t) hdI hd1 hd, fun O' hO' => ?_⟩
  exact (hb c t).unique ⟨d, hdI, hd1, (mv_iff_mem_and_extended_mv_atEveryPrime h d _ _).2 ⟨hd.1, (hO' d).2 hdI⟩⟩ ⟨d, hdI, hd1, hd⟩

theorem extended_stabilizer_trivial_or_eq_cyc_conj_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T)
    (O : Place (Qb p) T.KK) : (∀ d, e3_Mv_atEveryPrime T ac d O O → d = 1) ∨
      ∃ (c : Fin X.n) (t : X.F), ∀ d, e3_Mv_atEveryPrime T ac d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
  by_cases h1 : ∀ d, e3_Mv_atEveryPrime T ac d O O → d = 1
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨d, hd, hd1⟩ := h1
    obtain ⟨m, hm, hmD⟩ := e3_pow_mem h.opn d
    have hu : T.MapsPlaceTo₃ (d ^ m) O O := (mv_iff_mem_and_extended_mv_atEveryPrime h _ O O).2 ⟨hmD, e3_mv_pow_atEveryPrime hd m⟩
    obtain ⟨c, t, h0⟩ := exists_cusp_mem_cyc_conj_of_mv_self_atEveryPrime O
    exact ⟨c, t, extended_mv_self_iff_mem_cyc_conj_atEveryPrime hGi hC h (hb c t) (h0 _ hu) (fun e => hd1 (eq_one_of_pow_eq_one_surface_atEveryPrime hGi X hm e)) hu⟩

theorem exists_finset_ramified_place_representatives_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T) :
    ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 → e3_Mv_atEveryPrime T ac d O O →
      ∃ O0 ∈ S, ∃ t : X.F, e3_Mv_atEveryPrime T ac t O0 O := by
  classical
  choose β hβ using fun c => (existsUnique_place_extended_stabilizer_eq_cyc_atEveryPrime hGi hC h hb c 1).exists
  refine ⟨Finset.univ.image β, fun O d hd1 hd => ?_⟩
  rcases extended_stabilizer_trivial_or_eq_cyc_conj_atEveryPrime hGi hC h hb O with h1 | ⟨c, t, h1⟩
  · exact absurd (h1 d hd) hd1
  · obtain ⟨O', hO'⟩ := e3_mv_ex_atEveryPrime h t (β c)
    refine ⟨β c, Finset.mem_image_of_mem _ (Finset.mem_univ c), t, ?_⟩
    have e : O' = O := by
      refine (existsUnique_place_extended_stabilizer_eq_cyc_atEveryPrime hGi hC h hb c t).unique (fun u => ⟨fun hu => ?_, fun hu => ?_⟩) h1
      · have k := e3_cyc_conj_atEveryPrime t ((hβ c _).1 (e3_mv_mul_atEveryPrime (e3_mv_inv_atEveryPrime hO') (e3_mv_mul_atEveryPrime hu hO')))
        rwa [show t * (t⁻¹ * (u * t)) * t⁻¹ = u by group,
          show t * (1 * X.x c * 1⁻¹) * t⁻¹ = t * X.x c * t⁻¹ by group] at k
      · have k := e3_cyc_conj_atEveryPrime t⁻¹ hu
        rw [show t⁻¹ * (t * X.x c * t⁻¹) * t⁻¹⁻¹ = 1 * X.x c * 1⁻¹ by group] at k
        have k2 := e3_mv_mul_atEveryPrime (e3_mv_mul_atEveryPrime hO' ((hβ c _).2 k)) (e3_mv_inv_atEveryPrime hO')
        rwa [show t * (t⁻¹ * u * t⁻¹⁻¹) * t⁻¹ = u by group] at k2
    rwa [e] at hO'

theorem exists_extended_stabilizer_le_cyc_conj_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T)
    (O : Place (Qb p) T.KK) :
    ∃ (c : Fin X.n) (t : X.F), ∀ d, e3_Mv_atEveryPrime T ac d O O → d ∈ Cyc (t * X.x c * t⁻¹) := by
  rcases extended_stabilizer_trivial_or_eq_cyc_conj_atEveryPrime hGi hC h hb O with h1 | ⟨c, t, h1⟩
  · obtain ⟨c, t, -⟩ := exists_cusp_mem_cyc_conj_of_mv_self_atEveryPrime O
    exact ⟨c, t, fun d hd => by rw [h1 d hd]; exact one_mem _⟩
  · exact ⟨c, t, fun d hd => (h1 d).1 hd⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
