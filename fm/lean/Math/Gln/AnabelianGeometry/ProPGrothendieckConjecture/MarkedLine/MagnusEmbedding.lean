import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MagnusGroupProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MagnusProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Centralizers

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
theorem magnusEmbeddingsExist_of_marksGenerate : PW → MarksGenerate → NoncommPowerSeriesSubstitution → MagnusEmbeddingsExist := by
  intro _ gn ev p hp Q _ _ _ _ _ _ n x mk pp
  obtain ⟨dn, un⟩ := gn p Q n x mk pp
  obtain ⟨e1, e2, e3⟩ := ev p n
  have ex : ∀ o, ∃ μ : Q →* NoncommPowerSeries p n, Continuous μ ∧ (∀ q, μ q [] = 1) ∧ ∀ i ≠ o, μ (x i) = 1 + X i := fun o => by
    let η : Fin n → magnusGroup₂ p n := fun i => ⟨(e3 (1 + X i) (by simp)).unit, show (1 + X i : NoncommPowerSeries p n) [] = 1 by simp⟩
    obtain ⟨a, -, b, -, h⟩ := exists_prod_ofFn_update_eq_mul_mul η o ⊤ fun _ _ => trivial
    obtain ⟨t, ⟨tc, tx⟩, -⟩ := un (magnusGroup₂ p n) magnusGroup_openSubgroup_index_eq_prime_pow (Function.update η o (a⁻¹ * b⁻¹)) (by simp [h])
    refine ⟨(Units.coeHom _).comp ((magnusGroup₂ p n).subtype.comp t), Units.continuous_val.comp (continuous_subtype_val.comp tc), fun q => (t q).2, fun i hi => ?_⟩
    have : t (x i) = η i := (congrFun tx i).trans (Function.update_of_ne hi _ _)
    simp [this, η]
  choose μ mc m1 mx using ex
  refine ⟨μ, fun o => ?_⟩
  have mo : ∀ q w, o ∈ w → μ o q w = 0 := fun q w hw => by
    rw [continuous_hom_ext_of_marks_ne mk.2.1 dn o (μ o) ((dropLetterHom o).comp (μ o)) (mc o) ((continuous_dropLetterHom o).comp (mc o)) (fun i hi => noncommSeries_ext fun v => ?_) q]
    · exact if_pos hw
    · show _ = if o ∈ v then 0 else μ o (x i) v
      split_ifs with h
      · rw [mx o i hi, noncommSeries_add_apply, one_apply, X_apply, if_neg (List.ne_nil_of_mem h), if_neg (by rintro rfl; exact hi (List.mem_singleton.1 h).symm), add_zero]
      · rfl
  have ml : ∀ i, ∃ l, IsMarkDifferenceCharacter p x i o l ∧ ∀ q, μ o q [i] = (l q).toAdd := fun i => by
    let l : Q →* Multiplicative ℤ_[p] := .mk' (fun q => .ofAdd (μ o q [i])) fun a b => by
      rw [← ofAdd_add, map_mul, mul_cons]; simp [m1, add_comm]
    refine ⟨l, ⟨(continuous_noncommSeries_apply [i]).comp (mc o), ?_⟩, fun _ => rfl⟩
    have k : ∀ m ≠ o, (l (x m)).toAdd - ((if m = i then 1 else 0) - if m = o then 1 else 0) = 0 := fun m hm => by
      simp [l, mx o m hm, hm, X_apply, eq_comm]
    have s := congrArg (fun q => (l q).toAdd) mk.2.1
    simp only [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, map_one, toAdd_one, Function.comp] at s
    have t := Fintype.sum_eq_single o k
    rw [Finset.sum_sub_distrib, s, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_self, sub_self] at t
    intro m
    rw [← sub_eq_zero]
    by_cases hm : m = o
    exacts [hm ▸ t.symm, k m hm]
  have ms : ∀ o' (c : Q →* Q) (la : ℤ_[p]), Continuous c → ∃ S : NoncommPowerSeries p n →ₐ[ℤ_[p]] NoncommPowerSeries p n, Continuous S ∧ (∀ q, S (μ o q) = μ o' (c q)) ∧ (∀ j, ∀ f ∈ J p n j, S f ∈ J p n j) ∧
      ((∀ i ≠ o, μ o' (c (x i)) - 1 - la • X i ∈ J p n 2) → ∀ j, ∀ f ∈ J p n j, S f - la ^ j • f ∈ J p n (j + 1)) := fun o' c la cc => by
    obtain ⟨S, sc, sx, sj, sl⟩ := e1 (fun i => if i = o then la • X i else μ o' (c (x i)) - 1) fun i => J_one.2 (by split_ifs <;> simp [m1])
    refine ⟨S, sc, continuous_hom_ext_of_marks_ne mk.2.1 dn o ((S : NoncommPowerSeries p n →* NoncommPowerSeries p n).comp (μ o)) ((μ o').comp c) (sc.comp (mc o)) ((mc o').comp cc) fun i hi => by simp [mx o i hi, sx, hi],
      sj, fun h => sl la fun i => ?_⟩
    split_ifs with hi
    exacts [by simp, h i hi]
  have me : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t : Q →* P, IsLocallyConstant t →
      ∃ (ev : NoncommPowerSeries p n →+* MonoidAlgebra (ZMod p) P) (N : ℕ), (∀ q, ev (μ o q) = MonoidAlgebra.single (t q) 1) ∧ ∀ f ∈ J p n N, ev f = 0 := fun P _ _ hP t tc => by
    obtain ⟨N, hN⟩ := exists_prod_single_sub_one_eq_zero_of_isPGroup p P hP
    let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
    obtain ⟨E, ex, ej⟩ := e2 (MonoidAlgebra (ZMod p) P) (fun i => .single (t (x i)) 1 - 1) N fun w hw => by
      simpa [Function.comp_def] using hN (w.map (t ∘ x)) (by simpa using hw)
    let _ : TopologicalSpace (MonoidAlgebra (ZMod p) P) := ⊥
    have : DiscreteTopology (MonoidAlgebra (ZMod p) P) := ⟨rfl⟩
    have ec := continuous_ringHom_of_vanishes_on_lengthIdeal (by rw [← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero]) E.toRingHom N ej
    exact ⟨E.toRingHom, N, continuous_hom_ext_of_marks_ne mk.2.1 dn o ((E : NoncommPowerSeries p n →* _).comp (μ o)) ((MonoidAlgebra.of _ _).comp t) (ec.comp (mc o)) (tc.comp (MonoidAlgebra.of (ZMod p) P)).continuous
      fun i hi => by simp [mx o i hi, ex], ej⟩
  refine ⟨mc o, (injective_iff_map_eq_one _).2 fun q hq => ?_, m1 o, mx o, mo, ml, fun o' c cc => ?_, fun c la ⟨cc, u, hu⟩ => ?_, me⟩
  · by_contra h
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q)) (Ne.symm h)
    obtain ⟨e, he⟩ := pp N.toOpenSubgroup
    obtain ⟨E, -, hE, -⟩ := me (Q ⧸ N.toSubgroup) (.of_card he) (QuotientGroup.mk' _) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
    have := (hE q).symm.trans ((congrArg E (hq.trans (map_one _).symm)).trans (hE 1))
    exact hN ((QuotientGroup.eq_one_iff q).1 (MonoidAlgebra.of_injective (R := ZMod p) this)) rfl
  · obtain ⟨S, a, b, d, -⟩ := ms o' c 0 cc
    exact ⟨S, a, b, d⟩
  · obtain ⟨S, a, b, -, d⟩ := ms o c.toMonoidHom la cc
    refine ⟨S, a, b, d fun i hi w hw => ?_⟩
    match w, hw with
    | [], _ => simp [m1]
    | [j], _ =>
      obtain ⟨l, ⟨lc, lv⟩, hl⟩ := ml j
      have := toAdd_map_eq_mul_of_padicPow (hu i) lc
      rw [map_mul l, map_mul l, map_inv l, inv_mul_cancel_comm, lv] at this
      simp [hl, this, hi, X_apply, eq_comm]
end ProPGrothendieck.MarkedLine
