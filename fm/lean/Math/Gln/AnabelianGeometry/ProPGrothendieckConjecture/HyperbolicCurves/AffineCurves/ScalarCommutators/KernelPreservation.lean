import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.LinearIndependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.Scalars

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem nearOne_inter {R R' : X.Au → Prop} (h : HoldsNearIdentity₃ X R) (h' : HoldsNearIdentity₃ X R') : HoldsNearIdentity₃ X fun s => R s ∧ R' s := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨S', f', h'⟩ := h'
  exact ⟨S ∪ S', f.union f', fun s hs => ⟨h s (Fx_antitone Set.subset_union_left hs), h' s (Fx_antitone Set.subset_union_right hs)⟩⟩
theorem nearOne_forall_finite {I : Type} [Finite I] {R : I → X.Au → Prop} (h : ∀ i, HoldsNearIdentity₃ X (R i)) : HoldsNearIdentity₃ X fun s => ∀ i, R i s := by
  choose S f h using h
  exact ⟨⋃ i, S i, Set.finite_iUnion f, fun s hs i => h i s (Fx_antitone (Set.subset_iUnion S i) hs)⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem form_comp_eq_zero_iff (co : RestrictionCompositionFormRules) (sl : SL) (we : WeightsZeroAndOne₂) (hp : p ≠ 2) (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (O : OpenNormalSubgroup Q) (ch : SubgroupLayerCondition O.toSubgroup) (Z : Submodule ℂ_[p] (Q → ℂ_[p]))
    (hZ : ∀ c ∈ Z, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c) {n : MulAut Q} (cn : Continuous n)
    (st : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ (∀ c ∈ Z, galoisRingHom₂ (X.res s) ∘ c ∘ (κ⁻¹ : MulAut Q) ∈ Z) ∧ ∃ a, ∀ c ∈ Z, ∀ u ∈ O, c ((κ * n * κ⁻¹ * n⁻¹) u) = a * c u)
    (h0 : ∃ c ∈ Z, A.bz 1 c = 0 ∧ ∃ u ∈ O, c u ≠ 0) (h1 : ∃ c ∈ Z, A.bz 1 c ≠ 0) : ∀ c ∈ Z, A.bz 1 (c ∘ n) = 0 ↔ A.bz 1 c = 0 := by
  classical
  obtain ⟨m, k, e, l, G, li, lw, he, hl, ex⟩ := we p X hp Q A tg O
  have C := (co p X hp _ _ _ Q _ A.mp O.toOpenSubgroup).2 1
  let b : Fin m ⊕ Fin k → Q → ℂ_[p] := Sum.elim e l
  let w : Fin m ⊕ Fin k → ℤ := Sum.elim 0 (-1)
  let R : (Q → ℂ_[p]) → (Fin m ⊕ Fin k → ℂ_[p]) → Prop := fun c v => ∀ u ∈ O, c u = ∑ i, v i * b i u
  have zb : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (b i) := fun i => i.rec (fun i => (he i).1.1) fun i => (hl i).1.1
  have rx : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c → ∃ v, R c v := fun c z => by
    obtain ⟨a, ha, -⟩ := ex c z
    exact ⟨Sum.elim a.1 a.2, fun u hu => by rw [ha u hu, Fintype.sum_sum_type]; rfl⟩
  have r0 : ∀ v, R 0 v → v = 0 := fun v h => by
    have := (ex 0 (d1_zero _)).unique (y₁ := (v ∘ .inl, v ∘ .inr)) (y₂ := 0) (fun u hu => by rw [h u hu, Fintype.sum_sum_type]; rfl) (by simp)
    funext i
    exact i.rec (congrFun (congrArg Prod.fst this)) (congrFun (congrArg Prod.snd this))
  have rl : ∀ c v c' v' (a a' : ℂ_[p]), R c v → R c' v' → R (a • c + a' • c') (a • v + a' • v') := fun c v c' v' a a' h h' u hu => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h u hu, h' u hu, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  have mn : ∀ {κ : MulAut Q}, Continuous κ → ∀ u ∈ O, κ u ∈ O := fun h u => (ch _ h u).2
  choose F hF using fun i => rx _ (zc_comp_mulAut_of_mapsTo (zb i) cn (mn cn))
  have rF : ∀ c v, R c v → R (c ∘ n) ((Matrix.of F)ᵀ *ᵥ v) := fun c v h u hu => by
    have := fun i => hF i u hu
    simp only [Function.comp] at this
    simp only [Function.comp, h _ (mn cn u hu), this, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have bs : ∀ (v : Fin m ⊕ Fin k → ℂ_[p]) (T : Finset _), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (∑ i ∈ T, v i • b i) ∧ A.bz 1 (∑ i ∈ T, v i • b i) = ∑ i ∈ T, v i • A.bz 1 (b i) := fun v T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨d1_zero _, by simpa using (C 0 (d1_zero _)).2.1 1 0 (d1_zero _)⟩
    | cons i T _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih.2]; exact ⟨d1_lin _ (zb i) ih.1, (C _ (zb i)).2.1 _ _ ih.1⟩
  have rb : ∀ c v, R c v → (A.bz 1 c = 0 ↔ ∀ i, w i ≠ 0 → v i = 0) := fun c v h => by
    have e1 : A.bz 1 c = fun V : A.P => ∑ i, v (.inr i) * X.ev V.1 (G i) := by
      rw [← show A.bz 1 _ = A.bz 1 c from (C _ (bs v Finset.univ).1).1 1 c (fun _ _ => rfl) fun u hu => by rw [h u hu, Finset.sum_apply]; rfl, (bs v _).2]
      funext V
      simp [b, Finset.sum_apply, (he _).2, (hl _).2]
    rw [e1]
    refine ⟨fun h i => i.rec (fun i n => (n rfl).elim) fun i _ => congrFun (eq_zero_of_sum_eval_eq_zero hp A.mp.rc.1 A.mp.rc.2.1 li
      (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) (congrFun h)) i, fun h => funext fun V => Finset.sum_eq_zero fun i _ => ?_⟩
    rw [h (.inr i) (by simp [w]), zero_mul]
  let W : Submodule ℂ_[p] _ := Submodule.ofLinearComb {v | ∃ c ∈ Z, R c v} ⟨0, 0, Z.zero_mem, by simp [R]⟩ fun v ⟨c, z, h⟩ v' ⟨c', z', h'⟩ a a' =>
    ⟨_, Z.add_mem (Z.smul_mem a z) (Z.smul_mem a' z'), rl _ _ _ _ a a' h h'⟩
  obtain ⟨S, fS, hS⟩ := nearOne_inter st (nearOne_inter (nearOne_forall_finite fun i => (he i).1.2) (nearOne_forall_finite fun i => (hl i).1.2))
  obtain ⟨V, hV⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer hV.1 fS
  have key := mulVec_weight_zero_iff sl hp U w (fun i => i.rec (fun _ => Or.inl rfl) fun _ => Or.inr rfl) W (Matrix.of F)ᵀ ?_ ?_ ?_ ?_
  · intro c z
    obtain ⟨v, h⟩ := rx c (hZ c z)
    rw [rb c v h, rb _ _ (rF c v h)]
    exact key v ⟨c, z, h⟩
  · rintro v ⟨c, z, h⟩ e
    refine r0 v fun u hu => ?_
    have := rF c v h _ (mn (continuous_mulAut_inv₃ cn) u hu)
    rw [e] at this
    rw [← h u hu]
    simpa using this.symm
  · intro σ hσ
    obtain ⟨s, hs, -, rfl⟩ := hU σ hσ
    obtain ⟨⟨κ, ga, sz, a, ha⟩, w0, w1⟩ := hS s hs
    have ra : ∀ c v, R c v → R (galoisRingHom₂ (X.res s) ∘ c ∘ (κ⁻¹ : MulAut Q)) (weightTwistedAction w (X.res s) v) := fun c v h u hu => by
      have hu' := mn (continuous_mulAut_inv₃ ga.1) u hu
      simp only [Function.comp, h _ hu', map_sum, map_mul, weightTwistedAction]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ne := character_ne_zero₂ (X.res s)
      rcases i with i | i
      · have := w0 i κ ga _ hu'
        rw [MulAut.apply_inv_self, pow_zero, one_mul, smul_eq_galoisRingHom] at this
        simp [w, b, this]
      · have := w1 i κ ga _ hu'
        rw [MulAut.apply_inv_self, pow_one, smul_eq_galoisRingHom] at this
        change l i u = cyclotomicCharValue₂ (X.res s) * _ at this
        simp only [w, b, this, Sum.elim_inr, Pi.neg_apply, Pi.one_apply, zpow_neg, zpow_one]
        field_simp
    refine ⟨fun v ⟨c, z, h⟩ => ⟨_, sz c z, ra c v h⟩, a, fun v ⟨c, z, h⟩ => ?_⟩
    have := r0 _ fun u hu => Eq.trans ?_ (rl _ _ _ _ 1 (-a) (ra _ _ (rF c v h)) (rF _ _ (ra c v h)) u hu)
    · rwa [one_smul, neg_smul, add_neg_eq_zero] at this
    · have := ha _ (sz c z) _ (mn cn u hu)
      simp only [Function.comp, MulAut.mul_apply, MulAut.inv_apply_self] at this
      simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, Pi.zero_apply]
      ring
  · obtain ⟨c, z, e, u, hu, ne⟩ := h0
    obtain ⟨v, h⟩ := rx c (hZ c z)
    exact ⟨v, ⟨c, z, h⟩, fun e => ne (by simp [h u hu, e]), (rb c v h).1 e⟩
  · obtain ⟨c, z, e⟩ := h1
    obtain ⟨v, h⟩ := rx c (hZ c z)
    refine ⟨v, ⟨c, z, h⟩, ?_⟩
    by_contra n
    exact e ((rb c v h).2 fun i a => by_contra fun b => n ⟨i, a, b⟩)
end ProPGrothendieck.HyperbolicCurves
