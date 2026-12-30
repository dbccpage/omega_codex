import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {V W : X.ValuationRings} {g u s : X.Au}
def nearIdentityFilter₂ (X : ClosedCurveField p) : Filter X.Au where
  sets := {T | HyperbolicCurves.HoldsNearIdentity₃ X (· ∈ T)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, a, b⟩ l => ⟨S, a, fun s m => l (b s m)⟩
  inter_sets := fun ⟨S, a, b⟩ ⟨T, c, d⟩ => ⟨S ∪ T, a.union c, fun s m => ⟨b s (Fx_le_Fx_of_subset Set.subset_union_left m), d s (Fx_le_Fx_of_subset Set.subset_union_right m)⟩⟩
theorem eventually_nearIdentityFilter_of_near {P : X.Au → Prop} (h : HyperbolicCurves.HoldsNearIdentity₃ X P) : ∀ᶠ g in nearIdentityFilter₂ X, P g := h
theorem eventually_nearIdentityFilter_apply_eq (t : X.Ω) : ∀ᶠ g in nearIdentityFilter₂ X, g t = t := ⟨{t}, Set.finite_singleton t, fun _ => mem_Fx_singleton_iff.1⟩
theorem setOf_sum_card_le_subset_iUnion_nsmul_finite {M ι : Type} [AddCommGroup M] {T : Set M} (f : T.Finite) (d : ℕ) : {x | ∃ (s : Finset ι) (a : ι → M), s.card ≤ d ∧ (∀ i ∈ s, a i ∈ T) ∧ x = ∑ i ∈ s, a i} ⊆ ⋃ n ≤ d, n • T ∧ (⋃ n ≤ d, n • T).Finite := by
  refine ⟨?_, (Set.finite_Iic d).biUnion fun n _ => n.rec (by simp) fun n i => succ_nsmul T n ▸ i.add f⟩
  rintro _ ⟨s, a, l, m, rfl⟩
  exact Set.mem_biUnion l (Finset.sum_const T ▸ Set.finsetSum_mem_finsetSum s (fun _ => T) a m :)
open Classical in
def stabilizingCorrectionValue (A : CurveWithCusps X) (e : X.Au → ℤ_[p]) (W : X.ValuationRings) (g : X.Au) : ℤ_[p] := if h : ∃ u ∈ A.J, (u * g) • W = W then e h.choose else 0
variable (hp : p ≠ 2) (z : IsClassWithoutForm A e)
include hp z
theorem eq_zero_of_mem_J_of_smul_place_eq (v : IsPlaceTrivialOnConstants ℚ_[p] W) (j : s ∈ A.J) (q : s • W = W) : e s = 0 := by
  obtain ⟨t, ρ, b, h⟩ := exists_sheet_at_place hp A v
  obtain ⟨c, φ, l⟩ := (allClassesExpand_of_sheet hp h).2 e z.1
  exact (l1_z X.ep l.2).1.1 (z.2 _ _ _ _ _ _ l).1 s j q
theorem stabilizingCorrectionValue_eq (v : IsPlaceTrivialOnConstants ℚ_[p] W) (j : u ∈ A.J) (q : (u * g) • W = W) : stabilizingCorrectionValue A e W g = e u := by
  have h : ∃ u ∈ A.J, (u * g) • W = W := ⟨u, j, q⟩
  have := eq_zero_of_mem_J_of_smul_place_eq hp z v (mul_mem h.choose_spec.1 (inv_mem j)) (by rw [show h.choose * u⁻¹ = h.choose * g * (u * g)⁻¹ by group, mul_smul, inv_smul_eq_iff.2 q.symm, h.choose_spec.2])
  rw [z.1.1 _ h.choose_spec.1 _ (inv_mem j), vertexHom_map_inv z.1 j, add_neg_eq_zero] at this
  rw [stabilizingCorrectionValue, dif_pos h, this]
variable (fx : HyperbolicCurves.HoldsNearIdentity₃ X fun g => cj ℤ_[p] g e = e)
include fx
theorem stabilizingCorrectionValue_smul_eventuallyEq (v : IsPlaceTrivialOnConstants ℚ_[p] W) (j : s ∈ A.J) : stabilizingCorrectionValue A e (s • W) =ᶠ[nearIdentityFilter₂ X] stabilizingCorrectionValue A e W := by
  filter_upwards [eventually_nearIdentityFilter_of_near fx, eventually_nearIdentityFilter_of_near (Nr_Nm hp A), eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A v)] with g a n ⟨u, k, q⟩
  have m := (n.1 _).2 (inv_mem j)
  rw [stabilizingCorrectionValue_eq hp z v k q, stabilizingCorrectionValue_eq hp z (Pl_smul_valuationSubring v s) (mul_mem (mul_mem j k) m) (by rw [← mul_smul, show s * u * (g * s⁻¹ * g⁻¹) * g * s = s * (u * g) by group, mul_smul, q]), z.1.1 _ (mul_mem j k) _ m, z.1.1 _ j _ k,
    show e (g * s⁻¹ * g⁻¹) = e s⁻¹ from (congrFun a _).symm.trans (congrArg e (by group)), vertexHom_map_inv z.1 j, add_neg_cancel_comm]
theorem stabilizingCorrectionValue_eventuallyEq_of_mem_Sp (il : LocalInvarianceWithoutForm) {t ρ b} (h : A.AllClassesExpandOnSheet t V ρ b) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : stabilizingCorrectionValue A e W =ᶠ[nearIdentityFilter₂ X] stabilizingCorrectionValue A e V := by
  have v := h.1.2.2.2.1.2.1.1.1
  filter_upwards [eventually_nearIdentityFilter_of_near fx, eventually_nearIdentityFilter_of_near (Nr_Nm hp A), eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A v), eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A w.1.1), eventually_nearIdentityFilter_apply_eq t, eventually_nearIdentityFilter_apply_eq b] with g a n ⟨u, k, q⟩ ⟨u', k', q'⟩ ft fb
  have := il p X hp A e t V ρ b (u * g) z h (normalizes_mul₂ (normalizes_of_mem_group k) n) (by rw [cj_mul₂, a, cj_eq_self_of_mem_J z.1 k]) ((congrArg u ft).trans (mem_Fx_singleton_iff.1 (h.1.2.1 k))) q ((congrArg u fb).trans (h.1.2.2.2.1.2.2.1 u k)) W w _ (mul_mem k' (inv_mem k))
    (by rwa [mul_assoc, inv_mul_cancel_left])
  rw [z.1.1 _ k' _ (inv_mem k), vertexHom_map_inv z.1 k, add_neg_eq_zero] at this
  rw [stabilizingCorrectionValue_eq hp z v k q, stabilizingCorrectionValue_eq hp z w.1.1 k' q', this]
theorem exists_finite_stabilizingCorrectionValue_eventuallyEq (il : LocalInvarianceWithoutForm) (nh : NearbyFibres) {f} (ht : Transcendental (Qb p) f) (hJ : A.J ≤ X.PointwiseFixingSubgroup {f}) {Z} (c : IsCompact Z) : ∃ F : Set X.ValuationRings, F.Finite ∧ ∀ W ∈ X.PP f Z, ∃ V ∈ F, stabilizingCorrectionValue A e W =ᶠ[nearIdentityFilter₂ X] stabilizingCorrectionValue A e V := by
  have : ∀ V, ∃ t ρ b, IsPlaceTrivialOnConstants ℚ_[p] V → A.AllClassesExpandOnSheet t V ρ b := fun V => (em (IsPlaceTrivialOnConstants ℚ_[p] V)).elim (fun v => (exists_sheet_at_place hp A v).elim fun t ⟨_, b, h⟩ => ⟨t, _, b, fun _ => allClassesExpand_of_sheet hp h⟩) fun n => ⟨0, 0, 0, fun v => (n v).elim⟩
  choose t ρ b h using this
  choose F F1 F2 F3 using fun c => nh p X hp A f c t b (fun V => p * ρ V) ht hJ fun V v => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := (h V v.1).1
    have := Sh_and_Sp_subset_of_norm_le a4 (r := p * ρ V) (mul_ne_zero (NeZero.ne _) a4.1) (by rw [norm_mul, norm_prime_padicAlgClosure]; exact mul_le_of_le_one_left (norm_nonneg _) l2_q1.le)
    exact ⟨a1, a2, a3, this.1, fun W w => a5 W (this.2 w)⟩
  obtain ⟨T, -, hT⟩ := c.elim_nhds_subcover _ fun c _ => F3 c
  refine ⟨_, T.finite_toSet.biUnion fun c _ => F2 c, fun W w => ?_⟩
  obtain ⟨c, m, k⟩ := Set.mem_iUnion₂.1 (hT w.2.2)
  obtain ⟨V, a, s, j, q⟩ := k W ⟨w.1, w.2.1, rfl⟩
  exact ⟨V, Set.mem_biUnion m a, (stabilizingCorrectionValue_smul_eventuallyEq hp z fx w.1 j).symm.trans (stabilizingCorrectionValue_eventuallyEq_of_mem_Sp hp z fx il (h V (F1 c a).1) q)⟩
omit hp z fx
theorem pointsGiveOneSection_of_boundedOrbitCompactness (zw : FixedClassesHaveNoForm) (cp : BoundedOrbitCompactness) (il : LocalInvarianceWithoutForm) (rc : SumsOverFibres) (ry : OnePoleHighOrderZero) (nh : NearbyFibres) : PointsGiveOneSection := by
  classical
  intro p _ X hp A e he fx V V' v v'
  have z := zw p X hp A e he fx
  suffices h : stabilizingCorrectionValue A e V' =ᶠ[nearIdentityFilter₂ X] stabilizingCorrectionValue A e V from h.mono fun g h q u j k => by rw [← stabilizingCorrectionValue_eq hp z v' j k, h, stabilizingCorrectionValue_eq hp z v (one_mem _) (by rwa [one_mul]), map_one_eq_zero_of_hom he]
  by_cases nc : ∀ s ∈ A.J, s • V ≠ V'
  swap
  · push Not at nc
    obtain ⟨s, j, rfl⟩ := nc
    exact stabilizingCorrectionValue_smul_eventuallyEq hp z fx v j
  obtain ⟨d, ry⟩ := ry p X hp A
  obtain ⟨t, ht, hJ⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨S, fS, hS⟩ := (eventually_nearIdentityFilter_apply_eq t).and ((eventually_nearIdentityFilter_of_near (Nr_Nm hp A)).and (eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A v')))
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer v fS
  have jt s (j : s ∈ A.J) := mem_Fx_insert_Cs_iff.1 (hJ j)
  obtain ⟨F, fF, hF⟩ := exists_finite_stabilizingCorrectionValue_eventuallyEq hp z fx il nh ht (fun s j => mem_Fx_singleton_iff.2 (jt s j).1) (cp p hp U (d + 1))
  obtain ⟨F', fF', hF'⟩ := exists_finite_stabilizingCorrectionValue_eventuallyEq hp z fx il nh (f := t⁻¹) (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s j => mem_Fx_singleton_iff.2 (by rw [map_inv₀, (jt s j).1])) (cp p hp U (d + 1))
  let D (W : X.ValuationRings) : (nearIdentityFilter₂ X).Germ ℤ_[p] := (stabilizingCorrectionValue A e V : (nearIdentityFilter₂ X).Germ ℤ_[p]) - stabilizingCorrectionValue A e W
  have key (N : ℕ) : ∃ k ≥ N, -(k • D V') ∈ ⋃ n ≤ d, n • (D '' (F ∪ F')) := by
    obtain ⟨f, k, tf, jf, f0, po, le, e1, e2, sc⟩ := ry V V' v v' nc N
    set G := X.PointwiseFixingSubgroup (insert f X.ConstantField₃)
    have : (A.J.subgroupOf G).FiniteIndex := ⟨((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 f A.J tf (l1_le jf) (l1_cs A).2).1⟩
    have := Fintype.ofFinite (G ⧸ A.J.subgroupOf G)
    let q (i : G ⧸ A.J.subgroupOf G) : X.Au := i.out
    have qs (s : G) i : (q i)⁻¹ * s ∈ A.J ↔ i = s := (QuotientGroup.eq (s := A.J.subgroupOf G) (a := i.out) (b := s)).symm.trans (by rw [QuotientGroup.out_eq'])
    let I := Finset.univ.filter fun i => ∃ s ∈ A.J, s • V' = (q i)⁻¹ • V'
    have cI : k ≤ I.card := by
      rw [← e1, ← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective (fun x => ⟨Subgroup.quotientSubgroupOfEmbeddingOfLE A.J inf_le_left x, ?_⟩) fun x y h => (Subgroup.quotientSubgroupOfEmbeddingOfLE A.J inf_le_left).injective (congrArg Subtype.val h)
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, (qs ⟨s, s.2.1⟩ _).2 rfl, by rw [mul_smul, show s.1 • V' = V' from s.2.2]; rfl⟩
    have cC : Iᶜ.card ≤ d := by
      have : Fintype.card (G ⧸ A.J.subgroupOf G) ≤ k + d := Nat.card_eq_fintype_card.ge.trans e2
      rw [Finset.card_compl]; omega
    have pw i := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem i.out.2 : (q i)⁻¹ ∈ G) f0
    have ob i {τ} (a : ∀ s : X.Au, s t = t → s τ = τ) (m : τ ∈ (q i)⁻¹ • V') : {y | ∃ σ ∈ U, σ (X.ev ((q i)⁻¹ • V') τ) = y}.encard ≤ (d + 1 : ℕ) := by
      refine (Set.encard_le_encard (t := insert (X.ev V' τ) ((fun j => X.ev ((q j)⁻¹ • V') τ) '' (Iᶜ : Finset _))) ?_).trans ((Set.encard_insert_le _ _).trans (by
        push_cast; gcongr; exact (Set.encard_image_le _ _).trans (by rw [← Finset.coe_compl, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast cC)))
      rintro _ ⟨σ, u, rfl⟩
      obtain ⟨g, gs, gv, rfl⟩ := hU σ u
      obtain ⟨gt, gn, gp⟩ := hS g gs
      obtain ⟨c, hc⟩ := sc g gn gv gp
      have c0 : c ≠ 0 := fun x => tf (by simpa [show f = 0 by simpa [x] using hc] using isAlgebraic_zero)
      have w := Pl_smul_valuationSubring (pw i).1 g
      obtain ⟨s, sg, sv⟩ := exists_smul_eq_of_mem_PP_singleton tf (V := g • (q i)⁻¹ • V') (And.intro w ((mem_and_ev_eq_iff_valuation_sub_c_lt_one w).2 (by
        have := (valuation_smul_apply_lt_one_iff (s := g)).2 ((ev_eq_zero_iff_valuation_lt_one (pw i).1 (pw i).2.1).1 (pw i).2.2)
        rwa [hc, map_mul, valuation_c_eq_one w c0, one_mul, ← sub_zero f, ← map_zero X.c] at this))) f0
      have ev {W s} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : τ ∈ W) (j : s ∈ A.J) : τ ∈ s • W ∧ X.ev (s • W) τ = X.ev W τ := ⟨a s (jt s j).1 ▸ apply_mem_smul_valuationSubring_iff.2 m, by rw [← ev_smul_apply_of_fixes_c w (jt s j).2 m, a s (jt s j).1]⟩
      have E := ev w (a g gt ▸ apply_mem_smul_valuationSubring_iff.2 m) ((qs ⟨s, sg⟩ _).2 rfl)
      rw [mul_smul, sv] at E
      rw [← ev_smul_apply_eq_res_ev (pw i).1 g m, a g gt, ← E.2]
      by_cases o : ((⟨s, sg⟩ : G) : G ⧸ A.J.subgroupOf G) ∈ I
      · obtain ⟨-, r, j, x⟩ := Finset.mem_filter.1 o
        exact .inl (by rw [← (ev (pw _).1 E.1 (inv_mem j)).2, ← x, inv_smul_smul])
      · exact .inr ⟨_, Finset.mem_compl.2 o, rfl⟩
    refine ⟨_, le.trans cI, (setOf_sum_card_le_subset_iUnion_nsmul_finite ((fF.union fF').image D) d).1 ⟨Iᶜ, fun i => D ((q i)⁻¹ • V'), cC, fun i _ => ?_, neg_eq_of_add_eq_zero_right ?_⟩⟩
    · have r {F₀} (l : F₀ ⊆ F ∪ F') (h : ∃ V ∈ F₀, stabilizingCorrectionValue A e ((q i)⁻¹ • V') =ᶠ[nearIdentityFilter₂ X] stabilizingCorrectionValue A e V) : D ((q i)⁻¹ • V') ∈ D '' (F ∪ F') := h.elim fun Y y => ⟨Y, l y.1, congrArg (HSub.hSub _) (Germ.coe_eq.2 y.2.symm)⟩
      by_cases o : t ∈ (q i)⁻¹ • V' ∧ ‖X.ev ((q i)⁻¹ • V') t‖ ≤ 1
      · exact r Set.subset_union_left (hF _ ⟨(pw i).1, o.1, o.2, ob i (fun _ h => h) o.1⟩)
      · have : t⁻¹ ∈ (q i)⁻¹ • V' ∧ ‖X.ev ((q i)⁻¹ • V') t⁻¹‖ ≤ 1 := (em (t ∈ (q i)⁻¹ • V')).elim (fun m => have l := not_le.1 fun l => o ⟨m, l⟩
          (inv_mem_and_ev_inv (pw i).1 m (norm_pos_iff.1 (one_pos.trans l))).imp_right fun h => by rw [h, norm_inv]; exact inv_le_one_of_one_le₀ l.le) fun m => (inv_mem_and_ev_inv_eq_zero_of_notMem (pw i).1 m).imp_right fun h => by simp [h]
        exact r Set.subset_union_right (hF' _ ⟨(pw i).1, this.1, this.2, ob i (fun s h => by rw [map_inv₀, h]) this.1⟩)
    · obtain ⟨Y, y⟩ := PP_singleton_nonempty (t := f⁻¹) (fun a => tf (IsAlgebraic.inv_iff.1 a)) 0
      have yf : f ∉ Y := by simpa [show f ≠ 0 from fun x => tf (x ▸ isAlgebraic_zero)] using Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one y.1 y.2.1).1 y.2.2)
      have py i := Pl_smul_valuationSubring y.1 (q i)⁻¹
      have R : ∑ i, stabilizingCorrectionValue A e ((q i)⁻¹ • V') =ᶠ[nearIdentityFilter₂ X] ∑ i, stabilizingCorrectionValue A e ((q i)⁻¹ • Y) := by
        filter_upwards [eventually_nearIdentityFilter_of_near (rc p X hp A e f _ q V' Y z tf jf (fun i => i.out.2) (fun s m => ⟨_, (qs ⟨s, m⟩ _).2 rfl, fun i => (qs ⟨s, m⟩ i).1⟩) v' y.1), eventually_all.2 fun i => eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A (pw i).1), eventually_all.2 fun i => eventually_nearIdentityFilter_of_near (Nr_exists_mul_smul_place_eq hp A (py i))] with g a b c
        choose u u1 u2 using b
        choose w w1 w2 using c
        simpa only [Finset.sum_apply, fun i => stabilizingCorrectionValue_eq hp z (pw i).1 (u1 i) (u2 i), fun i => stabilizingCorrectionValue_eq hp z (py i) (w1 i) (w2 i)] using a u w fun i => ⟨u1 i, w1 i, u2 i, w2 i⟩
      rw [← Finset.sum_const, Finset.sum_congr rfl fun i m => show D V' = D ((q i)⁻¹ • V') from (Finset.mem_filter.1 m).2.elim fun s j => j.2 ▸ congrArg (HSub.hSub _) (Germ.coe_eq.2 (stabilizingCorrectionValue_smul_eventuallyEq hp z fx v' j.1).symm), Finset.sum_add_sum_compl, Finset.sum_sub_distrib, sub_eq_zero]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((map_sum (Germ.coeAddHom (M := ℤ_[p]) (nearIdentityFilter₂ X)) _ _).symm.trans ((Germ.coe_eq.2 R.symm).trans (map_sum (Germ.coeAddHom (M := ℤ_[p]) (nearIdentityFilter₂ X)) _ _)))
      obtain ⟨s, j, x⟩ := po _ (py i) fun m => yf (by rwa [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, (mem_Fx_insert_Cs_iff.1 i.out.2).1] at m)
      exact x ▸ Germ.coe_eq.2 (stabilizingCorrectionValue_smul_eventuallyEq hp z fx v j).symm
  obtain ⟨k, -, k', -, ne, h⟩ := (Nat.frequently_atTop_iff_infinite.1 (frequently_atTop.2 key)).exists_ne_map_eq_of_mapsTo (f := fun k => -(k • D V')) (fun _ m => m) (setOf_sum_card_le_subset_iUnion_nsmul_finite (ι := Unit) ((fF.union fF').image D) d).2
  refine (Germ.coe_eq.1 (show ((k • (stabilizingCorrectionValue A e V - stabilizingCorrectionValue A e V') : X.Au → ℤ_[p]) : (nearIdentityFilter₂ X).Germ ℤ_[p]) = (k' • (stabilizingCorrectionValue A e V - stabilizingCorrectionValue A e V') : X.Au → ℤ_[p]) from neg_injective h)).mono fun g h => ?_
  exact Eq.symm (by simpa [ne, sub_eq_zero] using h)
end ProPGrothendieck.CurvesOverTowers
