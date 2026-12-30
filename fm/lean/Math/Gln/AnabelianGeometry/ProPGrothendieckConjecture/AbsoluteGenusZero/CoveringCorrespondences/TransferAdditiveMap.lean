import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Germ

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
theorem exists_transfer_additive_map {R G : Type} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (o : (N : Set G) ∈ nhds 1) {φ : G → R} (a : ∀ x ∈ N, ∀ y ∈ N, φ (x * y) = φ x + φ y) (c : Tendsto φ (nhds 1) (nhds 0)) :
    ∃ m : G → R, Continuous m ∧ (∀ x y, m (x * y) = m x + m y) ∧ ∀ u ∈ N, m u = ∑ q : G ⧸ N, φ (q.out⁻¹ * u * q.out) := by
  let m : G → R := fun g => ∑ q : G ⧸ N, φ (((g : G ⧸ N) * q).out⁻¹ * g * q.out)
  have k : ∀ (g : G) (q : G ⧸ N), ((g : G ⧸ N) * q).out⁻¹ * g * q.out ∈ N := fun g q => by
    rw [mul_assoc, ← QuotientGroup.eq]; simp
  have ad : ∀ x y, m (x * y) = m x + m y := fun x y => by
    simp only [m]
    rw [← Equiv.sum_comp (Equiv.mulLeft (y : G ⧸ N)) fun q => φ (((x : G ⧸ N) * q).out⁻¹ * x * q.out), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Equiv.coe_mulLeft, ← a _ (k _ _) _ (k _ _)]
    simp [mul_assoc]
  have e : ∀ u ∈ N, m u = ∑ q : G ⧸ N, φ (q.out⁻¹ * u * q.out) := fun u h => by
    simp only [m, (QuotientGroup.eq_one_iff u).2 h, one_mul]
  refine ⟨m, ?_, ad, e⟩
  let ψ : G →* Multiplicative R := .mk' (fun x => .ofAdd (m x)) ad
  refine continuous_toAdd.comp (continuous_of_tendsto_nhds_one ψ ?_)
  show Tendsto m (nhds 1) (nhds 0)
  refine Tendsto.congr' (mem_of_superset o fun u h => (e u h).symm) ?_
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (G ⧸ N)))]
  refine tendsto_finsetSum _ fun q _ => c.comp ?_
  exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
theorem valuation_pow_apply_sub_lt_one (V : ValuationSubring F) (s : RingAut F) (h : ∀ x ∈ V, V.valuation (s x - x) < 1) (n : ℕ) : ∀ x ∈ V, V.valuation ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x m
    have k : s x ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 (h x m).le) m
    rw [pow_succ, ← sub_add_sub_cancel _ (s x)]
    exact V.valuation.map_add_lt (ih _ k) (h x m)
theorem exists_place_conj_valuation_sub_lt_one [IsAlgClosed Ω] {V : ValuationSubring F} (hV : IsPlaceTrivialOnConstants Ω V) (a : ConstantPreservingAutomorphisms Ω F) (s : RingAut F) (h : ∀ x ∈ V, V.valuation (s x - x) < 1) :
    ∃ W, IsPlaceTrivialOnConstants Ω W ∧ ∀ x ∈ W, W.valuation ((a.1.1⁻¹ * s * a.1.1) x - x) < 1 := by
  refine ⟨V.comap a.1.1.toRingHom, ⟨fun h => hV.1 (eq_top_iff.2 fun z _ => ?_), fun x hx => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := a.1.1.surjective z
    exact (h ▸ ValuationSubring.mem_top y : y ∈ V.comap a.1.1.toRingHom)
  · obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    change a.1.1 _ ∈ V
    rw [a.2]
    exact hV.2 _ (isAlgebraic_algebraMap _)
  · have := h (a.1.1 z) hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← a.1.1.apply_symm_apply (s _), ← map_sub, map_eq_zero, ← map_inv₀] at this
theorem tendsto_groupElement_nhds (C : IntermediateField Ω F) [Algebra.IsAlgebraic C F] : Tendsto (geS (C := C)) (nhds 1) (NearIdentityFilter₃ Ω F) :=
  tendsto_inf.2 ⟨tendsto_iInf.2 fun z => tendsto_principal.2 (((stabilizer_isOpen_of_isIntegral (K := C) z).preimage continuous_subtype_val).mem_nhds rfl),
    tendsto_principal.2 (.of_forall fun _ => rfl)⟩
end
theorem averagingOperatorExists_of_germsNatural (ge : GermsNatural) : AveragingOperatorExists := by
  intro p _ F _ _ _ C cv X cx
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := C)
  let H : Subgroup (Ge C) := { carrier := {v | ∀ z ∈ X, v.1 z = z}, one_mem' := fun _ _ => rfl, mul_mem' := fun {a b} h k z m => (congrArg a.1 (k z m)).trans (h z m)
                               inv_mem' := fun {a} h z m => a.1.symm_apply_eq.2 (h z m).symm }
  have oH : IsOpen (H : Set (Ge C)) := H.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((tendsto_groupElement_nhds C).eventually (ge_ev cx.1)) fun u ⟨v, e⟩ z m => (e z).trans (v.1.commutes ⟨z, m⟩))
  have := H.quotient_finite_of_isOpen oH
  have := H.finiteIndex_of_finite_quotient
  let N := H.normalCore
  have oN : (N : Set (Ge C)) ∈ nhds 1 := (N.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen oH))).mem_nhds N.one_mem
  have := Fintype.ofFinite (Ge C ⧸ N)
  have hT : ∀ u ∈ N, ∀ z, (geT X (geS u)).1 z = u.1 z := fun u m z => by
    obtain ⟨v, e⟩ := ge_fix (C := X) (geS u).1.1 (H.normalCore_le m)
    rw [groupElement_eq_of_apply_eq e]; exact (e z).symm
  let c : ℚ_[p] := Fintype.card (Ge C ⧸ N)
  have c0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let B := ∑ q : Ge C ⧸ N, ac p (geS q.out)
  refine ⟨c⁻¹ • B, Submodule.smul_mem _ (⟨c⁻¹, inv_mem (natCast_mem _ _)⟩ : (⊥ : Subfield ℚ_[p])) (sum_mem fun q _ => Submodule.subset_span ⟨_, rfl, rfl⟩), fun x m => ?_, fun x m => ?_⟩
  swap
  · have : ∀ q : Ge C ⧸ N, ac p (geS q.out) x = x := fun q => germ_action_eq_self_of_fixed ge cv (fun z m => q.out.1.commutes ⟨z, m⟩) m
    simp only [B, LinearMap.smul_apply, LinearMap.sum_apply, this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, inv_mul_cancel₀ c0, one_smul]
  refine Submodule.smul_mem _ _ ((Submodule.span_le (p := (GermSpanOfClasses p C).comap B)).2 ?_ m)
  rintro x ⟨l, h⟩
  obtain rfl := (gof_iff_eq_groupMapGerm cx.1).1 h
  obtain ⟨l1, l2, l3⟩ := ge_h1.1 l.2
  have l0 : l.1 1 = 0 := by simpa using l2 1 1
  obtain ⟨m, m1, m2, m3⟩ := exists_transfer_additive_map N oN (φ := fun u => l.1 (geT X (geS u))) (fun x a y b => by
      rw [← l2]
      exact congrArg l.1 (groupElement_eq_of_apply_eq fun z => by
        show _ = (geT X (geS x)).1 ((geT X (geS y)).1 z)
        rw [hT x a, hT y b]; rfl))
    ((l1.tendsto' 1 0 l0).comp (Tendsto.comp (g := geT X) (y := NearIdentityFilter₃ _ _) (fun s o => mem_map.2 <| mem_of_superset (j1_ev cx o) fun u ⟨v, a, b⟩ => by
      show geT X u ∈ s
      rwa [groupElement_eq_of_apply_eq b]) (tendsto_groupElement_nhds C)))
  have pw : ∀ v (n : ℕ), m (v ^ n) = n * m v := fun v n => by
    induction n with
    | zero => simpa using m2 1 1
    | succ n ih => rw [pow_succ, m2, ih]; push_cast; ring
  have i0 : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s : Ge C, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → m s = 0 := fun V v s w => by
    have k := N.pow_index_mem s
    refine (mul_eq_zero.1 ((pw s N.index).symm.trans ((m3 _ k).trans (Finset.sum_eq_zero fun q _ => ?_)))).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
    obtain ⟨W, a, b⟩ := exists_place_conj_valuation_sub_lt_one v (geS q.out) _ (valuation_pow_apply_sub_lt_one V (geS s).1.1 w N.index)
    refine l3 _ (Subgroup.mem_sInf.2 fun U h => h.2.2.2 W a (by simp) _ fun x o => ?_)
    rw [hT _ (Subgroup.Normal.conj_mem' inferInstance _ k _)]
    convert b x o using 3
    have : ∀ n : ℕ, (geS s).1.1 ^ n = (geS (s ^ n)).1.1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, ih]; rfl
    rw [this]; rfl
  refine Submodule.subset_span ⟨⟨m, ge_h1.2 ⟨m1, m2, fun x o => ?_⟩⟩, (gof_iff_eq_groupMapGerm cv.1).2 ?_⟩
  · refine (algebraMap ℚ_[p] ℂ_[p]).injective ((eq_zero_of_forall_norm_lt fun ε e => ?_).trans (map_zero _).symm)
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt (l := fun x => algebraMap ℚ_[p] ℂ_[p] (m x)) ((continuous_algebraMap _ _).comp m1) (by simp [m2]) e
    exact (u x).1 (Subgroup.mem_sInf.1 o U ⟨u1, u2, u3, fun V v _ s w => (u s).2 (by simpa [i0 V v s w] using e)⟩)
  · have : B (groupMapGerm p X l.1) = ((∑ q : Ge C ⧸ N, fun u => l.1 (geT X ((geS q.out)⁻¹ * u * geS q.out)) : ConstantPreservingAutomorphisms (Qb p) F → ℚ_[p]) : PadicGermSpace p (Qb p) F) := by
      rw [← Germ.coe_coeAddHom, map_sum, LinearMap.sum_apply]; rfl
    refine this.trans (Germ.coe_eq.2 ?_)
    filter_upwards [j1_ev cv oN] with u ⟨v, a, b⟩
    rw [Finset.sum_apply, Function.comp, groupElement_eq_of_apply_eq b, m3 v a]
    refine Finset.sum_congr rfl fun q _ => congrArg l.1 (groupElement_eq_of_apply_eq fun z => ?_)
    rw [hT _ (Subgroup.Normal.conj_mem' inferInstance _ a _)]
    exact congrArg q.out.1.symm (b _)
end ProPGrothendieck.AbsoluteGenusZero.N
