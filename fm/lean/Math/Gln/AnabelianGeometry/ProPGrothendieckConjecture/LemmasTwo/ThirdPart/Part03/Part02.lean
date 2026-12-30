import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
section
variable {p : ℕ} [Fact p.Prime] {C C' : IntermediateField Ω F}
theorem g_ac (a b : ConstantPreservingAutomorphisms Ω F) (x) : ac p (a * b) x = ac p a (ac p b x) := x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by group))
theorem g_1 (x) : ac p (1 : ConstantPreservingAutomorphisms Ω F) x = x := x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by group))
end
def IsRationalSumOfMaps (A : ∀ (l : ℕ) [Fact l.Prime], End ℚ_[l] (PadicGermSpace l Ω F)) : Prop := ∃ n ≠ (0 : ℕ), ∃ x : ConstantPreservingAutomorphisms Ω F →₀ ℤ, x ∈ Finsupp.supported ℤ ℤ {b | b.1.2 = 1} ∧ ∀ (l : ℕ) [Fact l.Prime], ev l x = n • A l
section
variable {A B : ∀ (l : ℕ) [Fact l.Prime], End ℚ_[l] (PadicGermSpace l Ω F)}
theorem g_e (l : ℕ) [Fact l.Prime] (x : ConstantPreservingAutomorphisms Ω F →₀ ℤ) : ev l x = Finsupp.linearCombination ℤ (ac l) x := rfl
theorem IsRationalSumOfMaps.ac (a : ConstantPreservingAutomorphisms Ω F) (h : a.1.2 = 1) : IsRationalSumOfMaps fun l _ => ac l a := ⟨1, one_ne_zero, _, Finsupp.single_mem_supported ℤ 1 h, fun l _ => by simp [g_e]⟩
theorem IsRationalSumOfMaps.add : IsRationalSumOfMaps A → IsRationalSumOfMaps B → IsRationalSumOfMaps fun l _ => A l + B l := fun ⟨n, a, x, b, c⟩ ⟨n', a', x', b', c'⟩ => ⟨n * n', mul_ne_zero a a', n' • x + n • x', add_mem (nsmul_mem b _) (nsmul_mem b' _), fun l _ => by
  rw [g_e, map_add, map_nsmul, map_nsmul, ← g_e, ← g_e, c, c', smul_add, mul_smul, mul_smul, smul_comm]⟩
theorem IsRationalSumOfMaps.smul (h : IsRationalSumOfMaps A) (q : ℚ) : IsRationalSumOfMaps fun l _ => (q : ℚ_[l]) • A l := let ⟨n, a, x, b, c⟩ := h; ⟨n * q.den, mul_ne_zero a q.den_nz, q.num • x, zsmul_mem b _, fun l _ => by
  rw [g_e, map_zsmul, ← g_e, c, mul_smul, smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l] q.den, smul_smul, ← Int.cast_smul_eq_zsmul ℚ_[l]]; congr 2; exact_mod_cast q.den_mul_eq_num.symm⟩
theorem IsRationalSumOfMaps.zero : IsRationalSumOfMaps fun l _ => (0 : End ℚ_[l] (PadicGermSpace l Ω F)) := ⟨1, one_ne_zero, 0, zero_mem _, fun _ _ => by simp [g_e]⟩
theorem IsRationalSumOfMaps.sum {I : Type} (s : Finset I) {A : I → _} (h : ∀ i, IsRationalSumOfMaps (Ω := Ω) (F := F) (A i)) : IsRationalSumOfMaps fun l _ => ∑ i ∈ s, A i l := s.induction_on .zero fun i s n k => by simpa only [Finset.sum_insert n] using (h i).add k
theorem IsRationalSumOfMaps.mul : IsRationalSumOfMaps A → IsRationalSumOfMaps B → IsRationalSumOfMaps fun l _ => A l * B l := fun ⟨n, a, x, b, c⟩ ⟨n', a', x', b', c'⟩ => ⟨n * n', mul_ne_zero a a', ∑ u ∈ x.support, ∑ v ∈ x'.support, .single (u * v) (x u * x' v),
  sum_mem fun u m => sum_mem fun v m' => Finsupp.single_mem_supported ℤ _ (show u.1.2 * v.1.2 = 1 by rw [b m, b' m', mul_one]), fun l _ => by
    rw [← smul_mul_smul_comm, ← c, ← c', g_e]
    simp only [map_sum, Finsupp.linearCombination_single, ev, Finsupp.sum, Finset.sum_mul_sum, smul_mul_smul_comm, show ∀ u v : ConstantPreservingAutomorphisms Ω F, N.ac l (u * v) = N.ac l u * N.ac l v from fun u v => LinearMap.ext (g_ac u v)]⟩
end
section
variable {r : ℕ} {A B : ∀ (l : ℕ) [Fact l.Prime], End ℚ_[l] (Fin r → PadicGermSpace l Ω F)}
variable (A) in
def RationalSumMatrix : Prop := ∃ E : Fin r → Fin r → _, (∀ i j, IsRationalSumOfMaps (E i j)) ∧ ∀ (l : ℕ) [Fact l.Prime] v i, A l v i = ∑ j, E i j l (v j)
theorem RationalSumMatrix.pm (s : Fin r → Fin r) {b : Fin r → _} (h : ∀ i, IsRationalSumOfMaps (b i)) (e : ∀ (l : ℕ) [Fact l.Prime] v i, A l v i = b i l (v (s i))) : RationalSumMatrix A :=
  ⟨fun i j => if j = s i then b i else fun _ _ => 0, fun i j => by dsimp only; split_ifs; exacts [h i, .zero], fun l _ x i => by rw [e, Finset.sum_eq_single (s i) (fun j _ n => by simp [n]) (by simp)]; simp⟩
theorem RationalSumMatrix.sum {I : Type} (s : Finset I) (q : I → ℚ) {A : I → _} (h : ∀ t, RationalSumMatrix (Ω := Ω) (F := F) (r := r) (A t)) : RationalSumMatrix fun l _ => ∑ t ∈ s, (q t : ℚ_[l]) • A t l := by
  choose E a b using h
  exact ⟨_, fun i j => .sum s fun t => (a t i j).smul (q t), fun l _ v i => by simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, b, Finset.smul_sum]; exact Finset.sum_comm⟩
theorem RationalSumMatrix.mul : RationalSumMatrix A → RationalSumMatrix B → RationalSumMatrix fun l _ => A l * B l := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun i j => .sum .univ fun k => (a i k).mul (c k j), fun l _ v i => by
  simp only [End.mul_apply, b, d, map_sum, LinearMap.sum_apply]; exact Finset.sum_comm⟩
theorem RationalSumMatrix.pow (h : RationalSumMatrix A) (n : ℕ) : RationalSumMatrix fun l _ => A l ^ n := n.rec (.pm id (fun _ => .ac 1 rfl) fun _ _ _ _ => (g_1 _).symm) fun n i => by simpa only [pow_succ] using i.mul h
theorem RationalSumMatrix.og (h : RationalSumMatrix A) (s : ConstantPreservingAutomorphisms Ω F) : ∃ x, ∃ n ≠ 0, (∀ i k, ∀ b ∈ (x i k).support, b.1.2 = 1) ∧ ∀ (l : ℕ) [Fact l.Prime] v i, og l s x n v i = N.ac l s (A l v i) := by
  obtain ⟨E, a, b⟩ := h
  choose n n0 x c d using fun z : Fin r × Fin r => a z.1 z.2
  have m := Finset.prod_ne_zero_iff.2 fun z (_ : z ∈ Finset.univ) => n0 z
  refine ⟨fun i k => (∏ z ∈ Finset.univ.erase (i, k), n z) • x (i, k), _, m, fun i k => nsmul_mem (c _) _, fun l _ v i => ?_⟩
  simp only [G.og, LinearMap.smul_apply, Pi.smul_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, b, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [g_e, map_nsmul, ← g_e, d, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ _), LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 m)]
end
variable [IsAlgClosed Ω] {C C' X : IntermediateField Ω F}
theorem g_ev (cv : Cv C ∅) {N : Set (Ge C)} (h : N ∈ nhds 1) : ∀ᶠ u in NearIdentityFilter₃ Ω F, ∃ v ∈ N, ∀ z, u.1.1 z = v.1 z := by
  obtain ⟨s, hs, e⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  obtain ⟨t, ht⟩ := cv.1
  have a : ∀ᶠ u in NearIdentityFilter₃ Ω F, ∀ z ∈ J ∪ t, u.1.1 z = z := (Filter.eventually_all_finset _).2 fun z _ => mem_inf_of_left (mem_iInf_of_mem z fun _ h => h)
  filter_upwards [a, show ∀ᶠ u in NearIdentityFilter₃ Ω F, u.1.2 = 1 from mem_inf_of_right fun _ h => h] with u a b
  refine ⟨geometricElementOfFixing C u.1.1 fun z m => ringAut_eq_of_mem_adjoin (k' := Ω) u.1.1 1 t (fun z m => a z (Finset.mem_union_right _ m)) (fun c => by rw [u.2 c, b]; rfl) z (ht ▸ m), e (hJ _ fun z m => a z (Finset.mem_union_left _ m)), fun _ => rfl⟩
theorem exists_galois_intertwining_ringAut (a : RingAut F) (h : ∀ z ∈ C, a z ∈ C') (v : Ge C') : ∃ u : Ge C, ∀ z, v.1 (a z) = a (u.1 z) :=
  ⟨geometricElementOfFixing C (a⁻¹ * (geS v).1.1 * a) fun z m => a.symm_apply_eq.2 (v.1.commutes ⟨_, h z m⟩), fun _ => (a.apply_symm_apply _).symm⟩
variable [IsAlgClosed F] (cv : Cv C ∅)
include cv
section
variable {p : ℕ} [Fact p.Prime] {a b : ConstantPreservingAutomorphisms Ω F} {x : PadicGermSpace p Ω F}
omit [IsAlgClosed F] in
theorem g_hg : x ∈ GermSpanOfClasses p C ↔ ∃ l : PadicH1OfSubfield p C, groupMapGerm p C l.1 = x :=
  ⟨fun h => (Submodule.span_le (p := (groupMapGerm p C ∘ₗ (PadicH1OfSubfield p C).subtype).range)).2 (by rintro _ ⟨l, o⟩; exact ⟨l, ((gof_iff_eq_groupMapGerm cv.1).1 o).symm⟩) h, fun ⟨l, e⟩ => Submodule.subset_span ⟨l, e ▸ gof_groupMapGerm _⟩⟩
theorem g_mv (cv' : Cv C' ∅) (h : ∀ z ∈ C, a.1.1 z ∈ C') (l : PadicH1OfSubfield p C) (l' : PadicH1OfSubfield p C') : CarriesFunctionTo a.1.1 l.1 l'.1 ↔ ac p a (groupMapGerm p C l.1) = groupMapGerm p C' l'.1 := ((ge_mv cv cv' a h l (gof_groupMapGerm _)).2 l').trans (gof_iff_eq_groupMapGerm cv'.1)
theorem g_le (cv' : Cv C' ∅) (h : ∀ z ∈ C, a.1.1 z ∈ C') (m : x ∈ GermSpanOfClasses p C) : ac p a x ∈ GermSpanOfClasses p C' := by
  obtain ⟨l, rfl⟩ := (g_hg cv).1 m
  exact (g_hg cv').2 ((ge_mv cv cv' a h l (gof_groupMapGerm _)).1.imp fun l' o => ((g_mv cv cv' h l l').1 o).symm)
theorem action_eq_self_of_fixes_field (h : ∀ z ∈ C, a.1.1 z = z) (m : x ∈ GermSpanOfClasses p C) : ac p a x = x := by
  obtain ⟨l, rfl⟩ := (g_hg cv).1 m
  obtain ⟨w, e⟩ := ge_fix a.1.1 h
  refine (g_mv cv cv (fun z o => (h z o).symm ▸ o) l l).1 fun u v o => add_right_cancel (b := l.1 w) ?_
  rw [← (ge_h1.1 l.2).2.1, add_comm, ← (ge_h1.1 l.2).2.1]
  exact congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => (congrArg v.1 (e z)).symm.trans ((o z).trans (e _))))
theorem action_eq_of_eqOn_field (h : ∀ z ∈ C, a.1.1 z = b.1.1 z) (m : x ∈ GermSpanOfClasses p C) : ac p a x = ac p b x := by
  rw [← mul_inv_cancel_left b a, g_ac, action_eq_self_of_fixes_field cv (a := b⁻¹ * a) (fun z o => b.1.1.symm_apply_eq.2 (h z o)) m]
variable [CharZero Ω]
theorem g_dn (rb : CompleteCurveMapsFreeValues) (m : Nonempty (Ω →+* Qb p)) : ∃ (I : Type) (_ : Fintype I) (x : I → Ge C) (l : I → PadicH1OfSubfield p C), (∀ v : PadicH1OfSubfield p C, (∀ i, v.1 (x i) = 0) → v = 0) ∧ ∀ w ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)), (w = ∑ j, w (x j) • fun u => (l j).1 u • 1) ∧
    ∀ f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], f ∘ w ∈ PadicH1OfSubfield p C := by
  obtain ⟨g, x, -, b, c⟩ := rb p Ω F C m cv
  choose l hl using fun j => b.2 (Pi.single j 1)
  refine ⟨_, inferInstance, x, l, fun v o => b.1 (funext o), fun w o => ?_⟩
  have e : w = ∑ j, w (x j) • fun u => (l j).1 u • 1 := c.injOn o (hc_mem.1 (sum_mem fun j _ => Submodule.smul_mem _ _ (j1_up (l j).2 _))) (funext fun i => by
    have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
    simp [this, Pi.single_apply, -Fintype.sum_sum_type])
  refine ⟨e, fun f => ?_⟩
  rw [show f ∘ w = ∑ j, f (w (x j)) • (l j).1 from funext fun u => by conv_lhs => rw [e]
                                                                      simp [mul_comm]]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (l j).2
end
variable [CharZero Ω]
theorem exists_isRationalSumOfMaps_retraction (cx : Cv X ∅) : ∃ A, IsRationalSumOfMaps A ∧ ∀ (p : ℕ) [Fact p.Prime], (∀ x ∈ GermSpanOfClasses p X, A p x ∈ GermSpanOfClasses p C) ∧ ∀ x ∈ GermSpanOfClasses p C, A p x = x := by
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
  refine ⟨_, (IsRationalSumOfMaps.sum .univ fun q : Ge C ⧸ N => .ac (geS q.out) rfl).smul (Fintype.card (Ge C ⧸ N) : ℚ)⁻¹, fun p _ => ?_⟩
  have c0 : (Fintype.card (Ge C ⧸ N) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let B := ∑ q : Ge C ⧸ N, ac p (geS q.out)
  refine ⟨fun x m => ?_, fun x m => ?_⟩
  swap
  · have : ∀ q : Ge C ⧸ N, ac p (geS q.out) x = x := fun q => action_eq_self_of_fixes_field cv (fun z m => q.out.1.commutes ⟨z, m⟩) m
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel₀ c0, one_smul]
  refine (GermSpanOfClasses p C).smul_mem _ (show B x ∈ _ from (Submodule.span_le (p := (GermSpanOfClasses p C).comap B)).2 ?_ m)
  rintro x ⟨l, h⟩
  obtain rfl := (gof_iff_eq_groupMapGerm cx.1).1 h
  obtain ⟨l1, l2, l3⟩ := ge_h1.1 l.2
  have l0 : l.1 1 = 0 := by simpa using l2 1 1
  obtain ⟨m, m1, m2, m3⟩ := exists_transfer_additive_map N oN (φ := fun u => l.1 (geT X (geS u))) (fun x a y b => by
      rw [← l2]
      exact congrArg l.1 (groupElement_eq_of_apply_eq fun z => by
        show _ = (geT X (geS x)).1 ((geT X (geS y)).1 z)
        rw [hT x a, hT y b]; rfl))
    ((l1.tendsto' 1 0 l0).comp (Tendsto.comp (g := geT X) (y := NearIdentityFilter₃ _ _) (fun s o => mem_map.2 <| mem_of_superset (g_ev cx o) fun u ⟨v, a, b⟩ => by
      show geT X u ∈ s
      rwa [groupElement_eq_of_apply_eq b]) (tendsto_groupElement_nhds C)))
  have pw : ∀ v (n : ℕ), m (v ^ n) = n * m v := fun v n => by
    induction n with
    | zero => simpa using m2 1 1
    | succ n ih => rw [pow_succ, m2, ih]; push_cast; ring
  have i0 : ∀ V, IsPlaceTrivialOnConstants Ω V → ∀ s : Ge C, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → m s = 0 := fun V v s w => by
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
  · have : B (groupMapGerm p X l.1) = ((∑ q : Ge C ⧸ N, fun u => l.1 (geT X ((geS q.out)⁻¹ * u * geS q.out)) : ConstantPreservingAutomorphisms Ω F → ℚ_[p]) : PadicGermSpace p Ω F) := by
      rw [← Germ.coe_coeAddHom, map_sum, LinearMap.sum_apply]; rfl
    refine this.trans (Germ.coe_eq.2 ?_)
    filter_upwards [g_ev cv oN] with u ⟨v, a, b⟩
    rw [Finset.sum_apply, Function.comp, groupElement_eq_of_apply_eq b, m3 v a]
    refine Finset.sum_congr rfl fun q _ => congrArg l.1 (groupElement_eq_of_apply_eq fun z => ?_)
    rw [hT _ (Subgroup.Normal.conj_mem' inferInstance _ a _)]
    exact congrArg q.out.1.symm (b _)
omit cv
theorem topPowerWeightCofinally_transfer (rb : CompleteCurveMapsFreeValues) {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsAlgClosed K] (ι : k →+* Ω) (J : K →+* F) (C : IntermediateField k K) (hJ : ∀ c, J (algebraMap k K c) = algebraMap _ F (ι c)) (hC : Cv C ∅) (hC' : Cv C' ∅)
    (e : C' = adjoin _ (J '' C)) : ∃ r : Ge C' →* Ge C, Function.Surjective r ∧ (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ ∀ (p : ℕ) [Fact p.Prime], Nonempty (Ω →+* Qb p) → Set.BijOn (· ∘ r) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C' ∅ p : Set (Ge C'))) := by
  have : CharZero k := ι.charZero
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨x, ht⟩ : ∃ x : C, Transcendental Ω (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic Ω C' := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans hC'.2.1)
  have hx : Transcendental k x.1 := fun h => ht (h.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  have hK : Algebra.trdeg k K = 1 := by rw [← trdeg_add_eq k C, hC.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨j, c, ej⟩ := exists_cx_lift_of_transcendental ι (J.comp (algebraMap C K)) hJ C' (by rw [e, Set.image_eq_range]; rfl) x
    (isAlgebraic_adjoin_of_trdeg_eq_one hC.2.1 x fun h => hx (IntermediateField.isAlgebraic_iff.1 h)) ht
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom j J fun a => (ej a).symm
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h2 : Function.Surjective r := fun s => by
    obtain ⟨u, hu⟩ := exists_algEquiv_extending ι J hJ C C' e x.1 (isAlgebraic_adjoin_of_trdeg_eq_one hK _ hx) ht s.1
    exact ⟨⟨u, algEquiv_mem_geometricGroup_of_isAlgClosed C' u⟩, Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (hu z).symm))⟩
  have h3 : ∀ u z, J ((r u).1 z) = u.1 (J z) := fun u z => hr u.1 z
  refine ⟨r, h2, h3, fun p _ ⟨m⟩ => ?_⟩
  obtain ⟨g, y, hg, -, hy⟩ := rb p k K C ⟨m.comp ι⟩ hC
  obtain ⟨g', y', hg', -, hy'⟩ := rb p _ F C' ⟨m⟩ hC'
  obtain rfl : g' = g := genus_unique₂ (constantExtension_genus k _ ι C C' j c g hg) hg'
  exact (bijOn_comp_padicComplexHoms p _ _ y y' hy hy' r h1 h2 (map_mem_maxProPUnramifiedKernel ι J p hJ C C' r h1 h2 h3))
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
