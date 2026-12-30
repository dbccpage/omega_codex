import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.SubPadicFields

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative Topology Filter ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [hp : Fact p.Prime] (M : MarkedGroupWithDouble p)
theorem continuous_hom_ext_of_generators {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p P) {f g : M.Y.Q →* P} (a : Continuous f) (b : Continuous g)
    (h : ∀ z, g (M.i z) = f (M.i z) ∧ g (M.i' z) = f (M.i' z)) (k : ∀ c, g (M.t c) = f (M.t c)) : g = f := by
  obtain ⟨-, -, hi, hi', -, -, -, ho, rel, up, -⟩ := M.dbl
  exact (up P pp (f.comp M.i) (f.comp M.i') (f ∘ M.t) (a.comp hi) (a.comp hi') (by simp [ho]) fun c => by simp [rel c]).unique ⟨b, fun z => (h z).1, fun z => (h z).2, k⟩ ⟨a, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem am_tw {c} (n : c ≠ M.o) : ∃ τ : Multiplicative ℤ_[p] →* MulAut M.Y.Q, (Continuous fun z : _ × M.Y.Q => τ z.1 z.2) ∧ ∀ z, (∀ y, τ z (M.i y) = M.i y) ∧ (∀ y, τ z (M.i' y) = M.i' y) ∧
    ∀ d, τ z (M.t d) = (if d = c then M.i (M.u c z) else 1) * M.t d := by
  obtain ⟨pp, -, hi, hi', -, -, -, ho, rel, up, -⟩ := M.dbl
  choose t ht using fun z => (up _ pp M.i M.i' (fun d => (if d = c then M.i (M.u c z) else 1) * M.t d) hi hi' (by simp [ho, n.symm]) fun d => by
    split_ifs with e
    · rw [e, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (M.i' _), ← mul_assoc (M.t c), ← mul_assoc (M.t c), ← rel, ← (M.lop c).2, ← map_inv, ← map_inv]
      simp only [← map_mul, mul_inv_cancel_comm_assoc]
    · simp [rel d]).exists
  let T : _ →* Monoid.End M.Y.Q := ⟨⟨t, continuous_hom_ext_of_generators M pp (f := .id _) continuous_id (ht _).1 (by simp [ht]) (by simp [ht])⟩, fun z w => continuous_hom_ext_of_generators M pp (f := (t z).comp (t w)) ((ht z).1.comp (ht w).1) (ht _).1 (by simp [ht]) fun d => by
    by_cases e : d = c <;> simp [ht, e, mul_comm z, mul_assoc]⟩
  refine ⟨.mk' (fun z => MonoidHom.toMulEquiv (T z) (T z⁻¹) ((T.map_mul _ _).symm.trans (by simp; rfl)) ((T.map_mul _ _).symm.trans (by simp; rfl))) fun z w => MulEquiv.ext fun y => DFunLike.congr_fun (F := M.Y.Q →* M.Y.Q) (T.map_mul z w) y,
    continuous_iff_continuousAt.2 fun x W m => Filter.mem_map.2 ?_, fun z => (ht z).2⟩
  obtain ⟨V, l, v, m⟩ := mem_nhds_iff.1 m
  obtain ⟨N, cN, s⟩ := C.exists_Cr_subset_of_isOpen M.Y (v.preimage (continuous_const_mul (t x.1 x.2))) (show t x.1 x.2 * 1 ∈ V by rw [mul_one]; exact m)
  have := C.normal_of_Cr cN
  have := N.quotient_finite_of_isOpen cN.1
  have := QuotientGroup.discreteTopology cN.1
  have lc := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := N))
  filter_upwards [(lc.comp_continuous (hi.comp ((M.lop c).1.comp continuous_fst))).eventually_eq x, (lc.comp_continuous ((ht x.1).1.comp continuous_snd)).eventually_eq x] with y a b
  have : (QuotientGroup.mk' N).comp (t y.1) = (QuotientGroup.mk' N).comp (t x.1) := continuous_hom_ext_of_generators M (fun U _ _ => (IsPGroup.iff_card.2 (M.Y.pro ⟨N, cN.1⟩)).index U) (lc.continuous.comp (ht _).1) (lc.continuous.comp (ht _).1) (by simp [ht]) fun d => by
    by_cases e : d = c <;> simp [ht, e, show (M.i (M.u c y.1) : M.Y.Q ⧸ N) = M.i (M.u c x.1) from a]
  exact l (show t y.1 y.2 ∈ V by simpa using s (QuotientGroup.eq.1 ((DFunLike.congr_fun this y.2).trans b).symm))
theorem am_of (db : DoubleExists) (cn : DoubleOfMapProperties) (xm : ExistsMemberAllMovingTypes) : A.ExistsAffineActionExample := fun p hp o => by_contra fun H => xm p 2 1 1 o (by simp) le_rfl (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π u h1 _ s pr c1 c2 _ c4 c5 _ c7 e e' _ _
  subst e e'
  have : T2Space Q := .of_injective_continuous c2 c1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero F
  obtain ⟨σ, hs⟩ := IR.exists_not_isOfFinOrder_cyclotomicCharacter_subPadic (Ω := Ω) o (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p ℚ_[p] F ⟨ℚ_[p], _, inferInstance, IntermediateField.fg_of_noetherian ⊤, ⟨.id _⟩⟩ (IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 ⟨A, h1.symm⟩)))
  obtain ⟨e, rfl⟩ := c4 σ
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j c2 (c5 ▸ inferInstance)
  obtain ⟨Y, i, i', r, t, w, d, f⟩ := db p Q 2 1 a b x o (fun U o _ => pr ⟨U, o⟩) s
  let M : MarkedGroupWithDouble p := ⟨Q, 2, 1, a, b, x, u, Y, i, i', r, t, w, fun U o _ => pr ⟨U, o⟩, s, fun c => ⟨(c7 c).1, (c7 c).2.1⟩, d, f⟩
  choose q hq using fun c => (c7 c).2.2 e
  obtain ⟨φ, hφ, -⟩ := (((cn p M).2 (κ e) _).1 q ⟨(OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding c1 c2 hκ).comp (.prodMk_right e), fun c => c2 ((hκ _ _).trans (hq c))⟩).1
  obtain ⟨c, n⟩ := exists_ne w
  obtain ⟨τ, cτ, h⟩ := am_tw M n
  have k := fun z => cτ.comp (Continuous.prodMk_right z)
  refine H ⟨Y, τ, φ, _, _, cτ, ⟨hφ.1, (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (((cn p M).2 _ _).2 φ hφ).1⟩, hs, ?_, ?_⟩
  · refine ⟨1, (map_one _).trans (mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 (MulEquiv.ext fun y => ?_))).symm⟩
    obtain ⟨cφ, q, _, by', rfl, e1, e2⟩ := hφ
    exact DFunLike.congr_fun (continuous_hom_ext_of_generators M d.1 (f := (τ _).toMonoidHom.comp φ.toMonoidHom) (g := φ.toMonoidHom.comp (τ _).toMonoidHom) ((k _).comp cφ) (cφ.comp (k _)) (by simp [h, e1])
      fun d => by by_cases e : d = c <;> simp [h, e, e1, e2, (M.lop c).2, by'.2, mul_assoc]) y
  rintro m m0 ⟨y, z⟩
  apply m0
  obtain ⟨l, ⟨-, -, -, hl⟩, -⟩ := s.2.2.2 (Multiplicative (ZMod (p ^ m))) (.of_card (n := m) (by simp)) 1 1 (fun d => ofAdd (if d = c then 1 else -1)) (by
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]; fin_cases c <;> simp)
  have := congrArg (l.comp r) ((DFunLike.congr_fun z (t c)).trans (map_pow τ _ m ▸ (h (ofAdd 1 ^ m)).2.2 c))
  simp only [MulAut.conj_apply, map_mul, map_inv, mul_inv_cancel_comm, if_true, map_pow, (M.lop c).2] at this
  rw [right_eq_mul, show l.comp r (M.i (M.x c)) = _ from (congrArg l (d.2.2.2.2.2.1 _)).trans (hl c), if_pos rfl, ← ofAdd_nsmul, nsmul_one] at this
  exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (Nat.lt_pow_self hp.out.one_lt))
end ProPGrothendieck.SO.A
