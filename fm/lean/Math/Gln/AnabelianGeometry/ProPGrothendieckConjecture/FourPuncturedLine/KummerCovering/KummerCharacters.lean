import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CocycleExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.KernelFieldStable
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {k F Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F]
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem exists_place_valuation_lt_one_of_transcendental₂ {w : F} (t : Transcendental k w) : ∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation w < 1 := by
  have : IsIntegrallyClosedIn (integralClosure k F).toSubring F := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k F) F)
  obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k F).toSubring) (x := w⁻¹) fun o => t (IsAlgebraic.inv_iff.1 (IsIntegral.isAlgebraic o))
  exact ⟨V, ⟨fun o => b (o ▸ trivial), fun x hx => a hx.isIntegral⟩, valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr b)⟩
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem ge_fixes_of_mem {M : IntermediateField k F} (s : Ge M) {z : F} (m : z ∈ M) : s.1 z = z := s.1.commutes ⟨z, m⟩
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem geometric_apply_algebraMap {M : IntermediateField k F} (s : Ge M) (c : k) : s.1 (algebraMap k F c) = algebraMap k F c := ge_fixes_of_mem s (M.algebraMap_mem c)
omit [IsAlgClosed k] in
theorem exists_ringEquiv_map_transcendental (d : Algebra.trdeg k F = 1) {w z : F} (t : Transcendental k w) (t' : Transcendental k z) : ∃ g : F ≃+* F, (∀ c, g (algebraMap k F c) = algebraMap k F c) ∧ g w = z := by
  obtain ⟨V, a, b⟩ := exists_place_valuation_lt_one_of_transcendental₂ t
  obtain ⟨W, a', b'⟩ := exists_place_valuation_lt_one_of_transcendental₂ t'
  obtain ⟨g, c, e, -⟩ := exists_ringEquiv_conj_valuationSubring d t (fun c => a.2 _ (isAlgebraic_algebraMap c)) b t' (fun c => a'.2 _ (isAlgebraic_algebraMap c)) b'
  exact ⟨g, c, e⟩
omit [IsAlgClosed k] in
theorem maxProPUnramifiedKernel_le {M : IntermediateField k F} [Algebra.IsAlgebraic M F] {C} (U : Subgroup (Ge M)) [n : U.Normal] (o : IsOpen (U : Set (Ge M))) (e : ∀ g, ∃ e, g ^ p ^ e ∈ U) (j : klJ M C ⊆ U) :
    MaxProPUnramifiedKernel M C p ≤ U := by
  have := compactSpace_Ge M
  have := U.quotient_finite_of_isOpen o
  refine sInf_le ⟨n, o, IsPGroup.exists_card_eq (G := Ge M ⧸ U) fun g => ?_, (klI M C).2 j⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact (e g).imp fun _ m => (QuotientGroup.eq_one_iff _).2 m
omit [CharZero k] [IsAlgClosed k] in
theorem stabilizes_iff_inertia₂ {M : IntermediateField k F} [Algebra.IsAlgebraic M F] (d : Algebra.trdeg k F = 1) {W} (w : IsPlaceTrivialOnConstants k W) (s : Ge M) : (∀ z ∈ W, s.1 z ∈ W) ↔ FinitelyGeneratedFields.In W s.1 := by
  refine ⟨fun a => (stabilizes_iff_inertia d w s).1 fun z => ⟨fun m => ?_, a z⟩, fun a z => ((stabilizes_iff_inertia d w s).2 a z).2⟩
  obtain ⟨n, n0, e⟩ := AbsoluteGenusZero.N.ge_per s.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  rw [← e]
  clear e n0
  induction n with
  | zero => simpa using m
  | succ n i => exact pow_succ' s.1 (n + 1) ▸ a _ i
variable [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) {u : F} (x : k) (h : Ge k⟮u⟯ →* Q)
def cuspPlaces (u : F) : Set (ValuationSubring k⟮u⟯) := {W | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k F x) i ∧ W.valuation z < 1}
structure kgH : Prop where
  x0 : x ≠ 0
  x1 : x ≠ 1
  cv : Cv k⟮u⟯ ∅
  hc : Continuous h
  hs : Function.Surjective h
  hk : h.ker = MaxProPUnramifiedKernel _ (cuspPlaces x u) p
  cs : ∀ i W, IsPlaceTrivialOnConstants k W → W.valuation (cu u (algebraMap k F x) i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * S.c i a * q⁻¹
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem cuspCoordinate_mem_adjoin_simple (i) : cu u (algebraMap k F x) i ∈ k⟮u⟯ := by
  have m := mem_adjoin_simple_self k u
  fin_cases i
  exacts [m, sub_mem m (one_mem _), inv_mem m, sub_mem m (IntermediateField.algebraMap_mem _ x)]
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem comap_mem_cuspPlaces_iff (W : ValuationSubring F) : W.comap (algebraMap k⟮u⟯ F) ∈ cuspPlaces x u ↔ ∃ i, W.valuation (cu u (algebraMap k F x) i) < 1 :=
  have m := valuation_map_lt_one_iff_of_mem_iff₂ (e := algebraMap k⟮u⟯ F) (U := W.comap (algebraMap k⟮u⟯ F)) (V := W) fun _ => .rfl
  exists_congr fun i => ⟨fun ⟨z, a, b⟩ => a ▸ (m z).2 b, fun a => ⟨⟨_, cuspCoordinate_mem_adjoin_simple x i⟩, rfl, (m _).1 a⟩⟩
variable {S x h} (H : kgH S x h)
include H
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] [Pf Q] in
theorem kgH.d : Algebra.trdeg k F = 1 := have := H.cv.2.2.2.1; (AbsoluteGenusZero.N.trdeg_eq_of_isAlgebraic_intermediate _).symm.trans H.cv.2.1
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] [Pf Q] in
theorem kgH.tr {w : F} (m : u ∈ k⟮w⟯) : Transcendental k w := fun a => by
  have := adjoin.finiteDimensional a.isIntegral
  have := adjoin.finiteDimensional (isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨u, m⟩ : k⟮w⟯))).isIntegral
  have t := H.cv.2.1
  rw [trdeg_eq_zero] at t
  exact zero_ne_one t
omit [CharZero k] [IsAlgClosed k] [Pf Q] in
theorem kgH.up (i a q) : ∃ W s, IsPlaceTrivialOnConstants k W ∧ W.valuation (cu u (algebraMap k F x) i) < 1 ∧ FinitelyGeneratedFields.In W s.1 ∧ h s = q * S.c i a * q⁻¹ := by
  have := H.cv.2.2.2.1
  obtain ⟨V, v, l⟩ := exists_place_valuation_lt_one_of_transcendental₂ (H.tr (G.adjoin_le_adjoin_cuspCoordinate (x := x) i (mem_adjoin_simple_self k u)))
  obtain ⟨r, e⟩ := H.cs i V v l
  obtain ⟨s, m, o⟩ := e.ge ⟨a, rfl⟩
  obtain ⟨g, b⟩ := H.hs (q * r⁻¹)
  obtain ⟨W, w, c⟩ := AbsoluteGenusZero.exists_place_apply_mem_iff v g
  refine ⟨W, g * s * g⁻¹, w, ?_, (stabilizes_iff_inertia₂ H.d w _).1 fun z n => (c _).2 (m _ ((c _).1 (by simpa using n))), by simp [b, o, mul_assoc]⟩
  rw [← ge_fixes_of_mem g (cuspCoordinate_mem_adjoin_simple x i)]
  exact (valuation_map_lt_one_iff_of_mem_iff₂ (e := (g.1 : F →+* F)) c _).2 l
omit [CharZero k] [IsAlgClosed k] [Pf Q] in
theorem kgH.dn {W s} (w : IsPlaceTrivialOnConstants k W) (n : FinitelyGeneratedFields.In W s.1) : ∃ i a q, h s = q * S.c i a * q⁻¹ := by
  have := H.cv.2.2.2.1
  by_cases o : W.comap (algebraMap k⟮u⟯ F) ∈ cuspPlaces x u
  · obtain ⟨i, l⟩ := (comap_mem_cuspPlaces_iff x W).1 o
    obtain ⟨q, e⟩ := H.cs i W w l
    obtain ⟨a, b⟩ := e.le ⟨s, (stabilizes_iff_inertia₂ H.d w s).2 n, rfl⟩
    exact ⟨i, a, q, b.symm⟩
  · exact ⟨0, 1, 1, (H.hk.ge (Subgroup.mem_sInf.2 fun U a => a.2.2.2 W w o s n)).trans (by simp)⟩
theorem kgH.exists_root_and_kummer_character (m i) : ∃ (y : F) (κ : Q →* kˣ), y ^ p ^ m = cu u (algebraMap k F x) i ∧ y ≠ 0 ∧ IsLocallyConstant κ ∧ (∀ q, κ q ^ p ^ m = 1) ∧ ∀ s, s.1 y = algebraMap k F (κ (h s)) * y := by
  have := H.cv.2.2.2.1
  have := compactSpace_Ge k⟮u⟯
  have ne := G.cuspCoordinate_ne_zero (x := x) (H.tr (mem_adjoin_simple_self k u))
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (cu u (algebraMap k F x) i) (NeZero.pos (p ^ m))
  have y0 := show y ≠ 0 from fun z => ne i (by rw [← e, z, zero_pow (NeZero.ne _)])
  have : ∀ s : Ge k⟮u⟯, ∃ c : kˣ, c ^ p ^ m = 1 ∧ s.1 y = algebraMap k F c * y := fun s => by
    have o : (s.1 y / y) ^ p ^ m = algebraMap k F 1 := by rw [div_pow, ← map_pow, e, map_one, ge_fixes_of_mem s (cuspCoordinate_mem_adjoin_simple x i)]; exact div_self (ne i)
    obtain ⟨b, c⟩ := G.exists_algebraMap_eq_of_pow_eq₂ (NeZero.ne _) o
    rw [← c, ← map_pow] at o
    exact ⟨.ofPowEqOne b _ ((algebraMap k F).injective o) (NeZero.ne _), Units.ext ((algebraMap k F).injective o), (div_eq_iff y0).1 c.symm⟩
  choose c c1 c2 using this
  have j : Function.Injective fun c : kˣ => algebraMap k F c * y := fun a b o => Units.ext ((algebraMap k F).injective (mul_right_cancel₀ y0 o))
  let κ : Ge k⟮u⟯ →* kˣ := .mk' c fun s t => j (by
    refine (c2 _).symm.trans ?_
    show _ = algebraMap k F (_ * _) * y
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, c2 t, map_mul, c2 s, geometric_apply_algebraMap, map_mul]
    exact (mul_left_comm ..).trans (mul_assoc ..).symm)
  have lc : IsLocallyConstant κ := .desc _ _ (by convert (isLocallyConstant_algEquiv_apply₃ (A := k⟮u⟯) y).comp_continuous continuous_subtype_val using 1; exact funext fun s => (c2 s).symm) j
  have le : h.ker ≤ κ.ker := H.hk.trans_le (maxProPUnramifiedKernel_le _ (lc.isOpen_fiber 1) (fun g => ⟨m, (map_pow ..).trans (c1 g)⟩) fun s ⟨W, w, o, n⟩ => Units.ext ((algebraMap k F).injective
    ((eq_one_of_inertia_apply_eq_mul w n ?_ (isAlgebraic_algebraMap _) (c2 s)).trans (map_one _).symm)))
  · have z := h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv H.hs) ⟨κ, le⟩
    refine ⟨y, _, e, y0, fun T => (H.hc.isClosedMap.isQuotientMap H.hc H.hs).isOpen_preimage.1 ?_, H.hs.forall.2 fun s => (congrArg (· ^ p ^ m) (z s)).trans (c1 s), fun s => by rw [z]; exact c2 s⟩
    convert lc T using 1
    exact Set.ext fun s => iff_of_eq (congrArg (· ∈ T) (z s))
  rw [comap_mem_cuspPlaces_iff, not_exists] at o
  refine (pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 ?_
  rw [← map_pow, e]
  refine ((W.valuation_le_one_iff _).2 ?_).eq_of_not_lt (o i)
  have a : u ∈ W := by_contra fun a => o 2 (valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr (by simpa [cu] using a)))
  fin_cases i
  exacts [a, sub_mem a (one_mem _), by_contra fun a => o 0 (valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr a)), sub_mem a (w.2 _ (isAlgebraic_algebraMap x))]
end ProPGrothendieck.FourPuncturedLine.K
