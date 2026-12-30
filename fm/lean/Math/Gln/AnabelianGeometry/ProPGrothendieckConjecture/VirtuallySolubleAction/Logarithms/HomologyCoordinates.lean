import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.HighestWeightVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Q → ℂ_[p]}
variable (p O) in
def a0B : Prop := ∃ (I : Type) (_ : Fintype I) (z : I → O) (l : I → O →* Multiplicative ℤ_[p]), (∀ i, Continuous (l i)) ∧ ∀ x : Q → ℂ_[p], IsZeroExtendedHom O x → ∀ y : O, x y = ∑ i, ((l i y).toAdd : ℚ_[p]) • x (z i)
def multiplicativeHomOfAdditive (h : IsZeroExtendedHom O x) : O →* Multiplicative ℂ_[p] := .mk' (fun y => ofAdd (x y)) fun a b => h.2.2 _ a.2 _ b.2
theorem homologyCoordinates_condition_of_proP [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (pp : ProP p Q) {h} {z : Fin h ⊕ Fin h → O} {χ : O →* IR.SurfacePowerSeriesRing p h} (u : IR.IsUniversalSurfaceCharacter z χ) : a0B p O := by
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex u.2.1 (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, l i (z k) = .ofAdd (if i = k then 1 else 0) := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  refine ⟨_, _, z, l, cl, fun x m y => DFunLike.congr_fun (SurfaceGroupOuterActions.A.monoidHom_ext_surface_generators (FreeGroupTowers.proP_of_isOpen_subgroup₄ pp u.1) u.2.1 (multiplicativeHomOfAdditive m) (.mk' (fun y => ofAdd (∑ i, ((l i y).toAdd : ℚ_[p]) • x (z i))) fun a b => by
    simp [add_smul, Finset.sum_add_distrib]) (m.1.comp continuous_subtype_val) (continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (cl i)).smul continuous_const)) fun k => ?_) y⟩
  rw [Sum.elim_comp_inl_inr]
  show x (z k) = ∑ i, ((l i (z k)).toAdd : ℚ_[p]) • x (z i)
  rw [Finset.sum_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]
  simp [hl]
theorem a0_int (b : a0B p O) (h : IsZeroExtendedHom O x) (S : Finset O) (s : ∀ y ∈ S, x y ≠ 0) : ∃ m : O →* Multiplicative ℤ_[p], Continuous m ∧ (∀ y ∈ S, m y ≠ 1) ∧ ∀ y : O, x y = 0 → m y = 1 := by
  obtain ⟨I, _, z, l, c, e⟩ := b
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ_[p]) (fun y : S => x y) fun y => s y y.2
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => f (x (z i))
  choose w hw using hb
  have k : ∀ y, ∑ i, (l i y).toAdd * w i = 0 ↔ f (x y) = 0 := fun y => by
    rw [← smul_eq_zero_iff_right (nonZeroDivisors.ne_zero b.2) (m := f (x y)), e x h y, map_sum, Finset.smul_sum, ← map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]), map_sum]
    exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => by rw [map_mul, hw, map_smul, smul_comm]; rfl))
  exact ⟨.mk' (fun y => ofAdd (∑ i, (l i y).toAdd * w i)) fun a b => by simp [add_mul, Finset.sum_add_distrib], continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (continuous_toAdd.comp (c i)).mul continuous_const),
    fun y m o => hf ⟨y, m⟩ ((k y).1 o), fun y o => (k y).2 (by simp [o])⟩
theorem a0_chr (b : a0B p O) (h : IsZeroExtendedHom O x) (S : Finset O) (s : ∀ y ∈ S, x y ≠ 0) : ∃ t ∈ FiniteOrderCharacters₂ p O, ∃ t' ∈ FiniteOrderCharacters₂ p O, t * t' = 1 ∧ (∀ y ∈ S, t y ≠ 1) ∧ ∀ y : O, x y = 0 → t y = 1 ∧ t' y = 1 := by
  obtain ⟨m, c, a, e⟩ := a0_int b h S s
  obtain ⟨n, hn⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 (Finset.prod_ne_zero_iff.2 a : ∏ y ∈ S, (m y).toAdd ≠ 0))
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have pr := AddChar.zmodChar_primitive_of_primitive_root _ hζ
  generalize AddChar.zmodChar (C := ℂ_[p]) (p ^ n) _ = χ at pr
  let g := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative.comp m
  have lc : IsLocallyConstant g := (IsLocallyConstant.iff_continuous _).2 ((SurfaceGroupOuterActions.A.continuous_toZModPow_reduction n).comp c)
  refine ⟨χ.toMonoidHom.comp g, lc.comp _, χ.toMonoidHom.comp g⁻¹, lc.comp (χ.toMonoidHom ·⁻¹), MonoidHom.ext fun y => (map_mul χ.toMonoidHom _ _).symm.trans (by simp), fun y o k => hn ?_, fun y o => by simp [g, e y o]⟩
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero o ((pr.zmod_char_eq_one_iff _ _).1 k)
theorem a0_dec [CompactSpace O] {I : Type} [Fintype I] {l : I → Q → ℂ_[p]} (h : ∀ i, IsZeroExtendedHom O (l i)) {t : O →* ℂ_[p]} (c : t ∈ FiniteOrderCharacters₂ p O) (k : ∀ y : O, (∀ i, l i y = 0) → t y = 1) :
    ∃ s : I → O →* ℂ_[p], (∀ i, s i ∈ FiniteOrderCharacters₂ p O ∧ ∀ y : O, l i y = 0 → s i y = 1) ∧ t = ∏ i, s i := by
  classical
  obtain ⟨ε, e0, e⟩ := (IsLocallyConstant.isOpen_fiber c 1).isClosed_compl.isCompact.exists_forall_le' (f := fun y : O => ‖fun i => l i y‖) (a := 0)
    (continuous_pi fun i => (h i).1.comp continuous_subtype_val).norm.continuousOn fun y n => norm_pos_iff.2 fun o => n (k y (congrFun o))
  let D := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] e0
  let g := fun i => (QuotientAddGroup.mk' D.toAddSubgroup).comp (multiplicativeHomOfAdditive (h i)).toAdditiveLeft
  let φ := AddMonoidHom.pi g
  obtain ⟨u, hu⟩ : ∃ u : φ.range →+ Additive ℂ_[p]ˣ, ∀ y, u (φ.rangeRestrict y) = t.toHomUnits.toAdditive y := ⟨_, φ.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv φ.rangeRestrict_surjective)
    ⟨t.toHomUnits.toAdditive, fun y m => Units.ext (by_contra fun n => (e y n).not_gt ((pi_norm_lt_iff e0).2 fun i => mem_ball_zero_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Subtype.val m) i))))⟩⟩
  have : DivisibleBy (Additive ℂ_[p]ˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} n0 a => by
    obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ_[p]) (Nat.pos_of_ne_zero n0)
    exact ⟨.ofMul (.mk0 b fun o => a.toMul.ne_zero (by rw [← e, o, zero_pow n0])), Units.ext e⟩
  have := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂ_[p]ˣ)
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom φ.range.subtype Subtype.val_injective u
  refine ⟨fun i => (Units.coeHom _).comp (MonoidHom.toAdditive.symm (v.comp ((AddMonoidHom.single _ i).comp (g i)))), fun i => ⟨?_, fun y o => ?_⟩, MonoidHom.ext fun y => ?_⟩
  · have := QuotientAddGroup.discreteTopology D.isOpen
    exact ((IsLocallyConstant.iff_continuous fun y : O => g i (.ofMul y)).2 (continuous_quot_mk.comp ((h i).1.comp continuous_subtype_val))).comp fun a => ((v (Pi.single i a)).toMul : ℂ_[p])
  · show ((v (Pi.single i (QuotientAddGroup.mk (l i y)))).toMul : ℂ_[p]) = 1
    simp [o]
  · have := (DFunLike.congr_fun hv _).trans (hu (.ofMul y))
    rw [MonoidHom.finsetProd_apply]
    show ((t.toHomUnits.toAdditive (.ofMul y)).toMul : ℂ_[p]) = ∏ i, ((v (Pi.single i (φ (.ofMul y) i))).toMul : ℂ_[p])
    rw [← Units.coe_prod, ← toMul_sum, ← map_sum, Finset.univ_sum_single, ← this]; rfl
theorem a0_fin (b : a0B p O) : ∃ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsZeroExtendedHom O φ) ∧ ∀ φ, IsZeroExtendedHom O φ → φ ∈ Submodule.span ℂ_[p] (S : Set (Q → ℂ_[p])) := by
  obtain ⟨I, _, z, l, c, e⟩ := b
  let H : Submodule ℂ_[p] (Q → ℂ_[p]) := ⟨⟨⟨{φ | IsZeroExtendedHom O φ}, fun a b => ⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y n => by simp only [Pi.add_apply, a.2.2 x m y n, b.2.2 x m y n]; abel⟩⟩,
    continuous_const, by simp⟩, fun c _ a => ⟨a.1.const_smul c, fun x m => by simp [a.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, mul_add]⟩⟩
  obtain ⟨S, s⟩ := Module.Finite.iff_fg.1 (Module.Finite.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] fun i => (z i).1).comp H.subtype) ((injective_iff_map_eq_zero _).2 fun φ o => Subtype.ext (funext fun y => by
    by_cases m : y ∈ O
    · exact (e _ φ.2 ⟨y, m⟩).trans (Finset.sum_eq_zero fun i _ => by rw [show φ.1 (z i) = 0 from congrFun o i, smul_zero])
    exact φ.2.2.1 y m)))
  exact ⟨S, fun φ m => s.le (Submodule.subset_span m), fun φ m => s.ge m⟩
theorem polynomial_of_homomorphism {N : Subgroup Q} (c : IsOpenCharacteristicSubgroup N) (le : N ≤ O) (h : IsZeroExtendedHom O x) : IsPolynomialAlongLayer x := ⟨h.1, N, 2, c, fun l e m => by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 e
  have a1 := le (m a (by simp))
  have b1 := le (m b (by simp))
  funext y
  by_cases o : y ∈ O
  · simp [SurfaceGroupOuterActions.IteratedDifference₂, h.2.2 _ b1 _ o, h.2.2 _ b1 _ (mul_mem a1 o)]
  simp [SurfaceGroupOuterActions.IteratedDifference₂, h.2.1, mul_mem_cancel_left, a1, b1, o]⟩
theorem a0_nn {N : Subgroup Q} {G : Subgroup (MulAut Q)} {k} (m : k ∈ HomologyTrivialStabilizer p G N) : (∀ y, k y ∈ N ↔ y ∈ N) ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom N l → l ∘ k = l := Subgroup.closure_induction (fun _ => id) ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
    (fun a b _ _ u v => ⟨fun y => (u.1 _).trans (v.1 y), fun l n => (congrArg (· ∘ b) (u.2 l n)).trans (v.2 l n)⟩)
    (fun a _ u => ⟨fun y => by rw [← u.1]; simp, fun l n => funext fun y => by simpa using (congrFun (u.2 l n) (a⁻¹ y)).symm⟩) m.2
theorem a0_no {N : Subgroup Q} (c : IsOpenCharacteristicSubgroup N) {G : Subgroup (MulAut Q)} (g : ∀ k ∈ G, Continuous k) : G ≤ Subgroup.normalizer (HomologyTrivialStabilizer p G N : Set (MulAut Q)) := by
  have e : ∀ k ∈ G, ∀ y, k y ∈ N ↔ y ∈ N := fun k m y => ⟨fun o => by simpa using c.2 _ (g _ (inv_mem m)) _ o, c.2 _ (g k m) y⟩
  have a : ∀ u ∈ G, ∀ k ∈ HomologyTrivialStabilizer p G N, u * k * u⁻¹ ∈ HomologyTrivialStabilizer p G N := fun u o k m => ⟨G.mul_mem (G.mul_mem o m.1) (inv_mem o), Subgroup.subset_closure ⟨e _ (mul_mem (mul_mem o m.1) (inv_mem o)), fun l n => funext fun y => by
    simpa using congrFun ((a0_nn m).2 (l ∘ u) ⟨n.1.comp (g u o), fun z v => n.2.1 _ (mt (e u o z).1 v), fun z v w q => by simpa using n.2.2 _ ((e u o z).2 v) _ ((e u o w).2 q)⟩) (u⁻¹ y)⟩⟩
  exact fun u o => Subgroup.mem_normalizer_iff.2 fun k => ⟨a u o k, fun m => by simpa [mul_assoc] using a _ (inv_mem o) _ m⟩
theorem a0_fix [IsTopologicalGroup Q] [CompactSpace Q] {N : Subgroup Q} (c : IsOpen (N : Set Q)) (le : N ≤ O) (h : IsZeroExtendedHom O x) {G : Subgroup (MulAut Q)} {k} (m : k ∈ HomologyTrivialStabilizer p G N) {y} (o : y ∈ O) (o' : k y ∈ O) : x (k y) = x y := by
  classical
  have a := a0_nn m
  have := N.quotient_finite_of_isOpen c
  obtain ⟨n, n0, -, u⟩ := N.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite y
  have b := congrFun (a.2 ((N : Set Q).indicator x) ⟨IsClopen.continuous_indicator ⟨N.isClosed_of_isOpen c, c⟩ h.1, fun _ n => Set.indicator_of_notMem n _, fun a u b v => by
    rw [Set.indicator_of_mem u, Set.indicator_of_mem v, Set.indicator_of_mem (mul_mem u v), h.2.2 _ (le u) _ (le v)]⟩) (y ^ n)
  rw [Function.comp_apply, Set.indicator_of_mem u, Set.indicator_of_mem ((a.1 _).2 u), map_pow] at b
  have w : ∀ y ∈ O, x (y ^ n) = n • x y := fun y o => map_pow (multiplicativeHomOfAdditive h) ⟨y, o⟩ n
  rw [w _ o, w _ o'] at b
  exact nsmul_right_injective n0.ne' b
end ProPGrothendieck.VirtuallySolubleAction
