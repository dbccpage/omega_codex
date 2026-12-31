import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PowerFixesFiniteSet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PairingMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {O : OpenSubgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} {κ T : MulAut Y.Q} {s : X.Au} {μ c : ℂ_[p]} {l l' : Y.Q → ℂ_[p]}
theorem cocycle_comp_of_continuous (ch : SubgroupLayerCondition O.toSubgroup) (k : Continuous κ) (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (l ∘ κ) := dp_comp ch k z
theorem bz_smul_add_of_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l') (a : ℂ_[p]) : A.bz 1 (a • l + l') = a • A.bz 1 l + A.bz 1 l' :=
  ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp O).2 1 l z).2.1 a l' z'
theorem smul_bz_eq_of_mul_eq_on (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l') (e : ∀ u ∈ O, μ * l u = c * l' u) : μ • A.bz 1 l = c • A.bz 1 l' := by
  have := ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp O).2 1 _ (d1_lin μ z (d1_zero _))).1 1 (c • l' + 0) (fun _ _ => rfl) fun u m => by simpa using e u m
  exact add_right_cancel (((bz_smul_add_of_cocycle z (d1_zero _) μ).symm.trans this).trans (bz_smul_add_of_cocycle z' (d1_zero _) c))
theorem continuous_aut_pow_of_continuous (k : Continuous κ) (n : ℕ) : Continuous ⇑(κ ^ n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ]; exact ih.comp k
theorem ga_pow_pow (g : A.IsCompatibleAutomorphismPair s κ) (n : ℕ) : A.IsCompatibleAutomorphismPair (s ^ n) (κ ^ n) := by
  induction n with
  | zero => exact ⟨continuous_id, fun g m => by simpa using m⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact galois_action_graph_mul ih g
variable (A) in
theorem exists_curve_cm_of_continuous (k : Continuous κ) : ∃ A₁ : Cu X Y.Q, A₁.IsComposedWith A κ := ⟨⟨A.t, A.B, A.J, κ ∘ A.π, A.mp.rc, A.mp.ft, A.mp.ne, fun s m s' m' => by simp [A.mp.mul s m s' m'],
  fun N => A.mp.con (N.comap κ.toMonoidHom k), fun V v s m e => by simp [A.mp.ur V v s m e]⟩, rfl, rfl, rfl, rfl⟩
variable (A O T μ c) in
def actsByTwoScalars : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → A.bz 1 (l ∘ T) = μ • A.bz 1 l ∧ (A.bz 1 l = 0 → ∀ u ∈ O, μ * l (T u) = c * l u)
theorem actsByTwoScalars_pow (ch : SubgroupLayerCondition O.toSubgroup) (k : Continuous T) (L : actsByTwoScalars A O T μ c) (n : ℕ) : actsByTwoScalars A O (T ^ n) (μ ^ n) (c ^ n) := by
  induction n with
  | zero => exact fun l _ => ⟨by rw [pow_zero, pow_zero, one_smul]; rfl, fun _ _ _ => by simp⟩
  | succ n ih =>
    intro l z
    obtain ⟨a, b⟩ := L _ (cocycle_comp_of_continuous ch (continuous_aut_pow_of_continuous k n) z)
    obtain ⟨a', b'⟩ := ih l z
    rw [pow_succ T]
    refine ⟨a.trans (by rw [a', smul_smul, pow_succ']), fun e u m => ?_⟩
    have : μ * l ((T ^ n * T) u) = c * l ((T ^ n) u) := b (by rw [a', e, smul_zero]) u m
    linear_combination μ ^ n * this + c * b' e u m
theorem cocycle_eq_on_of_comp_generators_eq (y : Y.IsSurfaceSystemOf O.toSubgroup x) (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l') (e : l ∘ x = l' ∘ x) : ∀ u ∈ O, l u = l' u :=
  fun _ m => (((systemsCocyclesSecondHomology_holds p Y _).2 h x y).2.2.1 _ _ _ _ z z' rfl).2 e m
theorem two_le_and_generators_mem (y : Y.IsSurfaceSystemOf O.toSubgroup x) : 2 ≤ h ∧ ∀ i, x i ∈ O := let ⟨_, z, a, b⟩ := y; ⟨b.1, fun i => a i ▸ (z i).2⟩
theorem not_forall_cocycle_comp_generators_eq_zero (y : Y.IsSurfaceSystemOf O.toSubgroup x) : ¬ ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l ∘ x = 0 := fun e =>
  one_ne_zero (congrFun ((Zc_hm_and_hm_comp₂ y 1).2.symm.trans (e _ (Zc_hm_and_hm_comp₂ y 1).1)) (.inl ⟨0, zero_lt_two.trans_le (two_le_and_generators_mem y).1⟩))
variable (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (iq : KernelIsotropy) (S : NodalCurveWithGroup p Y.Q Y.g) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (y : Y.IsSurfaceSystemOf O.toSubgroup x) (ch : SubgroupLayerCondition O.toSubgroup)
include hB S tg in
theorem curve_na_holds : A.CurveMapAuxCondition := by
  classical
  obtain ⟨h, x, y⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  obtain ⟨q1, -, q3⟩ := hB.1 p Y S ⊤ h x y fun _ _ _ => Iff.rfl
  have h2 := (two_le_and_generators_mem (O := ⊤) y).1
  let i : Fin h := ⟨0, by omega⟩
  let j : Fin h := ⟨1, by omega⟩
  obtain ⟨ψ, e⟩ := (q1 (1 + Pi.single (.inl i) (zC p p))).1 fun k => by
    by_cases o : k = .inl i
    · rw [o, Pi.add_apply, Pi.one_apply, add_sub_cancel_left, Pi.single_eq_same]
      exact (padicComplex_norm_algebraMap _).trans_lt ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
    · simp [o]
  obtain ⟨c, z, e', -⟩ := (q3 ψ.1 (Pi.single (.inl j) 1) ψ.2.1).2 (by simp [e, sy])
  choose s s1 s2 using (hB.2.2.2.2.2.2.1 p X Y.odd Y.Q A tg).1
  refine ⟨_, s1 (x (.inl i)), _, s1 (x (.inl j)), fun o => ?_⟩
  have := congrArg c o
  rw [s2, s2, (z.2.2.2 _ trivial _ trivial).2, (z.2.2.2 _ trivial _ trivial).2, show ψ.1 (x (.inl i)) = _ from congrFun e _, show c (x (.inl i)) = _ from congrFun e' _,
    show c (x (.inl j)) = _ from congrFun e' _] at this
  simp [i, j, (Fact.out : p.Prime).ne_zero] at this
include hB iq S tg nc y ch
theorem sy_eq_zero_of_bz_eq_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l') (b : A.bz 1 l = 0) (b' : A.bz 1 l' = 0) : sy (l' ∘ x) (l ∘ x) = 0 := by
  obtain ⟨ψ, e⟩ : ∃ ψ : CharacterSpace₂ p O.toSubgroup, ∀ u ∈ O, ψ.1 u = 1 := ⟨⟨(O : Set Y.Q).indicator 1, d1_mono le_rfl (d1_zero _) fun u m => Set.indicator_of_mem m _,
    fun u m => Set.indicator_of_notMem m _⟩, fun u m => Set.indicator_of_mem m _⟩
  have e' : ∀ u ∈ O, ψ.1⁻¹ u = 1 := fun u m => by simp [e u m]
  have C := fun c z => ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp O).2 1 c z).1
  obtain ⟨w, hw⟩ := (iq p Y S _ h x y ch X A tg nc).1 ψ l l' ⟨0, fun u m => by simp [e u m]⟩ (d1_mono le_rfl z e) (d1_mono le_rfl z' e')
    ((C l z _ l (fun u m => (e u m).symm) fun _ _ => rfl).symm.trans b) ((C l' z' _ l' (fun u m => (e' u m).symm) fun _ _ => rfl).symm.trans b')
  obtain ⟨N, hN⟩ := pairingMatrixExists_of_layer_properties hB p Y S _ h x y ch
  simpa [(hN ψ).1 e] using (hN ψ).2.2 l l' w hw
theorem exists_cocycle_form_ne_zero : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ A.bz 1 l ≠ 0 := by
  by_contra! n
  exact not_forall_cocycle_comp_generators_eq_zero y fun l z => eq_zero_of_forall_sy_eq_zero₄ fun w => (Zc_hm_and_hm_comp₂ y w).2 ▸ sy_eq_zero_of_bz_eq_zero hB iq S tg nc y ch z (Zc_hm_and_hm_comp₂ y w).1 (n _ z) (n _ (Zc_hm_and_hm_comp₂ y w).1)
theorem actsByTwoScalars_of_similitude (k : Continuous T) (a : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → A.bz 1 (l ∘ T) = μ • A.bz 1 l)
    (b : ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m → sy (l ∘ T ∘ x) (m ∘ T ∘ x) = c * sy (l ∘ x) (m ∘ x)) : actsByTwoScalars A O T μ c := fun l z => ⟨a l z, fun e u m => by
  have zt := cocycle_comp_of_continuous ch k z
  have := cocycle_eq_on_of_comp_generators_eq y (d1_lin μ zt (d1_lin (-c) z (d1_zero _))) (d1_zero _) (eq_zero_of_forall_sy_eq_zero₄ fun w => ?_) u m
  · simpa [add_neg_eq_zero] using this
  obtain ⟨m', z', rfl⟩ : ∃ m, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m ∧ m ∘ x = w := ⟨_, Zc_hm_and_hm_comp₂ y w⟩
  have i := sy_eq_zero_of_bz_eq_zero hB iq S tg nc y ch zt (d1_lin (-μ) z' (cocycle_comp_of_continuous ch k z')) (by rw [a l z, e, smul_zero]) (by rw [bz_smul_add_of_cocycle z' (cocycle_comp_of_continuous ch k z'), a _ z', neg_smul, neg_add_cancel])
  exact sy_smul_add_eq_zero i (b _ l z' z)⟩
theorem exists_weight_zero_form_eq_zero_ne_zero : ∃ e, A.HasWeight₂ O.toSubgroup 0 e ∧ A.bz 1 e = 0 ∧ ∃ u ∈ O, e u ≠ 0 := by
  obtain ⟨m, n, e, l, G, -, -, he, hl, un⟩ := hB.2.2.2.2.2.2.2 p X Y.odd Y.Q A tg ⟨O, normal_of_ch ch⟩
  by_contra! o
  have sp : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c → ∃ b : Fin n → ℂ_[p], c ∘ x = fun k => ∑ i, b i * (l i ∘ x) k := fun c z => by
    obtain ⟨a, ha, -⟩ := un c z
    exact ⟨a.2, funext fun k => by simpa [o _ (he _).1 (he _).2 _ ((two_le_and_generators_mem y).2 k)] using ha _ ((two_le_and_generators_mem y).2 k)⟩
  have z : ∀ i j, sy (l i ∘ x) (l j ∘ x) = 0 := fun i j => eq_zero_of_smul_eq_char_zpow_mul Y.odd A.mp.rc.1 hB.2.2.2.2.1 (i := -1) (by decide) (nearOne_mono (nearOne_and (nearOne_and ((hB.2.2.2.2.2.2.1 p X Y.odd Y.Q A tg).2.2.1 O).1
    (iq p Y S _ h x y ch X A tg nc).2) (nearOne_and (hl i).1.2 (hl j).1.2)) fun s ⟨⟨⟨κ, g, _⟩, a⟩, b, c⟩ _ => by
      have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
      have := a κ g _ _ (hl i).1.1 (hl j).1.1
      have r : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
      rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ z]
      refine mul_left_cancel₀ z (.trans ?_ this)
      simp only [sy, Function.comp_apply, b κ g _ ((two_le_and_generators_mem y).2 _), c κ g _ ((two_le_and_generators_mem y).2 _), r, map_sum, map_sub, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
  have z' : ∀ j, l j ∘ x = 0 := fun j => eq_zero_of_forall_sy_eq_zero₄ fun w => by
    obtain ⟨b, e⟩ := sp _ (Zc_hm_and_hm_comp₂ y w).1
    rw [← (Zc_hm_and_hm_comp₂ y w).2, e, sy_sum_left]
    simp [z]
  exact not_forall_cocycle_comp_generators_eq_zero y fun c zc => by
    obtain ⟨b, e⟩ := sp c zc
    rw [e]
    funext k
    simp only [z', Pi.zero_apply, mul_zero, Finset.sum_const_zero]
end ProPGrothendieck.HyperbolicCurves
