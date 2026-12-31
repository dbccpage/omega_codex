import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.TorsionPointGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TrivialOnHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : Cu X Y.Q} {O : Subgroup Y.Q} {hh r n : ℕ} {x : Ix hh → Y.Q} {i₀ : Ix hh} {η : Fin r → Ix hh} (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
  (tg : A.IsProPGroupOfCurve₂) (en : EnumeratesComplementOfPair₂ i₀ η)
include S fr ch en
theorem exists_form_eq_dotProduct_coordinates (ζ : CharacterSpace₂ p O) (t : Tr ζ) (x0 : ζ.1 (x i₀) ≠ 1) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : ∃ w : Fin r → ℂ_[p], ∀ V, A.bz ζ.1 c V = (fun j => A.bz ζ.1 (kc O x i₀ ζ.1 (η j)) V) ⬝ᵥ w := by
  obtain ⟨-, e2, e3⟩ := characterDiscOfFreeGroup_holds p Y S O hh x fr ch
  obtain ⟨-, ri, -, r4⟩ := koszulCocycleRows_holds p Y S O hh x fr ch X A i₀ i₀
  obtain ⟨k, t⟩ := t
  obtain ⟨l₀, -, -, hl₀, -⟩ := e2 ζ
  have n := sub_ne_zero.2 x0
  refine ⟨((ζ.1 (x i₀) - 1) ^ 2)⁻¹ • fun j => sy (Pi.single (η j) 1) ((ζ.1 (x i₀) - 1) • c ∘ x - c (x i₀) • (ζ.1 ∘ x - 1)), fun V => ?_⟩
  have b : A.bz ζ.1 (ζ.1 - 1) V = 0 := by simpa using congrFun ((r4 l₀ hl₀).1 k 0 ζ ⟨by simp, fun u hu => by simp [pow_add, pow_mul, t u hu]⟩) V
  have r2 := ri _ _ _ (cocycle_character_sub_one₂ z) b
  rw [b, mul_zero] at r2
  rw [dotProduct_smul, dotProduct, q2_sum en (y := fun k => A.bz ζ.1 (kc O x i₀ ζ.1 k) V) (q2_y0 A V x i₀ e3 ri ζ.2.1 b n) (by simp [mul_comm]), symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, ← ri _ _ _ z b,
    show ζ.1 ∘ x - 1 = (ζ.1 - 1) ∘ x from rfl, ← r2, smul_eq_mul]
  field_simp
  ring
theorem noTraceOrthogonalMatrix_of_hasBigImageAt (hr : 2 ≤ r) {T : Set (MulAut Y.Q)} {N : Subgroup (MulAut Y.Q)} (hN : N = Subgroup.closure {κ ∈ T | IsTrivialOnHoms p O κ}) (ζ : CharacterSpace₂ p O) (b : HasBigImageAt O x i₀ η T ζ) (A : Cu X Y.Q) :
    NoTraceOrthogonalMatrix fun g : (⁅N, N⁆ : Subgroup _) => my O x i₀ η g ζ.1 := by
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds fr ch (fun i j => (koszulCocycleRows_holds p Y S O hh x fr ch X A i j).1) i₀
  have tv : ∀ g : N, IsTrivialOnHoms p O g.1 := fun g => (hN.trans_le ((Subgroup.closure_le (trivialOnHomsSubgroup₃ p ch)).2 fun _ a => a.2)) g.2
  have n' := pow_ne_zero 2 (sub_ne_zero.2 b.1)
  let ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p] :=
    { toFun := fun g => ((ζ.1 (x i₀) - 1) ^ 2)⁻¹ • my O x i₀ η g ζ.1
      map_one' := by rw [OneMemClass.coe_one, actionMatrix_one_eq_smul_one H.U en ζ.2.1, inv_smul_smul₀ n']
      map_mul' := fun a b => by
        have := actionMatrix_mul_eq_smul_actionMatrix H.U en H.ch (tv a).1 (tv b).1 (dp_sym (tv b).1) ζ.2.1
        rw [character_comp_eq_of_tv H (tv a), show ζ.1 (a.1 (x i₀)) = ζ.1 (x i₀) from congrFun (character_comp_eq_of_tv H (tv a) ζ) _] at this
        rw [smul_mul_assoc, mul_smul_comm, this, inv_smul_smul₀ n', MulMemClass.coe_mul] }
  refine fun U o => t9_big hr ρ (bg_of_forall_exists_eq_smul b.2 ?_) U fun g => ?_
  · rintro _ ⟨g, m, rfl⟩
    exact ⟨_, ⟨⟨g, hN.ge (Subgroup.subset_closure m)⟩, trivial, rfl⟩, _, (smul_inv_smul₀ n' _).symm⟩
  · beta_reduce at o ⊢
    rw [show ρ g = ((ζ.1 (x i₀) - 1) ^ 2)⁻¹ • my O x i₀ η g.1.1 ζ.1 from rfl, mul_smul_comm, Matrix.trace_smul, o ⟨g, N.map_subtype_commutator.le ⟨_, g.2, rfl⟩⟩, smul_zero]
include tg
theorem t9_one (hr : 2 ≤ r) {l} {V : Fin n → A.P} (lf : A.StableLineWithZeros O l V) {U : Set A.P} (hU : ∀ a, V a ∈ U) {T : Set X.Ω} (fT : T.Finite) {N : Subgroup (MulAut Y.Q)} (hN : N = Subgroup.closure {κ ∈ A.GaloisInducedAutomorphisms T | IsTrivialOnHoms p O κ}) (ζ ξ : CharacterSpace₂ p O)
    (tζ : Tr ζ) (tξ : Tr ξ) (bζ : HasBigImageAt O x i₀ η (A.GaloisInducedAutomorphisms T) ζ) (bξ : HasBigImageAt O x i₀ η (A.GaloisInducedAutomorphisms T) ξ) (tl : ∀ z (ψ ψ' : CharacterSpace₂ p O), ‖z‖ < (p : ℝ)⁻¹ → (∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u)) →
      (∀ u ∈ O, ψ'.1 u = ξ.1 u * NormedSpace.exp (z * l u)) → ∀ κ ∈ ⁅N, N⁆, (my O x i₀ η κ ψ.1).trace * (ψ'.1 (x i₀) - 1) ^ 2 = (my O x i₀ η κ ψ'.1).trace * (ψ.1 (x i₀) - 1) ^ 2) :
    ∃ B ≠ 0, (∀ g : (⁅N, N⁆ : Subgroup _), B * (ξ.1 (x i₀) - 1) ^ 2 • my O x i₀ η g ζ.1 = (ζ.1 (x i₀) - 1) ^ 2 • my O x i₀ η g ξ.1 * B) ∧ ∃ W ∈ U, ∀ j k,
      ((fun j => A.bz ξ.1 (kc O x i₀ ξ.1 (η j)) W) ᵥ* B) j * A.bz ζ.1 (kc O x i₀ ζ.1 (η k)) W = ((fun j => A.bz ξ.1 (kc O x i₀ ξ.1 (η j)) W) ᵥ* B) k * A.bz ζ.1 (kc O x i₀ ζ.1 (η j)) W := by
  have hl := lf.hb.1
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := by simpa using la 1 (one_mem _) 1 (one_mem _)
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, eq_neg_of_add_eq_zero_left (by rw [← la _ (inv_mem u) _ u, inv_mul_cancel, l0])⟩ }
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  have tv : ∀ g : (⁅N, N⁆ : Subgroup _), IsTrivialOnHoms p O (⁅N, N⁆.subtype g) := fun g => (hN.trans_le ((Subgroup.closure_le (trivialOnHomsSubgroup₃ p ch)).2 fun _ a => a.2)) (N.commutator_le_self g.2)
  obtain ⟨M, D, P, ι, Ψ, l1, l2, l3, l4, l5, l6, l7⟩ := t9_line S fr ch tg en lf ζ tζ bζ.1 _ tv q qO hq
  obtain ⟨M', D', P', ι', Ψ', m1, m2, m3, m4, m5, m6, m7⟩ := t9_line S fr ch tg en lf ξ tξ bξ.1 _ tv q qO hq
  have := Fin.nontrivial_iff_two_le.2 hr
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  obtain ⟨B, b0, b, a, c, ac, e⟩ := t9_abs l1 m1 (t9_N0 (funext l3 ▸ noTraceOrthogonalMatrix_of_hasBigImageAt S fr ch en hr hN ζ bζ A)) (t9_N0 (funext m3 ▸ noTraceOrthogonalMatrix_of_hasBigImageAt S fr ch en hr hN ξ bξ A))
    (fun g => seriesOnDisc_fst_eq (mul_mem (l6 g) m7) (mul_mem (m6 g) l7) fun z o => tl z _ _ o (l5 z o) (m5 z o) _ g.2)
    (((k2_nr.1 ((galoisActionAndLayers_holds p X Y.odd Y.Q A tg).2.2.1 ⊤).1).and (k2_nr.1 (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup T) from ⟨T, fT, fun _ => id⟩))).mono fun s ⟨⟨κ, G, _⟩, m⟩ g => by
      have : N.map (MulAut.conj κ).toMonoidHom ≤ N := by
        rw [hN, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro k ⟨⟨t, u, v⟩, w⟩
        exact Subgroup.subset_closure ⟨⟨_, mul_mem (mul_mem m u) (inv_mem m), galoisAction_mul (galoisAction_mul G v) (galois_action_graph_inv G)⟩, tv_conj₂ ch G.1 w⟩
      exact ⟨⟨_, Subgroup.commutator_mono this this ((Subgroup.map_commutator _ _ _).le ⟨_, g.2, rfl⟩)⟩, κ, G, rfl⟩)
    fun i j i' j' f mf h mh f0 h0 ev => by
      obtain ⟨c, o, e⟩ := k2_ind j_l1 Y.odd (V i).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
        (fun s => l (q s i) + -l (q s j) + -l (q s i') + l (q s j')) (k2_nr.2 (ev.mono fun s y => by
          replace y : f * ex (-l (q s j)) * (ex (-l (q s i')) * ga (X.res s) h) = h * ex (-l (q s j')) * (ex (-l (q s i)) * ga (X.res s) f) := y
          simp only [expSeries_add₂]
          linear_combination -(ex (l (q s i)) * ex (l (q s j'))) * y - ga (X.res s) f * h * he (l (q s i)) - ga (X.res s) f * h * ex (-l (q s i)) * ex (l (q s i)) * he (l (q s j'))))
      refine (lf.key ![i, j, i', j'] c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).imp And.left And.left
      rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, sub_eq_add_neg, sub_eq_add_neg]
      rfl
  have ms : ∀ (f : ℂ_[p]⟦X⟧) (A : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), (f • A).map constantCoeff = constantCoeff f • A.map constantCoeff := fun f A => by ext1; simp
  refine ⟨B, b0, fun g => by simpa only [ms, l3, l4, m3, m4, Subgroup.subtype_apply] using b g, _, hU (ι c), fun j k => ?_⟩
  simpa only [Matrix.mul_apply, Matrix.map_apply, l2, m2, ac, Matrix.vecMul, dotProduct] using e j k
end
theorem t9_holds : T9 := by
  rintro p _ Y S _ hh x fr ch X A tg nc rfl ky r i e T ζ ξ en r3 fT tζ tξ bζ bξ tl
  have hr : 2 ≤ r := by omega
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds fr ch (fun i j => (koszulCocycleRows_holds p Y S ⊤ hh x fr ch X A i j).1) i
  have o := fun U m => (ky U m).elim fun l a => a.elim fun n a => a.elim fun V a => t9_one S fr ch tg en hr a.1 a.2 fT rfl ζ ξ tζ tξ bζ bξ fun z ψ ψ' o b c κ k => by
    rw [funext fun u => b u trivial, funext fun u => c u trivial]
    exact tl l z a.1.hb.1 a.1.hb.2.1 o _ rfl κ k
  have nd := noTraceOrthogonalMatrix_smul (noTraceOrthogonalMatrix_of_hasBigImageAt S fr ch en hr rfl ζ bζ A) (pow_ne_zero 2 (sub_ne_zero.2 bξ.1))
  obtain ⟨B, b0, b, -⟩ := o _ univ_mem
  have bζ' := fun c => exists_form_eq_dotProduct_coordinates (A := A) S fr ch en ζ tζ bζ.1 (c := c)
  have sm := fun a => q3_sum Y.odd A fr.1 ξ.2.1 a _ (fun j => H.U.k ξ.2.1 i (e j)) .univ
  obtain ⟨V₀, v₀⟩ : ∃ V, (fun j => A.bz ξ.1 (kc ⊤ x i ξ.1 (e j)) V) ≠ 0 := by
    by_contra! y
    have a := Submodule.finrank_mono (show LinearMap.ker (formLinearMap (ξ.1 ∘ x - 1)) ≤ A.KernelCocycleValues ⊤ x ξ.1 from fun w u => by
      obtain ⟨c, c1, c2, -⟩ := ((characterDiscOfFreeGroup_holds p Y S ⊤ hh x fr ch).2.2 ξ.1 w ξ.2.1).2 u
      obtain ⟨w, c3⟩ := exists_form_eq_dotProduct_coordinates (A := A) S fr ch en ξ tξ bξ.1 c1
      exact Submodule.subset_span ⟨c, c1, c2, funext fun V => by rw [c3, y, zero_dotProduct]; rfl⟩)
    have b := q3_dim (ξ.1 ∘ x - 1)
    rw [kernelValuesFinrank_holds p Y S ⊤ hh x fr ch X A tg nc ξ tξ] at a
    have : 2 ≤ hh := fr.2.elim fun _ z => z.2.1
    omega
  have cf := (koszulCocycleRows_holds p Y S ⊤ hh x fr ch X A i i).2.2.1
  have zz : ∀ y y' : A.P → Fin r → ℂ_[p], (∀ j, IsSumOfFunctionValues X A.t A.B (y · j)) → (∀ j, IsSumOfFunctionValues X A.t A.B (y' · j)) → ∀ q : MvPolynomial (Fin r ⊕ Fin r) ℂ_[p],
      (∃ᶠ V in A.𝓩, MvPolynomial.eval (Sum.elim (y V) (y' V)) q = 0) → ∀ V, MvPolynomial.eval (Sum.elim (y V) (y' V)) q = 0 := fun y y' a a' q h => by
    refine congrFun ((zeros_lemma_holds p X Y.odd A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V => Sum.elim (y V) (y' V)) (Sum.rec a a') q) ?_)
    refine Set.Infinite.mono ?_ (frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h))
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  replace zz := zz (fun V j => A.bz ζ.1 (kc ⊤ x i ζ.1 (e j)) V) (fun V j => A.bz ξ.1 (kc ⊤ x i ξ.1 (e j)) V) (fun j => cf ζ _ tζ (H.U.k ζ.2.1 i _)) fun j => cf ξ _ tξ (H.U.k ξ.2.1 i _)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mt (Matrix.eq_zero_of_vecMul_eq_zero ((intertwiner_det_ne_zero_and_proportional nd b b).1 b0)) v₀)
  let q : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℂ_[p] := fun k => ∑ a, .X (.inr a) * .C (B a k)
  have eq : ∀ y y' k, MvPolynomial.eval (Sum.elim y y') (q k) = (y' ᵥ* B) k := fun y y' k => by simp [q, Matrix.vecMul, dotProduct]
  have z1 := not_frequently.1 (mt (fun h => (eq _ _ j).symm.trans (zz (q j) h V₀)) hj)
  have z2 := fun k => zz (q j * .X (.inl k) - q k * .X (.inl j)) (frequently_iff.2 fun {U} m => by
    obtain ⟨B', b0', b', W, w, c⟩ := o U m
    obtain ⟨α, β, n, y⟩ := (intertwiner_det_ne_zero_and_proportional nd b b').2
    have a0 : α ≠ 0 := fun a => n.elim (· a) fun n => smul_ne_zero n b0' (by rw [← y, a, zero_smul])
    refine ⟨W, w, ?_⟩
    simp only [map_sub, map_mul, eq, MvPolynomial.eval_X, Sum.elim_inl]
    rw [(eq_inv_smul_iff₀ a0).2 y]
    simp only [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, c j k, sub_self])
  simp only [map_sub, map_mul, eq, MvPolynomial.eval_X, Sum.elim_inl, sub_eq_zero] at z1 z2
  refine ⟨fun V => A.bz ζ.1 (kc ⊤ x i ζ.1 (e j)) V / ((fun j => A.bz ξ.1 (kc ⊤ x i ξ.1 (e j)) V) ᵥ* B) j, fun c z => ?_⟩
  obtain ⟨w, hw⟩ := bζ' c z
  refine ⟨_, (sm (B *ᵥ w)).1, z1.mono fun V n => ?_⟩
  rw [(sm _).2, Finset.sum_apply, hw, show ∑ k, ((B *ᵥ w) k • A.bz ξ.1 (kc ⊤ x i ξ.1 (e k))) V = _ from (dotProduct_comm _ fun j => A.bz ξ.1 (kc ⊤ x i ξ.1 (e j)) V).trans (Matrix.dotProduct_mulVec _ _ _),
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, div_mul_eq_mul_div, mul_comm _ (_ ᵥ* B <| k), ← z2 k V, mul_div_cancel_left₀ _ n]
end ProPGrothendieck.HyperbolicCurves
