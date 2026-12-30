import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.OrthogonalDeformation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.DegreeOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.WeightOneRationalForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.CharacterExponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.SymplecticForm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
section
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (A : Cu X Q) (hp : p ≠ 2)
include hp
theorem formValue_one_zero : A.bz 1 0 = 0 := by simpa using ((co_holds p X hp _ _ _ _ _ A.mp ⊤).2 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)
theorem rank_le_card_of_homs_determined {n : ℕ} (h : A.HasRank₂ ⊤ n) {I : Type} [Fintype I] (y : I → Q) (o : ∀ l : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l ∘ y = 0 → l = 0) : n ≤ Fintype.card I := by
  classical
  obtain ⟨l, z, li⟩ := h
  have : LinearIndependent ℂ_[p] fun i => l i ∘ y := Fintype.linearIndependent_iff.2 fun c e => Fintype.linearIndependent_iff.1 li c (by
    have k : ∀ s : Finset (Fin n), NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ s, c i • l i) ∧ A.bz 1 (∑ i ∈ s, c i • l i) = ∑ i ∈ s, c i • A.bz 1 (l i) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨d1_zero _, formValue_one_zero A hp⟩
      | insert i s m k =>
        rw [Finset.sum_insert m, Finset.sum_insert m, ← k.2]
        exact ⟨d1_lin _ (z i) k.1, ((co_holds p X hp _ _ _ _ _ A.mp ⊤).2 1 _ (z i)).2.1 _ _ k.1⟩
    rw [← (k _).2, o _ (k _).1 (funext fun j => by simpa using congrFun e j), formValue_one_zero A hp])
  simpa using this.fintype_card_le_finrank
omit hp [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem galois_action_one : A.IsCompatibleAutomorphismPair 1 1 := ⟨continuous_id, fun g m => by simp [m]⟩
omit hp in
theorem hom_eq_zero_of_isFreeProPOn {n : ℕ} {x : Fin n → Q} (fr : Fr p ⊤ x) (l : Q → ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (e : l ∘ x = 0) : l = 0 := funext fun a => by simpa [e] using norm_cocycle_le_norm_comp_generators fr z a trivial
include A in
theorem exists_isFormalCocycle_coeff_zero_eq_of_free {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p ⊤ x) {l m : Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l) (l0 : l ≠ 0) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : ∃ d, IsFormalCocycle l d ∧ (fun a => coeff 0 (d a)) = m := by
  wlog x0 : l (x 0) ≠ 0 generalizing x
  · obtain ⟨i, o⟩ := Function.ne_iff.1 (mt (hom_eq_zero_of_isFreeProPOn fr l hl.1) l0)
    exact this (z3_perm fr (Equiv.swap 0 i)) (by simpa using o)
  obtain ⟨-, F, -, -, hF, -⟩ := line_germs_det_ne_zero A hp r1 fr hl x0 (H := Unit) (fun _ => 1) 1 (fun _ => galois_action_one A) (fun _ => 1) (fun _ u => by simp [cyclotomicScalar, k2_1]) ⊥ fun _ _ _ => rfl
  let c := fun u => mk fun n => coeff (n + 1) ((ex ∘ l - 1) u)
  have q : ∀ u, (ex ∘ l - 1) u = PowerSeries.X * c u := fun u => by
    rw [eq_X_mul_shift_add_const ((ex ∘ l - 1) u), ← coeff_zero_eq_constantCoeff_apply, show coeff 0 ((ex ∘ l - 1) u) = 0 from (congrArg _ (mul_one _)).symm.trans (coeff_exp_sub_one_mul (l u) 1).1, map_zero, add_zero]
  have c1 : c ∈ formalCocycleModule l := ⟨fun n => by simpa only [c, coeff_mk] using (exp_sub_one_mem_formalCocycleModule hl.1).1 (n + 1), fun u v => mul_left_cancel₀ X_ne_zero (by rw [← q, (exp_sub_one_mem_formalCocycleModule hl.1).2, q, q]; ring)⟩
  have c2 : ∀ u, coeff 0 (c u) = l u := fun u => by simpa [c] using (coeff_exp_sub_one_mul (l u) 1).2
  have f : ∀ k j, F k (x j) = Pi.single (M := fun _ => ℂ_[p]⟦X⟧) k.succ 1 j := fun k => congrFun (hF k).2
  have o := add_mem ((formalCocycleModule l).smul_mem (C (m (x 0) / l (x 0))) c1) (sum_mem (t := Finset.univ) fun k _ => (formalCocycleModule l).smul_mem (C (m (x k.succ) - m (x 0) / l (x 0) * l (x k.succ))) (hF k).1)
  refine ⟨_, o, funext fun a => dp_ext (z3_H A hp r1 fr).U (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)) z (fun j => ?_) trivial⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, coeff_C_mul, c2, f]
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩ <;> simp [Pi.single_apply, x0, (Fin.succ_ne_zero _).symm, apply_ite]
end
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isProPSurfaceGroup_of_no_cusp (hp : p ≠ 2) {X : ClosedCurveField p} {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂) {n : ℕ} (rk : A.HasRank₂ ⊤ (n + 3)) (nc : ∀ V, ¬ A.IsCuspPlace V) :
    ∃ (g : ℕ) (a b : Fin g → Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p Q g) := by
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  have e : k.ker = MaxProPUnramifiedKernel M ∅ p := G.2.2.2.trans (by_contra fun n => let ⟨V, c⟩ := exists_cusp_of_nu_ne G hJ hI n; nc V c)
  have cv : Cv M ∅ := ⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩
  have := G.1.2.2.2.1
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  have hQ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M ∅ cv
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := k.comp ψ.toMonoidHom) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← e]; rfl⟩
  have hg := rank_le_card_of_homs_determined A hp rk (Sum.elim a b) fun l z o => (continuousOn_univ.1 z.2.1).ext_on (dense_closure_presentation_generators hP h) continuous_const fun u m => by
    induction m using Subgroup.closure_induction with
    | mem u m =>
      rcases m with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩
      exacts [congrFun o (.inl i), congrFun o (.inr i), i.elim0]
    | one => exact dp_one z
    | mul u v _ _ i j => simp [map_mul_of_trivial_cocycle z, i, j]
    | inv u _ i => simpa [i, dp_one z] using (map_mul_of_trivial_cocycle z u⁻¹ u).symm
  have s := isProPSurfaceGroup_of_presentation_no_punctures (by simp at hg; omega) h
  obtain ⟨S, -⟩ := curveRestriction_T0 p { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s } X M k ⟨cv, G.2.1, G.2.2.1, e⟩
  exact ⟨g, a, b, hQ, s, ⟨S⟩⟩
end
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem exists_two_isFormalCocycle_sum_coeff_zero {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) {l : Fin 2 → Y.Q → ℂ_[p]} {m} (hl : ∀ i, IsBoundedHom ⊤ (l i))
    (li : LinearIndependent ℂ_[p] fun i => A.bz 1 (l i)) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) (o : A.bz 1 m = 0) :
    ∃ d : Fin 2 → Y.Q → ℂ_[p]⟦X⟧, (∀ i, IsFormalCocycle (l i) (d i) ∧ A.bz 1 (fun y => coeff 0 (d i y)) = 0) ∧ ∀ y, m y = ∑ i, coeff 0 (d i y) := by
  obtain ⟨h, x, hs⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  have lf : ∀ j c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → sy (l j ∘ x) (c ∘ x) = 0 → ∃ d, IsFormalCocycle (l j) d ∧ (fun a => coeff 0 (d a)) = c := fun j c z o => by
    obtain ⟨i, x0⟩ : ∃ i, l j (x i) ≠ 0 := not_forall.1 fun o => li.ne_zero j ((orthogonal_formKernel_iff S hs tg nc (hl j).1).1 fun _ _ _ => by simp [sy, o])
    obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
    obtain ⟨-, F, -, -, -, -, hF, -⟩ := line_germs_adjugate_det_ne_zero S hs (hl j) en x0 A (H := Unit) (fun _ => 1) 1 (fun _ => galois_action_one A) (fun _ => 1) (fun _ u => by simp [cyclotomicScalar, k2_1]) ⊥ fun _ _ _ => rfl
    exact h1c_lift (m4_H S hs i).U x0 hF z o
  have sl : ∀ v (t : ℂ_[p]) (a b : Y.Q → ℂ_[p]), sy v ((t • a + b) ∘ x) = t * sy v (a ∘ x) + sy v (b ∘ x) := fun v t a b => by
    rw [show (t • a + b) ∘ x = t • a ∘ x + b ∘ x from rfl, symplecticForm_add_right₂, symplecticForm_smul_right₂]
  have bl : ∀ (t : ℂ_[p]) {a b}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 a → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 b → A.bz 1 a = 0 → A.bz 1 b = 0 → A.bz 1 (t • a + b) = 0 := fun t a b za zb oa ob => funext fun V => by rw [formValue_smul_add A _ za zb, oa, ob]; simp
  obtain ⟨e, ze, be, e1, e0⟩ : ∃ e, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 e ∧ A.bz 1 e = 0 ∧ sy (l 1 ∘ x) (e ∘ x) = 0 ∧ sy (l 0 ∘ x) (e ∘ x) ≠ 0 := by
    by_contra! k
    obtain ⟨a, b⟩ := linearIndependent_fin2.1 li
    obtain ⟨c, zc, bc, n⟩ : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c ∧ A.bz 1 c = 0 ∧ sy (l 1 ∘ x) (c ∘ x) ≠ 0 := by
      by_contra! k
      exact a ((orthogonal_formKernel_iff S hs tg nc (hl 1).1).1 k)
    have := (orthogonal_formKernel_iff S hs tg nc (d1_lin (-(sy (l 0 ∘ x) (c ∘ x) / sy (l 1 ∘ x) (c ∘ x))) (hl 1).1 (hl 0).1)).1 fun e ze be => by
      have := k _ (d1_lin (-(sy (l 1 ∘ x) (e ∘ x) / sy (l 1 ∘ x) (c ∘ x))) zc ze) (bl _ zc ze bc be) (by rw [sl, neg_mul, div_mul_cancel₀ _ n, neg_add_cancel])
      rw [sl] at this
      rw [sy_antisymm, sl, sy_antisymm (e ∘ x), sy_antisymm (e ∘ x)]
      linear_combination this
    refine b (sy (l 0 ∘ x) (c ∘ x) / sy (l 1 ∘ x) (c ∘ x)) (funext fun V => ?_)
    have := (formValue_smul_add A _ (hl 1).1 (hl 0).1 V).symm.trans (congrFun this V)
    rw [neg_mul, Pi.zero_apply, neg_add_eq_zero] at this
    exact this
  generalize ht : sy (l 0 ∘ x) (m ∘ x) / sy (l 0 ∘ x) (e ∘ x) = t
  obtain ⟨d, d1, d2⟩ := lf 0 _ (d1_lin (-t) ze z) (by rw [sl, ← ht, neg_mul, div_mul_cancel₀ _ e0, neg_add_cancel])
  obtain ⟨d', d3, d4⟩ := lf 1 _ (d1_lin (t - 1) ze ze) (by rw [sl, e1, mul_zero, add_zero])
  refine ⟨![d, d'], Fin.forall_fin_two.2 ⟨⟨d1, (congrArg _ d2).trans (bl _ ze z be o)⟩, d3, (congrArg _ d4).trans (bl _ ze ze be be)⟩, fun y => ?_⟩
  rw [Fin.sum_univ_two]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrFun d2 y) (congrFun d4 y)).symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem weightZeroClassesLift_holds : ProPGrothendieck.HyperbolicCurves.WeightZeroClassesLift := by
  rintro p _ X hp Q _ _ _ _ _ _ A ⟨tg, -, rk⟩ l m hl li z o
  by_cases cs : ∃ V, A.IsCuspPlace V
  · obtain ⟨M, C, k, G, hJ, hI⟩ := tg
    obtain ⟨g, n, a, b, y, ⟨fr, -⟩, -⟩ := exists_mc_of_normal_of_cusp (O := ⊤) hp G hJ hI isOpen_univ cs
    generalize Fin.append (Fin.append a b) (y ∘ .succ) = x at fr
    generalize g + g + n = N at x fr
    have := rank_le_card_of_homs_determined A hp rk x (hom_eq_zero_of_isFreeProPOn fr)
    rw [Fintype.card_fin] at this
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
    obtain ⟨d, d1, rfl⟩ := exists_isFormalCocycle_coeff_zero_eq_of_free A hp (by omega) fr (hl 0) (fun e => li.ne_zero 0 ((congrArg _ e).trans (formValue_one_zero A hp))) z
    exact ⟨![d, 0], Fin.forall_fin_two.2 ⟨⟨d1, o⟩, zero_mem (formalCocycleModule (l 1)), formValue_one_zero A hp⟩, fun y => by simp⟩
  · obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := exists_isProPSurfaceGroup_of_no_cusp hp tg rk (not_exists.1 cs)
    exact exists_two_isFormalCocycle_sum_coeff_zero (Y := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s }) S tg (not_exists.1 cs) hl li z o
end ProPGrothendieck.HyperbolicCurves
