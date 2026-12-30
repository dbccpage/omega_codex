import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.RootsInTateAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.SheetCentre.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.TameElements.Commutator

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise Classical
theorem logarithmic_forms_not_glue_places {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (S : Finset (Place k F))
    (g : 3 ≤ 2 * gen k F + S.card) (g1 : S.card ≠ 1) (P : Place k F) (s : Finset (Place k F)) (c : s.card = 3) (n : ∀ R ∈ insert P s, R ∉ S)
    (h : ∀ ω : F, ω ≠ 0 → (∀ R : Place k F, -(if R ∈ S then 1 else 0) ≤ formOrder₂ R ω) → 1 ≤ formOrder₂ P ω → ∀ R ∈ s, 1 ≤ formOrder₂ R ω) : False := by
  by_cases o : S = ∅
  · subst o
    exact regular_forms_not_glue_three_places (by simp at g; omega) P s c (by simpa using h)
  have := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 o)
  obtain ⟨D, d, e⟩ : ∃ D : Finset (Place k F) → AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, (∀ T, deg (D T) = T.card - S.card) ∧ ∀ T R, D T R = (if R ∈ T then 1 else 0) - if R ∈ S then 1 else 0 :=
    ⟨fun T => ∑ i ∈ T, Finsupp.single i 1 - ∑ i ∈ S, Finsupp.single i 1, fun T => by rw [← deg_sum_single_one_eq_card T id, ← deg_sum_single_one_eq_card S id]; exact Finsupp.sum_sub_index (by simp), fun T R => by simp [Finsupp.single_apply]⟩
  have a : dm k (WW (D {P})) ≤ dm k (WW (D s)) := by
    have := finiteDimensional_WS (D s)
    rw [dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS]
    refine Submodule.finrank_mono fun ω m => ?_
    rw [mem_formSubspaceOfDivisor_iff, or_iff_not_imp_left] at m ⊢
    intro o R
    have u : ∀ R : Place k F, -(if R ∈ S then 1 else 0) ≤ formOrder₂ R ω := fun R => le_trans (by rw [e]; split_ifs <;> simp) (m o R)
    rw [e]
    by_cases i : R ∈ s
    · simpa [i, n R (by simp [i])] using h ω o u (by simpa [e, n P (by simp)] using m o P) R i
    simpa [i] using u R
  have r := riemann_roch₂ (D s)
  have r' := riemann_roch₂ (D {P})
  have := cliffordInequality_holds₃ (D s)
  rw [d] at *
  rw [Finset.card_singleton] at r'
  omega
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {t : X.Ω} {B : Set (Qb p)}
theorem three_le_two_mul_genus_add_card {M : IntermediateField (Qb p) X.Ω} (j : A.J = X.PointwiseFixingSubgroup M) {g} (gn : IsFunctionFieldOfGenus (Qb p) M g) {S} (hS : IsCuspSet M A S) (h : A.IsHyperbolic₂) : 3 ≤ 2 * g + S.card := by
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, G⟩, k⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M X.Ω S
  obtain ⟨α, β, x, pre⟩ := pk p (Qb p) M X.Ω F π S ⟨.id _⟩ G
  have rg := (fixingAutInclusion_range M).trans j.symm
  obtain ⟨H, o, r, ⟨e, i⟩, a, a', b, b', c⟩ := h p hp.out
  obtain ⟨a, rfl⟩ := rg.ge a'
  obtain ⟨b, rfl⟩ := rg.ge b'
  by_contra n
  have : π a * π b = π b * π a := (em (gen (Qb p) M = 0)).elim (fun z => comm_of_genus_zero_of_punctures_le_two (k F π G).1 pre z (by omega) _ _) fun z => comm_of_genus_le_one_of_punctures_trivial (k F π G).1 pre (by omega) (fun c => by have := c.2; omega) _ _
  refine c (by
    simpa using (G.2.2 (a * b * a⁻¹ * b⁻¹)).1 (by simp [this]) (H.comap (fixingAutInclusion M)) (r.comap ((fixingAutInclusion M).codRestrict A.J fun g => rg.le ⟨g, rfl⟩)) (isOpen_comap_fixingAutInclusion j hS o).1
      ⟨e, by rw [Subgroup.index_comap, rg, i]⟩ fun V O δ n i => o.2.2 O ((pl_iff_exists_place_comap_eq₂ O).2 ⟨V, i.1⟩) (mt (hS V O i.1).2 n) _ (rg.le ⟨δ, rfl⟩) (smul_valuationSubring_eq_iff₂.2 fun z => (i.2 z).symm))
variable (U t B) in
def isLogarithmicFormCoeff (f : X.Ω) : Prop := (∀ u ∈ U.J, u f = f) ∧ (∀ V ∈ X.PP t Bᶜ, f ∈ V) ∧ ∀ V w w', IsParameterWithDlog t B V w w' → w' * f ∈ V ∧ ((∃ l, U.IsPadicClass p l ∧ ∃ u ∈ U.J, u • V = V ∧ l u = 1) ∨ V.valuation (w' * f) < 1)
theorem sheetValue_geo (p2 : p ≠ 2) (h : A.IsHyperbolic₂) (le : A.IsCoveringWithSameCusps U) (ft : A.J ≤ X.PointwiseFixingSubgroup {t}) (rc : IsUnramifiedContinuousRep X t B U.J (n := 0) 1) (nc : ∀ V ∈ X.PP t Bᶜ, V ∉ U.C) {s} (sJ : s ∈ A.J) (s1 : s ∉ U.J) (s2 : s * s ∉ U.J) : ∃ f, isLogarithmicFormCoeff U t B f ∧ s f ≠ f := by
  by_contra! no
  have L := fun (A A₁ : CurveWithCusps X) le => ((levelsRanksParameters_holds p X p2 A).2.1 A₁ le).2.2.2
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing U
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  have hy := three_le_two_mul_genus_add_card j gn hS (Hy_of_Le le h)
  have := fun (o : S.card = 1) => show 3 ≤ 2 * g from by
    obtain ⟨M', g', gn', j'⟩ := exists_intermediateField_genus_group_eq_fixing A
    have := isAlgebraic_of_gn gn'
    obtain ⟨S', hS'⟩ := exists_isCuspSet j'
    obtain ⟨b, m⟩ := Finset.card_pos.1 (o ▸ one_pos)
    obtain ⟨V, v⟩ := rep_ext (algebraMap M X.Ω) b.1
    have c := le.2 ▸ (hS b V (ValuationSubring.ext _ _ v)).1 m
    obtain ⟨b', e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M') V).1 (A.st V c).1
    have hy' := three_le_two_mul_genus_add_card j' gn' hS' h
    have e1 := (eulerRank_iff_two_mul_genus_add_card j' hS' (fun B le => (L A B le).2) gn' ⟨b', (hS' b' V e).2 c⟩ (2 * g' + S'.card - 2)).2 (by omega)
    have := (eulerRank_iff_two_mul_genus_add_card j hS (fun B le => (L U B le).2) gn ⟨b, m⟩ _).1 fun q hq k A₁ l => (e1 q hq k A₁ (curveWithCusps_le_trans le l)).trans (by rw [← Subgroup.relIndex_mul_relIndex _ _ _ l.1.1 le.1.1, mul_comm (A₁.J.relIndex _), ← mul_assoc])
    have := Nat.mul_le_mul (show 1 ≤ 2 * g' + S'.card - 2 by omega) ((Nat.two_le_iff _).2 ⟨(L A U le).1, fun o => s1 (Subgroup.relIndex_eq_one.1 o sJ)⟩)
    omega
  obtain ⟨S', g3, g1, r⟩ : ∃ S' : Finset (Place (Qb p) M), 3 ≤ 2 * g + S'.card ∧ S'.card ≠ 1 ∧ ∀ b ∈ S', ∀ V : X.ValuationRings, V.comap (algebraMap M _) = b.1 → ∃ l, U.IsPadicClass p l ∧ ∃ u ∈ U.J, u • V = V ∧ l u = 1 :=
    (em (S.card = 1)).elim (fun o => ⟨∅, this o, by simp, by simp⟩) fun o => ⟨S, hy, o, fun b m V v => by
      obtain ⟨b', m', n⟩ := Finset.exists_mem_ne (lt_of_le_of_ne (Finset.card_pos.2 ⟨b, m⟩) (Ne.symm o)) b
      exact exists_class_stabilizer_apply_eq_one j hS gn m m' n v p⟩
  have ht := rc.1
  obtain ⟨τ, rfl⟩ : ∃ τ : M, τ.1 = t := ⟨⟨t, by_contra fun n => by
    have := isGalois_of_isAlgebraic_ambient (L := M)
    exact n (((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) t).2 fun u => mem_Fx_singleton_iff.1 (ft (le.1.1 (j.ge ((fixingAutInclusion_range M).le ⟨u, rfl⟩))))).elim fun z e => e ▸ z.2)⟩, rfl⟩
  obtain ⟨_, _, _, rfl⟩ := gn
  have hd : dx (Qb p) M τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := M)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := M) W).1
  obtain ⟨z, zB⟩ := rc.2.1.eventually_cofinite_notMem.exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X p2).2 _ ht).2.1 z).1
  replace v : ∀ g ∈ A.J, g⁻¹ • V ∈ X.PP τ.1 Bᶜ := fun g m => smul_mem_PP_of_mem_Fx_insert_Cs (l1_le ft (inv_mem m)) ⟨v.1, v.2.1, v.2.2 ▸ zB⟩
  have fr : ∀ g ∈ A.J, g ∉ U.J → ∀ W ∈ X.PP τ.1 Bᶜ, pl W ≠ pl (g⁻¹ • W) := fun g m n W v k => by
    obtain ⟨u, u1, u2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) W (g⁻¹ • W)).1 (by rw [hpl _ v.1, hpl _ (Pl_smul_valuationSubring v.1 _), k])
    exact n ((mul_mem_cancel_right (j.ge u1)).1 (le.1.2.2 W v.1 (le.2 ▸ nc W v) _ (mul_mem m (le.1.1 (j.ge u1))) (by rw [mul_smul, u2, smul_inv_smul])))
  have ur : ∀ W ∈ X.PP τ.1 Bᶜ, formOrder₂ (pl W) (dx (Qb p) M τ) = 0 := fun W w => basePoints_aux (hpl _ w.1) p2 (j ▸ rc) w
  have nS : ∀ W ∈ X.PP τ.1 Bᶜ, pl W ∉ S' := fun W w m => by
    obtain ⟨l, a, u, b, c, d⟩ := r _ m W (hpl _ w.1)
    simpa [d] using Hz_apply_eq_zero_of_mem_K a (Subgroup.mem_sInf.2 fun _ o => o.2.2 W w.1 (nc W w) u b c)
  have v0 := v 1 (one_mem _)
  rw [inv_one, one_smul] at v0
  refine logarithmic_forms_not_glue_places S' g3 g1 (pl V) {pl V, pl (s⁻¹ • V), pl ((s * s)⁻¹ • V)} (Finset.card_eq_three.2 ⟨_, _, _, fr s sJ s1 V v0, fr _ (mul_mem sJ sJ) s2 V v0,
    by simpa [mul_smul] using fr s sJ s1 _ (v s sJ), rfl⟩) (by simpa using ⟨nS V v0, nS _ (v s sJ), by simpa using nS _ (v _ (mul_mem sJ sJ))⟩) fun ω o m z => ?_
  have o' := div_ne_zero o hd
  have dv : ∀ R : Place (Qb p) M, formOrder₂ R ω = ord R (ω / dx (Qb p) M τ) + formOrder₂ R (dx (Qb p) M τ) := fun R => by rw [← ordw_mul_eq_ord_add_ordw R o' hd, div_mul_cancel₀ _ hd]
  generalize ω / dx (Qb p) M τ = f at *
  have e := no f ⟨fun u i => mem_Fx_iff_forall_apply_eq.1 (j.le i) _ f.2, fun W w => (i4_mem (hpl _ w.1) f).2 (by have := m (pl W); rw [if_neg (nS W w), dv, ur W w] at this; omega), fun W w w' k => by
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht k
    have a := m (pl W)
    rw [dv] at a
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 o']
    split_ifs at a with c
    exacts [⟨by omega, .inl (r _ c W (hpl _ v))⟩, ⟨by omega, .inr (.inr (by omega))⟩]⟩
  have k : ∀ g ∈ A.J, g f = f → 1 ≤ formOrder₂ (pl (g⁻¹ • V)) ω := fun g i l => by
    rw [dv, ur V v0, add_zero, ← or_iff_right (b := 1 ≤ _) o', ← i4_lt (hpl _ v0.1), ← l, ← smul_inv_smul g V, valuation_smul_apply_lt_one_iff, i4_lt (hpl _ (v g i).1), or_iff_right o'] at z
    rwa [dv, ur _ (v g i), add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl | rfl | rfl)
  exacts [z, k s sJ e, k _ (mul_mem sJ sJ) (by rw [AlgEquiv.mul_apply, e, e])]
theorem exists_eq_sum_mul_continuous_additive_padicInt {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {s : Finset Q} (d : (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) {l : Q → ℂ_[p]} (c : Continuous l) (h : ∀ a b, l (a * b) = l a + l b) :
    ∃ (k : ℕ) (ν : Fin k → Q → ℤ_[p]) (w : Fin k → ℂ_[p]), (∀ i, Continuous (ν i) ∧ ∀ a b, ν i (a * b) = ν i a + ν i b) ∧ ∀ q, l q = ∑ i, w i * zC p (ν i q) := by
  let M := Submodule.span ℚ_[p] (l '' s)
  have : FiniteDimensional ℚ_[p] M := .span_of_finite _ (s.finite_toSet.image l)
  have m : ∀ q, l q ∈ M := fun q => (Subgroup.topologicalClosure_minimal _ (t := M.toAddSubgroup.toSubgroup.comap (MonoidHom.mk' (fun q => Multiplicative.ofAdd (l q)) h)) ((Subgroup.closure_le _).2 fun q o => Submodule.subset_span ⟨q, o, rfl⟩)
    (M.closed_of_finiteDimensional.preimage c)) (d.ge trivial)
  let b := Module.finBasis ℚ_[p] M
  have k := b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp (c.subtype_mk m)
  obtain ⟨C, hC⟩ := (isCompact_range k).isBounded.exists_norm_le
  obtain ⟨a, a0, a1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := (|C| + 1)⁻¹) (by positivity)
  rw [lt_inv_comm₀ a0 (by positivity), ← one_div, lt_div_iff₀ a0] at a1
  refine ⟨_, fun i q => ⟨a * b.equivFun ⟨l q, m q⟩ i, (norm_mul _ _).trans_le ?_⟩, fun i => a⁻¹ • (b i).1, fun i => ⟨(((continuous_apply i).comp k).const_mul a).subtype_mk _, fun x y => Subtype.ext ?_⟩, fun q => ?_⟩
  · nlinarith [show ‖b.equivFun ⟨l q, m q⟩ i‖ ≤ |C| from (norm_le_pi_norm _ i).trans ((hC _ ⟨q, rfl⟩).trans (le_abs_self C))]
  · show a * b.equivFun ⟨l (x * y), m _⟩ i = _
    rw [show (⟨l (x * y), m _⟩ : M) = ⟨l x, m x⟩ + ⟨l y, m y⟩ from Subtype.ext (h x y), map_add]; exact mul_add _ _ _
  refine (congrArg Subtype.val (b.sum_equivFun ⟨l q, m q⟩)).symm.trans ((Submodule.coe_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact (show _ = (a * b.equivFun ⟨l q, m q⟩ i) • a⁻¹ • (b i).1 by rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (norm_pos_iff.1 a0), one_mul]; rfl).trans ((Algebra.smul_def _ _).trans (mul_comm _ _))
theorem exists_Rc_of_J_le_Fx (p2 : p ≠ 2) (U : CurveWithCusps X) (ht : Transcendental (Qb p) t) (ft : U.J ≤ X.PointwiseFixingSubgroup {t}) : ∃ (B : _) (n : ℕ) (G : Fin n → X.Ω), IsUnramifiedContinuousRep X t B U.J (n := 0) 1 ∧ (∀ V ∈ X.PP t Bᶜ, V ∉ U.C) ∧
    (∀ i, (∀ u ∈ U.J, u (G i) = G i) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → V ∉ U.C → (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ U.J) → G i ∈ V) ∧
    (∀ b, U.IsPadicClass p b → IsUnramifiedContinuousRep X t B U.J (fun s => !![1, zC p (b s); 0, 1]) ∧ ∃ a : Fin n → ℂ_[p], ∀ W ∈ X.PP t Bᶜ, cr X t 1 (fun s => zC p (b s)) W = ∑ i, a i * X.ev W (G i)) ∧
    ∀ f, isLogarithmicFormCoeff U t B f → ∃ (k : ℕ) (b : Fin k → _) (w : Fin k → ℂ_[p]), (∀ i, U.IsPadicClass p (b i)) ∧ ∀ W ∈ X.PP t Bᶜ, ∑ i, w i * cr X t 1 (fun s => zC p (b i s)) W = X.ev W f := by
  obtain ⟨T, fT, hT⟩ := U.fin
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, tB, h⟩ := exists_proPGroupOf p2 U ht ft (fT.image (X.ev · t))
  have le := l1_le ft
  generalize hE : (⟨t, B, U.J, π, mp⟩ : HyperbolicCurves.Cu X Q) = E at h
  obtain ⟨m₀, m, e₀, l, G, -, sG, w0, w1, un⟩ := weightsZeroAndOne_holds p X p2 Q E h.1 ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  replace sG : ∀ f, E.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G) := sG
  have lg := fun i => (sG _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have RC : ∀ {l : Q → ℂ_[p]} {f : X.Au → ℤ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (l ∘ E.π = fun s => zC p (f s)) → IsUnramifiedContinuousRep X E.t E.B U.J fun s => !![1, zC p (f s); 0, 1] := fun {l f} z q => by
    obtain ⟨J, a, c, -⟩ := (co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).1
    obtain rfl : U.J = J := Subgroup.ext fun s => by rw [a, h.2.1]; exact ⟨fun o => ⟨o, trivial⟩, And.left⟩
    have := continuousOn_univ.1 z.2.1
    convert c 2 (fun u => !![1, l u; 0, 1]) (Continuous.continuousOn (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)) (by rw [twistedCocycle_one_eq_zero z, Matrix.one_fin_two])
      fun u _ w _ => by simp [(z.2.2.2 u trivial w trivial).2, add_comm] using 2
    exact congrArg (!![1, ·; 0, 1]) (congrFun q _).symm
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤ := let ⟨M, C, k, G, _⟩ := h.1; (curveProP_openSubgroups_holds p Q _ _ M C k G.1 ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩).2.1
  have dn := fun e => formRoots_dn1 p2 h (e := e)
  have bz := fun I [Fintype I] c z w => auxiliary_property_of_function p2 (E := E) (I := I) (c := c) Finset.univ z w
  subst hE
  refine ⟨B, m, G, mp.rc, fun W w c => ?_, fun i => ⟨fun s m => (lg i).1 s ⟨m, trivial⟩, fun V v m c u => ?_⟩, fun b a => ?_, fun f ⟨f1, f2, f3⟩ => ?_⟩
  · obtain ⟨s, a, b⟩ := hT W c
    exact (smul_mem_PP_of_mem_Fx_insert_Cs (le a) w).2.2 (tB ⟨_, b, rfl⟩)
  · refine by_contra fun n => n ((lg i).2.1 ⟨V, v, m, fun o => n ?_⟩)
    have := valuation_le_valuation_sub_ev p2 ht le (go_geo U).2 ⟨v, m, o⟩ u (fun s k => by rw [map_mul, map_sub, (mem_Fx_insert_Cs_iff.1 (le k)).1, (mem_Fx_insert_Cs_iff.1 (le k)).2, (lg i).1 s ⟨k, trivial⟩])
      (((lg i).2.2 V _ _ (.inl ⟨⟨v, m, o⟩, rfl, rfl⟩)).2.resolve_left fun o => c (h.2.2.2.1 V o))
    rwa [map_mul, mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))), V.valuation_le_one_iff] at this
  · obtain ⟨L, z, q⟩ := dn b a
    obtain ⟨M, hM, -⟩ := un _ z
    refine ⟨RC z q, M.2, fun W w => ?_⟩
    have := congrFun (bz _ (Sum.elim e₀ l) (by rintro (i | i); exacts [(w0 i).1.1, (w1 i).1.1]) (Sum.elim M.1 M.2)).2 ⟨W, w⟩
    rw [show ∑ j, Sum.elim M.1 M.2 j • Sum.elim e₀ l j = L from funext fun u => by simp [hM u trivial]] at this
    rw [← q]
    exact this.trans (by simp [(w0 _).2, (w1 _).2])
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sG f).1 ⟨fun s m => f1 s m.1, fun V => f2 V V.2, fun V w w' k => (f3 V w w' k).imp_right (Or.imp_left fun ⟨l, a, u, b, c, d⟩ => ⟨pl_of_pm_homomorphismSpace k, u, b, c, fun n => by
    obtain ⟨l', z, q⟩ := dn l a
    simpa [show π u = 1 from n, twistedCocycle_one_eq_zero z, d] using congrFun q u⟩)⟩)
  obtain ⟨z, e⟩ := bz _ l (fun i => (w1 i).1.1) fun i => a i
  obtain ⟨k, ν, w, n1, n2⟩ := exists_eq_sum_mul_continuous_additive_padicInt hs (continuousOn_univ.1 z.2.1) fun x y => by simpa using (z.2.2.2 x trivial y trivial).2
  have o : ∀ i, ν i 1 = 0 := fun i => by simpa using (n1 i).2 1 1
  refine ⟨k, fun i => ν i ∘ π, w, fun i => ⟨fun s a s' b => (congrArg _ (mp.mul s a s' b)).trans ((n1 i).2 _ _), fun s m => (congrArg _ (h.2.2.1 s m)).trans (o i), fun Z u => ?_⟩, fun W y => ?_⟩
  · obtain ⟨K, n⟩ := NonarchimedeanAddGroup.is_nonarchimedean Z u
    obtain ⟨H, k⟩ := exists_subgroup_mem_iff_additive_mem (D := U) (l := ν i ∘ π) (fun s a s' b => (congrArg _ (mp.mul s a s' b)).trans ((n1 i).2 _ _)) K.toAddSubgroup
    obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (K.isOpen.preimage (n1 i).1) (show ν i 1 ∈ K from o i ▸ zero_mem _)
    exact ⟨H, ⟨fun s m => ((k s).1 m).1, gm_imp (gm_and_homomorphismSpace (go_geo U).2 (mp.con O.toOpenSubgroup)) fun s m => (k s).2 ⟨m.1, hO m.2⟩, fun W w c s m r => (k s).2 ⟨m, by
      rw [Function.comp_apply, show π s = 1 from by_contra fun q => c (h.2.2.2.1 W ⟨w, s, m, r, q⟩), o]; exact zero_mem _⟩⟩, fun s m => n ((k s).1 m).2⟩
  have := congrFun (bz _ (fun i q => zC p (ν i q)) (fun i => ⟨continuousOn_const, ((AddMonoidHomClass.continuous_of_bound (zC p) 1 fun x => by simp [norm_zC₂]).comp (n1 i).1).continuousOn, rfl, fun x _ y _ => by simp [(n1 i).2]⟩) w).2 ⟨W, y⟩
  rw [show ∑ i, w i • (fun q => zC p (ν i q)) = ∑ i, (a i : ℂ_[p]) • l i from funext fun q => by rw [n2]; simp, e] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, (w1 _).2] at this
  rw [(sum_smul_mem_and_eval_sum y.1 a fun i => (lg i).2.1 ⟨W, y⟩).2, coe_Qb_eq_algebraMap (∑ _, _), map_sum]
  refine .trans (Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_) (this.symm.trans (Finset.sum_congr rfl fun i _ => (map_mul (algebraMap (Qb p) ℂ_[p]) (a i) (X.ev W (G i))).symm))
  rfl
end ProPGrothendieck.CurvesOverTowers
