import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.TwistedAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.NonHyperelliptic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem finrank_eq_one_of_genus_le_succ {k F F' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F'] [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']
    {n : ℕ} (n3 : 3 ≤ n) (g : gen k F' ≤ n + 1) {f : Fin n → F} (li : LinearIndependent k f) {v : F} (d : dx k F' (algebraMap F F' v) ≠ 0)
    (h : ∀ r, algebraMap F F' (f r) * dx k F' (algebraMap F F' v) ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F')) : Module.finrank F F' = 1 := by
  have d' : dx k F v ≠ 0 := fun e => d (by rw [dx_algebraMap_chain_rule₂ v, e, map_zero, zero_mul])
  have := finiteDimensional_WS (0 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have g' : n ≤ gen k F := by
    have := (LinearIndependent.of_comp (FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F)).subtype (v := fun r => ⟨f r * dx k F v, (mem_formSubspaceOfDivisor_iff _ _).2 ((pull F' _ _).2 ((mem_formSubspaceOfDivisor_iff _ _).1 (h r)))⟩)
      (li.map' (LinearMap.mulRight k (dx k F v)) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ d')))).fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  obtain ⟨h1, h2⟩ := fund (k := k) (F := F) F'
  choose π hπ using h1
  choose t ht using fun V : Place k F => exists_isUnif_thm V
  have h3 := (rh (k := k) (F := F) F' (fun V' => ord V' (algebraMap F F' (t (π V')))) fun V' V s h hs => by
    obtain rfl : V = π V' := Subtype.ext (h.symm.trans (hπ V'))
    rw [ord_algebraMap_eq_ramification_mul h (ht _) s, ord_unif _ hs, mul_one]).2
  have h4 : 0 ≤ ∑ᶠ V' : Place k F', (ord V' (algebraMap F F' (t (π V'))) - 1) := finsum_nonneg fun V' => sub_nonneg.mpr ((h2 (π V') _ (ht _)).2.1 V' (hπ V'))
  have h5 : 0 < Module.finrank F F' := Module.finrank_pos
  have h6 : (3 : ℤ) ≤ gen k F := by omega
  have h8 : (gen k F' : ℤ) ≤ gen k F + 1 := by omega
  by_contra hn
  have h7 : (2 : ℤ) ≤ Module.finrank F F' := by omega
  nlinarith
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A A' : Cu X Q} (hp : p ≠ 2) {θ : X.Au} (c : θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {n : ℕ} {l : Fin n → Q → ℂ_[p]} {H K : Fin n → X.Ω}
include hp
theorem exists_lw_bz_eq_ev_of_wv (tg : A.IsProPGroupOfCurve₂) {l : Q → ℂ_[p]} (w : A.HasWeight₂ ⊤ 1 l) : ∃ H, A.Lw ⊤ H ∧ ∀ V, A.bz 1 l V = X.ev V H := by
  obtain ⟨_, _, e', l', G', -, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, h⟩ := exists_eq_sum_of_wv hp ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1 (fun i => (he i).1) (fun i => (hl i).1) un w
  refine ⟨∑ k, b k • G' k, (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩), fun V => ?_⟩
  rw [show l = ∑ i, (b i : ℂ_[p]) • l' i from funext fun u => by simpa using h u, (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (hl i).1.1) _).2,
    (eval_sum_smul_of_mem V.2.1 b fun k => ((sp _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1 V).2]
  simp [(hl _).2, PadicComplex.coe_eq, Algebra.smul_def]
include c
omit [T2Space Q]
theorem aut_form_mem_and_cr_eq_ev (iv : classesConjInvariantNearOne A l θ) (h : ∀ r, A.Lw ⊤ (H r) ∧ A.HasWeight₂ ⊤ 1 (l r) ∧ ∀ V, A.bz 1 (l r) V = X.ev V (H r)) {V} (v : V ∈ X.PP (θ A.t) A.Bᶜ) (r) :
    θ (H r) ∈ V ∧ cr X (θ A.t) 1 (l r ∘ A.π) V = X.ev V (θ (H r)) := by
  have w := smul_mem_placesOver_of_res_mem θ⁻¹ v (Z' := A.Bᶜ) (by simp [res_eq_one_iff_fixes_Cs.2 c])
  rw [show θ⁻¹ (θ A.t) = A.t from θ.symm_apply_apply _] at w
  have m := (h r).1.2.1 ⟨_, w⟩
  have e := ev_smul_apply_of_fixes_c w.1 (fun a => mem_Fx_iff_forall_apply_eq.1 c _ ⟨a, rfl⟩) m
  have m' := (apply_mem_smul_valuationSubring_iff (s := θ)).2 m
  rw [smul_inv_smul] at e m'
  have := (fieldNaturality_holds p X hp _ _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ (h r).2.1.1) _ w).2.1 θ
  simp only [chi_eq_one_of_mem_Fx_Cs c, res_eq_one_iff_fixes_Cs.2 c, one_smul, Units.val_one, map_one, matrix_map_one_smul_galois, smul_inv_smul] at this
  refine ⟨m', ?_⟩
  rw [e, ← (h r).2.2 ⟨_, w⟩]
  exact ((congrFun (congrFun this 0) 1).symm.trans (cr_congr_germ (ψ := 1) (c := fun g => l r (A.π (θ⁻¹ * g * θ))) (iv.imp fun S a => ⟨a.1, fun s m => ⟨rfl, a.2 s m r⟩⟩))).symm
theorem form_ratios_preserved (e : A'.π = A.π) (iv : classesConjInvariantNearOne A' l θ) (h : ∀ r, A.Lw ⊤ (H r) ∧ A.HasWeight₂ ⊤ 1 (l r) ∧ ∀ V, A.bz 1 (l r) V = X.ev V (H r))
    (k : ∀ r, A'.Lw ⊤ (K r) ∧ A'.HasWeight₂ ⊤ 1 (l r) ∧ ∀ V, A'.bz 1 (l r) V = X.ev V (K r)) (r s) : H r * θ (K s) = H s * θ (K r) := by
  have ht := A.mp.rc.1
  have hw := hf2_tr θ A'.mp.rc.1
  have fB := A.mp.rc.2.1.union (eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp ht (θ A'.t))
  have q : ∀ r, IsUnramifiedContinuousRep X A.t (A.B ∪ _) (co_sub A.mp ⊤ ⊓ X.PointwiseFixingSubgroup {θ A'.t}) fun s => !![1, (l r ∘ A.π) s; 0, 1] := fun r => by
    obtain ⟨-, -, a1, a2, a3, a4, a5⟩ := affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ (h r).2.1.1
    refine ⟨ht, fB, inf_le_left.trans a1, a2, fun s m s' m' => a3 s m.1 s' m'.1, fun ε o => ?_, fun V v s m o => ?_⟩
    · obtain ⟨S, f, a⟩ := a4 ε o
      refine ⟨insert (θ A'.t) S, f.insert _, fun s m => ?_⟩
      have := a s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_insert _ _)) m)
      exact ⟨⟨this.1, Fx_le_Fx_of_subset (by simp) m⟩, this.2⟩
    · have := a5 V ⟨v.1, v.2.1, fun b => v.2.2 (.inl b)⟩ s m o
      exact ⟨⟨this.1, mem_Fx_singleton_iff.2 (by_contra fun b => v.2.2 (.inr fun d => b (d V ⟨v.1, v.2.1, rfl⟩ s m o)))⟩, this.2⟩
  obtain ⟨B, ne, -, R⟩ := exists_Rc_change_of_parameter hp ht hw fB
  obtain ⟨-, ex, u⟩ := (ev_holds₂ p X hp).2 _ ht
  by_contra o
  obtain ⟨z, ⟨a1, a2⟩, a3, a4⟩ := (((eventually_places_over_mem_compl hp hw ht A'.mp.rc.2.1).and (eventually_places_over_mem_compl hp hw ht (R _ _ _ (q r)).2.1)).and ((eventually_places_over_mem_compl hp ht ht fB).and (u _ (sub_ne_zero.2 o)))).exists
  obtain ⟨V, v⟩ := (ex z).1
  have v' : V ∈ X.PP A.t A.Bᶜ := ⟨v.1, v.2.1, fun b => (a3 V v).2.2 (.inl b)⟩
  have a := forms_proportional_two_parameters hp (q r) (q s) (R _ _ _ (q r)) (R _ _ _ (q s)) (fun _ m => A.mp.ft m.1.1) inf_le_right (A.mp.ne.mono Set.subset_union_left) ne V (a3 V v) (a2 V v)
  have b := aut_form_mem_and_cr_eq_ev hp c iv k (a1 V v)
  have d : ∀ r, cr X A.t 1 (l r ∘ A.π) V = X.ev V (H r) := fun r => (h r).2.2 ⟨V, v'⟩
  have m := fun r => (h r).1.2.1 ⟨V, v'⟩
  rw [e] at b
  rw [(b _).2, (b _).2, d, d, ← coe_Qb_mul, ← coe_Qb_mul] at a
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (a4 V v)).2 ?_
  rw [place_ev_sub v.1 (mul_mem (m _) (b _).1) (mul_mem (m _) (b _).1), place_ev_mul v.1 (m _) (b _).1, place_ev_mul v.1 (m _) (b _).1, sub_eq_zero]
  exact (algebraMap (Qb p) ℂ_[p]).injective a
omit hp c [Fact p.Prime] in
theorem formHyperplaneNotDescend_holds : formHyperplaneNotDescend := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A tg nc n H l G n3 li sp h θ c iv
  obtain ⟨L, C, κ, g, eJ, -⟩ := id tg
  obtain ⟨_, gn⟩ := exists_genus_of_curve g.1
  have hL : (L : Set X.Ω) = A.LayerFunctionSet ⊤ := Set.ext fun f => ⟨fun m s a => mem_Fx_iff_forall_apply_eq.1 (eJ.le a.1) f m, fun m => mem_of_gn_of_fx_le ev_holds₂ hp gn fun s a => mem_Fx_singleton_iff.2 (m s ⟨eJ.ge a, trivial⟩)⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have h0 := li.ne_zero i
  have hu : Transcendental (Qb p) (H j / H i) := fun q => by
    obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    have := li.eq_of_smul_apply_eq_smul_apply a 1 i j
    have y : a • H i = (1 : Qb p) • H j := by rw [Algebra.smul_def, ← c_eq_algebraMap₂, e, div_mul_cancel₀ _ h0, one_smul]
    exact absurd (this (fun o => li.ne_zero j (by simpa [o] using y.symm)) y) (by simp [i, j])
  have uL : H j / H i ∈ L := div_mem (hL.ge (h j).1.1) (hL.ge (h i).1.1)
  have tu : θ (H j / H i) = H j / H i := by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero θ).2 h0) h0, mul_comm, form_ratios_preserved hp c rfl iv h h]
  generalize H j / H i = u at hu uL tu
  obtain ⟨B, ne, le, R⟩ := exists_Rc_change_of_parameter hp A.mp.rc.1 hu A.mp.rc.2.1
  let U : Cu X Q := ⟨u, B, A.J, A.π, R _ _ _ A.mp.rc, fun s a => mem_Fx_singleton_iff.2 (hL.le uL s ⟨a, trivial⟩), ne, A.mp.mul, A.mp.con, fun V v => A.mp.ur V (le v)⟩
  choose K k1 k2 using fun r => exists_lw_bz_eq_ev_of_wv (A := U) hp tg (h r).2.1
  have k : ∀ r, U.Lw ⊤ (K r) ∧ U.HasWeight₂ ⊤ 1 (l r) ∧ ∀ V, U.bz 1 (l r) V = X.ev V (K r) := fun r => ⟨k1 r, (h r).2.1, k2 r⟩
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have tK : ∀ r, θ (K r) = K r := fun r => sub_eq_zero.1 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp hu U.mp.rc.2.1 fun V v => by
    obtain ⟨a, b⟩ := aut_form_mem_and_cr_eq_ev (A := U) hp c iv k (V := V) (tu.symm ▸ v) r
    rw [place_ev_sub v.1 a ((k1 r).2.1 ⟨V, v⟩), sub_eq_zero]
    rw [show θ U.t = u from tu] at b
    exact ij (b.symm.trans (k2 r ⟨V, v⟩)))
  have k0 : K i ≠ 0 := fun o => h0 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v => ij (by
    have := (h i).2.2 ⟨V, v⟩
    rw [eq_zero_of_weight_one_of_form_eq_zero (A := U) hp tg (k i).2.1 (funext fun W => by rw [k2, o, place_ev_zero W.2.1]; simp)] at this
    refine this.symm.trans ?_
    simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ ∅ (fun i => (h i).2.1.1) 0).2 _))
  have lk : LinearIndependent (Qb p) K := by
    convert li.map' (LinearMap.mulRight (Qb p) (K i / H i)) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (div_ne_zero k0 h0))) using 1
    (try (any_goals rfl))
    funext r
    have := form_ratios_preserved (A := A) (A' := U) hp (one_mem _) rfl ⟨∅, Set.finite_empty, by simp⟩ h k r i
    simp only [AlgEquiv.one_apply] at this
    simp only [Function.comp, LinearMap.mulRight_apply]
    field_simp
    linear_combination -this
  let S : Finset X.Ω := insert u (Finset.univ.image K)
  let F := IntermediateField.adjoin (Qb p) (S : Set X.Ω)
  have uF : u ∈ F := IntermediateField.subset_adjoin _ _ (by simp [S])
  have kF : ∀ r, K r ∈ F := fun r => IntermediateField.subset_adjoin _ _ (by simp [S])
  have FL : F ≤ L := IntermediateField.adjoin_le_iff.2 (by simpa [S, Set.insert_subset_iff, Set.range_subset_iff] using ⟨uL, fun r => hL.ge (k1 r).1⟩)
  have tF : θ ∈ X.PointwiseFixingSubgroup F := by
    rw [Fx_adjoin_Qb_eq_Fx_union_Cs]
    exact mem_fixing_union_iff₂.2 ⟨mem_Fx_iff_forall_apply_eq.2 (by simp [S, tu, tK]), c⟩
  have := isAlgebraic_adjoin_transcendental hu
  obtain ⟨_, gF⟩ := exists_genus_of_adjoin_finset _ hu S F rfl uF
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gF
  let _ : Algebra F L := (IntermediateField.inclusion FL).toAlgebra
  have : IsScalarTower F L X.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Qb p) F L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F L := .tower_bot F L X.Ω
  have : Algebra.EssFiniteType (Qb p) L := IntermediateField.essFiniteType_iff.2 g.1.1
  have : Algebra.EssFiniteType F L := .of_comp (Qb p) _ _
  have : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨_, _, _, -⟩ := gF
  obtain ⟨_, _, _, -⟩ := gn
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  obtain ⟨d1, lw'⟩ := dx_ne_zero_and_lw_iff_mem_ws (A := U) hp nc hL uL
  have e := finrank_eq_one_of_genus_le_succ (F' := L) n3 ?_ (f := fun r => (⟨K r, kF r⟩ : F)) (.of_comp F.val.toLinearMap lk) (v := ⟨u, uF⟩) d1 fun r => (lw' _).1 (k1 r)
  · have := Module.Free.of_divisionRing F L
    refine eJ.ge (mem_Fx_iff_forall_apply_eq.2 fun z m => ?_)
    obtain ⟨w, e⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 e).2 ⟨z, m⟩
    obtain rfl : w.1 = z := congrArg Subtype.val e
    exact mem_Fx_iff_forall_apply_eq.1 tF _ w.2
  rw [← Fin.range_cons] at sp
  have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range (Fin.cons G H : Fin (n + 1) → X.Ω))) := .span_of_finite _ (Set.finite_range _)
  have a := LinearMap.finrank_le_finrank_of_injective (f := (L.val.toLinearMap ∘ₗ LinearMap.mulRight (Qb p) (dx (Qb p) L ⟨A.t, tL⟩)⁻¹).restrict (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L))
    fun ω m => sp _ ((lw (ω * _⁻¹)).2 (by rwa [inv_mul_cancel_right₀ d0])))
    fun a b e => Subtype.ext (mul_right_cancel₀ (inv_ne_zero d0) (Subtype.ext (congrArg Subtype.val e :)))
  have b := finrank_range_le_card (R := Qb p) (Fin.cons G H : Fin (n + 1) → X.Ω)
  rw [Set.finrank, Fintype.card_fin] at b
  exact a.trans b
end ProPGrothendieck.HyperbolicCurves
