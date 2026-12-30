import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.ProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Corner.Approximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Residues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology
open scoped Pointwise Classical
theorem goodClassesGenericAtCusp_of_eulerRankExistsUnique (eu : EulerRankExistsUnique) (l1 : L1) (l2 : L2) (br : LocalExpansionComparison) : GoodClassesGenericAtCusp := by
  intro p hp X p2 A t ρ b r k e V hV c4 sh er sp
  have ht := sh.1
  have v := (A.st V hV).1
  obtain ⟨T, fT, hT⟩ := A.fin
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, tB, h⟩ := exists_proPGroupOf p2 (chF A V) ht sh.2.1 (fT.image (X.ev · t))
  have rc : IsUnramifiedContinuousRep X t B A.J (n := 0) 1 := mp.rc
  have le := re_le rc sh.2.1
  have nc : ∀ W ∈ X.PP t Bᶜ, W ∉ A.C := fun W w c => by
    obtain ⟨s, a, b⟩ := hT W c
    exact (smul_mem_PP_of_mem_Fx_insert_Cs (le a) w).2.2 (tB ⟨_, b, rfl⟩)
  generalize hE : (⟨t, B, (chF A V).J, π, mp⟩ : HyperbolicCurves.Cu X Q) = E at h
  have cs : ∀ W ∈ (chF A V).C, E.IsCuspPlace W := fun W w => by
    obtain ⟨f, a, s, m, o, u⟩ := exists_Hz_stabilizer_apply_eq_one eu p2 w (chF_chF_C_nonempty_of_C4 c4 W V)
    obtain ⟨l, z, q⟩ := formRoots_dn1 p2 h a
    exact ⟨(A.st W w.1).1, s, h.2.1.ge m, o, fun n => by simpa [n, twistedCocycle_one_eq_zero z, u] using congrFun q s⟩
  obtain ⟨W₀, w₀, -⟩ := chF_chF_C_nonempty_of_C4 c4 V V
  obtain ⟨g, n, α, β, y, mc⟩ : ∃ (g n : ℕ) (a b : Fin g → Q) (y : Fin (n + 1) → Q), E.IsCuspMarking ⊤ a b y := let ⟨_, _, _, G, a, b⟩ := h.1; exists_mc_of_normal_of_cusp p2 G a b isOpen_univ ⟨W₀, cs W₀ w₀⟩
  have n2 : 2 ≤ n := by
    obtain ⟨U, u⟩ := c4
    obtain ⟨-, -, Z, -, -, z⟩ := mc
    have : ∀ i, ∃ o : Option (Fin (n + 1)), ∃ s ∈ A.J, s • o.elim V Z = U i := fun i => (em (U i ∈ (chF A V).C)).elim (fun c => (z _ (cs _ c)).exists.elim fun j ⟨s, m, q⟩ => ⟨some j, s, h.2.1.le m.1, q⟩)
      fun c => ⟨none, by_contra fun q => c ⟨(u i).1, fun s m o => q ⟨s, m, o⟩⟩⟩
    choose o s m q using this
    have := Fintype.card_le_of_injective o fun i j c => (u i).2 j _ (mul_mem (m j) (inv_mem (m i))) (by rw [mul_smul, ← q i, inv_smul_smul, c, q])
    simpa using this
  have rk := eulerRank_add_one_le_of_free h mc.1.1 ((((eu p X p2 _ ⟨W₀, w₀⟩).2 A V rfl (fun o => o.2 1 (one_mem _) (one_smul _ _)) fun W => ⟨fun a => or_iff_not_imp_right.2 fun b => ⟨a, fun s m r => b ⟨s, m, r⟩⟩,
    fun a => a.elim (·.1) fun ⟨s, m, r⟩ => r ▸ (A.st V hV).2 s m⟩).1 r).2 er)
  obtain ⟨two, jv, cnt⟩ := exists_injective_zeros_of_form p2 E h.1 mc n2
  obtain ⟨m₀, m, e₀, l, G, -, sG, w0, w1, un⟩ := weightsZeroAndOne_holds p X p2 Q E h.1 ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  replace sG : ∀ f, E.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G) := sG
  have he := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  choose L z q using fun i => formRoots_dn1 p2 h ((formRoots_fil hV).2 (he i))
  choose M hM _ using fun i => un _ (z i)
  have bz : ∀ (w : Fin k → ℂ_[p]) W, E.bz 1 (∑ i, w i • L i) W = ∑ j, X.ev W (G j) * ∑ i, (M i).2 j * w i := fun w W => by
    have : ∀ i, E.bz 1 (L i) W = ∑ j, (M i).2 j * X.ev W (G j) := fun i => by
      have := congrFun (auxiliary_property_of_function p2 (E := E) Finset.univ (c := Sum.elim e₀ l) (by rintro (i | i); exacts [(w0 i).1.1, (w1 i).1.1]) (Sum.elim (M i).1 (M i).2)).2 W
      rw [show ∑ j, Sum.elim (M i).1 (M i).2 j • Sum.elim e₀ l j = L i from funext fun u => by simp [hM i u trivial]] at this
      simpa [(w0 _).2, (w1 _).2] using this
    simp only [(auxiliary_property_of_function p2 (E := E) Finset.univ z w).2, Finset.sum_apply, Pi.smul_apply, this, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have on : ∀ c : Fin m → ℂ_[p], ∃ w : Fin k → ℂ_[p], ∀ j, ∑ i, (M i).2 j * w i = c j := fun c => by
    obtain ⟨f, f1, f2⟩ := formRoots_up p2 h mc.1.1 (by omega)
    choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 ((formRoots_fil hV).1 (f1 i)))
    have zc := (auxiliary_property_of_function p2 (E := E) Finset.univ (fun i => (w1 i).1.1) c).1
    obtain ⟨w, hw⟩ : ∃ w : Fin k → ℂ_[p], ∀ u, (∑ i, c i • l i) u = ∑ i, w i * L i u := ⟨fun i => ∑ j, zC p (a j i) * (∑ i, c i • l i) (Fin.append (Fin.append α β) (y ∘ .succ) j), fun u => by
      obtain ⟨s, -, rfl⟩ := (galoisActionAndLayers_holds p X p2 Q E h.1).1 u
      rw [f2 _ zc]
      simp only [← ha, show ∀ i, L i (E.π s) = _ from fun i => congrFun (q i) s, Finset.sum_apply s, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
    refine ⟨w, congrFun (congrArg Prod.snd ((un _ zc).unique (y₁ := (fun j => ∑ i, (M i).1 j * w i, fun j => ∑ i, (M i).2 j * w i)) (y₂ := (0, c)) (fun u o => ?_) fun u _ => by simp))⟩
    simp only [hw, hM _ u o, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have RC : ∀ {l : Q → ℂ_[p]} {f : X.Au → ℤ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (l ∘ E.π = fun s => zC p (f s)) → IsUnramifiedContinuousRep X E.t E.B A.J fun s => !![1, zC p (f s); 0, 1] := fun {l f} z q => by
    obtain ⟨J, a, c, -⟩ := (co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).1
    obtain rfl : A.J = J := Subgroup.ext fun s => by rw [a, h.2.1]; exact ⟨fun o => ⟨o, trivial⟩, And.left⟩
    have := continuousOn_univ.1 z.2.1
    convert c 2 (fun u => !![1, l u; 0, 1]) (Continuous.continuousOn (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)) (by rw [twistedCocycle_one_eq_zero z, Matrix.one_fin_two])
      fun u _ w _ => by simp [(z.2.2.2 u trivial w trivial).2, add_comm] using 2
    exact congrArg (!![1, ·; 0, 1]) (congrFun q _).symm
  have lg := fun i => (sG _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨H, h1, h2, h3⟩ := jv V v (hE ▸ sh.2.2.2.1.2.1.1.2.1) fun c => (h.2.2.2.1 V c).2 1 (one_mem _) (one_smul _ _)
  simp only [sG] at two cnt
  subst hE
  have g1 : ∀ i, ∀ s ∈ A.J, s (G i) = G i := fun i s m => (lg i).1 s ⟨m, trivial⟩
  have g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W := fun W w i => (lg i).2.1 ⟨W, w⟩
  obtain ⟨sa, al⟩ := (l1 p X p2 A t V ρ b sh).1
  have av : ∀ f, A.IsPadicClass p f ∧ A.Z0 V f → ∃ φ, A.Lo t V (p ^ 2 * ρ) b f 0 φ := fun f o => by
    obtain ⟨c, φ, u⟩ := al f o.1
    obtain rfl := (((l1 p X p2 A t V _ _ sa).2 p X.ζ _ X.ep o.1).2 c _ u.2).1.2 o.2
    exact ⟨φ, u⟩
  choose φ lo using fun i => av _ (he i)
  obtain ⟨w₁, n₁⟩ : ∃ w : Fin k → ℂ_[p], ∑ i, w i * φ i 1 ≠ 0 := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sG _).1 h1)
    obtain ⟨w, o⟩ := on fun j => a j
    refine ⟨w, sum_first_coeff_ne_zero p2 ht le rc.2.1 sh.2.2.1 sa.2.2.2.1 h2 h3 (fun s m => h1.1 s ⟨m, trivial⟩) (fun i => (lo i).1) fun W u c => ?_⟩
    have w' : W ∈ X.PP t Bᶜ := ⟨u.1.1, u.1.2.1, c⟩
    have := bz w ⟨W, w'⟩
    simp only [(auxiliary_property_of_function p2 Finset.univ z w).2, o, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [(sum_smul_mem_and_eval_sum w'.1 a (g2 W w')).2, coe_Qb_eq_algebraMap (∑ _, _), map_sum, Finset.sum_congr rfl fun j _ => (map_mul _ _ _).trans (mul_comm _ _)]
    refine (congrArg _ this.symm).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    have := (br p X p2 A t 0 V _ b _ 0 _ B (by simpa using lo i) (RC (z i) (q i)) W (by simpa using u) c).1
    rw [sub_zero, map_zero, zero_add, ← q i] at this
    rw [← this, mul_left_comm]
    rfl
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht le (go_geo A).2).1⟩
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ A.J.subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) A.J
  obtain ⟨N, d, hN⟩ := exists_normFormQuotient ht R g1
  obtain ⟨u, u1, u2⟩ : ∃ u, (∀ s ∈ A.J, s u = u) ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ A.J := by
    obtain ⟨S, fS, hS⟩ := (go_geo A).2
    obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev_holds₂ p2 ht (Set.mem_insert t X.ConstantField₃) fS (fun s hs => hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs)) le
    obtain ⟨u, b1, b2, b3⟩ := exists_element_separating_conjugates ev_holds₂ p2 ht v fT hJ fun s m o => sh.2.2.2.1.2.2.2.2 s m V sh.2.2.2.1.2.1 (o.symm ▸ sh.2.2.2.1.2.1)
    exact ⟨u, b1, fun s m o => by_contra fun c => one_ne_zero (b2.symm.trans (o ▸ (b3 s m).2 c))⟩
  let j := algebraMap (Qb p) ℂ_[p]
  have Z := (((formRoots_sh p2 ht R le u1 u2).and (eventually_cofinite_eventually_comap_nhds rc.2.1.eventually_cofinite_notMem)).and (eventually_cofinite_ne 0)).and (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := j) hN.1)).compl_mem_cofinite
  obtain ⟨a, a1, a2⟩ := formRoots_gen p2 rc sh.2.1 g1 g2 (j.injective.tendsto_cofinite.eventually Z) two
  obtain ⟨W, W1, W2⟩ := cnt _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) a1 a2 r rk
  obtain ⟨w, hw⟩ := on fun i => j (a i)
  obtain ⟨P, hP⟩ : ∃ P : (MvPolynomial (Fin k) ℂ_[p])[X], ∀ x, P.map (MvPolynomial.eval x) = normFormEval j (fun l => ∑ i, (M i).2 l * x i) N :=
    ⟨normFormEval (MvPolynomial.C.comp j) (fun l => ∑ i, MvPolynomial.C ((M i).2 l) * MvPolynomial.X i) N, fun x => by
      rw [map_normFormEval]; congr 1
      · ext; simp
      · ext; simp⟩
  have hd : ∀ (x : Fin k → ℂ_[p]) s, ((∏ z ∈ (mem_cofinite.1 Z).toFinset, (Polynomial.X - C (MvPolynomial.C z))).map (MvPolynomial.eval x)).eval s ≠ 0 ↔ s ∉ (mem_cofinite.1 Z).toFinset := fun x s => by
    generalize (mem_cofinite.1 Z).toFinset = F
    simp [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  simp only [Set.Finite.mem_toFinset, Set.notMem_compl_iff] at hd
  obtain ⟨F, F0, hF⟩ := exists_ne_zero_isSimpleRootOffRoots_map P (∏ z ∈ (mem_cofinite.1 Z).toFinset, (Polynomial.X - C (MvPolynomial.C z))) (MvPolynomial.eval w) (fun i => j (X.ev (W i) t)) (j.injective.comp W2) fun i => by
    have o := (a2 _ (W1 i).1 (W1 i).2).1
    obtain ⟨s1, s2, -⟩ := formRoots_root rc sh.2.1 R g1 g2 hN a2 (W1 i).1 (W1 i).2 fun c => o.2 (by rw [Set.mem_ofPred_eq, IsRoot, eval_map, eval₂_at_apply, c, map_zero])
    rw [hP, funext hw, show normFormEval j (fun i => j (a i)) N = _ from (map_normFormEval (.id _) a N j).symm]
    exact ⟨by rw [eval_map, eval₂_at_apply, s1, map_zero], by rwa [derivative_map, eval_map, eval₂_at_apply, _root_.map_ne_zero], (hd _ _).2 o⟩
  refine ⟨F * ∑ i, MvPolynomial.X i * MvPolynomial.C (φ i 1), mul_ne_zero F0 fun o => n₁ (by simpa using congrArg (MvPolynomial.eval w₁) o), fun a o => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at o
  have hz := (sp _).2 (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩))
  have qa : (∑ i, zC p (a i) • L i) ∘ π = fun s => zC p ((∑ i, a i • e i) s) := funext fun s => by simp [show ∀ i, L i (π s) = _ from fun i => congrFun (q i) s]
  constructor
  · obtain ⟨ψ, c⟩ := av _ hz
    refine ⟨ψ 1, fun z => o.2 ?_, _, _, ψ, c, rfl⟩
    simpa [z] using go_lin l1 l2 p2 sh (e := fun i : Option _ => i.elim (∑ i, a i • e i) e) (a := fun i => i.elim (ψ 1) (φ · 1)) (w := fun i => i.elim (-1) (zC p ∘ a))
      (by rintro (_ | i); exacts [⟨_, _, ψ, c, rfl⟩, ⟨_, _, _, lo i, rfl⟩]) fun s _ => by simp
  obtain ⟨x, x1, x2⟩ := hF _ o.1
  have x3 := fun i => (hd _ _).1 (x2 i).2.2
  obtain ⟨δ, ⟨d1, d2⟩, d0⟩ := ((((eventually_all.2 fun i => eventually_lt_nhds (norm_pos_iff.2 (x3 i).1.2)).and (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun c : l ≠ i =>
    eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 (x1.ne c.symm))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  choose c σ U f k1 k2 k3 k4 k5 using fun i => (x3 i).1.1.1.elim fun f o => exists_sheet_simple_zero_of_simple_root_normForm l1 br p2 sh.2.1 R hz.1 (RC (auxiliary_property_of_function p2 (E := ⟨t, B, _, π, mp⟩) Finset.univ z _).1 qa)
    (fun W w => ⟨nc W w, g2 W w, qa ▸ bz _ ⟨W, w⟩⟩) hN o.1 ((x3 i).1.1.2.and o.2) ⟨hP _ ▸ (x2 i).1, hP _ ▸ (x2 i).2.1, (x3 i).2⟩ d0
  have ul : ∀ {y : ℂ_[p]} {s : Qb p}, δ < ‖y‖ → ‖y - s‖ < δ → δ < ‖s‖ := fun {y s} a b => by
    have := IsUltrametricDist.norm_add_le_max (y - s) s
    rw [sub_add_cancel] at this
    exact ((lt_max_iff.1 (a.trans_le this)).resolve_left b.not_gt).trans_eq (UniformSpace.Completion.norm_coe _)
  refine ⟨c, σ, U, f, fun i => ⟨k3 i, k4 i, (k2 i).trans (ul (d1 i) (k1 i)), fun l o => (k2 i).trans (ul (d2 i l o) ?_), k5 i⟩⟩
  rw [coe_Qb_sub, sub_sub_sub_comm, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (k1 i) (by rw [norm_neg]; exact k1 l))
theorem goodClassesGenericAtCusp_of (h : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (l1 : L1) (l2 : L2) (br : LocalExpansionComparison) : GoodClassesGenericAtCusp := goodClassesGenericAtCusp_of_eulerRankExistsUnique h.2.1 l1 l2 br
theorem goodClassesGenericAtCusp_holds₂ : GoodClassesGenericAtCusp := goodClassesGenericAtCusp_of_eulerRankExistsUnique (eulerRankExistsUnique_of_levelsRanksParameters CurvesOverTowers.levelsRanksParameters_holds) l1_holds l2_holds (kummerCorner_main l1_holds)
end ProPGrothendieck.CurvesOverTowers
