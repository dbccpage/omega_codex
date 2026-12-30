import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.LevelDimension.Level

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
theorem bz_of_co_zz_sq_gp (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (zz : ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing) (sq : ProPGrothendieck.HyperbolicCurves.CountableFamilySpecialisation) (gp : ProPGrothendieck.HyperbolicCurves.SourcePointsOnTargetCurve) : ProPGrothendieck.HyperbolicCurves.FormMapOverConstants := by
  intro p _ _ X t B J Y S π mp G _ _ r h x ω ρ F k0 ⟨cf, fs⟩ H kp ⟨O, l3, u3, li⟩
  choose L h1 h2 h3 h4 using fun l => levelDimension_of_ly_of_dim co gp mp kp (fs l).1 (H l).1 (H l).2
  let N : ℕ → OpenSubgroup Y.Q := fun l => ⟨(r l).ker, (cf.1 l).2⟩
  have C := fun l => (co p X Y.odd t B J Y.Q π mp (N l)).2 1
  obtain ⟨ht, hB, hJ, -⟩ := mp.rc
  obtain ⟨-, iz, z3⟩ := zz p X Y.odd t B ht hB
  have res : ∀ {A A' : Subgroup Y.Q} {c : Y.Q → ℂ_[p]}, A' ≤ A → NodalCurveWithGroup.IsCharacterCocyclePair A 1 c → NodalCurveWithGroup.IsCharacterCocyclePair A' 1 c := fun a z => zc_mono_of_eqOn a z fun _ _ => rfl
  obtain ⟨l₀, hl₀⟩ := (cf.2 O.toOpenSubgroup).exists
  choose w hw using fun i => h3 l₀ (l3 i) (res hl₀ (u3 i).1)
  obtain ⟨i₀, j₀, V₀, W₀, mi⟩ := exists_minor_ne_zero_of_linearIndependent₂ _ w (by simpa only [hw] using li)
  obtain ⟨g, g1, g2, sp⟩ := sq p X Y.odd t B (Σ l, Fin (h l)) (fun u => CocycleForm X t B π 1 (L u.1 u.2))
    (MvPolynomial.X (⟨l₀, i₀⟩, V₀) * MvPolynomial.X (⟨l₀, j₀⟩, W₀) - MvPolynomial.X (⟨l₀, i₀⟩, W₀) * MvPolynomial.X (⟨l₀, j₀⟩, V₀))
    (fun u => (C u.1 _ (h1 u.1 u.2).1).2.2.1 rfl) (by simpa only [map_sub, map_mul, aeval_X, Function.uncurry] using mi)
  simp only [map_sub, map_mul, eval_X] at g2
  have up : ∀ l m, (r m).ker ≤ (r l).ker → ∀ i, ∃ d : Fin (h m) → Qb p, ω l i = ∑ j, d j • ω m j ∧ g ⟨l, i⟩ = ∑ j, d j • g ⟨m, j⟩ := fun l m le i => by
    obtain ⟨a1, a2⟩ := ((H l).2.sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (((H m).2.sp _).1 ⟨fun f v => ⟨fun o ho => (a1 f v).1 o (le ho), (a1 f v).2⟩, a2⟩)
    refine ⟨d, hd.symm, eq_sum_smul_of_forall_ev_eq Y.odd ht iz fun V => ⟨g1 _ _ V.2, fun _ => g1 _ _ V.2, ?_⟩⟩
    exact eq_sum_mul_of_eq_sum_algebraMap_mul sp (u := (⟨l, i⟩, V)) (w := fun j => (⟨m, j⟩, V)) (h2 m _ d (res le (h1 l i).1) (hd ▸ (h1 l i).2) V)
  obtain ⟨β, hβ⟩ := exists_linearMap_apply_eq_of_forall_finset (k := Qb p) (fun u : Σ l, Fin (h l) => ω u.1 u.2 1 0) g fun s => by
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 fun u _ => cf.2 (N u.1)).exists
    obtain ⟨β, hβ⟩ := exists_linearMap_apply_eq_of_linearIndependent (levelDimension_of_k_eq_zero k0 (H m).2) fun j => g ⟨m, j⟩
    refine ⟨β, fun u hu => ?_⟩
    obtain ⟨d, d1, d2⟩ := up u.1 m (hm u hu) u.2
    rw [d1, show g u = _ from d2]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, hβ]
  have hβ' : ∀ l i, β (ω l i 1 0) = g ⟨l, i⟩ := fun l i => hβ ⟨l, i⟩
  refine ⟨β, fun l i s hs => ?_, ?_⟩
  · simp only [hβ']
    have geo : ∀ s ∈ J, s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun s hs => mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (mp.ft hs) t rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (hJ hs) _ ⟨a, rfl⟩⟩
    refine eq_sum_smul_of_forall_ev_eq Y.odd ht iz fun W => ?_
    let V : X.PP t Bᶜ := ⟨s⁻¹ • W.1, z3 _ W.2 _ (geo _ (inv_mem hs))⟩
    have e : W.1 = s • V.1 := (smul_inv_smul s W.1).symm
    refine ⟨by rw [e]; exact apply_mem_smul_valuationSubring_iff.2 (g1 _ _ V.2), fun _ => g1 _ _ W.2, ?_⟩
    refine ((congrArg (X.ev · _) e).trans (ev_smul_apply_of_fixes_c V.2.1 (mem_Fx_insert_Cs_iff.1 (geo s hs)).2 (g1 _ _ V.2))).trans ?_
    refine eq_sum_mul_of_eq_sum_algebraMap_mul sp (u := (⟨l, i⟩, V)) (w := fun j => (⟨l, j⟩, W)) (((C l _ (h1 l i).1).2.2.2 s hs V W e).symm.trans
      (h2 l _ _ (zc_conj_of_normal (h1 l i).1 (π s)) (fun f v U hU => ?_) W))
    have e : S.cv 1 (fun u => L l i ((π s)⁻¹ * u * π s)) f v U = S.cv 1 (L l i) ((π s)⁻¹ * f) v U := by
      simp only [NodalCurveWithGroup.cv, Pi.one_apply, mul_assoc, mul_inv_rev, inv_inv]
    rw [e, (h1 l i).2 _ v U hU, (H l).2.ac]
    simp only [Finset.sum_apply, Pi.smul_apply]
  · filter_upwards [cf.2 (N l₀)] with l le
    simp only [hβ']
    have m : ∀ i, g ⟨l₀, i⟩ ∈ Submodule.span (Qb p) (Set.range fun i => g ⟨l, i⟩) := fun i => by
      obtain ⟨d, -, e⟩ := up l₀ l le i
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨d, e.symm⟩
    have := Module.Finite.span_of_finite (Qb p) (Set.finite_range fun i => g ⟨l, i⟩)
    refine ⟨two_le_finrank_of_ev_minor_ne_zero V₀.2.1 W₀.2.1 ⟨g1 _ _ V₀.2, g1 _ _ V₀.2, g1 _ _ W₀.2, g1 _ _ W₀.2⟩ g2 _ (m _) (m _), ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, g ⟨l, j⟩ ≠ 0 := by
      by_contra! n
      obtain ⟨d, -, e⟩ := up l₀ l le i₀
      simp only [n, smul_zero, Finset.sum_const_zero] at e
      exact g2 (by rw [e, place_ev_zero V₀.2.1, place_ev_zero W₀.2.1]; simp)
    exact iz_of_imp_off_zeros Y.odd ht (h4 l l3 (fun i => res (le.trans hl₀) (u3 i).1) li) hj fun V e n => ⟨fun _ => g1 _ _ V.2, mem_zs_of_eval_map_eq_zero sp (fun j => (⟨l, j⟩, V)) _ e j n⟩
end ProPGrothendieck.HyperbolicCurves
