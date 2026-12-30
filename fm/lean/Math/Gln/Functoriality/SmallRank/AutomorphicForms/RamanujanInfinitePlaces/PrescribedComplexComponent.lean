import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.ParameterPairs
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
variable {k k₁ : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁]
theorem exists_hecke_prescribed_complex_component (hd : HeckeInfinityTypesDense) (w : CP k) (l : ℤ) (s : ℝ) (F : Finset ℝ) : ∃ χ : Hecke k, UH χ ∧
    (∀ y : ℂˣ, (χ.co w y : ℂ) = chC l (s * Complex.I) y) ∧
    ∀ w', w' ≠ w → ∃ t : ℝ, t ∉ F ∧ ∀ y : ℂˣ, (χ.co w' y : ℂ) = chC 0 (t * Complex.I) y := by
  have := empty_case (k := k)
  let lf : CP k → ℤ := Pi.single w l
  let g : (RP k → ℝ) × (CP k → ℝ) → ℝ := fun t => ∏ w' ∈ Finset.univ.erase w, ∏ a ∈ F, (t.2 w' - t.2 w + s - a)
  have gc : Continuous g := by
    refine continuous_finsetProd _ fun w' _ => continuous_finsetProd _ fun a _ => ?_
    fun_prop
  have op : IsOpen {t | g t ≠ 0} := isOpen_ne_fun gc continuous_const
  obtain ⟨x₀, hx⟩ := Infinite.exists_notMem_finset (F.image fun a => a - s)
  have ne : {t | g t ≠ 0}.Nonempty := by
    refine ⟨(0, fun w' => if w' = w then 0 else x₀), Finset.prod_ne_zero_iff.2 fun w' m => Finset.prod_ne_zero_iff.2 fun a ma => ?_⟩
    have nw := (Finset.mem_erase.1 m).1
    simp only [if_neg nw, if_true]
    intro e
    exact hx (Finset.mem_image.2 ⟨a, ma, by linarith⟩)
  obtain ⟨r, gr, χ, u, h⟩ := (hd k 0 lf).inter_open_nonempty _ op ne
  have key : ∀ (w' : CP k) (y : ℂˣ), ((χ.mul (Hecke.abs k ((s - r.2 w : ℝ) * Complex.I))).co w' y : ℂ) =
      chC (lf w') ((r.2 w' + (s - r.2 w) : ℝ) * Complex.I) y := fun w' y => by
    have e1 : (χ.co w' y : ℂ) = chC (lf w') (r.2 w' * Complex.I) y := by
      refine (h _).trans ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.prod_eq_single w' (fun w'' _ ne => ?_) (by simp)]
      · simp
      · simp [Pi.mulSingle_eq_of_ne ne, chC]
    have e2 : ((Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)).co w' y : ℂ) = chC 0 ((s - r.2 w : ℝ) * Complex.I) y := by
      rw [← hecke_det_complexInclusion]
      refine (abs_det_complexPlace_cpow w' _ (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
      simp
    refine Eq.trans (b := (χ.co w' y : ℂ) * ((Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)).co w' y : ℂ)) rfl ?_
    rw [e1, e2, Loc.chC_mul _ _ _ _ y.ne_zero, add_zero]
    congr 1; push_cast; ring
  refine ⟨χ.mul (Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)), fun a => ?_, fun y => ?_, fun w' nw => ?_⟩
  · show ‖(χ.χ a : ℂ) * (abI a : ℂ) ^ (((s - r.2 w : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, u a, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
    simp
  · have e : ((r.2 w + (s - r.2 w) : ℝ) : ℂ) = s := by push_cast; ring
    rw [key, e]
    simp [lf]
  · refine ⟨r.2 w' + (s - r.2 w), fun tF => gr ?_, fun y => ?_⟩
    · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨nw, Finset.mem_univ _⟩) (Finset.prod_eq_zero tF ?_)
      ring
    · rw [key]
      simp [lf, Pi.single_eq_of_ne nw]
theorem tw_abs {n : ℕ} (f : Cusp k (Fin n)) (χ : Hecke k) (z : ℂ) : (f.twAbs z).tw χ = (f.tw χ).twAbs z := by
  rw [Cusp.twAbs_eq, Cusp.twAbs_eq, PotentialAutomorphyCyclicTowers.tw_tw, PotentialAutomorphyCyclicTowers.tw_tw]
  congr 1
  exact Hecke.ext' fun x => by simp [Hecke.mul, mul_comm]
theorem heckeTwist_eq_normTwist_unitaryPart (σ : CF k) (χ : Hecke k) : cf (σ.f.tw χ) σ.2 = twF (yy σ) (cf ((uu σ).tw χ) σ.2) := by
  have e : σ.f.tw χ = ((uu σ).tw χ).twAbs (yy σ : ℝ) := (congrArg (fun f => f.tw χ) (f_eq σ)).trans (tw_abs _ _ _)
  exact congrArg (fun f => cf f σ.2) e
theorem good_tw {χ : Hecke k} (u : UH χ) (σ τ : CF k) (e : τ = cf (σ.f.tw χ) σ.2)
    (re : ∀ w' x, x ∈ ((uu σ).tw χ).parC w' → ∃ y ∈ (uu σ).parC w', y.2.re = x.2.re)
    (b : |yy σ| ≤ 1 / 4 ∧ ∀ w, ∀ x ∈ (uu σ).parC w, |x.2.re| ≤ 1 / 4) :
    |yy τ| ≤ 1 / 4 ∧ ∀ w', ∀ x ∈ (uu τ).parC w', |x.2.re| ≤ 1 / 4 := by
  obtain ⟨ξ, eξ⟩ : ∃ ξ : CF k, ξ = cf ((uu σ).tw χ) σ.2 := ⟨_, rfl⟩
  have uξ : ξ.f.Unitary := by
    rw [eξ]; exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u (unitaryNormalisation_unitary σ)
  have e' : τ = twF (yy σ) ξ := by rw [e, eξ]; exact heckeTwist_eq_normTwist_unitaryPart σ χ
  subst e'
  have ey := Pn.exponent_twist_of_unitary (yy σ) ξ uξ
  have eU := U_twF (yy σ) ξ uξ
  refine ⟨by rw [ey]; exact b.1, fun w' x mx => ?_⟩
  have mx' : x ∈ ξ.f.parC w' := by
    rw [← eU]; exact mx
  rw [eξ] at mx'
  obtain ⟨y, my, e'⟩ := re w' x mx'
  rw [← e']; exact b.2 w' y my
theorem weakTensor_heckeTwist (I : In) (χ : Hecke k) {π ρ : CF k} {B : Isob k} (W : IsWeakTensorProduct₂ {π} {ρ} B) :
    IsWeakTensorProduct₂ {cf (π.f.tw χ) π.2} {ρ} (twI χ B) := by
  filter_upwards [W, isobaric_satake_twist_eventually_eq I χ B, isobaric_satake_twist_eventually_eq I χ {π}] with v a b c
  have e : ({cf (π.f.tw χ) π.2} : Isob k) = twI χ {π} := by simp [twI]
  rw [e, b, a, c]
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => by ring
theorem complexParam_heckeTwist (χ : Hecke k) (A : Isob k) (w : CP k) (l : ℤ) (u : ℂ) (h : ∀ y : ℂˣ, (χ.co w y : ℂ) = chC l u y) :
    TotallyRealFunctoriality.coI (twI χ A) w = (TotallyRealFunctoriality.coI A w).map fun a => (a.1 + l, a.2 + u) := by
  simp only [TotallyRealFunctoriality.coI, twI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => complexParameter_twist a.f χ w l u h
theorem ex_over (h : k ≤ k₁) (w : CP k) : ∃ a : CP k₁, wOf (a.1.embedding.comp (incl h)) = w := by
  obtain ⟨φ, hφ⟩ := ex_emb h w.1.embedding
  refine ⟨wOf φ, Subtype.ext ?_⟩
  show InfinitePlace.mk ((wOf φ).1.embedding.comp (incl h)) = w.1
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · have e' : (wOf φ).1.embedding = φ := e
    rw [e', hφ, InfinitePlace.mk_embedding]
  · have e' : (wOf φ).1.embedding = ComplexEmbedding.conjugate φ := e
    rw [e', BaseChangeAndInduction.Ar.conj_comp, hφ, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
end CyclicBaseChange.ParameterPairCount
end
end
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal ParameterPairCount ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
theorem dominance_at_infinity_zero_of_nonvanishing (C : AutomorphicTensorProduct.Core) (z : ZeroOrderAtHalf) (m : ZeroMirrorImageOrder) (nv : NonvanishingEvenCM) : MultiplicityDominanceSplit := by
  intro k _ _ Bk π ρ B uπ uρ W sp bd bB
  have I := C.gl
  obtain ⟨rB, sB⟩ := pair_B C Bk uπ uρ W
  obtain ⟨n, n1, n2, n3, n4⟩ := ex_n (2 * (π.rk * ρ.rk))
  have fin : {v | ¬ SphI {π, ρ} v}.Finite := sph_ev I {π, ρ}
  obtain ⟨T, hT⟩ := ex_T C Bk (hull fin.toFinset) (split_hull fun v m => (sp v).resolve_right (by simpa using m)) (cst_hull _)
    (2 * n + 1) n4
  have out : ∀ v ∉ T.S, SphI {π, ρ} v := fun v o => by
    by_contra c
    exact o (hT (mem_hull.2 (.inl (by simpa using c))))
  have out' : ∀ v ∉ T.S, SphI {π, ρ} (cv v) := fun v o => by
    by_contra c
    exact o (hT (mem_hull.2 (.inr (by simpa using c))))
  have oB : ∀ v ∉ T.S, SphI B v := fun v o => sB v (out v o) (out' v o)
  have rk : ∀ σ ∈ B, σ.rk ≤ π.rk * ρ.rk := fun σ mσ => by
    rw [← rB]; exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ mσ)
  let Y : Multiset (CF k × ℝ) := B.map fun σ => (U σ, |yy σ|)
  have mY : ∀ σ ∈ B, (U σ, |yy σ|) ∈ Y := fun σ mσ => Multiset.mem_map_of_mem (fun σ => (U σ, |yy σ|)) mσ
  have cY : ∀ p ∈ Y, p.1.f.Unitary ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧ ∀ v ∉ T.S, (p.1.f.loc v).Sph := fun p mp => by
    obtain ⟨σ, mσ, rfl⟩ := Multiset.mem_map.1 mp
    exact ⟨unitaryNormalisation_unitary σ, abs_nonneg _, by have := (bB σ mσ).1; show |yy σ| < 1 / 2; linarith, fun v o => CMBaseChange.sph_U (oB v o σ mσ)⟩
  have rY : 2 * (Y.map fun p => p.1.rk).sum ≤ n := by
    have e : (Y.map fun p => p.1.rk) = B.map CF.rk := by
      simp only [Y, Multiset.map_map]; rfl
    rw [e]
    show 2 * rank B ≤ n
    omega
  obtain ⟨κ0, nv⟩ := nv k Bk.1 n T Y n2 n3 n4 cY rY
  obtain ⟨K, hK⟩ := bound B (fun σ K => yy σ < 0 → ∀ (l : ArithProgressionWeights k) χ τ f, (∀ φ, l.c φ = 0 ∧ K ≤ l.st φ) → Fin0 χ → Tw T l τ →
      IsFinitePartLFunction τ ((U σ).f.tw χ) f → f (1 - ((1 / 2 + yy σ : ℝ) : ℂ)) ≠ 0 →
      analyticOrderAt f ((1 / 2 + yy σ : ℝ) : ℂ) = (∑ w, ((U σ).f.parC w).count (0, (-(1 / 2 + yy σ : ℝ) : ℂ)) : ℕ))
    (fun σ K K' le H a l χ τ f hl => H a l χ τ f fun φ => ⟨(hl φ).1, le.trans (hl φ).2⟩)
    fun σ mσ => by
      by_cases a : yy σ < 0
      · have b := (abs_le.1 (bB σ mσ).1).1
        obtain ⟨K, hK⟩ := m k Bk n T (U σ) (1 / 2 + yy σ) n4 (unitaryNormalisation_unitary σ) (by have := rk σ mσ; show σ.rk ≤ n; omega)
          (fun v o => CMBaseChange.sph_U (oB v o σ mσ)) (by linarith) (by linarith)
        exact ⟨K, fun _ => hK⟩
      · exact ⟨0, fun b => (a b).elim⟩
  let l : ArithProgressionWeights k := ⟨fun _ => 0, fun _ => max (max κ0 K) 1, fun _ => by simp, fun _ => rfl⟩
  obtain ⟨χ, τ, hχ, tτ, nv⟩ := nv l fun φ => (le_max_left _ _).trans (le_max_left _ _)
  have hl : ∀ φ, l.c φ = 0 ∧ 1 ≤ l.st φ := fun φ => ⟨rfl, le_max_right _ _⟩
  have hl' : ∀ φ, l.c φ = 0 ∧ K ≤ l.st φ := fun φ => ⟨rfl, (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨z0, tz⟩ := id tτ
  have ex : ∀ σ : CF k, ∃ f, σ ∈ B → IsFinitePartLFunction τ ((uu σ).tw χ) f := fun σ => by
    by_cases mσ : σ ∈ B
    · obtain ⟨f, hf⟩ := exists_finitePartLFunction_of_rank_ne I (τ := τ) (σ := (uu σ).tw χ) (Nat.succ_pos _) σ.2 tz.1
        (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ (Ar.unitary_hecke_of_finite_order hχ) (unitaryNormalisation_unitary σ)) (by have := rk σ mσ; show 2 * n + 1 ≠ σ.rk; omega)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (mσ h).elim⟩
  choose f hf using ex
  have Z := z k Bk n T π ρ B n4 uπ uρ W (by omega) (fun v o => ⟨out v o, oB v o⟩) bd l χ τ f hl hχ tτ hf
  have key : ∀ σ ∈ B, analyticOrderAt (f σ) (1 / 2 + yy σ) ≤ ((∑ w, (σ.f.parC w).count (0, -1 / 2) : ℕ) : ℕ∞) := fun σ mσ => by
    obtain ⟨P, Pd, ε, J, dd, lf⟩ := id (hf σ mσ)
    have n0 : f σ (1 / 2 + ((|yy σ| : ℝ) : ℂ)) ≠ 0 := nv _ (mY σ mσ) P Pd ε (f σ) J dd lf
    by_cases a : yy σ < 0
    · rw [abs_of_neg a] at n0
      have e : (1 / 2 + (yy σ : ℂ)) = ((1 / 2 + yy σ : ℝ) : ℂ) := by push_cast; ring
      rw [e, hK σ mσ a l χ τ (f σ) hl' hχ tτ (hf σ mσ) ?_]
      · simp only [cnt]; exact le_rfl
      · convert n0 using 2
        push_cast; ring
    · rw [abs_of_nonneg (not_lt.1 a)] at n0
      rw [((dd.analyticAt _).analyticOrderAt_eq_zero).2 n0]
      exact zero_le
  have := Z.trans ((Multiset.sum_map_le_sum_map _ _ key).trans_eq (cast_sum B _))
  rw [sum_count_complexParameter_isobaric]
  exact_mod_cast this
theorem dominance_at_infinity_of_density (C : AutomorphicTensorProduct.Core) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (d : MultiplicityDominanceSplit) : MultiplicityDominanceAtPlace := by
  intro k _ _ Bk π ρ B w c uπ uρ W bd bB hc
  have I := C.gl
  let F : Finset ℝ := Finset.univ.biUnion fun w' => ((TotallyRealFunctoriality.coI B w').map fun a => -a.2.im).toFinset
  obtain ⟨χ, u, hw, hF⟩ := exists_hecke_prescribed_complex_component hd w (-c.1) (-c.2.im) F
  have co : ∀ w', ∃ (l : ℤ) (t : ℝ), ∀ y : ℂˣ, (χ.co w' y : ℂ) = chC l (t * Complex.I) y := fun w' => by
    by_cases e : w' = w
    · subst e; exact ⟨_, _, hw⟩
    · obtain ⟨t, -, h⟩ := hF w' e; exact ⟨0, t, h⟩
  have re : ∀ {n : ℕ} (f : Cusp k (Fin n)) (w' : CP k) {x : ℤ × ℂ}, x ∈ (f.tw χ).parC w' → ∃ y ∈ f.parC w', y.2.re = x.2.re := fun f w' x m => by
    obtain ⟨l, t, h⟩ := co w'
    rw [complexParameter_twist f χ w' _ _ h] at m
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨a, ma, by simp⟩
  let π' : CF k := cf (π.f.tw χ) π.2
  have uπ' : π'.f.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u uπ
  have W' : IsWeakTensorProduct₂ {π'} {ρ} (twI χ B) := weakTensor_heckeTwist I χ W
  have bd' : ∀ w', (∀ x ∈ π'.f.parC w', |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w', |y.2.re| ≤ 1 / 4 := fun w' => ⟨fun x m => by
    obtain ⟨y, my, e⟩ := re _ w' m
    rw [← e]; exact (bd w').1 y my, (bd w').2⟩
  have bB' : ∀ τ ∈ twI χ B, |yy τ| ≤ 1 / 4 ∧ ∀ w', ∀ x ∈ (uu τ).parC w', |x.2.re| ≤ 1 / 4 := fun τ mτ => by
    obtain ⟨σ, mσ, e⟩ := Multiset.mem_map.1 mτ
    exact good_tw u σ τ e.symm (fun w' x m => re _ w' m) (bB σ mσ)
  have fn : {v | ¬ SphI {π', ρ} v}.Finite := sph_ev I {π', ρ}
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, D, ok, -, hB, -⟩ := fl.quad k k fn.toFinset ∅ Bk.1 inferInstance gk
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ D (Tower.refl k) Nat.prime_two ok.1 fun v =>
    (ok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  have B₁ : Base k₁ := (fl.tower _ k k₁ T0).2.2.2.2 Bk
  have L := lift_sum C d B₁ D.le (fun A A' uA uA' wA φ => I.arch.2 k k₁ 2 s σ ξ D Nat.prime_two ‹_› A A' uA uA' wA φ)
    (fun A uA => by
      obtain ⟨A', u', w', -⟩ := I.bc k k₁ 2 s σ ξ D Nat.prime_two Bk.1 ok.1 A uA
      exact ⟨A', u', w'⟩)
    (fun A A' uA uA' wA v a => ((((I.locS k k₁ 2 s σ ξ D Nat.prime_two Bk.1 ok.1 A A' uA uA').2 wA).2 v).1 a).1)
    uπ' uρ W' (fun v => by
      by_cases m : SphI {π', ρ} (und D.le v)
      · exact .inr m
      · exact .inl ((hB _ (fn.mem_toFinset.2 m)).2 v rfl)) bd' bB'
  simp only [prs_parE_eq_prs_parC, count_embeddingParam_eq_count_complexParam] at L
  have h0 : ∀ b, b ≠ w → (TotallyRealFunctoriality.coI (twI χ B) b).count (0, -1 / 2) = 0 := fun b nb => by
    obtain ⟨t, tF, ht⟩ := hF b nb
    rw [complexParam_heckeTwist χ B b _ _ ht, Multiset.count_eq_zero]
    intro m
    obtain ⟨a, ma, e⟩ := Multiset.mem_map.1 m
    have e2 := congrArg (fun x : ℤ × ℂ => x.2.im) e
    simp at e2
    refine tF (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨a, ma, ?_⟩)⟩)
    linarith
  have e0 := fiber (fun a : CP k₁ => wOf (a.1.embedding.comp (incl D.le))) (fun w' => projectionDatum (π'.f.parC w') (ρ.f.parC w') (0, -1 / 2))
    (fun w' => (TotallyRealFunctoriality.coI (twI χ B) w').count (0, -1 / 2)) w (ex_over D.le w) h0 L
  let g : ℤ × ℂ → ℤ × ℂ := fun a => (a.1 + -c.1, a.2 + ((-c.2.im : ℝ) : ℂ) * Complex.I)
  have gi : Function.Injective g := fun a b e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (by simpa [g] using e1) (by simpa [g] using e2)
  have gc : g c = (0, -1 / 2) := by
    refine Prod.ext (by simp [g]) (Complex.ext ?_ ?_)
    · simp [g, hc]
    · simp [g]
  have e1 : projectionDatum (π'.f.parC w) (ρ.f.parC w) (0, -1 / 2) = projectionDatum (π.f.parC w) (ρ.f.parC w) c := by
    show projectionDatum ((π.f.tw χ).parC w) _ _ = _
    rw [complexParameter_twist π.f χ w _ _ hw, ← gc]
    have := prs_map_of_injective (X := π.f.parC w) (Y := ρ.f.parC w) g id g (fun x y => Prod.ext (by simp [g]; ring) (by simp [g]; ring)) gi c
    rwa [Multiset.map_id] at this
  have e2 : (TotallyRealFunctoriality.coI (twI χ B) w).count (0, -1 / 2) = (TotallyRealFunctoriality.coI B w).count c := by
    rw [complexParam_heckeTwist χ B w _ _ hw, ← gc]
    exact Multiset.count_map_eq_count' _ _ gi _
  rw [← e1, ← e2]
  exact e0
end CyclicBaseChange
end
end
