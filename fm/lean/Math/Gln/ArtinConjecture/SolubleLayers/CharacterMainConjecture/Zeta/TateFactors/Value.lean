import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Bracket

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open WeilDeligneTheory.F NumberField Filter
open AutomorphicRepresentationsGL (Hecke abI)

theorem indep {K : Type} [Field K] [NumberField K] {r r' : Pl K → Kˣ →* ℂ} (h : ∀ v, HeckeSeries₂.IsTrivialNearOne₂ v (r v)) (h' : ∀ v, HeckeSeries₂.IsTrivialNearOne₂ v (r' v))
    {T : Set (Pl K)} (fin : T.Finite) (out : ∀ v ∉ T, ∀ x, r v x = r' v x) (p : ∀ x, HasProd (r · x) 1)
    (p' : ∀ x, HasProd (r' · x) 1) (v x) : r v x = r' v x := by
  classical
  by_cases m : v ∈ T
  swap; exact out v m x
  choose γ g0 hγ using h
  choose δ d0 hδ using h'
  let y (w : Pl K) : Kˣ := if w = v then x else 1
  obtain ⟨t, ht, -⟩ := HeckeSeries₂.approx' fin (fun w => min 1 (min (γ w) (δ w)) * w.1.valuation K (y w)) (by simp [g0, d0]) fun w => y w
  have near (w) (m : w ∈ T) : w.valuation K (t / y w - 1) < min 1 (min (γ w) (δ w)) := by
    rw [div_sub_one (Units.ne_zero _), map_div₀, div_lt_iff₀ (by simp [zero_lt_iff])]; exact ht ⟨w, m⟩
  simp only [lt_min_iff] at near
  have one (w) (m : w ∈ T) : w.valuation K (t / y w) = 1 := by simpa using Valuation.map_one_add_of_lt _ (near w m).1
  lift t to Kˣ using Ne.isUnit (by rintro rfl; simpa using one v m)
  have ne (w) (x) : r' w x ≠ 0 := ((Group.isUnit x).map _).ne_zero
  refine eq_of_div_eq_one ((one_mul _).symm.trans
    (((p' t).mul (hasProd_ite_eq v (r v x / r' v x))).unique ((p t).congr_fun fun w => ?_)))
  by_cases k : w ∈ T
  · have a := hγ w (t / y w) (by simpa using (near w k).2.1.le) (by simpa using one w k)
    have b := hδ w (t / y w) (by simpa using (near w k).2.2.le) (by simpa using one w k)
    rw [map_div] at a b
    rw [eq_of_div_eq_one a, eq_of_div_eq_one b]
    by_cases e : w = v <;> simp [y, e, mul_div_cancel₀, ne]
  · rw [if_neg (by rintro rfl; exact k m), out w k, mul_one]

theorem exists_order {x : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ CompletionUnits x.v, χ u ^ N = 1 := by
  have : CompactSpace (CompletionUnits x.v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits x.v)
  have := (χ.comp (CompletionUnits x.v).subtype).ker.quotient_finite_of_isOpen <| Subgroup.isOpen_of_mem_nhds _ (g := 1) <|
    mem_of_superset (((open_le x.v (-WeilDeligneTheory.cond x χ)).preimage (f := fun u : CompletionUnits x.v => u.1.1 - 1) (by fun_prop)).mem_nhds (by simp))
      fun u h => ClassFieldsTheory.H.tr_cond c u (mem_completionUnits_iff_valued.1 u.2) h
  exact ⟨(χ.comp (CompletionUnits x.v).subtype).ker.index, Nat.card_pos, fun u m => (map_pow _ _ _).symm.trans
    ((χ.comp (CompletionUnits x.v).subtype).ker.pow_index_mem ⟨u, m⟩)⟩

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : Hecke K) (v : Pl K)

theorem loc_pow (n : ℤ) (u) : (η.pow n).loc v u = η.loc v u ^ n := by simp only [Hecke.loc_apply]; rfl

theorem loc_mul (μ : Hecke K) (u) : (μ.hmul η).loc v u = μ.loc v u * η.loc v u := by simp only [Hecke.loc_apply]; rfl

theorem unr_pow : ∀ᶠ j : ℕ in atTop, ∀ v, (η.pow j.factorial).Unr v := by
  have fin : {v | ¬ η.Unr v}.Finite := LocalCoefficients.BaseChangeRankOne.unr_ae η
  have (v : Pl K) : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ CompletionUnits v, η.loc v u ^ N = 1 := exists_order (x := WeilDeligneTheory.ptV K v) (η.loc_cont v)
  choose N N0 hN using this
  filter_upwards [fin.eventually_all.2 fun v _ => eventually_ge_atTop (N v)] with j hj v
  refine (unr_iff _ _).2 fun u m => ?_
  rw [loc_pow, zpow_natCast]
  by_cases c : η.Unr v
  · rw [(unr_iff _ _).1 c u m, one_pow]
  · obtain ⟨k, e⟩ := Nat.dvd_factorial (N0 v) (hj v c)
    rw [e, pow_mul, hN v u m, one_pow]

def toLoc : Kˣ →* (v.adicCompletion K)ˣ := up (WeilDeligneTheory.ptV K v)

theorem od_toLoc_eq_ord (x : Kˣ) : od (toLoc v x) = ord v x.1 := ord_up_eq_ord (WeilDeligneTheory.ptV K v) x

def rs : Kˣ →* ℂ := res (WeilDeligneTheory.ptV K v) (η.loc v)

theorem localRestriction_apply (x : Kˣ) : rs η v x = η.loc v (toLoc v x) := rfl

def fr : ℂˣ := η.loc v (SymplecticTransfer.unif v)

variable {η v} {a : (K →+* ℂ) → ℤ}

theorem rs_eq_zpow_ord_of_unramified (h : η.Unr v) (x : Kˣ) : rs η v x = (fr η v : ℂ) ^ ord v x.1 := by
  rw [← od_toLoc_eq_ord, ← Units.val_zpow_eq_zpow_val]
  exact congrArg Units.val (ClassFieldsTheory.H.unr_eq (x := WeilDeligneTheory.ptV K v) (χ := η.loc v) ((unr_iff _ _).1 h) (ord_uniformizer₂ v) _)

variable [IsTotallyComplex K]

theorem hasProd_localRestriction (h : LocalCoefficients.Alg η a) (x : Kˣ) : HasProd (rs η · x) (∏ τ : K →+* ℂ, τ x ^ a τ) := by
  have s : ((WeilDeligneTheory.principalIdele₄ K x).1, 1) * (1, (WeilDeligneTheory.principalIdele₄ K x).2) = WeilDeligneTheory.principalIdele₄ K x := Prod.fst_mul_snd _
  have i (τ : K →+* ℂ) : (WeilDeligneTheory.R.archimedeanComponentAt τ ((WeilDeligneTheory.principalIdele₄ K x).1, 1) : ℂ) = τ x := WeilDeligneTheory.R.archimedeanComponentAt_principal τ x
  have t : η.χ (WeilDeligneTheory.principalIdele₄ K x) = 1 := η.triv x
  rw [← s, map_mul, h _ rfl fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim] at t
  have e : (η.χ (1, (WeilDeligneTheory.principalIdele₄ K x).2) : ℂ) = ∏ τ : K →+* ℂ, τ x ^ a τ := by rw [eq_inv_of_mul_eq_one_right t]; simp [i]
  rw [← e]
  refine (((Units.continuous_val.comp η.cont).tendsto _).comp (tends_prod (WeilDeligneTheory.principalIdele₄ K x))).congr fun S => ?_
  simp only [Function.comp, map_prod, Units.coe_prod, localRestriction_apply, Hecke.loc_apply, BaseChangeAndInduction.TateHarmonicGaussians.idele_at_place_eq]
  exact Finset.prod_congr rfl fun v _ => congrArg (fun u => (η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : ℂ)) (Units.ext rfl)

theorem prod_fr (h : LocalCoefficients.Alg η a) (u : ∀ v, η.Unr v) (x : Kˣ) : (∏ᶠ v, fr η v ^ ord v x.1 : ℂˣ) = ∏ τ : K →+* ℂ, τ x ^ a τ := by
  rw [(hasProd_localRestriction h x).unique (hasProd_prod_of_ne_finset_one (s := (HeckeSeries₂.dv x).support) (by simp +contextual [rs_eq_zpow_ord_of_unramified, u])),
    HeckeSeries₂.finprod_eq (HeckeSeries₂.dv x).support (by simp +contextual)]
  simp [rs_eq_zpow_ord_of_unramified, u]

variable {Cn T : Set (Pl K)} {A : Type} [CommGroup A] (r : Ray T A) (f : A →* ℂ) {μ : Hecke K} (fin : T.Finite) (h0 : LocalCoefficients.Alg μ 0)
  (out : ∀ v ∉ T, μ.Unr v ∧ fr μ v = f (r.frob v))
include fin h0 out

theorem rs_eq_apply_loc (v x) : rs μ v x = f (r.loc v x) := by
  classical
  refine indep (r := rs μ) (r' := fun v => f.comp (r.loc v)) (fun v => smooth_res₂ (x := WeilDeligneTheory.ptV K v) (μ.loc_cont v)) (fun v => ?_) fin
    (fun v n x => by simp [rs_eq_zpow_ord_of_unramified (out v n).1, (out v n).2, r.unr v n]) (fun x => by simpa using hasProd_localRestriction h0 x) (fun x => ?_) v x
  · simpa [HeckeSeries₂.IsTrivialNearOne₂, HeckeSeries₂.comp_apply] using HeckeSeries₂.smooth_localComponent 1 r f v
  · have z : ∀ v ∉ fin.toFinset ∪ (HeckeSeries₂.dv x).support, r.loc v x = 1 := by simp +contextual [r.unr]
    rw [← f.map_one, ← r.prod x, HeckeSeries₂.finprod_eq _ z, map_prod]
    exact hasProd_prod_of_ne_finset_one fun v n => by simp [z v n]

theorem bracket_zero_eq_sum_hecke₂ [Finite A] (le : Cn ⊆ T) {d k : ℕ} (hk : 3 ≤ k) (Φ : Fin d → K →+* ℂ)
    (hΦ : ∀ x, ‖∏ i, Φ i x‖ ^ 2 = |Algebra.norm ℚ x|) (u : ∀ v, η.Unr v)
    (hη : ∀ x : Kˣ, (∏ᶠ v, fr η v ^ ord v x.1 : ℂˣ) * (∏ i, Φ i x) ^ k = 1) {x : ℝ} (g : Gen (μ.hmul η) x) {R}
    (hR : IsClasses Cn R) : ((k - 1).factorial : ℂ) ^ d * br (μ.hmul η) T Cn 0 =
      ∑ a ∈ R, (a.prod fun v n => (fr η v : ℂ) ^ n) * hecke Cn Φ (r.test Cn f a) k := by
  have loc (v) (y : Kˣ) : rs (μ.hmul η) v y = f (r.loc v y) * (fr η v : ℂ) ^ ord v y.1 := by
    rw [← rs_eq_apply_loc r f fin h0 out, ← rs_eq_zpow_ord_of_unramified (u v)]; simp [localRestriction_apply, loc_mul]
  have x1 : 1 < x := by
    obtain ⟨P, m⟩ := Ideal.exists_maximal (𝓞 K)
    have v : Pl K := ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField K)⟩
    obtain ⟨y, hy : ord v y.1 = 1⟩ := HeckeSeries₂.ord_surj v 1
    have := g.norm_loc (toLoc v y)
    rw [← localRestriction_apply, loc, od_toLoc_eq_ord, hy, zpow_one, norm_mul, (f.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one, one_mul,
      HeckeSeries₂.norm_eta (P := fun x => ∏ i, Φ i x) hΦ hη, ← Real.rpow_neg (by positivity)] at this
    have := (Real.rpow_le_rpow_left_iff (one_lt_abs v)).1 this.ge
    push_cast at this
    linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨L, p, e⟩ := sum_hecke fin le hk Φ hΦ _ hη r f hR
  obtain ⟨M, q, e'⟩ := g.isLGammaQuotientAt_bracket fin le (s := 0) (by simpa)
  rw [e, e', mul_assoc]
  congr 2
  · refine q.unique (p.congr_fun fun v => ?_)
    rw [eu, sa_eq, if_pos (c := (μ.hmul η).Unr v) fun y h => by rw [loc_mul, (out v v.2).1 y h, u v y h, mul_one], ← (out v v.2).2]
    simp [fr, loc_mul]
  · refine finprod_mem_congr rfl fun v _ => ?_
    have : ‖sa (μ.hmul η) v‖ < 1 := by simpa using g.lt (v := v) (s := 0) (by simp; linarith)
    simp only [← loc]
    exact (invGamma_eq (x := WeilDeligneTheory.ptV K v) ((μ.hmul η).loc_cont v) this).symm

end ArtinSoluble.C.Zeta.TateFactors
