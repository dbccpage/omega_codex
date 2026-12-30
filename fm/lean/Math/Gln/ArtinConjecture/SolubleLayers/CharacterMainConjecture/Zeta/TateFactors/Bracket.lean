import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Local

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open WeilDeligneTheory.F NumberField Filter
open AutomorphicRepresentationsGL (Hecke abI)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : Hecke K) (v : Pl K)

def sa : ℂ := sat (WeilDeligneTheory.ptV K v) (η.loc v)

def ga : ℂ → ℂ := gam (WeilDeligneTheory.ptV K v) (η.loc v)

def eu (s : ℂ) : ℂ := 1 - sa η v * (v.asIdeal.absNorm : ℂ) ^ (-s)

def IsLGammaQuotientAt (S T : Set (Pl K)) (s z : ℂ) : Prop :=
  ∃ L, HasProd (fun w : {w // w ∉ S} => (eu η w s)⁻¹) L ∧ z = L * ∏ᶠ w ∈ T, (ga η w s)⁻¹

def IsEntireLGammaQuotient (S T : Set (Pl K)) (F : ℂ → ℂ) : Prop := Differentiable ℂ F ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re → IsLGammaQuotientAt η S T s (F s)

def br (S T : Set (Pl K)) : ℂ → ℂ := Classical.epsilon (IsEntireLGammaQuotient η S T)

structure Gen (x : ℝ) : Prop where
  norm : ∀ y, ‖(η.χ y : ℂ)‖ = abI y ^ x
  ne : ∀ z, η ≠ Hecke.abs K z

theorem one_lt_abs : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem abs_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_abs v)).ne'

theorem norm_eq (u : (v.adicCompletion K)ˣ) : ‖u.1‖ = (v.asIdeal.absNorm : ℝ) ^ (-od u) := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := WeilDeligneTheory.ptV K v) u

theorem ord_uniformizer₂ : od (SymplecticTransfer.unif v) = 1 := LocalCoefficients.Loc.od_uniformizer (WeilDeligneTheory.ptV K v)

theorem unr_iff : η.Unr v ↔ ∀ u ∈ CompletionUnits v, η.loc v u = 1 :=
  forall_congr' fun u => imp_congr_left <| by
    rw [norm_eq v u, zpow_eq_one_iff_right₀ (by positivity) (one_lt_abs v).ne', neg_eq_zero, mem_completionUnits_iff_ord]

open Classical in
theorem sa_eq : sa η v = if η.Unr v then (η.loc v (SymplecticTransfer.unif v) : ℂ) else 0 :=
  if_congr ((ClassFieldsTheory.H.cond_zero (x := WeilDeligneTheory.ptV K v) (η.loc_cont v)).trans (unr_iff η v).symm) rfl rfl

variable {η v} {x : ℝ} {S T : Set (Pl K)}

theorem IsEntireLGammaQuotient.unique {F G : ℂ → ℂ} (f : IsEntireLGammaQuotient η S T F) (g : IsEntireLGammaQuotient η S T G) : F = G := by
  obtain ⟨df, c, f⟩ := f
  obtain ⟨dg, d, g⟩ := g
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ => df.analyticAt z) (fun z _ => dg.analyticAt z) (z₀ := (max c d + 1 : ℝ)) ?_
  filter_upwards [(Complex.continuous_re.tendsto (max c d + 1 : ℝ)).eventually_const_lt (lt_add_one (max c d))] with s h
  obtain ⟨L, p, e⟩ := f s (max_lt_iff.1 h).1
  obtain ⟨M, q, e'⟩ := g s (max_lt_iff.1 h).2
  rw [e, e', p.unique q]

theorem IsEntireLGammaQuotient.eq {F : ℂ → ℂ} (f : IsEntireLGammaQuotient η S T F) : br η S T = F := IsEntireLGammaQuotient.unique (Classical.epsilon_spec ⟨F, f⟩) f

theorem Gen.norm_loc (h : Gen η x) (u) : ‖(η.loc v u : ℂ)‖ = (v.asIdeal.absNorm : ℝ) ^ (-od u * x) := by
  rw [η.loc_apply, h.norm, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, norm_eq v u, ← Real.rpow_intCast_mul (by positivity), Int.cast_neg]

theorem Gen.lt (h : Gen η x) {s : ℂ} (hs : -x < s.re) : ‖sa η v * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
  have q := zero_lt_one.trans (one_lt_abs v)
  rw [sa_eq]
  split_ifs
  · rw [norm_mul, h.norm_loc, ord_uniformizer₂, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q), ← Real.rpow_add q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_abs v) (by simp; linarith)
  · simp

theorem Gen.eulerFactor_ne_zero (h : Gen η x) {s : ℂ} (hs : -x < s.re) : eu η v s ≠ 0 := fun e =>
  (h.lt (v := v) hs).ne (by rw [← sub_eq_zero.1 e, norm_one])

theorem differentiable_eulerFactor : Differentiable ℂ (eu η v) :=
  ((differentiable_neg.const_cpow (.inl (abs_ne v))).const_mul _).const_sub 1

theorem Gen.entire (h : Gen η x) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 - x < s.re → HasProd (fun v => (eu η v s)⁻¹) (L s) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Hecke K, ∀ y, (μ.χ y : ℂ) = η.χ y * (abI y : ℂ) ^ (-x : ℂ) := ⟨η.hmul (Hecke.abs K (-x)), fun _ => rfl⟩
  have loc (v u) : (μ.loc v u : ℂ) = η.loc v u * (‖u.1‖ : ℂ) ^ (-x : ℂ) := by simp only [Hecke.loc_apply, hμ, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  have l1 (v u) : (Hecke.one K).loc v u = 1 := by rw [Hecke.loc_apply]; rfl
  have fin : {v | ¬ η.Unr v}.Finite := LocalCoefficients.BaseChangeRankOne.unr_ae η
  obtain ⟨L, d, -, p, -⟩ := (RankinSelbergTheory.Main.part K 1 1 μ.cusp (Hecke.one K).cusp fin.toFinset (fun v _ => μ.loc v (SymplecticTransfer.unif v))
    (fun v _ => (Hecke.one K).loc v (SymplecticTransfer.unif v)) one_pos one_pos
    (μ.unitary_iff.2 fun y => by
      rw [hμ, norm_mul, h.norm, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ y), ← Real.rpow_add (AutomorphicRepresentationsGL.ideleNorm_pos₂ y)]; simp)
    (Hecke.unitary_of _ (by simp [Hecke.one]))
    (fun v n => UnitaryConverseTheorem.EulerProductLogSums.hm μ fun u e => Units.ext (by rw [loc, (by simpa using n : η.Unr v) u e, e]; simp))
    fun v _ => UnitaryConverseTheorem.EulerProductLogSums.hm _ fun u _ => l1 v u).1 fun t ⟨_, e⟩ => h.ne (-(t * Complex.I) + x) <| by
      have e := congrArg AutomorphicRepresentationsGL.Cusp.dual (show _ = μ.cusp.dual from e)
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs, Hecke.one_dual, AutomorphicRepresentationsGL.Cusp.dual_dual, AutomorphicRepresentationsGL.Cusp.twAbs_eq, Hecke.one_tw] at e
      obtain rfl := Hecke.cusp_inj e
      refine Hecke.ext' fun y => ?_
      have y0 : (abI y : ℂ) ≠ 0 := by exact_mod_cast (AutomorphicRepresentationsGL.ideleNorm_pos₂ y).ne'
      show _ = (abI y : ℂ) ^ (_ : ℂ)
      rw [Complex.cpow_add _ _ y0, show (abI y : ℂ) ^ (-(t * Complex.I)) = _ from hμ y, mul_assoc, ← Complex.cpow_add _ _ y0]
      simp
  refine ⟨fun s => L (s + x), by fun_prop, fun s hs => ?_⟩
  refine (Subtype.val_injective (p := (· ∉ fin.toFinset)).hasProd_iff (f := fun v => (eu η v s)⁻¹)
    (by simp +contextual [eu, sa_eq])).1 ((p (s + x) (by simp; linarith)).congr_fun fun v => ?_)
  simp only [Function.comp, eu, RankinSelbergTheory.eul, Fin.prod_univ_one, l1, loc, Units.val_one, mul_one]
  rw [sa_eq, if_pos (by simpa using v.2), norm_eq v.1, ord_uniformizer₂, ← Real.rpow_intCast,
    ← Complex.cpow_mul_ofReal_nonneg (by positivity), show SymplecticTransfer.qv v.1 = v.1.asIdeal.absNorm from rfl, mul_assoc,
    Complex.ofReal_natCast, ← Complex.cpow_add _ _ (abs_ne _)]
  congr 4; push_cast; ring

theorem exists_num (η : Hecke K) (v : Pl K) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, (ga η v s)⁻¹ = g s / eu η v s := by
  have (x : WeilDeligneTheory.Pt) (χ : x.Kˣ →* ℂˣ) (c : Continuous χ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s, (gam x χ s)⁻¹ = g s / (1 - sat x χ * (x.v.asIdeal.absNorm : ℂ) ^ (-s)) := by
    have q := ClassFieldsTheory.H.q_ne x
    refine ⟨fun s => (1 - sat x χ⁻¹ * (x.q : ℂ) ^ (-(1 - s))) / tateEpsilonFactor x χ s, Differentiable.div
      (((Differentiable.const_cpow (by fun_prop) (.inl q)).const_mul _).const_sub 1)
      ((Differentiable.const_cpow (by fun_prop) (.inl q)).const_mul _)
      fun s => mul_ne_zero (tate_ne c) fun e => q ((Complex.cpow_eq_zero_iff _ _).1 e).1, fun s => ?_⟩
    rw [gam, inv_div, div_div, ClassFieldsTheory.H.q_eq]
  exact this (WeilDeligneTheory.ptV K v) _ (η.loc_cont v)

theorem Gen.exists_bracket_entire (h : Gen η x) (T : Set (Pl K)) : ∃ M : ℂ → ℂ, ∀ S : Set (Pl K), S.Finite → T ⊆ S →
    br η S T = (fun s => M s * ∏ᶠ v ∈ S \ T, eu η v s) ∧ Differentiable ℂ (br η S T) ∧
      ∀ s : ℂ, 1 - x < s.re → IsLGammaQuotientAt η S T s (br η S T s) := by
  classical
  obtain ⟨L, d, p⟩ := h.entire
  choose g dg e using exists_num η
  refine ⟨fun s => L s * ∏ᶠ v ∈ T, g v s, fun S fin le => ?_⟩
  obtain ⟨T, rfl⟩ := (fin.subset le).exists_finset_coe
  obtain ⟨S, rfl⟩ := fin.exists_finset_coe
  simp only [← Finset.coe_sdiff, finprod_mem_coe_finset]
  have D : Differentiable ℂ fun s => (L s * ∏ v ∈ T, g v s) * ∏ v ∈ S \ T, eu η v s :=
    (d.mul (.fun_finset_prod fun v _ => dg v)).mul (.fun_finset_prod fun v _ => differentiable_eulerFactor)
  suffices A : ∀ s : ℂ, 1 - x < s.re → IsLGammaQuotientAt η S T s ((L s * ∏ v ∈ T, g v s) * ∏ v ∈ S \ T, eu η v s) by
    rw [IsEntireLGammaQuotient.eq ⟨D, _, A⟩]; exact ⟨rfl, D, A⟩
  intro s hs
  have ne (v) : eu η v s ≠ 0 := h.eulerFactor_ne_zero (by linarith)
  refine ⟨L s * ∏ v ∈ S, eu η v s, ?_, ?_⟩
  · refine (hasProd_subtype_iff_mulIndicator (s := (S : Set (Pl K))ᶜ) (f := fun v => (eu η v s)⁻¹)).2
      (((p s hs).mul (hasProd_subtype_iff_mulIndicator.1 (S.hasProd fun v => eu η v s))).congr_fun fun v => ?_)
    by_cases m : v ∈ S <;> simp [m, ne]
  · have := Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ T) => ne v
    simp only [finprod_mem_coe_finset, e, Finset.prod_div_distrib, ← Finset.prod_sdiff (Finset.coe_subset.1 le)]
    field_simp

theorem Gen.isLGammaQuotientAt_bracket (h : Gen η x) (fin : S.Finite) (le : T ⊆ S) {s : ℂ} (hs : 1 - x < s.re) : IsLGammaQuotientAt η S T s (br η S T s) :=
  ((h.exists_bracket_entire T).choose_spec S fin le).2.2 s hs

theorem Gen.isEntireLGammaQuotient_bracket (h : Gen η x) (fin : S.Finite) (le : T ⊆ S) : IsEntireLGammaQuotient η S T (br η S T) :=
  ⟨((h.exists_bracket_entire T).choose_spec S fin le).2.1, _, fun _ => h.isLGammaQuotientAt_bracket fin le⟩

theorem Gen.bracket_insert_eq_eulerFactor_mul (h : Gen η x) (fin : S.Finite) (le : T ⊆ S) (n : v ∉ S) (s : ℂ) :
    br η (insert v S) T s = eu η v s * br η S T s := by
  obtain ⟨M, e⟩ := h.exists_bracket_entire T
  simp only [(e S fin le).1, (e _ (fin.insert v) (le.trans (Set.subset_insert _ _))).1]
  rw [Set.insert_diff_of_notMem _ fun m => n (le m), finprod_mem_insert _ (fun m => n m.1) fin.diff, mul_left_comm]

theorem ne_abs {a : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (ne : ∀ τ, a τ ≠ a (ComplexEmbedding.conjugate τ)) (z : ℂ) :
    η ≠ Hecke.abs K z := by
  classical
  rintro rfl
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have n : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun e => ne w.embedding (by rw [e])
  have c : w.IsComplex := InfinitePlace.isComplex_iff.2 n
  have key (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) : (u : ℂ) ^ (a (ComplexEmbedding.conjugate w.embedding) - a w.embedding) = 1 := by
    have : (abI (BaseChangeAndInduction.TateHarmonicGaussians.jc ⟨w, c⟩ u) : ℂ) ^ z = _ := congrArg Units.val (h (BaseChangeAndInduction.TateHarmonicGaussians.jc ⟨w, c⟩ u) rfl fun _ => one_pos)
    rw [BaseChangeAndInduction.TateHarmonicGaussians.ideleNorm_complexPlace, hu] at this
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, BaseChangeAndInduction.TateHarmonicGaussians.jc, LocalCoefficients.Gal.iAt_C] at this
    rw [Fintype.prod_eq_mul _ _ n fun τ h => by simp [h.1, h.2]] at this
    simpa [n, ← Complex.inv_eq_conj hu, zpow_sub₀, div_eq_mul_inv] using this.symm
  have m0 := sub_ne_zero.2 (ne w.embedding).symm
  generalize a (ComplexEmbedding.conjugate w.embedding) - a w.embedding = m at *
  have := key (Units.mk0 _ (Complex.exp_ne_zero _)) (Complex.norm_exp_ofReal_mul_I (Real.pi / m))
  rw [Units.val_mk0, ← Complex.exp_int_mul, show m * (((Real.pi / m : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
    push_cast; field_simp] at this
  norm_num at this

end ArtinSoluble.C.Zeta.TateFactors
