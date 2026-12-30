import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.UnipotentCharacter
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.SphericalData
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem metrizableSpace_of_secondCountable_group (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] : TopologicalSpace.MetrizableSpace G :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _
theorem sfin {X : Type} [MeasurableSpace X] {μ : Measure X} (h : IsProbabilityMeasure μ) : SFinite μ := inferInstance
variable (C M) in
def Mop (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n))) (s : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ :=
  ∫ u, fl C M s f ((longWeylElementLift C M)⁻¹ * nH C M u.1 * x) ∂ν
variable (l) in
def IntertwiningIntegrand (s : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) (u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)) : ℂ :=
  (AdelicIwasawaHeight (prH C M (WeylElementLiftInv M C * nH C M u.1 * x)) : ℂ) ^ s * Wh C M l f (WeylElementLiftInv M C * nH C M u.1 * x)
theorem Mop_m (hc : StCov ψ M C l ε) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n))) [ν.IsHaarMeasure] {ρ}
    (hρ : l.Cusp ρ) {f} (hf : Sec C M ρ false f) (s x) (a : LeviUnipotentRadical F S0 n) : Mop M C ν s f (mH C M a.1 * x) =
      ε (SignElementLift M C) * ∫ u, fl C M s f (mH C M (αA a.1) * (WeylElementLiftInv M C * nH C M u.1 * x)) ∂ν := by
  rw [Mop, ← integral_leviConjugation ν a.2, ← integral_const_mul]; congr 1; ext u
  have h1 := (coverRelation_leviLift_unipotentLift (C := C) (M := M) a.1 u.2).ev (flatSection_genuine hf.1 s) (longWeylElementLift C M)⁻¹ x
  have h2 := (R_conj (WeylElementLiftInv M C) αA αA_mul αA_N Y_conj a.1 a.2).ev (flatSection_genuine hf.1 s) 1 (nH C M u.1 * x)
  have h3 := hc.2.2.2.2.2.2.2.2 ρ false f s (SignElementLift M C) (WeylElementLiftInv M C * mH C M a.1 * (nH C M u.1 * x)) hρ hf
    ⟨dSign n F, 0, by simp [SignElementLift, metaplecticProjection_lift]⟩
  simp only [one_mul, mul_assoc] at h1 h2 h3 ⊢
  rw [← h2, ← h3, leviConjugation_val]
  simp only [mul_assoc]
  rw [← h1, WeylElementLiftInv]; simp only [mul_assoc, mul_inv_cancel_left]
theorem whM (hn : 1 ≤ n) (I : InputsEis ψ m σ0 ℒ M C l ε) (hc : StCov ψ M C l ε)
    (hθ : StTheta ψ M C) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) {ρ} (hρ : l.Cusp ρ) {f}
    (hf : Sec C M ρ false f) {s : ℂ} (hs : (n : ℝ) + 1 < s.re) (x) : Integrable (IntertwiningIntegrand l s f x) ν ∧
      Wh C M l (Mop M C ν s f) x = ε (SignElementLift M C) * ∫ u, IntertwiningIntegrand l s f x u ∂ν := by
  have := hq.1
  have := l.q.prob
  have := sfin this
  have : NeZero n := ⟨by omega⟩
  let K : LeviUnipotentRadical F S0 n → adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → ℂ := fun a u =>
    (γH C M a.1)⁻¹ * fl C M s f (mH C M a.1 * (WeylElementLiftInv M C * nH C M u.1 * x)) * (ψL ψ a.1)⁻¹
  have hK : ∀ u, ∃ φ ∈ ρ, ∀ a, K a u = (AdelicIwasawaHeight (prH C M (WeylElementLiftInv M C * nH C M u.1 * x)) : ℂ) ^ s *
      (ex φ a.1 * (ψL ψ a.1)⁻¹) := fun u => by
    obtain ⟨φ, h1, h2⟩ := hf.2.2.2 (WeylElementLiftInv M C * nH C M u.1 * x)
    refine ⟨φ, h1, fun a => ?_⟩
    simp only [K, fl, h2, abDet_N a.2, Real.one_rpow]
    rw [metaplecticProjection_mul, metaplecticProjection_leviLift, adelicIwasawaHeight_leviUnipotent_mul a.2]
    have := γH_ne (C := C) (M := M) a.1
    simp only [Bool.false_eq_true, if_false, Complex.ofReal_one]; field_simp
  have e3 : ∀ u, ∫ a in l.E, K a u ∂l.ν = IntertwiningIntegrand l s f x u := fun u => by
    simp only [K, IntertwiningIntegrand, Wh, WL, fl, mul_one]
    rw [← integral_const_mul]; congr 1; ext a
    rw [metaplecticProjection_mul, metaplecticProjection_leviLift, adelicIwasawaHeight_leviUnipotent_mul a.2]; ring
  have hi : Integrable (Function.uncurry K) ((l.ν.restrict l.E).prod ν) := by
    obtain ⟨B, hB⟩ := sec_bd hn I hρ hf
    have h1 := (integrable_height_siegelUnipotent hn I.god hq γ0_triv (σ := s.re + ((n : ℝ) + 1) / 2) (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith) (prH C M x)).const_mul B
    have : TopologicalSpace.MetrizableSpace (LeviUnipotentRadical F S0 n) := metrizableSpace_of_secondCountable_group _
    refine (h1.comp_snd _).mono' (measurable_uncurry_of_continuous_of_measurable (fun u => ?_)
      fun a => ?_).aestronglyMeasurable (.of_forall fun p => ?_)
    · obtain ⟨φ, h1, h2⟩ := hK u
      simp only [h2]
      exact continuous_const.mul (((ex_cont hn hρ h1).comp continuous_subtype_val).mul ψL_inv_cont)
    · refine Continuous.measurable ((continuous_const.mul (Continuous.mul ?_ ?_)).mul continuous_const)
      · refine ((continuous_adelicIwasawaHeight_cpow s).comp (f := fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) =>
          mA a.1 * (prH C M (WeylElementLiftInv M C) * u.1 * prH C M x)) (by fun_prop)).congr fun u => ?_
        simp [metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift u.2]
      · simpa only [mul_assoc] using cont_n hθ hf.1 (mH C M a.1 * WeylElementLiftInv M C) x
    · simp only [Function.uncurry, K, norm_mul, norm_inv, γH_norm, E2.ψL_norm, norm_flatSection, inv_one, one_mul, mul_one]
      refine (mul_le_mul_of_nonneg_left (hB _) (Real.rpow_nonneg (adelicHeight_pos _).le _)).trans (le_of_eq ?_)
      rw [metaplecticProjection_mul, metaplecticProjection_leviLift, adelicIwasawaHeight_leviUnipotent_mul p.1.2, metaplecticProjection_mul, metaplecticProjection_mul, prH_YH_eq_gamma0, metaplecticProjection_unipotentLift p.2.2, Real.rpow_add (adelicHeight_pos _)]; ring
  refine ⟨by simpa only [Function.uncurry, e3] using hi.integral_prod_right, ?_⟩
  simp only [← e3]
  rw [← integral_integral_swap hi, ← int_α (J := fun a => ∫ u, K a u ∂ν) fun γ hγ a => ?_, ← integral_const_mul]
  · simp only [Wh, WL, mul_one]
    congr 1; ext a
    rw [Mop_m hc ν hρ hf]
    simp only [K, show (αN a).1 = αA a.1 from rfl, ψL_α _ a.2, γH_N a.2, γH_N (αA_N _ a.2)]
    rw [integral_mul_const, integral_const_mul]; ring
  · congr 1; ext u
    obtain ⟨φ, h1, h2⟩ := hK u
    obtain ⟨δ, hδ⟩ := mem_ΓL.1 hγ
    rw [h2, h2, Subgroup.coe_mul, ψL_rat hγ, ← hδ, ex_rat hn hρ h1]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem fp_split {V : Type} {g : V → ℂ} (h : ∀ᶠ v in cofinite, g v = 1) (S : Finset V) :
    open Classical in ∏ᶠ v, g v = (∏ v ∈ S, g v) * ∏ᶠ v, if v ∈ S then 1 else g v := by
  classical
  have e : g = fun v => (if v ∈ S then g v else 1) * if v ∈ S then 1 else g v := by
    ext v; split_ifs <;> simp
  conv_lhs => rw [e]
  rw [finprod_mul_distrib (S.finite_toSet.subset fun v hv => by by_contra h'; exact hv (if_neg h'))
    ((eventually_cofinite.1 h).subset fun v hv h' => hv (by simp [h'])),
    finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by by_contra h'; exact hv (if_neg h')]
  congr 1
  exact Finset.prod_congr rfl fun v hv => if_pos hv
theorem pure_split {𝒰 du f FR fv} (hp : IsPureSection ψ M C l f FR fv) (hf : LocSec ψ M 𝒰 du fv) (s : ℂ) (x : AdelicMetaplecticGroup C M) :
    (∀ᶠ v in cofinite, localFlatTwist (M v) s (fv v) (x.2.1.2 v) 1 = 1) ∧ (AdelicIwasawaHeight (prH C M x) : ℂ) ^ s * Wh C M l f x =
      (AdelicIwasawaHeight (C.pr x.1, 1) : ℂ) ^ s * FR x.1 * ∏ᶠ v, localFlatTwist (M v) s (fv v) (x.2.1.2 v) 1 := by
  have h : ∀ᶠ v in cofinite, LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) = 1 ∧ fv v (x.2.1.2 v) 1 = 1 := by
    filter_upwards [eventually_localHeight_eq_one (prH C M x).2, hf.2, ae_s x] with v h1 h2 ⟨k, h3⟩
    exact ⟨h1, by rw [h3, ← one_mul ((M v).s k), h2.2.2, h2.2.1.1]⟩
  refine ⟨h.mono fun v h => by simp [localFlatTwist, proj_finite_component_eq, h.1, h.2], ?_⟩
  set T := (eventually_cofinite.1 h).toFinset
  have hT : ∀ v ∉ T, LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) = 1 ∧ fv v (x.2.1.2 v) 1 = 1 := fun v hv => by
    by_contra h'; exact hv ((Set.Finite.mem_toFinset _).2 h')
  rw [hp x, adelicHeight_eq_semilocal_mul_finprod, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (adelicHeight_pos _).le
    (finprod_nonneg fun _ => (localHeight_pos₂ _).le), finprod_eq_prod_of_mulSupport_subset (s := T),
    finprod_eq_prod_of_mulSupport_subset (s := T), finprod_eq_prod_of_mulSupport_subset (s := T),
    cpow_prod _ fun _ => (localHeight_pos₂ _).le]
  · simp only [localFlatTwist, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, proj_finite_component_eq]
    rw [mul_mul_mul_comm]; rfl
  all_goals intro v hv; by_contra h'; simp [localFlatTwist, proj_finite_component_eq, hT v h'] at hv
theorem loc_Y {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ) {Y : N.G}
    (h : N.pr Y = (mS (dSign n _))⁻¹ * (mS (Jn n _) * wSp n _)⁻¹) : ∃ c : ℂ, ∀ P g s z, IsSec N P 0 g →
      localFlatTwist N s g (Y * z) 1 = c * localFlatTwist N s g ((w0 N)⁻¹ * z) (dSign n _) := by
  have hd : ‖(dSign n (Fv F v)).val.det‖ = 1 := norm_det_integralGLSubgroup dSign_mem_integralGLSubgroup
  have e : N.pr Y = N.pr (N.mt (dSign n _) * N.nt 0 * (w0 N)⁻¹) := by
    simp [h, N.proj_auxMap_eq, N.proj_unipotentLift, metaplectic_pr_w0_eq, ← siegelLevi_inv, dSign_inv]
  have k : ∀ P g s z, IsSec N P 0 g → localFlatTwist N s g (N.mt (dSign n _) * N.nt 0 * (w0 N)⁻¹ * z) 1 =
      N.γψ (dSign n (Fv F v)).val.det * localFlatTwist N s g ((w0 N)⁻¹ * z) (dSign n _) := fun P g s z hg => by
    rw [mul_assoc, (isSection_top_localFlatSection hg s).2.2.1]; simp [hd, rt]
  rcases N.eq_or_eq_central_mul_of_proj_eq e with e | e
  · exact ⟨_, e ▸ k⟩
  · refine ⟨-N.γψ (dSign n (Fv F v)).val.det, fun P g s z hg => ?_⟩
    rw [e, mul_assoc N.zz, (isSection_top_localFlatSection hg s).2.1, Pi.neg_apply, k P g s z hg, neg_mul]
theorem neg_inv {T : Type} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [τ.IsAddHaarMeasure] :
    τ.IsNegInvariant := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (0 : T)
  have := Measure.regular_of_isAddLeftInvariant (μ := τ) hK ⟨0, mem_interior_iff_mem_nhds.2 hK1⟩ hK.measure_lt_top.ne
  infer_instance
abbrev AdelicSiegelRadical₂ (S0 : Finset (Pl F)) (n : ℕ) := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)
def πU (v : Pf F S0) (u : AdelicSiegelRadical₂ S0 n) : Sym n (Fv F v.1) := ⟨(spMap (finiteAdeleEval v) u.1.2).val.toBlocks₁₂, by
  obtain ⟨b, h⟩ := (exists_siegelUnipotent_components_of_mem_radical u.2).2.2
  rw [h, spMap_siegelUnipotent, siegelUnipotent_val, toBlocks_fromBlocks₁₂]; exact (symMap _ b).2⟩
theorem πU_spec (v : Pf F S0) (u : AdelicSiegelRadical₂ S0 n) : spMap (finiteAdeleEval v) u.1.2 = nS (πU v u) := by
  obtain ⟨b, h⟩ := (exists_siegelUnipotent_components_of_mem_radical u.2).2.2
  have : πU v u = symMap (finiteAdeleEval v) b := Subtype.ext (by simp only [πU, h, spMap_siegelUnipotent, siegelUnipotent_val, toBlocks_fromBlocks₁₂])
  rw [this, h, spMap_siegelUnipotent]
theorem πU_cont (v : Pf F S0) : Continuous (πU (n := n) v) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  exact (continuous_symplectic_entry _ _).comp ((spMap_cont (continuous_finiteAdeleEval v)).comp (continuous_snd.comp continuous_subtype_val))
theorem nH_finite_component (u : AdelicSiegelRadical₂ S0 n) (v) : (nH C M u.1).2.1.2 v = (M v).nt (πU v u) := (nH_component_eq_nt u.2).2.2 v _ (πU_spec v u)
theorem exists_unipotent_embedding_finite_places (S : Finset (Pf F S0)) : ∃ i : (∀ v : S, Sym n (Fv F v.1.1)) → AdelicSiegelRadical₂ S0 n, Continuous i ∧
    ∀ t, (i t).1.1 = 1 ∧ (∀ v : S, πU v.1 (i t) = t v) ∧ ∀ v ∉ S, πU v (i t) = 0 := by
  classical
  choose g hg using fun t : ∀ v : S, Sym n (Fv F v.1.1) => exists_finiteAdelicSp_map_eq (S0 := S0)
    (fun v => if h : v ∈ S then nS (t ⟨v, h⟩) else 1) (S.eventually_cofinite_notMem.mono fun v h => by
      rw [dif_neg h]; exact one_mem _)
  have hm : ∀ t, ((1, g t) : GA F S0 n) ∈ AdelicSiegelRadical₂ S0 n := fun t => mem_adelicRadicalSp_iff.2 ⟨fun _ => Rad.one _, fun _ => Rad.one _,
    radical_iff_forall_finiteAdeleEval.2 fun v => mem_unipotentRadicalSp.1 (show spMap (finiteAdeleEval v) (g t) ∈ _ by
      rw [hg]; split_ifs; exacts [mem_siegelRadical_iff.2 ⟨_, rfl⟩, one_mem _])⟩
  refine ⟨fun t => ⟨_, hm t⟩, (continuous_const.prodMk (continuous_finiteAdelicSp_of_components S (fun t v h => ?_) fun v => ?_)).subtype_mk _,
    fun t => ⟨rfl, fun v => siegelUnipotent_injective ?_, fun v h => siegelUnipotent_injective ?_⟩⟩
  · rw [hg, dif_neg h]; exact one_mem _
  · simp only [hg]; split_ifs; exacts [continuous_siegelUnipotent.comp (continuous_apply _), continuous_const]
  · rw [← πU_spec, hg, dif_pos v.2]
  · rw [← πU_spec, hg, dif_neg h]; simp
theorem πU_mul (v : Pf F S0) (u u' : AdelicSiegelRadical₂ S0 n) : πU v (u * u') = πU v u + πU v u' :=
  siegelUnipotent_injective (by rw [siegelUnipotent_add₂, ← πU_spec, ← πU_spec, ← πU_spec, ← spMap_mul]; rfl)
theorem nH_semilocal_congr {u u' : AdelicSiegelRadical₂ S0 n} (h : u.1.1 = u'.1.1) : (nH C M u.1).1 = (nH C M u'.1).1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun v => ?_)
  · obtain ⟨b, e⟩ := (exists_siegelUnipotent_components_of_mem_radical u.2).1 w
    rw [(nH_component_eq_nt u.2).1 w b e, (nH_component_eq_nt u'.2).1 w b (h ▸ e)]
  · obtain ⟨b, e⟩ := (exists_siegelUnipotent_components_of_mem_radical u.2).2.1 v
    rw [(nH_component_eq_nt u.2).2.1 v b e, (nH_component_eq_nt u'.2).2.1 v b (h ▸ e)]
theorem whittaker_intertwining_factorization (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (hc : StCov ψ M C l ε)
    (hθ : StTheta ψ M C) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) {ρ} (𝒰 : PMs S0 n) (hρ : l.Cusp ρ)
    (S : Finset (Pf F S0)) (FR : C.G → ℂ) (fA : LocalSectionTuple ψ M) : ∃ B : ℂ → C.G → ℂ, ∀ f fv, Sec C M ρ false f →
      IsPureSection ψ M C l f FR fv → LocSec ψ M 𝒰 false fv → (∀ v ∉ S, fv v = fA v) → ∃ X : ℝ, ∀ s : ℂ, X < s.re →
      ∀ x : AdelicMetaplecticGroup C M, (∀ v ∉ S, x.2.1.2 v = 1) → Wh C M l (Mop M C ν s f) x = B s x.1 *
        ∏ v ∈ S, ∫ b, localFlatTwist (M v) s (fv v) ((w0 (M v))⁻¹ * (M v).nt b * x.2.1.2 v) (dSign n _) ∂volU n v.1 := by
  classical
  have := hq.1
  choose c hc' using fun v => loc_Y (M v) (Y := (WeylElementLiftInv M C).2.1.2 v) (by
    rw [proj_finite_component_eq, prH_YH_eq_gamma0]; simp [ιG, γ0, spMap_mul, spMap_inv, spMap_siegelLevi, spMap_wSp,
      map_dSign, map_antidiagonalMatrix])
  obtain ⟨i, hi, hi'⟩ := exists_unipotent_embedding_finite_places (n := n) S
  let b : ℂ → C.G → AdelicSiegelRadical₂ S0 n → ℂ := fun s y u => (AdelicIwasawaHeight (C.pr ((WeylElementLiftInv M C).1 * (nH C M u.1).1 * y), 1) : ℂ) ^ s *
    FR ((WeylElementLiftInv M C).1 * (nH C M u.1).1 * y) *
    ∏ᶠ v, if v ∈ S then 1 else localFlatTwist (M v) s (fA v) ((WeylElementLiftInv M C).2.1.2 v * (M v).nt (πU v u)) 1
  let A : Set (∀ v : S, Sym n (Fv F v.1.1)) := Set.univ.pi fun v => {b | IsIntegralMatrix₃ v.1.1 b.1}
  have hA : MeasurableSet A := .univ_pi fun v => symInt_open.measurableSet
  have hA1 : Measure.pi (fun v : S => volU n v.1.1) A = 1 := by simp [A, Measure.pi_pi, symmetricVolume_integral_eq_one]
  refine ⟨fun s y => ε (SignElementLift M C) * (∏ v ∈ S, c v) * ∫ u, A.indicator 1 (fun v : S => πU v.1 u) * b s y u ∂ν,
    fun f fv hf hp hl hA' => ⟨n + 1, fun s hs x hx => ?_⟩⟩
  obtain ⟨h1, h2⟩ := whM hn I hc hθ hq hρ hf hs x
  let a : (∀ v : S, Sym n (Fv F v.1.1)) → ℂ := fun t => ∏ v : S,
    c v * localFlatTwist (M v) s (fv v) ((w0 (M v))⁻¹ * (M v).nt (t v) * x.2.1.2 v) (dSign n _)
  have e : IntertwiningIntegrand l s f x = fun u => a (fun v : S => πU v.1 u) * b s x.1 u := by
    ext u
    obtain ⟨k1, k2⟩ := pure_split hp hl s (WeylElementLiftInv M C * nH C M u.1 * x)
    rw [IntertwiningIntegrand, k2, fp_split k1 S, ← Finset.prod_coe_sort S]
    simp only [a, b, Prod.snd_mul, Prod.fst_mul, Subgroup.coe_mul, Pi.mul_apply, nH_finite_component, mul_assoc ((WeylElementLiftInv M C).2.1.2 _),
      mul_assoc (w0 _)⁻¹, ← hc' _ _ _ _ _ (hl.1 _)]
    rw [finprod_congr (g := fun v => if v ∈ S then 1 else
      localFlatTwist (M v) s (fA v) ((WeylElementLiftInv M C).2.1.2 v * (M v).nt (πU v u)) 1) fun v => by
        split_ifs with h; exacts [rfl, by rw [hx v h, hA' v h, mul_one]]]
    ring
  rw [e] at h1
  have hτ : (Measure.pi fun v : S => volU n v.1.1).IsNegInvariant := by
    have := fun v : S => neg_inv (volU n v.1.1)
    infer_instance
  rw [h2, e, shear ν (Measure.pi fun v : S => volU n v.1.1) hi.measurable
    (continuous_pi fun v : S => πU_cont v.1).measurable (fun t u => funext fun v => by
      rw [πU_mul, (hi' t).2.1]; rfl) (measurable_one.indicator hA)
    ((integrable_indicator_iff hA).2 (integrableOn_const (by simp [hA1])))
    (by rw [integral_indicator hA]; simp [Measure.real, hA1]) (fun t u => ?_) h1]
  · simp only [a]
    rw [integral_fintype_prod_eq_prod (fun (v : S) b => c v * localFlatTwist (M v) s (fv v)
      ((w0 (M v))⁻¹ * (M v).nt b * x.2.1.2 v) (dSign n _))]
    simp only [integral_const_mul, Finset.prod_mul_distrib]
    rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort S]; ring
  · simp only [b]
    rw [nH_semilocal_congr (u' := u) (by simp [(hi' t).1])]
    congr 1
    refine finprod_congr fun v => ?_
    split_ifs with h; exacts [rfl, by rw [πU_mul, (hi' t).2.2 v h, zero_add]]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
theorem eisPack (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (hc : StCov ψ M C l ε)
    (hθ : StTheta ψ M C) (hg : StGSec ψ M C l) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) {Rp}
    (hR : IsRepsP Rp) {ρ 𝒰} (hρ : l.Cusp ρ) (h𝒰 : IsCompL ψ l ρ 𝒰) {f} (hf : Sec C M ρ false f) {σ 𝒲}
    (hσ : InT ψ m σ0 σ) (h𝒲 : IsComp ψ m σ 𝒲) {φ} (hφ : φ ∈ σ) (hk : IsSmoothKFiniteSp φ) (ΦR) {Φ} (hΦ : IsPureSchwartzTensor Φ) :
    ∃ (D II : ℂ → ℂ) (k : ℕ) (μ : Fin k → ℂ → ℂ) (g : Fin k → AdelicMetaplecticGroup C M → ℂ) (X : ℝ),
      Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ II ∧ (∀ j, Differentiable ℂ (μ j) ∧ Sec C M ρ true (g j) ∧
        ∃ FR fv, SectionOccursIn ψ M C l ρ true FR ∧ LocSec ψ M 𝒰 true fv ∧ IsPureSection ψ M C l (g j) FR fv) ∧
      (∀ s : ℂ, X < s.re → II s = D s * pairII ψ m M C φ ΦR Φ (eis C M ε Rp (fl C M s f)) ∧
        ∀ x, D s * (ε (longWeylElementLift C M) * Wh C M l (Mop M C ν s f) x) =
          ∑ j, μ j s * ((AdelicIwasawaHeight (prH C M x) : ℂ) ^ (-s) * Wh C M l (g j) x)) ∧
      ∀ s : ℂ, s.re < -X → II s = ∑ j, μ j s * pairII ψ m M C φ ΦR Φ (eis C M ε Rp (fl C M (-s) (g j))) := by
  classical
  obtain ⟨D, Et, k, μ, f', X, hD, hD0, hμ, hE, hG, hb, hp, hm⟩ := (I.eis ρ hρ Rp hR ν E hq).2 f hf
  choose kk g hsum hg' using fun j => (hg ρ 𝒰 true hρ h𝒰).2 (f' j) (hμ j).2
  have hφc : Continuous φ := (hσ.1.1.1 hφ).1
  have hd := (I.whR σ 𝒲 hσ h𝒲).2.2 φ hφ hk
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using P.1.meas.2.2.1⟩
  let e := (Fintype.equivFin (Σ j, Fin (kk j))).symm
  have re : ∀ T : (Σ j, Fin (kk j)) → ℂ, ∑ j, T (e j) = ∑ j, ∑ i, T ⟨j, i⟩ := fun T => by
    rw [e.sum_comp T, Fintype.sum_sigma]
  have inv : ∀ s γ x, prH C M γ ∈ ΓG S0 n → Et s (γ * x) = ε γ * Et s x := fun s γ x hγ =>
    congrFun (LF.eq_of_half (hE (γ * x)) ((hE x).const_mul (ε γ)) 1 X one_ne_zero fun s hs => by
      rw [one_mul] at hs
      rw [(hp s hs _).1, (hp s hs _).1, eis_inv I.eps hc hR hρ hf s hγ]; ring) s
  have flsum : ∀ j s x, fl C M s (f' j) x = ∑ i, fl C M s (g j i) x := fun j s x => by
    rw [hsum j]; simp [fl, Finset.mul_sum]
  refine ⟨D, fun s => pairII ψ m M C φ ΦR Φ (Et s), _, fun j => μ (e j).1, fun j => g (e j).1 (e j).2,
    max X (n + 1), hD, hD0, holo_int (fun x => (hE _).const_mul _) (fun s => ?_) fun s₀ => ?_,
    fun j => ⟨(hμ _).1, hg' _ _⟩, fun s hs => ⟨?_, fun x => ?_⟩, fun s hs => ?_⟩
  · simp only [mul_assoc]
    exact (hφc.mul (desc_cont (hθ ΦR Φ hΦ).2.2 (hG s))).aestronglyMeasurable
  · obtain ⟨B, r, h⟩ := hb s₀
    obtain ⟨c, hc'⟩ := pair_bd hn I.eps hθ hd ΦR hΦ B r
    exact ⟨c, h.mono fun s h => hc' _ (inv s) h⟩
  · simp only [pairII, (hp s (lt_of_le_of_lt (le_max_left _ _) hs) _).1]
    rw [← integral_const_mul]; congr 1; ext x; ring
  · have h := fun x => (hp s (lt_of_le_of_lt (le_max_left _ _) hs) x).2.2
    simp only [← sectionWhittakerValue_flatSection]
    simp only [Wh, WL, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (l.q.integrableOn (continuous_whittaker_integrand₃ hn hρ (hg' _ _).1 (-s) x)).const_mul _]
    congr 1; ext a
    rw [re fun p => μ p.1 s * ((γH C M (a.1 * 1))⁻¹ * fl C M (-s) (g p.1 p.2) (mH C M (a.1 * 1) * x) * (ψL ψ a.1)⁻¹)]
    have := h (mH C M (a.1 * 1) * x)
    simp only [flsum, Finset.mul_sum] at this
    rw [show ∀ A B C D E : ℂ, A * (B * (C * D * E)) = C * E * (A * (B * D)) from fun _ _ _ _ _ => by ring,
      Mop, this]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have h1 : s.re < -X := lt_of_lt_of_le hs (neg_le_neg (le_max_left _ _))
    have h2 : (n : ℝ) + 1 < (-s).re := by
      have := le_max_right X (n + 1); rw [Complex.neg_re]; linarith
    simp only [pairII, hm s h1, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ =>
      (eis_int hn P I hc hθ hR hρ (hg' _ _).1 h2 hφc hd ΦR hΦ).const_mul _]
    congr 1; ext x
    rw [re fun p => μ p.1 s * (φ x * theta C M ΦR Φ (liftH C M x) *
      eis C M ε Rp (fl C M (-s) (g p.1 p.2)) (liftH C M x)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : eis C M ε Rp (fl C M (-s) (f' j)) (liftH C M x) =
        ∑ i, eis C M ε Rp (fl C M (-s) (g j i)) (liftH C M x) := by
      simp only [eis]
      rw [← Summable.tsum_finsetSum fun i _ => ((eis_bd hn I hR hρ (hg' j i).1 h2).choose_spec.choose_spec _).1]
      simp only [eisT, flsum, Finset.mul_sum]
    rw [this, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem whittaker_intertwining_invariant (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (hc : StCov ψ M C l ε)
    (hθ : StTheta ψ M C) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) {ρ} (hρ : l.Cusp ρ) {f}
    (hf : Sec C M ρ false f) : ∃ X : ℝ, ∀ s : ℂ, X < s.re → ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n →
      (∀ x, Wh C M l f (x * k) = Wh C M l f x) → ∀ x, Wh C M l (Mop M C ν s f) (x * k) = Wh C M l (Mop M C ν s f) x := by
  refine ⟨n + 1, fun s hs k hk h x => ?_⟩
  rw [(whM hn I hc hθ hq hρ hf hs _).2, (whM hn I hc hθ hq hρ hf hs _).2]
  congr 2; ext u
  rw [IntertwiningIntegrand, IntertwiningIntegrand, ← mul_assoc, h, metaplecticProjection_mul _ k, adelicHeight_mul_of_mem_KA _ hk]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem sum_semilocalZetaIntegral_eq_zero {ι : Type} [Fintype ι] {WR : SAdicSymplecticGroup F S0 n → ℂ} (h1 : Continuous WR) (h2 : ∃ B, ∀ g, ‖WR g‖ ≤ B)
    (ΦR : C.S) (FR : ι → C.G → ℂ) (s : ℂ) (h : ∀ i, Integrable (semilocalThetaSectionProduct ψ C ΦR (FR i) s) (haarAny _)) (c : ι → ℂ)
    (e : ∀ y, ∑ i, c i * FR i y = 0) : ∑ i, c i * SemilocalZetaIntegral ψ C WR ΦR (FR i) s = 0 := by
  obtain ⟨B, hB⟩ := h2
  simp only [SemilocalZetaIntegral, ← integral_const_mul]
  rw [← integral_finset_sum _ fun i _ =>
    ((h i).bdd_mul h1.aestronglyMeasurable (.of_forall hB)).const_mul _]
  refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
  have := congrArg (WR g * ((βR S0 n g : ℝ) * ωR C ΦR (C.lift g) (eA n F) * (AdelicIwasawaHeight (g, 1) : ℂ) ^ s) * ·) (e (C.lift g))
  simp only [Finset.mul_sum, mul_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  simp only [semilocalThetaSectionProduct]; ring
theorem adelicHeight_pow_mul_Wh_eq_prod {g FR fv} (h : IsPureSection ψ M C l g FR fv) {T : Finset (Pf F S0)} (hT : ∀ v ∉ T, fv v 1 1 = 1)
    {x : AdelicMetaplecticGroup C M} (hx : ∀ v ∉ T, x.2.1.2 v = 1) (s : ℂ) : (AdelicIwasawaHeight (prH C M x) : ℂ) ^ s * Wh C M l g x =
      (AdelicIwasawaHeight (C.pr x.1, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ s * (FR x.1 * ∏ v ∈ T, localFlatTwist (M v) s (fv v) (x.2.1.2 v) 1) := by
  rw [h, AdelicThetaCover.adelicHeight_eq_semilocal_mul_finprod, finprod_eq_prod_of_mulSupport_subset (s := T), finprod_eq_prod_of_mulSupport_subset (s := T)]
  · rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (AdelicThetaCover.adelicHeight_pos _).le
      (Finset.prod_nonneg fun v _ => (AdelicThetaCover.localHeight_pos₂ _).le)]
    have : ∀ U : Finset (Pf F S0), ((∏ v ∈ U, LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) : ℝ) : ℂ) ^ s =
        ∏ v ∈ U, (LocalIwasawaHeight ((M v).pr (x.2.1.2 v)) : ℂ) ^ s := fun U => by
      classical
      induction U using Finset.induction_on with
      | empty => simp
      | insert w U hw ih =>
        rw [Finset.prod_insert hw, Finset.prod_insert hw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
          (AdelicThetaCover.localHeight_pos₂ _).le (Finset.prod_nonneg fun v _ => (AdelicThetaCover.localHeight_pos₂ _).le), ih, AdelicThetaCover.proj_finite_component_eq]
    rw [this]
    simp only [localFlatTwist, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    show (AdelicIwasawaHeight (C.pr x.1, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ s * _ * _ = _
    ring
  · intro v hv
    by_contra h'
    exact hv (by simp only [hx v h', hT v h'])
  · intro v hv
    by_contra h'
    exact hv (by simp only [← AdelicThetaCover.proj_finite_component_eq, hx v h', map_one, AdelicThetaCover.localHeight_eq_one_of_mem_Kv (one_mem _)])
theorem differentiable_localFlatSection {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ) (f x a) :
    Differentiable ℂ fun s => localFlatTwist N (-s) f x a :=
  (differentiable_neg.const_cpow (.inl (by exact_mod_cast (AdelicThetaCover.localHeight_pos₂ _).ne'))).mul_const _
theorem exists_sk {v : Pf F S0} (ho : OddUnram v.1 (ψ.loc v)) (k : (M v).K') : ∃ κ : AdelicMetaplecticGroup C M, prH C M κ ∈ AdelicMaximalCompactSp S0 n ∧
    κ.1 = 1 ∧ κ.2.1.2 v = (M v).s k ∧ ∀ v' ≠ v, κ.2.1.2 v' = 1 := by
  classical
  obtain ⟨g, h1, h2⟩ := exists_Gh (C := C) 1 (Function.update 1 v ((M v).s k))
    ((Set.finite_singleton v).eventually_cofinite_notMem.mono fun v' h => by
      rw [Function.update_of_ne h]; rfl)
  have h3 : ∀ v' ≠ v, g.2.1.2 v' = 1 := fun v' h => by rw [h2, Function.update_of_ne h]; rfl
  have h4 : g.2.1.2 v = (M v).s k := by rw [h2, Function.update_self]
  refine ⟨g, ⟨fun w => ?_, fun w => ?_, Subgroup.subset_closure fun v' => mem_integralSp_iff.1 ?_⟩, h1, h4, h3⟩
  · rw [← AdelicThetaCover.proj_real_component_eq, h1]; simp
  · rw [← AdelicThetaCover.pr_fin_eq_prH_component, h1]; simp
  · rw [← AdelicThetaCover.proj_finite_component_eq]
    by_cases e : v' = v
    · subst e; rw [h4, Mp.projSection]; exact ((M v').good ho).1 ▸ k.2
    · rw [h3 _ e, map_one]; exact one_mem _
theorem red_loc {ι : Type} [Fintype ι] [DecidableEq (Pf F S0)] {𝒰 : PMs S0 n} (c : ι → ℂ) (A : ι → LocalSectionTuple ψ M)
    (hA : ∀ i v, IsSec (M v) (dualP (𝒰 v)) 0 (A i v)) {T : Finset (Pf F S0)} {v} (hv : v ∈ T)
    (ho : OddUnram v.1 (ψ.loc v)) {𝔣 z χ fA fB} (H : SphericalSectionData (M v) 𝔣 z (𝒰 v) χ fA fB) (s : ℂ)
    (h : ∀ (x : ∀ v, (M v).G) k, ∑ i, c i * ∏ v' ∈ T, localFlatTwist (M v') s (A i v') (Function.update x v (x v * (M v).s k) v') 1 =
      ∑ i, c i * ∏ v' ∈ T, localFlatTwist (M v') s (A i v') (x v') 1) (x : ∀ v, (M v).G) :
    ∑ i, c i * ∏ v' ∈ T, localFlatTwist (M v') s (A i v') (x v') 1 =
      (∑ i, c i * ∏ v' ∈ T, localFlatTwist (M v') s (A i v') (Function.update x v 1 v') 1) * localFlatTwist (M v) s fB (x v) 1 := by
  let g := ∑ i, (c i * ∏ v' ∈ T.erase v, localFlatTwist (M v') s (A i v') (x v') 1) • A i v
  have e : ∀ y, ∑ i, c i * ∏ v' ∈ T, localFlatTwist (M v') s (A i v') (Function.update x v y v') 1 =
      (LocalIwasawaHeight ((M v).pr y) : ℂ) ^ s * g y 1 := fun y => by
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ hv, Function.update_self, Finset.prod_congr rfl fun v' hv' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv')]]
    simp only [localFlatTwist, Pi.smul_apply, smul_eq_mul]; ring
  have u := H.uniq g (LF.sec_sum _ (fun i => hA i v) _) fun y k => by
    have := h (Function.update x v y) k
    rw [Function.update_idem, Function.update_self, e, e, map_mul, Mp.projSection,
      AdelicThetaCover.localHeight_mul_of_mem_Kv _ (((M v).good ho).1 ▸ k.2)] at this
    exact mul_left_cancel₀ (by simp [Complex.cpow_eq_zero_iff, (AdelicThetaCover.localHeight_pos₂ _).ne']) this
  have e1 := e (x v)
  rw [Function.update_eq_self] at e1
  rw [e1, e, map_one, AdelicThetaCover.localHeight_eq_one_of_mem_Kv (one_mem _)]
  conv_lhs => rw [u]
  simp only [localFlatTwist, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, Complex.one_cpow]; ring
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem exists_metaplectic_with_components (y : C.G) (x : ∀ v, (M v).G) (T : Finset (Pf F S0)) :
    ∃ g : AdelicMetaplecticGroup C M, g.1 = y ∧ (∀ v ∈ T, g.2.1.2 v = x v) ∧ ∀ v ∉ T, g.2.1.2 v = 1 := by
  classical
  obtain ⟨g, h1, h2⟩ := exists_Gh (C := C) y (fun v => if v ∈ T then x v else 1)
    (T.eventually_cofinite_notMem.mono fun v h => if_neg h)
  exact ⟨g, h1, fun v h => by rw [h2, if_pos h], fun v h => by rw [h2, if_neg h]⟩
section
variable {k : ℕ} {μ : Fin k → ℂ → ℂ} {g : Fin k → AdelicMetaplecticGroup C M → ℂ} {FRj : Fin k → C.G → ℂ} {fj : Fin k → LocalSectionTuple ψ M}
  {T S : Finset (Pf F S0)} {h : ℂ → AdelicMetaplecticGroup C M → ℂ} {X : ℝ} {𝒰 : PMs S0 n}
theorem theta_eq (hp : ∀ j, IsPureSection ψ M C l (g j) (FRj j) (fj j)) (hT : ∀ j, ∀ v ∉ T, fj j v 1 1 = 1) {s : ℂ} {a : ℂ}
    {G : AdelicMetaplecticGroup C M} (e : a = ∑ j, μ j s * ((AdelicIwasawaHeight (prH C M G) : ℂ) ^ (-s) * Wh C M l (g j) G)) {y} {x : ∀ v, (M v).G}
    (h1 : G.1 = y) (h2 : ∀ v ∈ T, G.2.1.2 v = x v) (h3 : ∀ v ∉ T, G.2.1.2 v = 1) :
    ∑ j, (μ j s * FRj j y) * ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (x v) 1 =
      (AdelicIwasawaHeight (C.pr y, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ s * a := by
  have : (AdelicIwasawaHeight (C.pr y, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ s * (AdelicIwasawaHeight (C.pr y, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast (AdelicThetaCover.adelicHeight_pos _).ne')]; simp
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adelicHeight_pow_mul_Wh_eq_prod (hp j) (hT j) h3, h1, show ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (G.2.1.2 v) 1 =
    ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (x v) 1 from Finset.prod_congr rfl fun v hv => by rw [h2 v hv]]
  linear_combination (-(μ j s * FRj j y) * ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (x v) 1) * this
theorem theta_red [DecidableEq (Pf F S0)] (hμ : ∀ j, Differentiable ℂ (μ j))
    (hp : ∀ j, IsPureSection ψ M C l (g j) (FRj j) (fj j)) (hl : ∀ j, LocSec ψ M 𝒰 true (fj j))
    (hT : ∀ j, ∀ v ∉ T, fj j v 1 1 = 1) (hST : S ⊆ T)
    (e : ∀ s : ℂ, X < s.re → ∀ G, h s G = ∑ j, μ j s * ((AdelicIwasawaHeight (prH C M G) : ℂ) ^ (-s) * Wh C M l (g j) G))
    (hinv : ∀ s : ℂ, X < s.re → ∀ v ∉ S, ∀ k (κ : AdelicMetaplecticGroup C M), prH C M κ ∈ AdelicMaximalCompactSp S0 n → κ.1 = 1 → κ.2.1.2 v = (M v).s k →
      (∀ v' ≠ v, κ.2.1.2 v' = 1) → ∀ G, h s (G * κ) = h s G)
    {fB : LocalSectionTuple ψ M} (H : ∀ v ∉ S, OddUnram v.1 (ψ.loc v) ∧ ∃ 𝔣 z χ fA, SphericalSectionData (M v) 𝔣 z (𝒰 v) χ fA (fB v))
    (s : ℂ) (y) (x : ∀ v, (M v).G) :
    ∑ j, (μ j s * FRj j y) * ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (x v) 1 =
      (∑ j, ((μ j s * FRj j y) * ∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fj j v) 1 1) *
        ∏ v ∈ S, localFlatTwist (M v) (-s) (fj j v) (x v) 1) * ∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fB v) (x v) 1 := by
  refine sph_red (fun j v x => localFlatTwist (M v) (-s) (fj j v) x 1) (fun v x => localFlatTwist (M v) (-s) (fB v) x 1)
    (fun _ => 1) _ hST (fun v hv x => ?_) x
  obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
  obtain ⟨ho, 𝔣, z, χ, fA, H⟩ := H v hv2
  refine red_loc _ fj (fun j v => (hl j).1 v) hv1 ho H _ (fun x k => ?_) x
  have dd : ∀ x : ∀ v, (M v).G, Differentiable ℂ fun s =>
      ∑ j, (μ j s * FRj j y) * ∏ v ∈ T, localFlatTwist (M v) (-s) (fj j v) (x v) 1 := fun x =>
    .fun_sum fun j _ => ((hμ j).mul_const _).mul (.fun_finsetProd fun v _ => differentiable_localFlatSection _ _ _ _)
  refine eqR (dd _) (dd _) (X := X) (fun s hs => ?_) s
  obtain ⟨G, g1, g2, g3⟩ := exists_metaplectic_with_components (C := C) y x T
  obtain ⟨κ, k1, k2, k3, k4⟩ := exists_sk (C := C) ho k
  have m2 : ∀ v', (G * κ).2.1.2 v' = G.2.1.2 v' * κ.2.1.2 v' := fun _ => rfl
  rw [theta_eq hp hT (e s hs G) g1 g2 g3, theta_eq hp hT (e s hs (G * κ)) (by rw [Prod.fst_mul, k2, mul_one, g1])
    (fun v' hv' => ?_) fun v' hv' => ?_, hinv s hs v hv2 k κ k1 k2 k3 k4]
  · rw [m2, g2 _ hv']
    by_cases q : v' = v
    · subst q; rw [k3, Function.update_self]
    · rw [k4 _ q, Function.update_of_ne q, mul_one]
  · rw [m2, g3 _ hv', k4 _ (by rintro rfl; exact hv' hv1), mul_one]
theorem pure_inv {f FR fv} (hp : IsPureSection ψ M C l f FR fv) {v k} (hk : ∀ x, fv v (x * (M v).s k) = fv v x)
    {κ : AdelicMetaplecticGroup C M} (k2 : κ.1 = 1) (k3 : κ.2.1.2 v = (M v).s k) (k4 : ∀ v' ≠ v, κ.2.1.2 v' = 1) (G) :
    Wh C M l f (G * κ) = Wh C M l f G := by
  rw [hp, hp, Prod.fst_mul, k2, mul_one]
  congr 1
  refine finprod_congr fun v' => ?_
  show fv v' (G.2.1.2 v' * κ.2.1.2 v') 1 = _
  by_cases q : v' = v
  · subst q; rw [k3, hk]
  · rw [k4 _ q, mul_one]
end
section
variable {v : Pl F} {χ : AddChar (Fv F v) Circle} {N : Mp n v χ} {𝔣 : Fam n v} {Λ : 𝔣.Lam}
def LocalIntertwinedOnLine (N : Mp n v χ) (Λ : 𝔣.Lam) (z : 𝔣.Z) {k : ℕ} (r : Fin k → 𝔣.Z → ℂ) (f' : Fin k → 𝔣.Z → N.G → 𝔣.Fn) (s : ℂ) :
    N.G → GL (Fin n) (Fv F v) → ℂ :=
  ∑ j, r j (fun i => z i + s) • wh N 𝔣 Λ true (fun i => z i + s) (f' j fun i => z i + s)
theorem Gl_diff (hF : StFlat N 𝔣) (hΛ : 𝔣.Jac χ Λ) {f D k r f'} (h : IsIntertwiningExpansion N 𝔣 Λ false f D (m := k) r f') (z x) :
    Differentiable ℂ fun s => LocalIntertwinedOnLine N Λ z r f' s x 1 := by
  simp only [LocalIntertwinedOnLine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wh]
  exact .fun_sum fun j _ => (LocalZetaIntegrals.ldiff (one_lt_residueCard₇ v) (h.2.2.1 j).1 z).mul
    (LocalZetaIntegrals.ldiff (one_lt_residueCard₇ v) ((hF.2.2.2.2.2.2 Λ hΛ).2 _ _ (h.2.2.1 j).2 x _) z)
theorem Gl_int (hΛ : 𝔣.Jac χ Λ) {f D k r f'} (hf : FlatSec N 𝔣 false f) (h : IsIntertwiningExpansion N 𝔣 Λ false f D (m := k) r f')
    (z : 𝔣.Z) : ∃ X : ℝ, ∀ s : ℂ, X < s.re → ∀ x, D (fun i => z i + s) *
      ∫ b, localFlatTwist N s (wh N 𝔣 Λ false z (f z)) ((w0 N)⁻¹ * N.nt b * x) (dSign n _) ∂volU n v = LocalIntertwinedOnLine N Λ z r f' s x 1 := by
  obtain ⟨X, hX⟩ := h.2.2.2
  obtain ⟨Y, hY⟩ := E1.far z X
  refine ⟨Y, fun s hs x => ?_⟩
  simp only [localFlatSection_whittaker_eq hΛ hf z s _ dSign_mem_integralGLSubgroup]
  rw [(hX _ (fun i => by simpa using (hY s).1 (by simpa using hs) i) x _).2]
  simp [LocalIntertwinedOnLine, wh, signedDualTwist]
end
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem apply_fun (L : LocAll ψ M) {ι ι' : Type} [Fintype ι] [Fintype ι'] {WR : SAdicSymplecticGroup F S0 n → ℂ}
    (h1 : Continuous WR) (h2 : ∃ B, ∀ g, ‖WR g‖ ≤ B) (ΦR : C.S) {s : ℂ} {FR : ι → C.G → ℂ} {F0 : ι' → C.G → ℂ}
    (i1 : ∀ i, Integrable (semilocalThetaSectionProduct ψ C ΦR (FR i) s) (haarAny _)) (i2 : ∀ i, Integrable (semilocalThetaSectionProduct ψ C ΦR (F0 i) s) (haarAny _))
    {W : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (hW : ∀ v, FSmooth (W v)) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1)
    {a : ι → LocalSectionTuple ψ M} {G : LocalSectionTuple ψ M} {T : Finset (Pf F S0)}
    (ha : ∀ i v, (∃ s, IsSec (M v) ⊤ s (a i v)) ∧ iwasawaLOneNorm n v.1 (fun x => W v x * wPhi (M v) (Φ v) (a i v) x) < ⊤)
    (hG : ∀ v ∈ T, (∃ s, IsSec (M v) ⊤ s (G v)) ∧ iwasawaLOneNorm n v.1 (fun x => W v x * wPhi (M v) (Φ v) (G v) x) < ⊤)
    {μ : ι → ℂ} {m0 : ι' → ℂ} {α β : ℂ} (e : ∀ y (x : ∀ v, (M v).G),
      α * ∑ j, (μ j * FR j y) * ∏ v ∈ T, a j v (x v) 1 = β * (∑ j, m0 j * F0 j y) * ∏ v ∈ T, G v (x v) 1) :
    α * ∑ j, (μ j * SemilocalZetaIntegral ψ C WR ΦR (FR j) s) * ∏ v ∈ T, Zeta (M v) (W v) (Φ v) (a j v) =
      β * (∑ j, m0 j * SemilocalZetaIntegral ψ C WR ΦR (F0 j) s) * ∏ v ∈ T, Zeta (M v) (W v) (Φ v) (G v) := by
  classical
  let A : Option ι → LocalSectionTuple ψ M := fun i => i.elim G a
  have := tens (X := fun v => (M v).G) (fun i v x => A i v x 1) (fun i v => Zeta (M v) (W v) (Φ v) (A i v)) T
    (fun v hv c hc => zeta_rel (L v).1.1 (hW v) (Φ v) (fun i => A i v)
      (fun i => by cases i; exacts [(hG v hv).1, (ha _ v).1])
      (fun i => by cases i; exacts [(hG v hv).2, (ha _ v).2]) c hc)
    (fun i => i.elim (-(β * ∑ j, m0 j * SemilocalZetaIntegral ψ C WR ΦR (F0 j) s)) fun j => α * (μ j * SemilocalZetaIntegral ψ C WR ΦR (FR j) s))
    fun x => by
      have := sum_semilocalZetaIntegral_eq_zero h1 h2 ΦR (Sum.elim FR F0) s (fun i => by cases i; exacts [i1 _, i2 _])
        (Sum.elim (fun j => α * μ j * ∏ v ∈ T, a j v (x v) 1) fun j => -(β * m0 j * ∏ v ∈ T, G v (x v) 1))
        fun y => by
          have := e y x
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Finset.sum_mul] at this ⊢
          rw [Finset.sum_congr rfl fun j _ => show _ = α * (μ j * FR j y * ∏ v ∈ T, a j v (x v) 1) by ring, this,
            ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun j _ => by ring
      rw [← this, Fintype.sum_option, Fintype.sum_sum_type, add_comm]
      simp only [A, Option.elim, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Finset.sum_mul, neg_mul,
        Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_option] at this
  simp only [A, Option.elim, mul_assoc, ← Finset.mul_sum] at this ⊢
  linear_combination this
theorem euler_split {V : Type} [DecidableEq V] {Z a b : V → ℂ} {S T : Finset V} (hST : S ⊆ T)
    (h : ∀ U : Finset V, S ⊆ U → Multipliable (fun v : {v // v ∉ U} => a v) ∧
      Multipliable fun v : {v // v ∉ U} => b v) (hZ : ∀ v ∉ T, Z v = a v * b v) :
    ∏' v, Z v = (∏ v ∈ T, Z v) * ∏' v : {v // v ∉ T}, a v * b v ∧
    (∏' v : {v // v ∉ S}, a v) * ∏' v : {v // v ∉ S}, b v =
      (∏ v ∈ T \ S, a v * b v) * ∏' v : {v // v ∉ T}, a v * b v := by
  have e : (fun v : {v // v ∉ T} => Z v) = fun v : {v // v ∉ T} => a v * b v := funext fun v => hZ v v.2
  refine ⟨?_, ?_⟩
  · rw [tprod_split Z T (e ▸ (h T hST).1.mul (h T hST).2), e]
  · rw [← (h S le_rfl).1.tprod_mul (h S le_rfl).2]
    exact tprod_split2 (fun v => a v * b v) hST ((h S le_rfl).1.mul (h S le_rfl).2) ((h T hST).1.mul (h T hST).2)
theorem Gl_zeta (P : TransferHypotheses₂ ψ m σ0 ℒ M) (L : LocAll ψ M) {σ 𝒲} (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {v}
    {𝔣 : Fam n v.1} {Λ : 𝔣.Lam} (hΛ : 𝔣.Jac (ψ.loc v) Λ) {W} (hW : W ∈ 𝒲 v) (Φ) {f D k r f'}
    (h : IsIntertwiningExpansion (M v) 𝔣 Λ false f D (m := k) r f') (z : 𝔣.Z) : ∃ X : ℝ, ∀ s : ℂ, s.re < -X →
      IsSec (M v) ⊤ 0 (LocalIntertwinedOnLine (M v) Λ z r f' s) ∧
      iwasawaLOneNorm n v.1 (fun x => W x * wPhi (M v) Φ (LocalIntertwinedOnLine (M v) Λ z r f' s) x) < ⊤ ∧
      Zeta (M v) W Φ (LocalIntertwinedOnLine (M v) Λ z r f' s) =
        ∑ j, r j (fun i => z i + s) * VectorSectionZeta (M v) 𝔣 Λ true W Φ (f' j) fun i => z i + s := by
  obtain ⟨X, hX⟩ := E1.far z 0
  refine ⟨X, fun s hs => ?_⟩
  have m1 : ∀ j, wh (M v) 𝔣 Λ true (fun i => z i + s) (f' j fun i => z i + s) ∈ LocalZetaIntegrals.ZetaConvergentSections (L v).1.1 (h2.1 v) := by
    intro j
    have hf := (h.2.2.1 j).2
    have w := ((((L v).1.2.2 𝔣).1.2.2.2.2.2.2 Λ hΛ).1 _ _ _ (hf.1 fun i => z i + s))
    exact ⟨w.1, w.2, fun W hW Φ => LF.conv P.2.2.1 L hΛ h1 h2 hW Φ hf fun i =>
      ((hX s).2 (by linarith) i).le⟩
  have m2 : LocalIntertwinedOnLine (M v) Λ z r f' s ∈ LocalZetaIntegrals.ZetaConvergentSections (L v).1.1 (h2.1 v) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (m1 j)
  exact ⟨m2.1, m2.2.2 W hW Φ, LocalZetaIntegrals.Zeta_sum _ _ hW Φ _ m1⟩
theorem sec_zero (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (du) : Sec C M ρ du 0 ∧ Wh C M l 0 = 0 := by
  refine ⟨⟨⟨by simp, fun _ => continuous_const, fun _ => ⊤, fun _ => ⊤, fun _ => isOpen_univ, fun _ => isOpen_univ,
    .of_forall fun _ => rfl, fun _ _ _ _ => rfl⟩, ?_, fun _ _ _ => rfl, fun _ => ⟨0, zero_mem _, fun a => ?_⟩⟩, ?_⟩
  · refine .span_of_finite _ ((Set.finite_singleton 0).subset ?_)
    rintro _ ⟨k, -, rfl⟩; rfl
  · simp [ex]
  · funext x; simp [Wh, WL]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
end SymplecticTransfer.GlobalIntertwining
namespace SymplecticTransfer
open AdelicSymplecticBasics GlobalIntertwining
theorem tII : IntertwiningObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I L hc hθ hg hcv hU ρ 𝒰 hρ h𝒰 p S WR ΦR FR hFR
  classical
  by_cases hgood : ∀ v ∉ S, (p.fam v).Good (ψ.loc v) ∧ ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W
  swap
  · exact ⟨1, 1, ⟨0, fun _ _ => one_ne_zero⟩, fun σ 𝒲 _ _ hu =>
      absurd (fun v hv => ⟨(hu v hv).1, (hu v hv).2.1⟩) hgood⟩
  have J := fun v => (P.2.2.1.2.2.2.2.2 v).2 (p.fam v)
  have : ∀ v, ∃ χ fA fB, v ∉ S → SphericalSectionData (M v) (p.fam v) (p.z v) (𝒰 v) χ fA fB := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, 0, 0, fun h => absurd hv h⟩
    · obtain ⟨χ, a, b, h⟩ := exists_sphericalSectionData (L v).1.2.1 (hgood v hv).1 (J v).1 (J v).2.1 (J v).2.2.2.2.1
        ((L v).2.2.1 _).1 P.2.2.1.2.2.1 (p.le v) (h𝒰.1 v).1.1 (hgood v hv).2
      exact ⟨χ, a, b, fun _ => h⟩
  choose χ fA fB H using this
  have hz : ∀ v ∉ S, ∀ i, |(p.z v i).re| ≤ 1 / 2 := fun v hv =>
    ((I.flath ρ hρ).2 𝒰 h𝒰).2 v _ _ (hgood v hv).1.2 (p.le v) (hgood v hv).2
  have sB : ∀ v ∉ S, IsNormalizedSphericalGL (fB v 1) := fun v hv => ((((L v).2.2.1 (p.fam v)).1 (hgood v hv).1.1 P.2.2.1.2.2.1).1
    _ _ (fun i => inv_ne_zero (LF.y_ne (H v hv).nrm _ i)) (H v hv).cB).1
  have syA' := fun (U : Finset (Pf F S0)) (hU : S ⊆ U) (s : ℂ) (hs : 3 < s.re) => eulerProduct_symmetric_ne_zero (T := U)
    (y := fun v => (p.fam v).y (χ v) (p.z v)) (fun v hv i =>
      (y_bd (H v fun h => hv (hU h)).nrm (hz v fun h => hv (hU h)) i).1) hs
  have syB' := fun (U : Finset (Pf F S0)) (hU : S ⊆ U) (s : ℂ) (hs : 3 < s.re) => eulerProduct_symmetric_ne_zero (T := U)
    (y := fun v i => ((p.fam v).y (χ v) (p.z v) i)⁻¹) (fun v hv i =>
      (y_bd (H v fun h => hv (hU h)).nrm (hz v fun h => hv (hU h)) i).2) hs
  obtain ⟨ν, E, hq⟩ := I.qU
  obtain ⟨Rp, hR⟩ := exists_siegelCosetRepresentatives (F := F) (n := n)
  obtain ⟨B, hB⟩ := whittaker_intertwining_factorization hn P I hc hθ hq 𝒰 hρ S FR fA
  obtain ⟨c, hc0, hU⟩ := hU
  obtain ⟨XR, hcv⟩ := hcv
  obtain ⟨k0, m0, F0, E0, dE, Obj8, h0, href⟩ := exists_reference_sections (fun s y =>
    (AdelicIwasawaHeight (C.pr y, (1 : FiniteAdelicSymplecticGroup F S0 n)) : ℂ) ^ s * ε (longWeylElementLift C M) * B s y) (SectionOccursIn ψ M C l ρ true)
  refine ⟨fun s => ∏' v : {v // v ∉ S}, syA ψ p χ s v, fun s => (E0 s)⁻¹ *
    (∑ j, m0 j s * SemilocalZetaIntegral ψ C WR ΦR (F0 j) (-s)) * ∏' v : {v // v ∉ S}, sphericalInverseParameterFactor ψ p χ (-s) v,
    ⟨3, fun s hs => (syA' S le_rfl s hs).2⟩, ?_⟩
  intro σ 𝒲 hσ h𝒲 hu hW Λ W Φ f Dv k r f' hS
  have : ∀ v, ∃ W' ∈ 𝒲 v, (v ∈ S → W' = W v) ∧ (v ∉ S → IsNormalizedSphericalSp W') := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨W v, (hS v hv).2.1, fun _ => rfl, fun h => absurd hv h⟩
    · obtain ⟨W', a, b⟩ := (hu v hv).2.2
      exact ⟨W', a, fun h => absurd h hv, fun _ => b⟩
  choose W0 w1 w2 w3 using this
  obtain ⟨Φ0, p2, p3⟩ : ∃ Φ0 : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1, (∀ v ∈ S, Φ0 v = Φ v) ∧ ∀ v ∉ S, (Φ0 v).1 = integralVectorIndicator n v.1 :=
    ⟨fun v => if v ∈ S then Φ v else integralIndicatorSchwartz n v.1, fun v h => if_pos h, fun v h => by simp only [if_neg h]; rfl⟩
  obtain ⟨fv, f2, f3⟩ : ∃ fv : LocalSectionTuple ψ M, (∀ v ∈ S, fv v = wh (M v) (p.fam v) (Λ v) false (p.z v) (f v (p.z v))) ∧
      ∀ v ∉ S, fv v = fA v := ⟨fun v => if v ∈ S then _ else fA v, fun v h => if_pos h, fun v h => if_neg h⟩
  have cS := S.eventually_cofinite_notMem
  have hWp : IsPureWhittakerTensorSp 𝒲 W0 := ⟨w1, cS.mono w3⟩
  have hΦp : IsPureSchwartzTensor Φ0 := cS.mono p3
  have hfv : LocSec ψ M 𝒰 false fv := by
    refine ⟨fun v => ?_, cS.mono fun v hv => ?_⟩
    · by_cases hv : v ∈ S
      · rw [f2 v hv]
        exact ⟨(hS v hv).2.2.2.1, (LA.isSec_wh_of_vSec _ (Λ v) ((hS v hv).2.2.1.1 _)).2⟩
      · rw [f3 v hv]; exact (H v hv).secA
    · rw [f3 v hv]; exact ⟨(hgood v hv).1.1, (H v hv).sA, (H v hv).hA.2.2⟩
  obtain ⟨φ, hφ, hk, hφW⟩ := (I.whR σ 𝒲 hσ h𝒲).2.1 WR W0 hW hWp
  obtain ⟨f0, hf0, hp0⟩ := (hg ρ 𝒰 false hρ h𝒰).1 FR fv hFR hfv
  obtain ⟨D, II, k1, μ, g, X1, dD, D0, dII, hμ, e1, e2⟩ := eisPack hn P I hc hθ hg hq hR hρ h𝒰 hf0 hσ h𝒲 hφ hk ΦR hΦp
  choose FRj fj o1 o2 o3 using fun j => (hμ j).2.2
  obtain ⟨X2, hinv⟩ := whittaker_intertwining_invariant hn P I hc hθ hq hρ hf0
  obtain ⟨X3, hfac⟩ := hB f0 fv hf0 hp0 hfv f3
  obtain ⟨X4, u0⟩ := hU σ 𝒲 ρ 𝒰 false Rp f0 FR fv φ WR W0 ΦR Φ0 hσ h𝒲 hρ h𝒰 hR hf0 hFR hfv hp0 hφ hk hW hWp hφW hΦp
  choose X5 uj using fun j => hU σ 𝒲 ρ 𝒰 true Rp (g j) (FRj j) (fj j) φ WR W0 ΦR Φ0 hσ h𝒲 hρ h𝒰 hR (hμ j).2.1
    (o1 j) (o2 j) (o3 j) hφ hk hW hWp hφW hΦp
  obtain ⟨f1, f4, f5⟩ : ∃ f1 : LocalSectionTuple ψ M, LocSec ψ M 𝒰 true f1 ∧ ∀ v ∉ S, f1 v = fB v := by
    refine ⟨fun v => if v ∈ S then 0 else fB v, ⟨fun v => ?_, cS.mono fun v hv => ?_⟩, fun v h => if_neg h⟩
    · by_cases hv : v ∈ S
      · simp only [if_pos hv]; exact IsSec.zero
      · simp only [if_neg hv]; exact (H v hv).secB
    · simp only [if_neg hv]; exact ⟨(hgood v hv).1.1, sB v hv, (H v hv).hB.2.2⟩
  obtain ⟨X7, u1⟩ := hU σ 𝒲 ρ 𝒰 true Rp 0 0 f1 φ WR W0 ΦR Φ0 hσ h𝒲 hρ h𝒰 hR (sec_zero (l := l) ρ _).1
    ⟨0, (sec_zero (l := l) ρ _).1, 1, by rw [(sec_zero ρ true).2]; rfl⟩ f4
    (fun x => by rw [(sec_zero ρ true).2]; simp) hφ hk hW hWp hφW hΦp
  have zu := fun v (hv : v ∉ S) (s : ℂ) (hs : 3 < s.re) =>
    zeta_unr hn P L hσ h𝒲 (hgood v hv).1 (H v hv) (hz v hv) (w1 v) (w3 v hv) (p3 v hv) hs
  obtain ⟨T, hST, hT⟩ : ∃ T : Finset (Pf F S0), S ⊆ T ∧ ∀ j, ∀ v ∉ T, fj j v = fB v := by
    have := (eventually_all.2 fun j => (o2 j).2).and cS
    refine ⟨(eventually_cofinite.1 this).toFinset, fun v hv => by simp [hv], fun j v hv => ?_⟩
    have h : _ ∧ _ := by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h)
    rw [(H v h.2).uniq _ ((o2 j).1 v) fun x k => by rw [(h.1 j).2.2], (h.1 j).2.1.1, one_smul]
  have hT1 : ∀ j, ∀ v ∉ T, fj j v 1 1 = 1 := fun j v hv => by
    rw [hT j v hv]; exact (sB v fun h => hv (hST h)).1
  have red := theta_red (X := max X1 X2) (fun j => (hμ j).1) o3 o2 hT1 hST
    (h := fun s x => D s * (ε (longWeylElementLift C M) * Wh C M l (Mop M C ν s f0) x))
    (fun s hs => (e1 s ((le_max_left _ _).trans_lt hs)).2)
    (fun s hs v hv k κ k1 k2 k3 k4 G => by
      simp only [hinv s ((le_max_right _ _).trans_lt hs) κ k1 (pure_inv hp0
        (fun x => by rw [f3 v hv]; exact (H v hv).hA.2.2 x k) k2 k3 k4)])
    (fB := fB) fun v hv => ⟨(hgood v hv).1.1, _, _, _, _, H v hv⟩
  have : ∀ v, ∃ X : ℝ, v ∈ S → (∀ s : ℂ, X < s.re → ∀ x, Dv v (fun i => p.z v i + s) *
      ∫ b, localFlatTwist (M v) s (fv v) ((w0 (M v))⁻¹ * (M v).nt b * x) (dSign n _) ∂volU n v.1 =
      LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s x 1) ∧ ∀ s : ℂ, s.re < -X →
      IsSec (M v) ⊤ 0 (LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s) ∧ iwasawaLOneNorm n v.1 (fun x => W0 v x *
        wPhi (M v) (Φ0 v) (LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s) x) < ⊤ ∧
      Zeta (M v) (W0 v) (Φ0 v) (LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s) = ∑ j, r v j (fun i => p.z v i + s) *
        VectorSectionZeta (M v) (p.fam v) (Λ v) true (W v) (Φ v) (f' v j) fun i => p.z v i + s := fun v => by
    by_cases hv : v ∈ S
    · obtain ⟨a1, a2, a3, -, a5⟩ := hS v hv
      obtain ⟨X, hX⟩ := Gl_int a1 a3 a5 (p.z v)
      obtain ⟨Y, hY⟩ := Gl_zeta P L hσ h𝒲 a1 a2 (Φ v) a5 (p.z v)
      rw [w2 v hv, p2 v hv, f2 v hv]
      exact ⟨max X Y, fun _ => ⟨fun s hs => hX s ((le_max_left _ _).trans_lt hs), fun s hs =>
        hY s (hs.trans_le (neg_le_neg (le_max_right _ _)))⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose X6 hG using this
  obtain ⟨Y6, hY6⟩ := (S.finite_toSet.image X6).bddAbove
  have hY6 : ∀ v ∈ S, X6 v ≤ Y6 := fun v hv => hY6 ⟨v, hv, rfl⟩
  obtain ⟨Y5, hY5⟩ := (Set.finite_range X5).bddAbove
  have hY5 : ∀ j, X5 j ≤ Y5 := fun j => hY5 ⟨j, rfl⟩
  have dDv : Differentiable ℂ fun s => ∏ v ∈ S, Dv v fun i => p.z v i + s :=
    .fun_finsetProd fun v hv => LocalZetaIntegrals.ldiff (one_lt_residueCard₇ v.1) (hS v hv).2.2.2.2.1 _
  have key : ∀ (s : ℂ) y (x : ∀ v, (M v).G), (E0 s * ∏ v ∈ S, Dv v fun i => p.z v i + s) *
      ∑ j, ((μ j s * FRj j y) * ∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fj j v) 1 1) *
        ∏ v ∈ S, localFlatTwist (M v) (-s) (fj j v) (x v) 1 =
      D s * (∑ j, m0 j s * F0 j y) * ∏ v ∈ S, LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s (x v) 1 := by
    intro s y x
    have := href k1 (fun j s => (∏ v ∈ S, Dv v fun i => p.z v i + s) * (μ j s *
        (∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fj j v) 1 1) * ∏ v ∈ S, localFlatTwist (M v) (-s) (fj j v) (x v) 1)) FRj
      (fun s => D s * ∏ v ∈ S, LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s (x v) 1)
      (fun j => ⟨dDv.mul (((hμ j).1.mul (.fun_finsetProd fun v _ => differentiable_localFlatSection _ _ _ _)).mul
        (.fun_finsetProd fun v _ => differentiable_localFlatSection _ _ _ _)), o1 j⟩)
      (dD.mul (.fun_finsetProd fun v hv => Gl_diff ((L v).1.2.2 _).1 (hS v hv).1 (hS v hv).2.2.2.2 _ _))
      ⟨max (max X1 X3) Y6, fun s hs y => by
        simp only [max_lt_iff] at hs
        obtain ⟨G, g1, g2, g3⟩ := exists_metaplectic_with_components (C := C) y x S
        have a := theta_eq o3 hT1 ((e1 s hs.1.1).2 G) g1 (x := fun v => G.2.1.2 v) (fun _ _ => rfl)
          fun v hv => g3 v fun h => hv (hST h)
        rw [hfac s hs.1.2 G g3, g1] at a
        rw [show ∏ v ∈ S, LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s (x v) 1 = _ from Finset.prod_congr rfl fun v hv =>
          (congrArg (fun t => LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s t 1) (g2 v hv).symm).trans
            ((hG v hv).1 s ((hY6 v hv).trans_lt hs.2) _).symm, Finset.prod_mul_distrib]
        refine Eq.trans ?_ ((congrArg ((∏ v ∈ S, Dv v fun i => p.z v i + s) * ·) a).trans (by ring))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.prod_sdiff hST, show ∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fj j v) (G.2.1.2 v) 1 =
          ∏ v ∈ T \ S, localFlatTwist (M v) (-s) (fj j v) 1 1 from Finset.prod_congr rfl fun v hv => by
            rw [g3 v (Finset.mem_sdiff.1 hv).2], show ∏ v ∈ S, localFlatTwist (M v) (-s) (fj j v) (G.2.1.2 v) 1 =
          ∏ v ∈ S, localFlatTwist (M v) (-s) (fj j v) (x v) 1 from Finset.prod_congr rfl fun v hv => by rw [g2 v hv]]
        ring⟩ s y
    refine Eq.trans ?_ (this.trans (by ring))
    rw [mul_assoc, Finset.mul_sum _ _ (∏ v ∈ S, _)]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  refine ⟨D, fun s => c⁻¹ * II s, max (max (max X1 X4) (max XR 3)) (max Y5 (max Y6 X7)), {s | E0 s = 0}, dD, D0,
    dII.const_mul _, zeros_count dE Obj8, fun s hs => ?_, fun s hs hE => ?_⟩
  · simp only [max_lt_iff] at hs
    have z := fun v hv => (zu v hv s hs.1.2.2).1
    obtain ⟨a, b⟩ := euler_split (Z := fun v => Zeta (M v) (W0 v) (Φ0 v) (localFlatTwist (M v) s (fv v))) (S := S) le_rfl
      (a := syA ψ p χ s) (b := fun v => (iL ℒ (𝒲 v) (p.fam v) fun i => s + 1 / 2 + p.z v i)⁻¹)
      (fun U hU => ⟨(syA' U hU s hs.1.2.2).1, (eul fun v hv => ⟨(z v fun h => hv (hU h)).1,
        (z v fun h => hv (hU h)).2.1⟩).1⟩) fun v hv => by rw [f3 v hv]; exact (z v hv).2.2
    rw [Finset.sdiff_self, Finset.prod_empty, one_mul] at b
    beta_reduce
    rw [(e1 s hs.1.1.1).1, (u0 s hs.1.1.2).2.2, a, ← b, show ∏ v ∈ S, Zeta (M v) (W0 v) (Φ0 v)
      (localFlatTwist (M v) s (fv v)) = ∏ v ∈ S, VectorSectionZeta (M v) (p.fam v) (Λ v) false (W v) (Φ v) (f v) (fun i => p.z v i + s) from
      Finset.prod_congr rfl fun v hv => by
      rw [w2 v hv, p2 v hv, f2 v hv, zeta_congr _ _ (g := wh (M v) (p.fam v) (Λ v) false (fun i => p.z v i + s)
        (f v fun i => p.z v i + s)) fun x => localFlatSection_whittaker_eq (hS v hv).1 (hS v hv).2.2.1 _ s x (one_mem _)]; rfl]
    simp only [PartialLFunction]
    field_simp
  · have hs : max (max (max X1 X4) (max XR 3)) (max Y5 (max Y6 X7)) < (-s).re := by simp only [Complex.neg_re]; linarith
    simp only [max_lt_iff] at hs
    have hn' : ∀ {X : ℝ}, X < (-s).re → s.re < -X := fun h => by simp only [Complex.neg_re] at h; linarith
    have z := fun v hv => (zu v hv (-s) hs.1.2.2).2
    simp only [neg_neg] at z
    obtain ⟨wc, wb⟩ := continuous_and_bounded_of_occW hn P I hσ h𝒲 hW
    let G : LocalSectionTuple ψ M := fun v => if v ∈ S then LocalIntertwinedOnLine (M v) (Λ v) (p.z v) (r v) (f' v) s else localFlatTwist (M v) (-s) (fB v)
    have G1 : ∀ v ∈ S, G v = _ := fun v h => if_pos h
    have G2 : ∀ v ∈ T \ S, G v = _ := fun v h => if_neg (Finset.mem_sdiff.1 h).2
    have fin := apply_fun L wc wb ΦR (fun j => (hcv ρ true ΦR _ hρ (o1 j)).1 (-s) hs.1.2.1)
      (fun j => (hcv ρ true ΦR _ hρ (h0 j).2).1 (-s) hs.1.2.1) (fun v => (h𝒲.1 v).1.2.2.1 _ (w1 v)) Φ0
      (a := fun j v => localFlatTwist (M v) (-s) (fj j v)) (G := G) (T := T)
      (fun j v => ⟨⟨_, isSection_top_localFlatSection ((o2 j).1 v) _⟩, (uj j _ ((hY5 j).trans_lt hs.2.1)).1 v⟩)
      (fun v hv => by
        by_cases h : v ∈ S
        · have := (hG v h).2 s (hn' ((hY6 v h).trans_lt hs.2.2.1))
          rw [G1 v h]; exact ⟨⟨_, this.1⟩, this.2.1⟩
        · rw [G2 v (Finset.mem_sdiff.2 ⟨hv, h⟩)]
          refine ⟨⟨_, isSection_top_localFlatSection (H v h).secB _⟩, ?_⟩
          rw [← f5 v h]; exact (u1 _ hs.2.2.2).1 v)
      (μ := fun j => μ j s) (m0 := fun j => m0 j s) (α := E0 s * ∏ v ∈ S, Dv v fun i => p.z v i + s) (β := D s)
      fun y x => by
        rw [red s y x, ← mul_assoc, key, ← Finset.prod_sdiff hST,
          Finset.prod_congr rfl fun v hv => congrFun (congrFun (G2 v hv) (x v)) 1,
          Finset.prod_congr rfl fun v hv => congrFun (congrFun (G1 v hv) (x v)) 1]
        ring
    have es := fun (q : LocalSectionTuple ψ M) (hq : ∀ v ∉ T, q v = fB v) => euler_split
      (Z := fun v => Zeta (M v) (W0 v) (Φ0 v) (localFlatTwist (M v) (-s) (q v))) hST
      (a := sphericalInverseParameterFactor ψ p χ (-s)) (b := fun v => (iLd ℒ (𝒲 v) (p.fam v) fun i => 1 / 2 - s - p.z v i)⁻¹)
      (fun U hU => ⟨(syB' U hU _ hs.1.2.2).1, (eul fun v hv => ⟨(z v fun h => hv (hU h)).1,
        (z v fun h => hv (hU h)).2.1⟩).1⟩) fun v hv => by
        rw [hq v hv, sphericalInverseParameterFactor, neg_neg]; exact (z v fun h => hv (hST h)).2.2
    have e3 : ∏ v ∈ T, Zeta (M v) (W0 v) (Φ0 v) (G v) = (∏ v ∈ T \ S, sphericalInverseParameterFactor ψ p χ (-s) v *
        (iLd ℒ (𝒲 v) (p.fam v) fun i => 1 / 2 - s - p.z v i)⁻¹) * ∏ v ∈ S, ∑ j, r v j (fun i => p.z v i + s) *
        VectorSectionZeta (M v) (p.fam v) (Λ v) true (W v) (Φ v) (f' v j) fun i => p.z v i + s := by
      rw [← Finset.prod_sdiff hST]
      congr 1
      · exact Finset.prod_congr rfl fun v hv => by
          rw [G2 v hv, sphericalInverseParameterFactor, neg_neg]; exact (z v (Finset.mem_sdiff.1 hv).2).2.2
      · exact Finset.prod_congr rfl fun v hv => by
          rw [G1 v hv]; exact ((hG v hv).2 s (hn' ((hY6 v hv).trans_lt hs.2.2.1))).2.2
    have e4 : c⁻¹ * II s = (∑ j, (μ j s * SemilocalZetaIntegral ψ C WR ΦR (FRj j) (-s)) * ∏ v ∈ T, Zeta (M v) (W0 v) (Φ0 v)
        (localFlatTwist (M v) (-s) (fj j v))) * ∏' v : {v // v ∉ T}, sphericalInverseParameterFactor ψ p χ (-s) v *
        (iLd ℒ (𝒲 v) (p.fam v) fun i => 1 / 2 - s - p.z v i)⁻¹ := by
      rw [e2 s (hn' hs.1.1.1), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(uj j _ ((hY5 j).trans_lt hs.2.1)).2.2, (es (fj j) (hT j)).1]
      field_simp
    have e5 := (es fB fun _ _ => rfl).2
    have hE : E0 s ≠ 0 := hE
    rw [e3] at fin
    refine mul_left_cancel₀ hE ?_
    simp only [LSd]
    rw [e4]
    generalize ∏' v : {v // v ∉ T}, sphericalInverseParameterFactor ψ p χ (-s) v * _ = R at e5 ⊢
    have i1 := mul_inv_cancel₀ hE
    generalize ∑ j, m0 j s * SemilocalZetaIntegral ψ C WR ΦR (F0 j) (-s) = Z0 at fin ⊢
    generalize ∏ v ∈ S, ∑ j, r v j (fun i => p.z v i + s) * _ = ZS at fin ⊢
    generalize ∏' v : {v // v ∉ S}, sphericalInverseParameterFactor ψ p χ (-s) v = a at e5 ⊢
    generalize ∏' v : {v // v ∉ S}, (iLd ℒ (𝒲 v) (p.fam v) fun i => 1 / 2 - s - p.z v i)⁻¹ = b at e5 ⊢
    linear_combination R * fin - D s * Z0 * ZS * e5 - D s * Z0 * a * b * ZS * i1
end SymplecticTransfer
end
end
