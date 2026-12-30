import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
section
open NumberField IsDedekindDomain
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
theorem int3 {A B C : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [LocallyCompactSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    (π : UnitaryContinuousRep ((A × B) × C)) (μ : Measure ((A × B) × C)) [μ.IsHaarMeasure] (ν : Measure A) [ν.IsHaarMeasure]
    {J : Subgroup (B × C)} (Jo : IsOpen (J : Set (B × C))) (Jc : IsCompact (J : Set (B × C))) {x : π.E}
    (hJ : ∀ k ∈ J, π.ρ ((1, k.1), k.2) x = x) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : A → ℂ,
    ∫ g, (a g.1.1 * (J : Set (B × C)).indicator 1 (g.1.2, g.2)) • π.ρ g x ∂μ = c • ∫ g, a g • π.ρ ((g, 1), 1) x ∂ν := by
  obtain ⟨ν3, h3, rfl⟩ := haar_prod' μ (ν.prod (Measure.haar : Measure B))
  set ν' := (Measure.haar : Measure B).prod ν3
  have p : 0 < ν'.real J := ENNReal.toReal_pos (Jo.measure_pos ν' ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne
  refine ⟨ν'.real J, by exact_mod_cast p.ne', fun a => ?_⟩
  let G : (B × C) × A → π.E := fun z => (J : Set (B × C)).indicator (1 : B × C → ℂ) z.1 • (a z.2 • π.ρ ((z.2, 1), 1) x)
  have e : ∀ g : (A × B) × C, (a g.1.1 * (J : Set (B × C)).indicator 1 (g.1.2, g.2)) • π.ρ g x =
      G (MeasurableEquiv.prodAssoc g).swap := fun g => by
    show _ = (J : Set (B × C)).indicator (1 : B × C → ℂ) (g.1.2, g.2) • (a g.1.1 • π.ρ ((g.1.1, 1), 1) x)
    by_cases h : (g.1.2, g.2) ∈ J
    · have : π.ρ g x = π.ρ ((g.1.1, 1), 1) x := by
        conv_rhs => rw [← hJ _ h, ← π.mul]
        simp
      rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one, one_smul]
    · rw [Set.indicator_of_notMem h, mul_zero, zero_smul, zero_smul]
  simp only [e]
  rw [(measurePreserving_prodAssoc _ _ _).integral_comp' (fun z => G z.swap), integral_prod_swap]
  refine (integral_prod_smul _ (fun z => a z • π.ρ ((z, 1), 1) x)).trans ?_
  rw [integral_indicator Jo.measurableSet]
  simp [ν']
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem hasCompactOpenSubgroupBasis_local (v : Pl F) : HasCompactOpenSubgroupBasis (Sp n (Fv F v)) := fun U hU =>
  let ⟨m, h⟩ := exists_Kvc hU; ⟨Kvc n v m, Kvc_open m, Kvc_compact m, h⟩
theorem lgf : HasCompactOpenSubgroupBasis (FiniteAdelicSymplecticGroup F S0 n) := fun U hU =>
  let ⟨m, a, h⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hU; ⟨KfG S0 n m, isOpen_adelicCongruenceSp a, isCompact_adelicCongruenceSp m, h⟩
theorem lgS : HasCompactOpenSubgroupBasis (GS F S0 n) := LGrp.pi fun v => hasCompactOpenSubgroupBasis_local v.1
abbrev ArchimedeanSymplecticGroup (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Sp n ℝ
abbrev ArchimedeanMaximalCompactSp (F : Type) [Field F] (n : ℕ) : Subgroup (ArchimedeanSymplecticGroup F n) := Subgroup.pi Set.univ fun _ => Kre n
def archimedeanInclusionSp : ArchimedeanSymplecticGroup F n →* GA F S0 n := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
def nonarchimedeanInclusionSp : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n →* GA F S0 n := (MonoidHom.inr _ _).prodMap (MonoidHom.id _)
abbrev jR : SAdicSymplecticGroup F S0 n →* GA F S0 n := MonoidHom.inl _ _
abbrev finiteAdelicInclusionSp : FiniteAdelicSymplecticGroup F S0 n →* GA F S0 n := MonoidHom.inr _ _
theorem flI : Fl (archimedeanInclusionSp (S0 := S0) (n := n) (F := F)) nonarchimedeanInclusionSp where
  c1 := (Continuous.prodMk_left 1).comp (Continuous.prodMk_left 1)
  c2 := (Continuous.prodMk_right 1).prodMap continuous_id
  comm a b := by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp, Prod.ext_iff]
  surj h := ⟨h.1.1, (h.1.2, h.2), by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp]⟩
  lg := LGrp.prod lgS lgf
  nb J Jo := mem_of_superset ((Jo.preimage (f := fun h : GA F S0 n => (h.1.2, h.2)) (by fun_prop)).mem_nhds J.one_mem)
    fun h hh => ⟨h.1.1, _, hh, by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp]⟩
theorem flR : Fl (jR (S0 := S0) (n := n) (F := F)) finiteAdelicInclusionSp where
  c1 := Continuous.prodMk_left 1
  c2 := Continuous.prodMk_right 1
  comm a b := by simp
  surj h := ⟨h.1, h.2, by simp⟩
  lg := lgf
  nb J Jo := mem_of_superset ((Jo.preimage continuous_snd).mem_nhds J.one_mem) fun h hh => ⟨h.1, _, hh, by simp⟩
variable {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
def piS (hσ : IsCusp m σ) : URep (GA F S0 n) := hsURep hσ m.fd fun _ => ΓG_inter
def iS (hσ : IsCusp m σ) : σ →ₗ[ℂ] (piS hσ).E := jH hσ.1
theorem iS_inj (hσ : IsCusp m σ) : Function.Injective (iS hσ) := hilbertEmbedding_injective hσ.1 m.fd
theorem cuspEmbedding_rightTranslate (hσ : IsCusp m σ) (g φ) : (piS hσ).ρ g (iS hσ φ) = iS hσ (rtL hσ.1 g φ) := π0_j hσ.1 m.fd g φ
theorem inner_iS (hσ : IsCusp m σ) (φ φ' : σ) :
    ⟪iS hσ φ', iS hσ φ⟫_ℂ = ∫ x in m.D, φ.1 x * starRingEnd ℂ (φ'.1 x) ∂m.μ :=
  (inner_hilbertEmbedding hσ.1 φ (jH hσ.1 φ')).trans (integral_congr_ae ((jH_ae_eq_restrict hσ.1 φ').mono fun y hy => by simp only [hy]))
theorem inner_translate_cuspEmbedding_eq_integral (hσ : IsCusp m σ) (φ φ' : σ) (g h) : ⟪(piS hσ).ρ h (iS hσ φ'), (piS hσ).ρ g (iS hσ φ)⟫_ℂ =
    ∫ x in m.D, φ.1 (x * g) * starRingEnd ℂ (φ'.1 (x * h)) ∂m.μ := by rw [cuspEmbedding_rightTranslate, cuspEmbedding_rightTranslate, inner_iS]; rfl
theorem ev_S (hσ : IsCusp m σ) {α : GA F S0 n → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) (x : (piS hσ).E) :
    ∃ φ : σ, iS hσ φ = ∫ g, α g • (piS hσ).ρ g x ∂m.μ ∧ ∀ φ', iS hσ φ' = x → φ.1 = WhittakerL2Bounds.conv m.μ id α φ'.1 := by
  obtain ⟨h, e⟩ := ev_mem hσ.1 m.fd (fun _ => ΓG_inter) hα hs x
  refine ⟨_, e, fun φ' e' => funext fun g => ?_⟩
  rw [← ev_j hσ.1 m.fd (fun _ => ΓG_inter) hα hs]
  exact congrArg _ e'.symm
theorem compactApproximateIdentity₂ (hn : 1 ≤ n) (hσ : IsCusp m σ) : CompactApproximateIdentity (ur (piS hσ)) m.μ :=
  compactApproximateIdentity_of_smoother hσ.1 m.fd (fun _ => ΓG_inter) (inVol hn m) (smG m hn (inS0 F S0 n))
attribute [irreducible] piS iS
theorem exists_testFunction_fixing_kFinite_smooth (hn : 1 ≤ n) (hσ : IsCusp m σ) {x : (piS hσ).E} (hK : IsKFiniteVector₂ (ur (piS hσ)) (archimedeanInclusionSp '' ArchimedeanMaximalCompactSp F n) x)
    (sm : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : ∃ α, IsJointlySmoothTestFunction α ∧ Continuous α ∧ ∫ g, α g • (piS hσ).ρ g x ∂m.μ = x := by
  have ec : Continuous fun (g : ArchimedeanSymplecticGroup F n) w i j => (g w).val i j :=
    continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => (continuous_symplectic_entry i j).comp (continuous_apply w)
  obtain ⟨a, a1, a2, a3⟩ := fix_abs flI (piS hσ) (compactApproximateIdentity₂ hn hσ) ec (fixed_symplectic_real_pi _ n) Measure.haar hK sm
  have ac := a1.continuous.comp ec
  obtain ⟨J, Jo, Jc, hJ⟩ := flI.lg _ sm
  obtain ⟨c, c0, hc⟩ := int3 (ur (piS hσ)) m.μ Measure.haar Jo Jc (x := x) hJ
  refine ⟨fun g => (c⁻¹ * a fun w i j => (g.1.1 w).val i j) * (J : Set _).indicator 1 (g.1.2, g.2),
    ⟨HasCompactSupport.intro ((a2.prod (Jc.image continuous_fst)).prod (Jc.image continuous_snd)) fun g hg => ?_,
      fun y => c⁻¹ * a y, J, contDiff_const.mul a1, Jo, Jc, fun _ => rfl⟩, ?_, ?_⟩
  · by_contra h
    have h2 := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)
    exact hg ⟨⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)), _, h2, rfl⟩, _, h2, rfl⟩
  · exact (continuous_const.mul (ac.comp (continuous_fst.comp continuous_fst))).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp (by fun_prop))
  refine (hc fun g => c⁻¹ * a fun w i j => (g w).val i j).trans ?_
  simp only [mul_smul, integral_smul]
  rw [smul_inv_smul₀ c0]; exact a3
theorem smooth_of (hn : 1 ≤ n) (hσ : IsCusp m σ) {x : (piS hσ).E} (hK : IsKFiniteVector₂ (ur (piS hσ)) (archimedeanInclusionSp '' ArchimedeanMaximalCompactSp F n) x)
    (sm : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : ∃ φ : σ, iS hσ φ = x ∧ ∃ α, IsJointlySmoothTestFunction α ∧ φ.1 = WhittakerL2Bounds.conv m.μ id α φ.1 := by
  obtain ⟨α, a1, a2, a3⟩ := exists_testFunction_fixing_kFinite_smooth hn hσ hK sm
  obtain ⟨φ, e, h⟩ := ev_S hσ a2 a1.1 x
  exact ⟨φ, e.trans a3, α, a1, h φ (e.trans a3)⟩
def IsKFiniteAndSmooth (hσ : IsCusp m σ) (x : (piS hσ).E) : Prop := IsKFiniteVector₂ (ur (piS hσ)) (jR '' WhittakerFunctionals.SemilocalMaximalCompact S0 n) x ∧ x ∈ OpenFixedVectors (ur (piS hσ)) finiteAdelicInclusionSp
theorem IsKFiniteAndSmooth.smooth (hn : 1 ≤ n) (hσ : IsCusp m σ) {x} (h : IsKFiniteAndSmooth hσ x) :
    ∃ φ : σ, iS hσ φ = x ∧ ∃ α, IsJointlySmoothTestFunction α ∧ φ.1 = WhittakerL2Bounds.conv m.μ id α φ.1 := by
  refine smooth_of hn hσ (h.1.mono ?_) ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨(k, 1), ⟨fun w => hk w trivial, fun v => one_mem _, one_mem _⟩, rfl⟩
  have := nss lgS ((ur (piS hσ)).comp (jR.comp (MonoidHom.inr _ _)) (flR.c1.comp (Continuous.prodMk_right 1)))
    (K := Subgroup.pi Set.univ fun v : S0 => Kv n v.1)
    ((isOpen_set_pi Set.finite_univ fun v _ => isOpen_Kv).mem_nhds fun _ _ => one_mem _) (x := x)
    (h.1.map (π' := (ur (piS hσ)).comp (jR.comp (MonoidHom.inr _ _)) (flR.c1.comp (Continuous.prodMk_right 1)))
      LinearMap.id fun k hk => ⟨_, ⟨(1, k), ⟨fun w => one_mem _, fun v => hk v trivial, one_mem _⟩, rfl⟩, rfl⟩)
  refine (this.prod_nhds h.2).mono fun k hk => ?_
  rw [show nonarchimedeanInclusionSp k = jR (1, k.1) * finiteAdelicInclusionSp k.2 by simp [nonarchimedeanInclusionSp]; rfl, (ur (piS hσ)).mul]
  exact (congrArg _ hk.2).trans hk.1
theorem isKFiniteAndSmooth_cuspEmbedding_iff (hσ : IsCusp m σ) (φ : σ) : IsKFiniteAndSmooth hσ (iS hσ φ) ↔ IsSmoothKFiniteSp φ.1 := by
  have e : {k ∈ AdelicMaximalCompactSp S0 n | k.2 = 1} = jR '' WhittakerFunctionals.SemilocalMaximalCompact (F := F) S0 n := Set.ext fun k =>
    ⟨fun h => ⟨k.1, show (k.1, 1) ∈ AdelicMaximalCompactSp S0 n from h.2 ▸ h.1, Prod.ext rfl h.2.symm⟩, by
      rintro ⟨k, hk, rfl⟩; exact ⟨hk, rfl⟩⟩
  have i := iS_inj hσ
  have r : ∀ g, (piS hσ).ρ g (iS hσ φ) = iS hσ (rtL hσ.1 g φ) := fun g => cuspEmbedding_rightTranslate hσ g φ
  rw [IsKFiniteAndSmooth, IsSmoothKFiniteSp, and_comm, e]
  refine and_congr ?_ ?_
  · let S : Subgroup (FiniteAdelicSymplecticGroup F S0 n) :=
      { carrier := {h | rt (1, h) φ.1 = φ.1}
        one_mem' := funext fun g => congrArg φ.1 (mul_one g)
        mul_mem' := fun {a b} ha hb => funext fun g => by
          have := congrFun hb (g * (1, a))
          simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one] at this ⊢
          exact this.trans (congrFun ha g)
        inv_mem' := fun {a} ha => funext fun g => by
          have := congrFun ha (g * (1, a⁻¹))
          simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk_one_one] at this ⊢
          exact this.symm }
    exact ⟨fun h => S.isOpen_of_mem_nhds (Eventually.mono h fun k hk => congrArg Subtype.val (i ((r _).symm.trans hk))),
      fun h => mem_of_superset (h.mem_nhds S.one_mem) fun k hk => (r _).trans (congrArg _ (Subtype.ext hk))⟩
  · set W := Submodule.span ℂ ((fun k => rtL hσ.1 k φ) '' (jR '' WhittakerFunctionals.SemilocalMaximalCompact S0 n))
    have e1 : Submodule.span ℂ ((fun k => (piS hσ).ρ k (iS hσ φ)) '' (jR '' WhittakerFunctionals.SemilocalMaximalCompact S0 n)) = W.map (iS hσ) := by
      rw [Submodule.map_span, Set.image_image (iS hσ)]; simp only [r]
    have e2 : Submodule.span ℂ ((fun k => rt k φ.1) '' (jR '' WhittakerFunctionals.SemilocalMaximalCompact S0 n)) = W.map σ.subtype := by
      rw [Submodule.map_span, Set.image_image σ.subtype]; rfl
    rw [IsKFiniteVector₂, e1, e2]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have : FiniteDimensional ℂ W := Module.Finite.equiv (Submodule.equivMapOfInjective _ i W).symm
      infer_instance
    · have : FiniteDimensional ℂ W := Module.Finite.equiv (Submodule.equivMapOfInjective _ σ.injective_subtype W).symm
      infer_instance
theorem decay (hn : 1 ≤ n) (hσ : IsCusp m σ) {φ} (h : φ ∈ σ) (k : IsSmoothKFiniteSp φ) (N : ℕ) :
    ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B := by
  obtain ⟨φ', e, α, a1, a2⟩ := ((isKFiniteAndSmooth_cuspEmbedding_iff hσ ⟨φ, h⟩).2 k).smooth hn hσ
  obtain rfl := iS_inj hσ e
  have c := hσ.1.1 h
  obtain ⟨B, hB⟩ := cuspForm_rapid_decay_symplectic m hn (inS0 F S0 n) φ α c.1 c.2.1 c.2.2.2 (l2Mod m φ c) a1 N
  exact ⟨B, fun g => (hB g).imp fun γ h => by rw [show φ g = _ from congrFun a2 g]; exact h⟩
end GlobalFlathSymplectic
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable (S0 n) in
def GG : InfinitePlace F ⊕ S0 → Type
  | .inl _ => Sp n ℝ
  | .inr v => Sp n (Fv F v.1)
instance : ∀ i, Group (GG (F := F) S0 n i)
  | .inl _ => inferInstanceAs (Group (Sp n ℝ))
  | .inr v => inferInstanceAs (Group (Sp n (Fv F v.1)))
instance : ∀ i, TopologicalSpace (GG (F := F) S0 n i)
  | .inl _ => inferInstanceAs (TopologicalSpace (Sp n ℝ))
  | .inr v => inferInstanceAs (TopologicalSpace (Sp n (Fv F v.1)))
def pG : (∀ i, GG (F := F) S0 n i) →* SAdicSymplecticGroup F S0 n where
  toFun g := (fun w => g (.inl w), fun v => g (.inr v))
  map_one' := rfl
  map_mul' _ _ := rfl
theorem surjective_pG : Function.Surjective (pG (F := F) (S0 := S0) (n := n)) := fun g =>
  ⟨fun i => match i with
    | .inl w => g.1 w
    | .inr v => g.2 v, rfl⟩
def LocalRepresentationFamily {κ} (σ0 : Sigma0 F S0 n κ) : ∀ i, URep (GG S0 n i)
  | .inl w => σ0.re w
  | .inr v => σ0.fin v
variable {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
theorem cont_hom (hσ : IsCusp m σ) {G : Type} [Group G] [TopologicalSpace G] {A : URep G} {j : G → GA F S0 n}
    (h : Contains m σ A j) (j' : G →* GA F S0 n) (e : ∀ g, j' g = j g) : BoundedIntertwiners A (ur (piS hσ)) j' ≠ ⊥ := by
  obtain ⟨φ, hφ, u, u0, h⟩ := h
  refine hom_gns A _ j' (x := iS hσ ⟨φ, hφ⟩) u0 fun g => ?_
  have := inner_translate_cuspEmbedding_eq_integral hσ ⟨φ, hφ⟩ ⟨φ, hφ⟩ (j g) 1
  simp only [map_one, mul_one] at this
  rw [e, ← h, ← this]; rfl
theorem exR (hn : 1 ≤ n) (hσ : IsCusp m σ) : (∃ E : URep (SAdicSymplecticGroup F S0 n), JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp ≠ ⊥) ∧
    ∀ E : URep (SAdicSymplecticGroup F S0 n), BoundedIntertwiners E (ur (piS hσ)) jR ≠ ⊥ → ∃ ip, FlathSmoothTensorDecomposition flR.toGen2 (ur (piS hσ)) E ip :=
  unitaryFlathProperty_holds _ _ _ _ flR (piS hσ) m.μ (compactApproximateIdentity₂ hn hσ)
open Classical in
theorem factor_hom_ne_bot_of_multiplicitySpace_ne_bot {κ} {σ0 : Sigma0 F S0 n κ} {ψ} (h : InT ψ m σ0 σ) {E} (hE : JSp E (ur (piS h.1)) jR finiteAdelicInclusionSp ≠ ⊥) (i) :
    BoundedIntertwiners (LocalRepresentationFamily σ0 i) (ur E) (pG.comp (MonoidHom.mulSingle _ i)) ≠ ⊥ := by
  refine hom_down flR.toGen2 hE ?_
  rcases i with w | v
  · refine cont_hom h.1 (h.2.2.1 w) _ fun g => Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun v => ?_)) rfl
    · show Pi.mulSingle (M := GG S0 n) (.inl w) g (.inl w') = Pi.mulSingle (M := fun _ => Sp n ℝ) w g w'
      by_cases e : w' = w
      · subst e; rw [Pi.mulSingle_eq_same]; exact Pi.mulSingle_eq_same (M := GG S0 n) (.inl w') g
      · rw [Pi.mulSingle_eq_of_ne e]
        exact Pi.mulSingle_eq_of_ne (M := GG S0 n) (i := .inl w) (i' := .inl w') (by simpa using e) g
    · exact Pi.mulSingle_eq_of_ne (M := GG S0 n) (i := .inl w) (i' := .inr v) (by simp) g
  · refine cont_hom h.1 (h.2.2.2 v) _ fun g => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v' => ?_)) rfl
    · exact Pi.mulSingle_eq_of_ne (M := GG S0 n) (i := .inr v) (i' := .inl w) (by simp) g
    · show Pi.mulSingle (M := GG S0 n) (.inr v) g (.inr v') = Pi.mulSingle (M := fun v : S0 => Sp n (Fv F v.1)) v g v'
      by_cases e : v' = v
      · subst e; rw [Pi.mulSingle_eq_same]; exact Pi.mulSingle_eq_same (M := GG S0 n) (.inr v') g
      · rw [Pi.mulSingle_eq_of_ne e]
        exact Pi.mulSingle_eq_of_ne (M := GG S0 n) (i := .inr v) (i' := .inr v') (by simpa using e) g
def rep (hσ : IsCusp m σ) : (piS hσ).E →ₗ[ℂ] σ :=
  ((iS hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj hσ))).choose
theorem rep_j (hσ : IsCusp m σ) (φ) : rep hσ (iS hσ φ) = φ := DFunLike.congr_fun
  ((iS hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj hσ))).choose_spec φ
attribute [irreducible] rep
theorem j_rep (hσ : IsCusp m σ) {x} (h : x ∈ LinearMap.range (iS hσ)) : iS hσ (rep hσ x) = x := by
  obtain ⟨φ, rfl⟩ := h; rw [rep_j]
def finiteAdelicStabilizer (φ : GA F S0 n → ℂ) : Subgroup (FiniteAdelicSymplecticGroup F S0 n) where
  carrier := {h | rt (1, h) φ = φ}
  one_mem' := funext fun g => congrArg φ (mul_one g)
  mul_mem' := fun {a b} ha hb => funext fun g => by
    have := congrFun hb (g * (1, a))
    simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one] at this ⊢
    exact this.trans (congrFun ha g)
  inv_mem' := fun {a} ha => funext fun g => by
    have := congrFun ha (g * (1, a⁻¹))
    simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk_one_one] at this ⊢
    exact this.symm
def KFiniteSubmodule {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (K : Set H) : Submodule ℂ π.E where
  carrier := {x | IsKFiniteVector₂ π K x}
  zero_mem' := Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; simp))
  add_mem' := fun {u u'} h h' => by
    have : FiniteDimensional ℂ _ := h
    have : FiniteDimensional ℂ _ := h'
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => π.ρ k u) '' K) ⊔
      Submodule.span ℂ ((fun k => π.ρ k u') '' K)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    simp only [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
  smul_mem' := fun c x h => by
    have : FiniteDimensional ℂ _ := h
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => π.ρ k x) '' K)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem isKFiniteAndSmooth_sum (hσ : IsCusp m σ) {N} (x : Fin N → (piS hσ).E) (h : ∀ a, IsKFiniteAndSmooth hσ (x a)) : IsKFiniteAndSmooth hσ (∑ a, x a) :=
  ⟨(KFiniteSubmodule (ur (piS hσ)) _).sum_mem fun a _ => (h a).1, Submodule.sum_mem _ fun a _ => (h a).2⟩
theorem isKFiniteAndSmooth_smul (hσ : IsCusp m σ) (c : ℂ) {x : (piS hσ).E} (h : IsKFiniteAndSmooth hσ x) : IsKFiniteAndSmooth hσ (c • x) :=
  ⟨(KFiniteSubmodule (ur (piS hσ)) _).smul_mem c h.1, Submodule.smul_mem _ c h.2⟩
variable {E : URep (SAdicSymplecticGroup F S0 n)}
theorem isKFiniteAndSmooth_intertwiner_apply (hσ : IsCusp m σ) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) {u} (hu : E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u) : IsKFiniteAndSmooth hσ (j.1 u) :=
  ⟨IsKFiniteVector₂.map (π := ur E) (π' := ur (piS hσ)) hu j.1.toLinearMap (by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (j.2.1 k u).symm⟩), j.2.2.mono fun _ h => h u⟩
theorem j_rep' (hn : 1 ≤ n) (hσ : IsCusp m σ) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) {u} (hu : E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u) :
    iS hσ (rep hσ (j.1 u)) = j.1 u := by
  obtain ⟨φ, e, -⟩ := IsKFiniteAndSmooth.smooth hn hσ (isKFiniteAndSmooth_intertwiner_apply hσ j hu)
  exact j_rep hσ ⟨φ, e⟩
theorem kf_adj (hσ : IsCusp m σ) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) {x} (h : IsKFiniteAndSmooth hσ x) :
    E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) (adjoint j.1 x) :=
  h.1.map (π' := ur E) (adjoint j.1).toLinearMap fun k hk => ⟨_, ⟨k, hk, rfl⟩, (adj_tw _ _ _ (j.2.1 k) _).symm⟩
def intertwinerToCuspForm (hσ : IsCusp m σ) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) : E.E →ₗ[ℂ] (GA F S0 n → ℂ) :=
  σ.subtype ∘ₗ rep hσ ∘ₗ j.1.toLinearMap
theorem emb_J (hn : 1 ≤ n) (hσ : IsCusp m σ) {ip} (P : FlathSmoothTensorDecomposition flR.toGen2 (ur (piS hσ)) E ip)
    {j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp} (h1 : ip j j = 1) : WhittakerFunctionals.Emb m σ E (intertwinerToCuspForm hσ j) := fun u hu =>
  ⟨(rep hσ (j.1 u)).2, (isKFiniteAndSmooth_cuspEmbedding_iff hσ (rep hσ (j.1 u))).1 (by rw [j_rep' hn hσ j hu]; exact isKFiniteAndSmooth_intertwiner_apply hσ j hu), fun u' hu' g h => by
    refine (inner_translate_cuspEmbedding_eq_integral hσ (rep hσ (j.1 u)) (rep hσ (j.1 u')) (jR g) (jR h)).symm.trans ?_
    refine (congrArg₂ (inner ℂ) ((congrArg _ (j_rep' hn hσ j hu')).trans (j.2.1 h u').symm)
      ((congrArg _ (j_rep' hn hσ j hu)).trans (j.2.1 g u).symm)).trans ((P.inner_eq _ _ _ _).trans ?_)
    rw [h1, one_mul]⟩
theorem translate_mem_range_cuspEmbedding (hσ : IsCusp m σ) (g) : ∀ x ∈ LinearMap.range (iS hσ), (piS hσ).ρ g x ∈ LinearMap.range (iS hσ) := by
  rintro _ ⟨φ, rfl⟩; exact ⟨_, (cuspEmbedding_rightTranslate hσ g φ).symm⟩
theorem flath_semilocal_of (hn : 1 ≤ n) (hσ : IsCusp m σ) (hE : BoundedIntertwiners E (ur (piS hσ)) jR ≠ ⊥) {φ} (h : φ ∈ σ) (k : IsSmoothKFiniteSp φ) :
    ∃ (N : ℕ) (j : Fin N → E.E →ₗ[ℂ] (GA F S0 n → ℂ)) (u : Fin N → E.E),
    (∀ a, WhittakerFunctionals.Emb m σ E (j a) ∧ E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) (u a)) ∧ φ = ∑ a, j a (u a) := by
  obtain ⟨ip, P⟩ := (exR hn hσ).2 E hE
  have ks := (isKFiniteAndSmooth_cuspEmbedding_iff hσ ⟨φ, h⟩).2 k
  obtain ⟨N, e, on, s, -⟩ := good lgf P ⊤ (fun _ _ _ => trivial) (x := iS hσ ⟨φ, h⟩) trivial ks.2
  refine ⟨N, fun a => intertwinerToCuspForm hσ (e a), fun a => adjoint (e a).1 (iS hσ ⟨φ, h⟩),
    fun a => ⟨emb_J hn hσ P ((on a a).trans (if_pos rfl)), kf_adj hσ (e a) ks⟩, ?_⟩
  exact ((congrArg Subtype.val (rep_j hσ ⟨φ, h⟩)).symm.trans (congrArg (σ.subtype ∘ₗ rep hσ) s).symm).trans
    (map_sum (σ.subtype ∘ₗ rep hσ) _ _)
end GlobalFlathSymplectic
open GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def trivialUnitaryRep (H : Type) [Group H] [TopologicalSpace H] : URep H where
  E := ℂ
  ρ := 1
  cont := fun _ => continuous_const
  nontriv := inferInstance
  irr := fun W _ _ => eq_bot_or_eq_top W
theorem inFlathR {κ} (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : WhittakerFunctionals.FlathFactorisation ψ m σ0 := by
  classical
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  by_cases h : ∃ σ, InT ψ m σ0 σ
  swap
  · exact ⟨trivialUnitaryRep _, fun σ hσ => (h ⟨σ, hσ⟩).elim⟩
  obtain ⟨σ1, h1⟩ := h
  obtain ⟨E, hE⟩ := (exR hn h1.1).1
  refine ⟨E, fun σ h φ => flath_semilocal_of hn h.1 ?_⟩
  obtain ⟨E', hE'⟩ := (exR hn h.1).1
  exact hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_forall_factor_hom_ne_bot pG surjective_pG (LocalRepresentationFamily σ0) E E' (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h1 hE) (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h hE')) (hom_ne_bot_of_multiplicitySpace_ne_bot hE')
end LocalHarmonicAnalysis
end
end
