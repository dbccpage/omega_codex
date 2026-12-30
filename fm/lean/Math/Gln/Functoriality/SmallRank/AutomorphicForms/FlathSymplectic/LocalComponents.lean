import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.IrreducibleFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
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
section abs
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {E : URep G1}
  {B : URep G2} (Φ : B.E ≃ₗ[ℂ] BoundedIntertwiners E π j1) (h1 : ∀ h b u, (Φ (B.ρ h b)).1 u = π.ρ (j2 h) ((Φ b).1 u))
  (h2 : ∀ b b' u u', ⟪(Φ b).1 u, (Φ b').1 u'⟫_ℂ = ⟪b, b'⟫_ℂ * ⟪u, u'⟫_ℂ)
include h1 h2 in
theorem phi_hom (u : E.E) : ∃ T ∈ BoundedIntertwiners B π j2, ∀ b, T b = (Φ b).1 u := by
  have nm : ∀ b, ‖(Φ b).1 u‖ = ‖u‖ * ‖b‖ := fun b => by
    have := congrArg norm (h2 b b u u)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  exact ⟨(homEv E π j1 u ∘ₗ Φ.toLinearMap).mkContinuous ‖u‖ fun b => (nm b).le, fun g b => h1 g b u, fun _ => rfl⟩
include h1 in
theorem model {f : Gen2 j1 j2} {ip} (P : FlathSmoothTensorDecomposition f π E ip) (W : π.E →ₗ[ℂ] ℂ) {u : E.E} (h0 : Lam j1 j2 W u ≠ 0) :
    ∃ (𝒲 : Submodule ℂ (G2 → ℂ)) (T : B.E →ₗ[ℂ] (G2 → ℂ)), IrrAdmFn 𝒲 ∧
      (∀ w, w ∈ 𝒲 ↔ ∃ j, w = fun g => Lam j1 j2 W u (UnitaryMultiplicityRepresentation f E π g j)) ∧
      (∀ b, IsOpen {g | B.ρ g b = b} → T b ∈ 𝒲 ∧ (T b = 0 → b = 0) ∧ ∀ g, T (B.ρ g b) = rt g (T b)) ∧
      ∀ w ∈ 𝒲, ∃ b, IsOpen {g | B.ρ g b = b} ∧ T b = w := by
  obtain ⟨𝒲, a, b⟩ := exists_function_model_of_functional P.adm P.irr h0
  let T : B.E →ₗ[ℂ] (G2 → ℂ) := LinearMap.pi fun g => W ∘ₗ (π.L (j2 g)).toLinearMap ∘ₗ homEv E π j1 u ∘ₗ Φ.toLinearMap
  have hT : ∀ b g, T b g = W (π.ρ (j2 g) ((Φ b).1 u)) := fun _ _ => rfl
  refine ⟨𝒲, T, a, b, fun x hx => ?_, fun w hw => ?_⟩
  · let j : JSp E π j1 j2 := ⟨(Φ x).1, (Φ x).2, mem_of_superset (hx.mem_nhds ((ur B).one x)) fun k hk u => by
      rw [← h1, show B.ρ k x = x from hk]⟩
    refine ⟨(b _).2 ⟨j, rfl⟩, fun z => ?_, fun g => funext fun k => ?_⟩
    · have := inj_of P.irr.2 (φ := LinearMap.pi fun g => Lam j1 j2 W u ∘ₗ UnitaryMultiplicityRepresentation f E π g) (fun e => h0 (by
        ext y; simpa using congrFun (DFunLike.congr_fun e y) 1))
        (ρ := fun g => LinearMap.funLeft ℂ ℂ (· * g)) (fun g y => funext fun k => by simp) (a₁ := j) (a₂ := 0)
        (z.trans (map_zero _).symm)
      exact Φ.map_eq_zero_iff.1 (Subtype.ext (congrArg (fun j : JSp E π j1 j2 => j.1) this))
    · rw [rt, hT, hT, h1, map_mul, π.mul]
  · obtain ⟨j, rfl⟩ := (b w).1 hw
    refine ⟨Φ.symm ⟨j.1, j.2.1⟩, ?_, funext fun g => by rw [hT, Φ.apply_symm_apply]; rfl⟩
    refine (congrArg IsOpen (Set.ext fun k => ⟨fun h => Φ.injective (Subtype.ext (ContinuousLinearMap.ext fun y => ?_)),
      fun h => Subtype.ext (ContinuousLinearMap.ext fun y => ?_)⟩)).mp (P.adm.1 j)
    · rw [h1, Φ.apply_symm_apply]; exact congrArg (fun j : JSp E π j1 j2 => j.1 y) h
    · have := h1 k (Φ.symm ⟨j.1, j.2.1⟩) y
      rw [show B.ρ k _ = _ from h, Φ.apply_symm_apply] at this
      exact this.symm
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
  (hσ : IsCusp m σ) (ψ : GlobalAddCharacter F S0)
theorem contains_of {G : Type} [Group G] [TopologicalSpace G] {A : URep G} {j : G →* GA F S0 n} {S}
    (hS : S ∈ BoundedIntertwiners A (ur (piS hσ)) j) {a} (h0 : S a ≠ 0) (hX : S a ∈ CuspEmbeddingRange hσ) : Contains m σ A j := by
  obtain ⟨c, -, hc⟩ := hom_inner hS hS
  have e : ∃ φ, iS hσ φ = S a := hX
  refine e.elim fun φ e => ?_
  have a0 : a ≠ 0 := fun z => h0 (by rw [z, map_zero])
  have p : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 a0
  have q : (‖S a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  refine ⟨φ, φ.2, ((‖S a‖ / ‖a‖ : ℝ) : ℂ) • a, smul_ne_zero (by push_cast; exact div_ne_zero q p) a0, fun g => ?_⟩
  have k := inner_translate_cuspEmbedding_eq_integral hσ φ φ (j g) 1
  simp only [map_one, mul_one] at k
  have k2 := hc a a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k2
  simp only [Complex.coe_algebraMap] at k2
  rw [← k, e]
  refine ((congrArg _ (hS g a).symm).trans (hc _ _)).trans ?_
  simp only [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast; field_simp
  rw [k2]; ring
theorem exI (hn : 1 ≤ n) : ∃ (E : URep (ArchimedeanSymplecticGroup F n)) (j : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp), j.1 ≠ 0 :=
  (unitaryFlathProperty_holds _ _ _ _ flI (piS hσ) m.μ (compactApproximateIdentity₂ hn hσ)).1.imp fun E hE =>
    ((Submodule.ne_bot_iff _).1 hE).elim fun T h => ⟨⟨T, h.1⟩, h.2⟩
theorem memI (hn : 1 ≤ n) {E : URep (ArchimedeanSymplecticGroup F n)} (j : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) {u} (hu : IsKFiniteVector₂ (ur E) (ArchimedeanMaximalCompactSp F n) u) :
    j.1 u ∈ CuspEmbeddingRange hσ :=
  (smooth_of hn hσ (hu.map (π' := ur (piS hσ)) j.1.toLinearMap (by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (j.2.1 k u).symm⟩)) (j.2.2.mono fun _ h => h u)).imp fun _ h => h.1
theorem isCompact_KI : IsCompact (ArchimedeanMaximalCompactSp F n : Set (ArchimedeanSymplecticGroup F n)) := isCompact_univ_pi fun _ => Kre_compact
include hσ in
open Classical in
theorem cont_re (hn : 1 ≤ n) (w) : ∃ E, Contains m σ E (realPlaceEmbeddingSp w) := by
  obtain ⟨E, j, j0⟩ := exI hσ hn
  obtain ⟨B, T, b, h1, h2, h3⟩ := factor isCompact_KI (admissible_symplectic_real_pi _ n) E (MonoidHom.mulSingle (fun _ => Sp n ℝ) w)
    (continuous_mulSingle (A := fun _ => Sp n ℝ) w) (Kre n) Kre_compact (ArchimedeanMaximalCompactSp F n ⊓ (Pi.evalMonoidHom (fun _ => Sp n ℝ) w).ker)
    (isCompact_KI.inter_right (isClosed_eq (continuous_apply w) continuous_const))
    (fun a b => (mul_mulSingle_comm_of_eq_one (G := fun _ => Sp n ℝ) (k := w) (h := b.1) b.2.2 a).symm) fun k hk => ⟨k w, hk w trivial, Function.update k w 1,
      ⟨fun i _ => by
        by_cases e : i = w
        · subst e; simp
        · simpa [e] using hk i trivial, by simp⟩, funext fun i => by
        by_cases e : i = w
        · subst e; simp
        · simp [e]⟩
  exact ⟨B, contains_of hσ (j := archimedeanInclusionSp.comp (MonoidHom.mulSingle _ w)) (S := j.1 ∘L T)
    (fun g u => (congrArg j.1 (h1 g u)).trans (j.2.1 _ _)) (fun e => j0 (hom_zero j.2.1 h2 e)) (memI hσ hn j h3)⟩
def localEmbeddingSp (v : S0) : Sp n (Fv F v.1) →* GA F S0 n := MonoidHom.mk' (jS v) (jS_map_mul v)
def localProjectionSp (v : S0) : GA F S0 n →* Sp n (Fv F v.1) := MonoidHom.mk' (fun g => g.1.2 v) fun _ _ => rfl
theorem eval_localEmbedding (v : S0) (g : Sp n (Fv F v.1)) : localProjectionSp v (localEmbeddingSp v g) = g := by simp [localProjectionSp, localEmbeddingSp, jS]
theorem isLocalProductRight_localProjectionSp (v : S0) : Fl (localProjectionSp (n := n) v).ker.subtype (localEmbeddingSp v) where
  c1 := continuous_subtype_val
  c2 := continuous_sPlaceEmbeddingSp v
  comm a b := by
    classical
    exact Prod.ext (Prod.ext (by simp [localEmbeddingSp, jS]) (mul_mulSingle_comm_of_eq_one (G := fun v : S0 => Sp n (Fv F v.1)) a.2 b)) (by simp [localEmbeddingSp, jS])
  surj h := ⟨⟨h * (localEmbeddingSp v (localProjectionSp v h))⁻¹, by simp [eval_localEmbedding]⟩, localProjectionSp v h, by simp⟩
  lg := hasCompactOpenSubgroupBasis_local v.1
  nb J Jo := mem_of_superset ((Jo.preimage (f := fun h : GA F S0 n => h.1.2 v) (by fun_prop)).mem_nhds J.one_mem)
    fun h hh => ⟨⟨h * (localEmbeddingSp v (localProjectionSp v h))⁻¹, by simp [eval_localEmbedding]⟩, localProjectionSp v h, hh, by simp⟩
theorem mem_Sm_jv_of_mem_Sm_jF (v : S0) {x} (h : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : x ∈ OpenFixedVectors (ur (piS hσ)) (localEmbeddingSp v) := by
  classical
  exact (((continuous_mulSingle (A := fun v : S0 => Sp n (Fv F v.1)) v).prodMk
    (continuous_const (y := (1 : FiniteAdelicSymplecticGroup F S0 n)))).tendsto' 1 1 (by simp [Prod.mk_one_one])).eventually h
theorem IsKFiniteAndSmooth.smF {x} (h : IsKFiniteAndSmooth hσ x) : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp := by
  have := nss lgS ((ur (piS hσ)).comp (jR.comp (MonoidHom.inr _ _)) (flR.c1.comp (Continuous.prodMk_right 1)))
    (K := Subgroup.pi Set.univ fun v : S0 => Kv n v.1)
    ((isOpen_set_pi Set.finite_univ fun v _ => isOpen_Kv).mem_nhds fun _ _ => one_mem _) (x := x)
    (h.1.map (π' := (ur (piS hσ)).comp (jR.comp (MonoidHom.inr _ _)) (flR.c1.comp (Continuous.prodMk_right 1)))
      LinearMap.id fun k hk => ⟨_, ⟨(1, k), ⟨fun w => one_mem _, fun v => hk v trivial, one_mem _⟩, rfl⟩, rfl⟩)
  refine (this.prod_nhds h.2).mono fun k hk => ?_
  rw [show nonarchimedeanInclusionSp k = jR (1, k.1) * finiteAdelicInclusionSp k.2 by simp [nonarchimedeanInclusionSp]; rfl, (ur (piS hσ)).mul]
  exact (congrArg _ hk.2).trans hk.1
theorem gen_sm' (hg : Generic ψ m σ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (lg : HasCompactOpenSubgroupBasis G) (j : G →* GA F S0 n) (jc0 : Continuous j) :
    ∃ φ : σ, iS hσ φ ∈ OpenFixedVectors (ur (piS hσ)) j ∧ Wφ ψ m φ.1 1 ≠ 0 := by
  obtain ⟨φ, hφ, h0⟩ := hg
  have p := norm_pos_iff.2 h0
  have c0 := (hσ.1.1 hφ).1
  have c : Continuous fun k => Wφ ψ m φ (j k) := (WhittakerL2Bounds.W_cont ψ m c0).comp jc0
  obtain ⟨J, Jo, Jc, hJ⟩ := lg {k | ‖Wφ ψ m φ (j k) - Wφ ψ m φ 1‖ ≤ ‖Wφ ψ m φ 1‖ / 2}
    (((c.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity))
  have : CompactSpace J := isCompact_iff_compactSpace.1 Jc
  borelize ↥J
  let ν : Measure J := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have jc : Continuous fun k : J => j k := jc0.comp continuous_subtype_val
  have lb := E2.lb (α := fun _ => (1 : ℂ)) jc (.of_compactSpace _) c0
  refine ⟨⟨_, WhittakerL2Bounds.conv_mem (ν := ν) m.fd jc.measurable (integrable_const _) lb hσ.1 hφ⟩, ?_, fun e => ?_⟩
  · refine mem_of_superset (Jo.mem_nhds J.one_mem) fun k hk =>
      (cuspEmbedding_rightTranslate hσ _ _).trans (congrArg _ (Subtype.ext (funext fun g => ?_)))
    show ∫ x : J, 1 * φ (g * j k * j x) ∂ν = ∫ x : J, 1 * φ (g * j x) ∂ν
    refine .trans ?_ (integral_mul_left_eq_self (fun x : J => 1 * φ (g * j x)) ⟨k, hk⟩)
    simp only [Subgroup.coe_mul, map_mul, mul_assoc]
  · have e : Wφ ψ m (WhittakerL2Bounds.conv ν (fun k : J => j k) (fun _ => 1) φ) 1 = 0 := e
    rw [WhittakerL2Bounds.W_conv ψ m jc.measurable (integrable_const _) c0 lb] at e
    have := near (μ := ν) (a := fun _ => 1) (integrable_const _) (fun _ => zero_le_one) (by simp)
      (f := fun k : J => Wφ ψ m φ (j k)) (by
        simp only [Complex.ofReal_one, one_smul]
        exact (c.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun k _ => hJ k.2
    simp only [one_mul, Complex.ofReal_one, one_smul] at this e
    rw [e, zero_sub, norm_neg] at this
    linarith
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
section abs
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {E : URep G1}
theorem exists_hom_apply_ne_zero_and_mem {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {ip} (P : FlathSmoothTensorDecomposition f π E ip) {X : Submodule ℂ π.E}
    (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors π j2) (x0 : x ≠ 0) {B : URep G2}
    (Φ : B.E ≃ₗ[ℂ] BoundedIntertwiners E π j1) (h1 : ∀ h b u, (Φ (B.ρ h b)).1 u = π.ρ (j2 h) ((Φ b).1 u))
    (h2 : ∀ b b' u u', ⟪(Φ b).1 u, (Φ b').1 u'⟫_ℂ = ⟪b, b'⟫_ℂ * ⟪u, u'⟫_ℂ) :
    ∃ T ∈ BoundedIntertwiners B π j2, ∃ b, T b ≠ 0 ∧ T b ∈ X := by
  obtain ⟨N, e, -, s, k⟩ := good lg P X (fun h => hX _) hx sm
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s.trans_ne x0)
  obtain ⟨T, a, b⟩ := phi_hom Φ h1 h2 (adjoint (e i).1 x)
  refine ⟨T, a, Φ.symm ⟨(e i).1, (e i).2.1⟩, ?_, ?_⟩ <;> rw [b, Φ.apply_symm_apply]
  exacts [h, k i _]
theorem functional_translate_mul_mem_of_rightInvariant {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {ip} (P : FlathSmoothTensorDecomposition f π E ip) {X : Submodule ℂ π.E}
    (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors π j2) {W : π.E →ₗ[ℂ] ℂ}
    {Λ : JSp E π j1 j2 →ₗ[ℂ] ℂ} (l : ∀ u, Good j1 j2 X u → ∃ c : ℂ, Lam j1 j2 W u = c • Λ)
    (S : Submodule ℂ (G2 → ℂ)) (hS : ∀ j, (fun h => Λ (UnitaryMultiplicityRepresentation f E π h j)) ∈ S) (r : IsRightInvariantSpace S) (g₀ : H) :
    (fun h => W (π.ρ (j2 h * g₀) x)) ∈ S := by
  obtain ⟨a, b, rfl⟩ := f.surj g₀
  convert r b _ (functional_translate_mem_of_multiplicityRep lg P hX hx sm l a S hS) using 2 with h
  rw [rt, map_mul j2, ← mul_assoc, ← f.comm, mul_assoc]
theorem place [IsTopologicalGroup H] [MeasurableSpace H] [OpensMeasurableSpace H] {μ : Measure H}
    [IsFiniteMeasureOnCompacts μ] (f : Fl j1 j2) (π : URep H) (hc : CompactApproximateIdentity (ur π) μ) {X : Submodule ℂ π.E}
    (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors (ur π) j2) (x0 : x ≠ 0) :
    ∃ B : URep G2, (∃ T ∈ BoundedIntertwiners B (ur π) j2, ∃ b, T b ≠ 0 ∧ T b ∈ X) ∧ ∀ (W : π.E →ₗ[ℂ] ℂ) (N : Set G2) (χ : G2 → ℂ),
      LocalWhittakerUniqueness N χ → (∀ a ∈ N, ∀ x ∈ X, W (π.ρ (j2 a) x) = χ a * W x) → ∀ y ∈ X, y ∈ OpenFixedVectors (ur π) j2 → W y ≠ 0 →
      ∃ (𝒲 : Submodule ℂ (G2 → ℂ)) (T : B.E →ₗ[ℂ] (G2 → ℂ)), IsWhittakerModel N χ 𝒲 ∧
      (∀ x ∈ X, x ∈ OpenFixedVectors (ur π) j2 → ∀ g₀, (fun h => W (π.ρ (j2 h * g₀) x)) ∈ 𝒲) ∧
      (∀ b, IsOpen {g | B.ρ g b = b} → T b ∈ 𝒲 ∧ (T b = 0 → b = 0) ∧ ∀ g, T (B.ρ g b) = rt g (T b)) ∧
      ∀ w ∈ 𝒲, ∃ b, IsOpen {g | B.ρ g b = b} ∧ T b = w := by
  obtain ⟨⟨E, hE⟩, h⟩ := unitaryFlathProperty_holds G1 G2 j1 j2 f π μ hc
  obtain ⟨ip, P⟩ := h E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds G1 G2 j1 j2 f.toGen2 π E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  refine ⟨B, exists_hom_apply_ne_zero_and_mem f.lg P hX hx sm x0 Φ h1 h2, fun W N χ lu hW y hy sy y0 => ?_⟩
  obtain ⟨u, hu, u0⟩ := exists_inducedFunctional_ne_zero f.lg P hX hy sy y0
  have wh : ∀ u : E.E, Good (π := ur π) j1 j2 X u → ∀ a ∈ N, ∀ j, Lam (π := ur π) j1 j2 W u
      (UnitaryMultiplicityRepresentation f.toGen2 E (ur π) a j) = χ a * Lam (π := ur π) j1 j2 W u j := fun u hu a ha j => hW a ha _ (hu j)
  obtain ⟨𝒲, T, a, b, c, d⟩ := model Φ h1 P W u0
  refine ⟨𝒲, T, ⟨a, fun w hw x hx g => ?_⟩, fun x hx sx => functional_translate_mul_mem_of_rightInvariant f.lg P hX hx sx (fun u' hu' =>
    lu _ _ P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ _ _ (wh u hu) (wh u' hu') u0) 𝒲 (fun j => (b _).2 ⟨j, rfl⟩) a.1, c, d⟩
  obtain ⟨j, rfl⟩ := (b w).1 hw
  exact (congrArg _ (LB.pi_mul _ _ _)).trans (wh u hu x hx _)
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
  (hσ : IsCusp m σ) (ψ : GlobalAddCharacter F S0)
theorem at_eq (v : S0) {g : Sp n (Fv F v.1)} {h : GA F S0 n} (a : AutomorphicRepresentationsGL.Sp.At v.1 g h) : h = localEmbeddingSp v g := by
  classical
  refine Prod.ext (Prod.ext a.1 (funext fun w => ?_)) (finiteAdelicSp_ext fun w => ?_)
  · show _ = Pi.mulSingle (M := fun v : S0 => Sp n (Fv F v.1)) v g w
    rcases a.2.1 w with ⟨e, k⟩ | ⟨e, k⟩
    · obtain rfl : w = v := Subtype.ext k
      rw [Pi.mulSingle_eq_same]; exact eq_of_heq e
    · rw [e, Pi.mulSingle_eq_of_ne fun z => k (congrArg _ z)]
  · rcases a.2.2 w with ⟨e, k⟩ | ⟨e, k⟩
    · exact (w.2 (k ▸ v.2)).elim
    · exact e.trans (spMap_one _).symm
theorem exists_smooth_cuspVector_ne_zero (hn : 1 ≤ n) : ∃ x ∈ CuspEmbeddingRange hσ, x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp ∧ x ≠ 0 := by
  obtain ⟨E, j, j0⟩ := exI hσ hn
  obtain ⟨u, u0, hu⟩ := ex_kf E _ isCompact_KI
  exact ⟨j.1 u, memI hσ hn j hu, j.2.2.mono fun _ h => h u, fun e => j0 (hom_zero j.2.1 u0 e)⟩
theorem whittakerFunctional_local_unipotent_translate (hn : 1 ≤ n) (v : S0) : ∀ a ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∀ x ∈ CuspEmbeddingRange hσ,
    W0 hσ ψ ((ur (piS hσ)).ρ (localEmbeddingSp v a) x) = (ψ.ψS v (genericCharacterArg 2⁻¹ a) : ℂ)⁻¹ * W0 hσ ψ x := fun a ha x hx => by
  classical
  refine (whittakerFunctional_unipotent_translate hσ ψ hn hx (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => one_mem _, fun w => ?_, one_mem _⟩)).trans
    (congrArg (fun z => z⁻¹ * W0 hσ ψ x) (ψ.genericCharacter_sPlaceEmbeddingSp v a))
  show Pi.mulSingle (M := fun v : S0 => Sp n (Fv F v.1)) v a w ∈ _
  by_cases e : w = v
  · subst e; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
theorem place_v (hn : 1 ≤ n) (v : S0) : ∃ B : URep (Sp n (Fv F v.1)), Contains m σ B (jS v) ∧ (Generic ψ m σ →
      ∃ (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (T : B.E →ₗ[ℂ] (Sp n (Fv F v.1) → ℂ)), IsWhittakerModel₂ (ψ.ψS v) 𝒲 ∧
      (∀ x ∈ CuspEmbeddingRange hσ, x ∈ OpenFixedVectors (ur (piS hσ)) (localEmbeddingSp v) → ∀ g₀, (fun h => W0 hσ ψ ((ur (piS hσ)).ρ (localEmbeddingSp v h * g₀) x)) ∈ 𝒲) ∧
      (∀ b, IsOpen {g | B.ρ g b = b} → T b ∈ 𝒲 ∧ (T b = 0 → b = 0) ∧ ∀ g, T (B.ρ g b) = rt g (T b)) ∧
      ∀ w ∈ 𝒲, ∃ b, IsOpen {g | B.ρ g b = b} ∧ T b = w) := by
  refine (exists_smooth_cuspVector_ne_zero hσ hn).elim fun x hx => ?_
  have pl := place (isLocalProductRight_localProjectionSp v) (piS hσ) (compactApproximateIdentity₂ hn hσ) (X := CuspEmbeddingRange hσ) (rtX hσ) hx.1 (mem_Sm_jv_of_mem_Sm_jF hσ v hx.2.1) hx.2.2
  refine pl.imp fun B hB => ⟨?_, fun hg => ?_⟩
  · exact hB.1.elim fun T hT => hT.2.elim fun b hb => contains_of hσ (j := localEmbeddingSp v) hT.1 hb.1 hb.2
  refine (gen_sm' hσ ψ hg (hasCompactOpenSubgroupBasis_local v.1) (localEmbeddingSp v) (continuous_sPlaceEmbeddingSp v)).elim fun φ hφ => ?_
  have b : W0 hσ ψ (iS hσ φ) ≠ 0 := by
    have b := hφ.2
    rwa [← whittakerFunctional_translate_cuspEmbedding hσ, UnitaryContinuousRep.one] at b
  have lu : LocalWhittakerUniqueness (unipotentRadicalSp (wtB n) (Fv F v.1) : Set (Sp n (Fv F v.1))) fun a => (ψ.ψS v (genericCharacterArg 2⁻¹ a) : ℂ)⁻¹ :=
    GelfandKazhdan.whittakerUniqueSp_holds v.1 n _ (ψ.cont v) (ψ.neS v)
  exact hB.2 (W0 hσ ψ) _ _ lu (whittakerFunctional_local_unipotent_translate hσ ψ hn v) _ (cuspEmbedding_mem_range hσ φ) hφ.1 b
theorem whittakerComponent_of_mem_model (v : S0) {𝒲} (h : IsWhittakerModel₂ (ψ.ψS v) 𝒲) (h' : ∀ x ∈ CuspEmbeddingRange hσ, x ∈ OpenFixedVectors (ur (piS hσ)) (localEmbeddingSp v) → ∀ g₀,
    (fun h => W0 hσ ψ ((ur (piS hσ)).ρ (localEmbeddingSp v h * g₀) x)) ∈ 𝒲) : AutomorphicRepresentationsGL.Sp.IsWhittakerComponent ψ m σ v.1 𝒲 := by
  refine ⟨by rw [AutomorphicRepresentationsGL.Sp.locPsi, dif_pos v.2]; exact h, fun φ hφ kf j hj g₀ => ?_⟩
  have := h' _ (cuspEmbedding_mem_range hσ ⟨φ, hφ⟩) (mem_Sm_jv_of_mem_Sm_jF hσ v (((isKFiniteAndSmooth_cuspEmbedding_iff hσ ⟨φ, hφ⟩).2 kf).smF hσ)) g₀
  obtain rfl : j = fun g => localEmbeddingSp v g := funext fun g => at_eq v (hj g)
  exact (funext fun g => whittakerFunctional_translate_cuspEmbedding hσ ψ ⟨φ, hφ⟩ (localEmbeddingSp v g * g₀)) ▸ this
end GlobalFlathSymplectic
open GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem flath_semilocal_symplectic (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) : AutomorphicRepresentationsGL.Sp.FlathWhittakerSp ψ m := fun σ hσ =>
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  ⟨cont_re hσ hn, fun v => (place_v hσ ψ hn v).imp fun B hB => ⟨hB.1, fun hg => (hB.2 hg).imp fun 𝒲 h =>
    h.imp fun T h => ⟨whittakerComponent_of_mem_model hσ ψ v h.1 h.2.1, fun b hb => h.2.2.1 b ((tSm F n v.1 B b).1 hb),
      fun W hW => (h.2.2.2 W hW).imp fun b hb => ⟨(tSm F n v.1 B b).2 hb.1, hb.2⟩⟩⟩⟩
end LocalHarmonicAnalysis
end
end
section
end
