import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.KFiniteCuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductLemma
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.WhittakerFunctions
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
section
open NumberField IsDedekindDomain
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable (S0 n) in
def rpG : RestrictedProductData (Pf F S0) (fun v => Sp n (Fv F v.1)) (FiniteAdelicSymplecticGroup F S0 n) where
  Kc v m := Kvc n v.1 m
  CompactOpenSubgroupIsOpen _ := Kvc_open
  CompactOpenSubgroupIsCompact _ := Kvc_compact
  CompactOpenSubgroupBasis _ _ := exists_Kvc
  ev v := ⟨⟨spMap (finiteAdeleEval v), spMap_one _⟩, spMap_mul _⟩
  ev_cont v := spMap_cont (continuous_finiteAdeleEval v)
  emb := finitePlaceEmbeddingSp
  emb_cont := continuous_finitePlaceEmbeddingSp
  ev_emb := eval_finitePlaceEmbeddingSp_self
  ev_ne v v' g h := eval_finitePlaceEmbeddingSp_of_ne h g
  ext _ _ := finiteAdelicSp_ext
  ae h := by simp only [Kvc_zero]; exact eventually_spMap_evf_mem_Kv h
  box_cpt := isCompact_adelicCongruenceSp
  box_open _ := isOpen_adelicCongruenceSp
  basis _ := exists_adelicCongruenceSp_subset_of_nhds_one
abbrev LocalBorelUnipotentSet (n : ℕ) (v : Pf F S0) : Set (Sp n (Fv F v.1)) := unipotentRadicalSp (wtB n) (Fv F v.1)
abbrev χG (ψ : GlobalAddCharacter F S0) (n : ℕ) (v : Pf F S0) (u : Sp n (Fv F v.1)) : ℂ := (ψ.loc v (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹
theorem sph_iff {v : Pf F S0} {W} : Sph ((rpG S0 n).Kc v 0) W ↔ IsNormalizedSphericalSp W := by
  show Sph (Kvc n v.1 0) W ↔ _
  rw [Kvc_zero]; rfl
theorem pure_iff {𝒲 W} : (rpG S0 n).Pure 𝒲 W ↔ IsPureWhittakerTensorSp 𝒲 W := by simp only [RestrictedProductData.Pure, IsPureWhittakerTensorSp, sph_iff]
theorem span_eq (𝒲) : (rpG S0 n).Span 𝒲 = Submodule.span ℂ
    {P | ∃ W, IsPureWhittakerTensorSp 𝒲 W ∧ P = fun h : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)} := by
  simp only [RestrictedProductData.Span, pure_iff]; rfl
theorem exists_vector_whittaker_eq_finprod_symplectic (ψ : GlobalAddCharacter F S0) {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (FiniteAdelicSymplecticGroup F S0 n) Y}
    (a : Admis τ) (i : Irred τ) (u : IsUnitarizableSmooth τ) {Λ : Y →ₗ[ℂ] ℂ} (h : (rpG S0 n).IsWhittakerAtEveryPlace (LocalBorelUnipotentSet n) (χG ψ n) τ Λ) (h0 : Λ ≠ 0) :
    (∀ Λ', (rpG S0 n).IsWhittakerAtEveryPlace (LocalBorelUnipotentSet n) (χG ψ n) τ Λ' → ∃ c : ℂ, Λ' = c • Λ) ∧
    (∃ 𝒰, (∀ v, IsWhittakerModel₂ (ψ.loc v) (𝒰 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, IsNormalizedSphericalSp W) ∧
      ∀ y, (fun h => Λ (τ h y)) ∈ (rpG S0 n).Span 𝒰) ∧
    ∀ 𝒰, (∀ v, IrrAdmFn (𝒰 v)) → (∀ y, (fun h => Λ (τ h y)) ∈ (rpG S0 n).Span 𝒰) → ∀ W, IsPureWhittakerTensorSp 𝒰 W →
      ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (spMap (finiteAdeleEval v) h) := by
  have := RestrictedProductData.restrictedProductWhittakerUniqueness_holds (rpG S0 n) (LocalBorelUnipotentSet n) (χG ψ n) (fun v => GelfandKazhdan.whittakerUniqueSp_holds v.1 n _ (ψ.loc_cont v) (ψ.ne v))
    ((GlobalWeilRepresentation.ae_good ψ).mono fun v hv => by
      show SphOne _ _ (Kvc n v.1 0)
      rw [Kvc_zero]; exact GelfandKazhdan.sphOneSp v.1 n _ hv) Y τ a i u Λ h h0
  simp only [sph_iff, pure_iff] at this
  exact this
section abs
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {E : URep G1}
variable (j1 j2) in
def Lam (W : π.E →ₗ[ℂ] ℂ) (u : E.E) : JSp E π j1 j2 →ₗ[ℂ] ℂ := W ∘ₗ (OpenFixedVectors π j2).subtype ∘ₗ (bJ E π j1 j2).flip u
theorem lam_ap (W : π.E →ₗ[ℂ] ℂ) (u : E.E) (j : JSp E π j1 j2) : Lam j1 j2 W u j = W (j.1 u) := rfl
theorem multiplicityRep_apply (f : Gen2 j1 j2) (h) (j : JSp E π j1 j2) (u) : (UnitaryMultiplicityRepresentation f E π h j).1 u = π.ρ (j2 h) (j.1 u) := rfl
variable (j1 j2) in
def Good (X : Submodule ℂ π.E) (u : E.E) : Prop := ∀ j : JSp E π j1 j2, j.1 u ∈ X
theorem Good.rt {X : Submodule ℂ π.E} (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {u : E.E} (h : Good j1 j2 X u) (g) :
    Good j1 j2 X (E.ρ g u) := fun j => by rw [j.2.1]; exact hX _ _ (h j)
theorem inducedFunctional_translate (f : Gen2 j1 j2) (W : π.E →ₗ[ℂ] ℂ) (u : E.E) (g h j) :
    Lam j1 j2 W (E.ρ g u) (UnitaryMultiplicityRepresentation f E π h j) = W (π.ρ (j1 g * j2 h) (j.1 u)) := by
  rw [lam_ap, multiplicityRep_apply, j.2.1, f.comm, π.mul]
theorem dec {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {ip} (P : FlathSmoothTensorDecomposition f π E ip) {X : Submodule ℂ π.E}
    (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors π j2) :
    ∃ (N : ℕ) (e : Fin N → JSp E π j1 j2), (∀ a, Good j1 j2 X (adjoint (e a).1 x)) ∧ ∀ (W : π.E →ₗ[ℂ] ℂ) g h,
      W (π.ρ (j1 g * j2 h) x) = ∑ a, Lam j1 j2 W (E.ρ g (adjoint (e a).1 x)) (UnitaryMultiplicityRepresentation f E π h (e a)) := by
  obtain ⟨N, e, -, s, k⟩ := good lg P X (fun h => hX _) hx sm
  refine ⟨N, e, k, fun W g h => ?_⟩
  simp only [inducedFunctional_translate]
  rw [← map_sum, ← map_sum, s]
variable {f : Gen2 j1 j2} (lg : HasCompactOpenSubgroupBasis G2) {ip} (P : FlathSmoothTensorDecomposition f π E ip) {X : Submodule ℂ π.E}
  (hX : ∀ g, ∀ x ∈ X, π.ρ g x ∈ X) {x} (hx : x ∈ X) (sm : x ∈ OpenFixedVectors π j2) {W : π.E →ₗ[ℂ] ℂ}
include lg P hX hx sm
theorem exists_inducedFunctional_ne_zero (h : W x ≠ 0) : ∃ u : E.E, Good j1 j2 X u ∧ Lam j1 j2 W u ≠ 0 := by
  obtain ⟨N, e, k, s⟩ := dec lg P hX hx sm
  have := s W 1 1
  rw [map_one, map_one, mul_one, π.one] at this
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.symm.trans_ne h)
  exact ⟨_, (k i).rt hX 1, fun z => h (by rw [z]; rfl)⟩
variable {Λ : JSp E π j1 j2 →ₗ[ℂ] ℂ} (l : ∀ u, Good j1 j2 X u → ∃ c : ℂ, Lam j1 j2 W u = c • Λ)
include l
theorem functional_translate_mem_of_multiplicityRep (g) (S : Submodule ℂ (G2 → ℂ)) (hS : ∀ j, (fun h => Λ (UnitaryMultiplicityRepresentation f E π h j)) ∈ S) :
    (fun h => W (π.ρ (j1 g * j2 h) x)) ∈ S := by
  obtain ⟨N, e, k, s⟩ := dec lg P hX hx sm
  choose z hz using fun a => l _ ((k a).rt hX g)
  have : (fun h => W (π.ρ (j1 g * j2 h) x)) = ∑ a, z a • fun h => Λ (UnitaryMultiplicityRepresentation f E π h (e a)) := funext fun h => by
    rw [s]; simp [hz]
  rw [this]
  exact S.sum_mem fun a _ => S.smul_mem _ (hS _)
theorem abs2 (j : JSp E π j1 j2) (h0) (S : Submodule ℂ π.E) (hS : ∀ e : JSp E π j1 j2, j.1 (adjoint e.1 x) ∈ S) :
    ∃ y ∈ X ⊓ S, ∀ g h, W (π.ρ (j1 g * j2 h) y) = W (π.ρ (j1 g * j2 h0) x) * Λ (UnitaryMultiplicityRepresentation f E π h j) := by
  obtain ⟨N, e, k, s⟩ := dec lg P hX hx sm
  refine ⟨∑ a, Λ (UnitaryMultiplicityRepresentation f E π h0 (e a)) • j.1 (adjoint (e a).1 x),
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ⟨k a j, hS _⟩, fun g h => ?_⟩
  choose z hz using fun a => l _ ((k a).rt hX g)
  simp only [map_sum, map_smul, s, ← inducedFunctional_translate f, hz, Finset.sum_mul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring
end abs
variable {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
  (hσ : IsCusp m σ) (ψ : GlobalAddCharacter F S0) {E : URep (SAdicSymplecticGroup F S0 n)}
def GlobalWhittakerFunctional₂ : σ →ₗ[ℂ] ℂ where
  toFun φ := Wφ ψ m φ.1 1
  map_add' a b := WhittakerL2Bounds.W_add ψ m (hσ.1.1 a.2).1 (hσ.1.1 b.2).1 1
  map_smul' c a := WhittakerL2Bounds.W_smul ψ m c 1
theorem exists_whittakerFunctional_cuspEmbedding : ∃ W : (ur (piS hσ)).E →ₗ[ℂ] ℂ, ∀ φ g, W ((ur (piS hσ)).ρ g (iS hσ φ)) = Wφ ψ m φ.1 g :=
  ⟨GlobalWhittakerFunctional₂ hσ ψ ∘ₗ rep hσ, fun φ g => by
    refine (congrArg (GlobalWhittakerFunctional₂ hσ ψ) ((congrArg (rep hσ) (cuspEmbedding_rightTranslate hσ g φ)).trans (rep_j hσ _))).trans ?_
    show Wφ ψ m (rt g φ.1) 1 = _
    simp only [Wφ, rt, mul_one]⟩
def W0 : (ur (piS hσ)).E →ₗ[ℂ] ℂ := (exists_whittakerFunctional_cuspEmbedding hσ ψ).choose
theorem whittakerFunctional_translate_cuspEmbedding (φ g) : W0 hσ ψ ((ur (piS hσ)).ρ g (iS hσ φ)) = Wφ ψ m φ.1 g := (exists_whittakerFunctional_cuspEmbedding hσ ψ).choose_spec φ g
attribute [irreducible] W0
theorem whittakerFunctional_translate_mul_cuspEmbedding (φ g h) : W0 hσ ψ ((ur (piS hσ)).ρ (jR g * finiteAdelicInclusionSp h) (iS hσ φ)) = Wφ ψ m φ.1 (g, h) := by
  rw [whittakerFunctional_translate_cuspEmbedding]; simp
abbrev CuspEmbeddingRange : Submodule ℂ (ur (piS hσ)).E := LinearMap.range (iS hσ)
theorem rtX : ∀ g, ∀ x ∈ CuspEmbeddingRange hσ, (ur (piS hσ)).ρ g x ∈ CuspEmbeddingRange hσ := translate_mem_range_cuspEmbedding hσ
theorem cuspEmbedding_mem_range (φ : σ) : iS hσ φ ∈ CuspEmbeddingRange hσ := ⟨φ, rfl⟩
theorem whittakerFunctional_unipotent_translate (hn : 1 ≤ n) {x} (hx : x ∈ CuspEmbeddingRange hσ) {a} (ha : a ∈ adelicUnipotentRadicalSp S0 (wtB n)) :
    W0 hσ ψ ((ur (piS hσ)).ρ a x) = (ψ.N a)⁻¹ * W0 hσ ψ x := by
  obtain ⟨φ, rfl⟩ := hx
  have := WhittakerL2Bounds.W_left ψ m (WhittakerFunctionals.inMeas_of m (inVol hn m)) (hσ.1.1 φ.2).2.1 ha 1
  rw [mul_one, ← whittakerFunctional_translate_cuspEmbedding hσ, ← whittakerFunctional_translate_cuspEmbedding hσ, map_one] at this
  exact this
theorem inducedFunctional_isWhittaker (hn : 1 ≤ n) {u : E.E} (hu : Good jR finiteAdelicInclusionSp (CuspEmbeddingRange hσ) u) :
    (rpG S0 n).IsWhittakerAtEveryPlace (LocalBorelUnipotentSet n) (χG ψ n) (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piS hσ))) (Lam jR finiteAdelicInclusionSp (W0 hσ ψ) u) := fun v x hx j => by
  refine (whittakerFunctional_unipotent_translate hσ ψ hn (hu j) (a := (1, finitePlaceEmbeddingSp v x))
    (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => one_mem _, fun _ => one_mem _, embG_mem_unipotentRadicalSp hx⟩)).trans ?_
  exact congrArg₂ (· * ·) (congrArg _ (ψ.genericCharacter_finitePlaceEmbeddingSp v x)) rfl
theorem cuspEmbedding_mem_smooth_iff_isOpen_stabilizer (φ : σ) : iS hσ φ ∈ OpenFixedVectors (ur (piS hσ)) finiteAdelicInclusionSp ↔ IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ.1 = φ.1} :=
  ⟨fun h => (finiteAdelicStabilizer φ.1).isOpen_of_mem_nhds (Eventually.mono h fun k hk =>
      congrArg Subtype.val (iS_inj hσ ((cuspEmbedding_rightTranslate hσ _ φ).symm.trans hk))),
    fun h => mem_of_superset (h.mem_nhds (funext fun g => congrArg φ.1 (mul_one g))) fun k hk =>
      (cuspEmbedding_rightTranslate hσ _ φ).trans (congrArg _ (Subtype.ext hk))⟩
include hσ in
theorem exists_smooth_whittaker_one_ne_zero_of_generic (hg : Generic ψ m σ) : ∃ φ : σ, IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ.1 = φ.1} ∧ Wφ ψ m φ.1 1 ≠ 0 := by
  obtain ⟨φ, hφ, h0⟩ := hg
  have p := norm_pos_iff.2 h0
  have c0 := (hσ.1.1 hφ).1
  have c : Continuous fun k => Wφ ψ m φ (finiteAdelicInclusionSp k) := (WhittakerL2Bounds.W_cont ψ m c0).comp flR.c2
  obtain ⟨J, Jo, Jc, hJ⟩ := lgf {k | ‖Wφ ψ m φ (finiteAdelicInclusionSp k) - Wφ ψ m φ 1‖ ≤ ‖Wφ ψ m φ 1‖ / 2}
    (((c.sub continuous_const).norm.tendsto' 1 0 (by simp [Prod.mk_one_one])).eventually_le_const (by positivity))
  have : CompactSpace J := isCompact_iff_compactSpace.1 Jc
  let ν : Measure J := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have jc : Continuous fun k : J => (finiteAdelicInclusionSp k : GA F S0 n) := flR.c2.comp continuous_subtype_val
  have lb := E2.lb (α := fun _ => (1 : ℂ)) jc (.of_compactSpace _) c0
  refine ⟨⟨_, WhittakerL2Bounds.conv_mem (ν := ν) m.fd jc.measurable (integrable_const _) lb hσ.1 hφ⟩, ?_, fun e => ?_⟩
  · refine ((finiteAdelicStabilizer _).isOpen_of_mem_nhds (mem_of_superset (Jo.mem_nhds J.one_mem) fun k hk => funext fun g => ?_))
    show ∫ x : J, 1 * φ (g * (1, k) * finiteAdelicInclusionSp x) ∂ν = ∫ x : J, 1 * φ (g * finiteAdelicInclusionSp x) ∂ν
    refine .trans ?_ (integral_mul_left_eq_self (fun x : J => 1 * φ (g * finiteAdelicInclusionSp x)) ⟨k, hk⟩)
    simp only [Subgroup.coe_mul, map_mul, mul_assoc]; rfl
  · have e : Wφ ψ m (WhittakerL2Bounds.conv ν (fun k : J => finiteAdelicInclusionSp k) (fun _ => 1) φ) 1 = 0 := e
    rw [WhittakerL2Bounds.W_conv ψ m jc.measurable (integrable_const _) c0 lb] at e
    have := near (μ := ν) (a := fun _ => 1) (integrable_const _) (fun _ => zero_le_one) (by simp)
      (f := fun k : J => Wφ ψ m φ (finiteAdelicInclusionSp k)) (by
        simp only [Complex.ofReal_one, one_smul]
        exact (c.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun k _ => hJ k.2
    simp only [one_mul, Complex.ofReal_one, one_smul] at this e
    rw [e, zero_sub, norm_neg] at this
    linarith
theorem ex_lam {ip} (P : FlathSmoothTensorDecomposition flR.toGen2 (ur (piS hσ)) E ip) (hg : Generic ψ m σ) :
    ∃ u : E.E, Good jR finiteAdelicInclusionSp (CuspEmbeddingRange hσ) u ∧ Lam jR finiteAdelicInclusionSp (W0 hσ ψ) u ≠ 0 := by
  obtain ⟨φ, a, b⟩ := exists_smooth_whittaker_one_ne_zero_of_generic hσ ψ hg
  refine exists_inducedFunctional_ne_zero lgf P (rtX hσ) (cuspEmbedding_mem_range hσ φ) ((cuspEmbedding_mem_smooth_iff_isOpen_stabilizer hσ φ).2 a) ?_
  rwa [← whittakerFunctional_translate_cuspEmbedding hσ, UnitaryContinuousRep.one] at b
theorem lam_fn {u : E.E} (hu : Good jR finiteAdelicInclusionSp (CuspEmbeddingRange hσ) u) (y : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) :
    ∃ φ : σ, IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ.1 = φ.1} ∧
      ∀ h, Lam jR finiteAdelicInclusionSp (W0 hσ ψ) u (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piS hσ)) h y) = Wφ ψ m φ.1 (1, h) := by
  have e : ∃ φ, iS hσ φ = y.1 u := hu y
  refine e.imp fun φ e => ⟨(cuspEmbedding_mem_smooth_iff_isOpen_stabilizer hσ φ).1 (by rw [e]; exact y.2.2.mono fun k hk => hk u), fun h => ?_⟩
  rw [lam_ap, multiplicityRep_apply, ← e]
  exact whittakerFunctional_translate_cuspEmbedding hσ ψ φ _
def KFiniteSmoothSubmodule : Submodule ℂ (ur (piS hσ)).E := KFiniteSubmodule (ur (piS hσ)) (jR '' WhittakerFunctionals.SemilocalMaximalCompact S0 n) ⊓ OpenFixedVectors (ur (piS hσ)) finiteAdelicInclusionSp
end GlobalFlathSymplectic
open GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem inFlath (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) : FlathFactorizationSp ψ m := fun σ hσ hg => by
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  obtain ⟨⟨E, hE⟩, h⟩ := exR hn hσ
  obtain ⟨ip, P⟩ := h E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨u, hu, h0⟩ := ex_lam hσ ψ P hg
  obtain ⟨l, ⟨𝒰, a, b, c⟩, -⟩ := exists_vector_whittaker_eq_finprod_symplectic ψ P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ (inducedFunctional_isWhittaker hσ ψ hn hu) h0
  refine ⟨𝒰, a, b, fun φ hφ o g' => ?_⟩
  have := functional_translate_mem_of_multiplicityRep lgf P (rtX hσ) (cuspEmbedding_mem_range hσ ⟨φ, hφ⟩) ((cuspEmbedding_mem_smooth_iff_isOpen_stabilizer hσ _).2 o) (fun u hu => l _ (inducedFunctional_isWhittaker hσ ψ hn hu)) g' _ c
  rw [funext (whittakerFunctional_translate_mul_cuspEmbedding hσ ψ ⟨φ, hφ⟩ g'), span_eq] at this
  exact this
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
namespace GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
  (hσ : IsCusp m σ) (ψ : GlobalAddCharacter F S0) {E : URep (SAdicSymplecticGroup F S0 n)}
theorem lam_span {𝒲} (hc : IsComp ψ m σ 𝒲) {u : E.E} (hu : Good jR finiteAdelicInclusionSp (CuspEmbeddingRange hσ) u) (y : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) :
    (fun h => Lam jR finiteAdelicInclusionSp (W0 hσ ψ) u (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piS hσ)) h y)) ∈ (rpG S0 n).Span 𝒲 := by
  refine (lam_fn hσ ψ hu y).elim fun φ e => ?_
  have := hc.2.2 _ φ.2 e.1 1
  rw [← span_eq, ← funext e.2] at this
  exact this
theorem mem_kFiniteSmoothSubmodule {x} : x ∈ KFiniteSmoothSubmodule hσ ↔ IsKFiniteAndSmooth hσ x := Iff.rfl
theorem mem_range_cuspEmbedding_iff {x} : x ∈ CuspEmbeddingRange hσ ↔ ∃ φ, iS hσ φ = x := Iff.rfl
theorem IsKFiniteAndSmooth.sm {x} (h : IsKFiniteAndSmooth hσ x) : x ∈ OpenFixedVectors (ur (piS hσ)) finiteAdelicInclusionSp := h.2
theorem change {ip} (P : FlathSmoothTensorDecomposition flR.toGen2 (ur (piS hσ)) E ip) {Λ : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp →ₗ[ℂ] ℂ}
    (l : ∀ u, Good jR finiteAdelicInclusionSp (CuspEmbeddingRange hσ) u → ∃ c : ℂ, Lam jR finiteAdelicInclusionSp (W0 hσ ψ) u = c • Λ) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp)
    (φ : σ) (kf : IsSmoothKFiniteSp φ.1) (h0) : ∃ φ' ∈ σ, IsSmoothKFiniteSp φ' ∧
      ∀ g h, Wφ ψ m φ' (g, h) = Wφ ψ m φ.1 (g, h0) * Λ (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piS hσ)) h j) := by
  have ks := (isKFiniteAndSmooth_cuspEmbedding_iff hσ φ).2 kf
  have k : ∀ e : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp, j.1 (ContinuousLinearMap.adjoint e.1 (iS hσ φ)) ∈ KFiniteSmoothSubmodule hσ :=
    fun e => (mem_kFiniteSmoothSubmodule hσ).2 (isKFiniteAndSmooth_intertwiner_apply hσ j (kf_adj hσ e ks))
  refine (abs2 lgf P (rtX hσ) (cuspEmbedding_mem_range hσ φ) (ks.sm hσ) l j h0 (KFiniteSmoothSubmodule hσ) k).elim fun y hy => ?_
  have k1 := Submodule.mem_inf.1 hy.1
  refine ((mem_range_cuspEmbedding_iff hσ).1 k1.1).elim fun φ' e => ?_
  subst e
  exact ⟨φ', φ'.2, (isKFiniteAndSmooth_cuspEmbedding_iff hσ φ').1 ((mem_kFiniteSmoothSubmodule hσ).1 k1.2), fun g h => (whittakerFunctional_translate_mul_cuspEmbedding hσ ψ φ' g h).symm.trans
    ((hy.2 g h).trans (congrArg (· * _) (whittakerFunctional_translate_mul_cuspEmbedding hσ ψ φ g h0)))⟩
end GlobalFlathSymplectic
open GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem whittakerFactorisation_symplectic {κ} (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : WhittakerFunctionals.WhittakerFactorisation ψ m σ0 := by
  intro σ 𝒲 h hc
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  have hσ := h.1
  refine ⟨fun WR W hR hW => ?_, fun φ => decay hn hσ⟩
  obtain ⟨φ, hφ, kf, h0, rfl⟩ := hR
  obtain ⟨⟨E, hE⟩, h'⟩ := exR hn hσ
  obtain ⟨ip, P⟩ := h' E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨u, hu, l0⟩ := ex_lam hσ ψ P h.2.1
  obtain ⟨l, -, o⟩ := exists_vector_whittaker_eq_finprod_symplectic ψ P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ (inducedFunctional_isWhittaker hσ ψ hn hu) l0
  obtain ⟨j, hj⟩ := o 𝒲 (fun v => (hc.1 v).1) (lam_span hσ ψ hc hu) W hW
  obtain ⟨φ', a, b, c⟩ := change hσ ψ P (fun u hu => l _ (inducedFunctional_isWhittaker hσ ψ hn hu)) j ⟨φ, hφ⟩ kf h0
  exact ⟨φ', a, b, fun g h => (c g h).trans (congrArg _ (hj h))⟩
end LocalHarmonicAnalysis
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
open NumberField AdelicSymplecticBasics EisensteinContinuation.N BoundedContinuousFunction GlobalFlathSymplectic
open ContinuousLinearMap (adjoint)
open scoped Matrix.Norms.Operator
section abs
variable {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] [LocallyCompactSpace G1]
  [T2Space G1] [SecondCountableTopology G1] [MeasurableSpace G1] [BorelSpace G1] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2] [MeasurableSpace G2]
  [BorelSpace G2]
theorem compactApproximateIdentity_of_JSp_ne_bot (π : UnitaryContinuousRep (G1 × G2)) (μ : Measure (G1 × G2)) [μ.IsHaarMeasure] (h : CompactApproximateIdentity π μ) (ν : Measure G1)
    [ν.IsHaarMeasure] {E : URep G1} (hE : JSp E π (MonoidHom.inl _ _) (MonoidHom.inr _ _) ≠ ⊥) :
    CompactApproximateIdentity (ur E) ν := fun U hU => by
  obtain ⟨j, ⟨j1, j2⟩, j0⟩ := (Submodule.ne_bot_iff _).1 hE
  obtain ⟨ν', _, rfl⟩ := haar_prod' μ ν
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := h _ (prod_mem_nhds hU j2)
  have ib := b1.integrable_of_hasCompactSupport (μ := ν.prod ν') b2
  have s2 := b2.isCompact.image continuous_snd
  have z : ∀ g, ∀ k ∉ Prod.snd '' tsupport β, β (g, k) = 0 := fun g k hk =>
    image_eq_zero_of_notMem_tsupport fun e => hk ⟨_, e, rfl⟩
  have ac : Continuous fun g => ∫ k, β (g, k) ∂ν' := by
    have := continuous_parametric_integral_of_continuous (μ := ν') (f := fun g k => β (g, k)) b1 s2
    refine this.congr fun g => setIntegral_eq_integral_of_forall_compl_eq_zero (z g)
  have as : HasCompactSupport fun g => ∫ k, β (g, k) ∂ν' :=
    HasCompactSupport.intro (b2.isCompact.image continuous_fst) fun g hg => by
      simp [show ∀ k, β (g, k) = 0 from fun k => image_eq_zero_of_notMem_tsupport fun e => hg ⟨_, e, rfl⟩]
  refine ⟨_, ac, as, fun g hg => ?_, fun g => integral_nonneg fun k => b4 _, by rw [← integral_prod _ ib, b5], ?_⟩
  · by_contra e
    exact hg (by simp [show ∀ k, β (g, k) = 0 from fun k => by by_contra o; exact e (b3 o).1])
  obtain ⟨c, hc, hc'⟩ := hom_inner j1 j1
  have c0 : c ≠ 0 := fun e => j0 (ContinuousLinearMap.ext fun u => inner_self_eq_zero.1 (by rw [hc', e, zero_mul]))
  have := ((b6.comp_clm j).clm_comp (adjoint j)).smul c⁻¹
  refine (congrArg IsCompactOperator (funext fun u => ?_)).mp this
  have e : ∀ p : G1 × G2, (β p : ℂ) • π.ρ p (j u) = (β p : ℂ) • j (E.ρ p.1 u) := fun p => by
    by_cases o : β p = 0
    · simp [o]
    · have := (π.mul (p.1, 1) (1, p.2) (j u)).trans (congrArg _ ((b3 o).2 u))
      rw [Prod.mk_mul_mk, mul_one, one_mul] at this
      rw [j1, this]; rfl
  have ia : Integrable (fun g => ((∫ k, β (g, k) ∂ν' : ℝ) : ℂ) • E.ρ g u) ν :=
    ((Complex.continuous_ofReal.comp ac).smul (E.cont u)).integrable_of_hasCompactSupport
      (as.comp_left (g := Complex.ofReal) rfl).smul_right
  simp only [Pi.smul_apply, Function.comp, e]
  rw [integral_prod (fun x : G1 × G2 => (β x : ℂ) • j (E.ρ x.1 u)) (((Complex.continuous_ofReal.comp b1).smul (j.continuous.comp ((E.cont u).comp
    continuous_fst))).integrable_of_hasCompactSupport (b2.comp_left (g := Complex.ofReal) rfl).smul_right)]
  simp only [Function.comp, integral_smul_const, integral_complex_ofReal]
  simp only [← map_smul j]
  rw [j.integral_comp_comm ia, hc, inv_smul_smul₀ c0]
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ σ' : Submodule ℂ (GA F S0 n → ℂ)}
theorem testElement (hn : 1 ≤ n) (hσ : IsCusp m σ) (ν : Measure (ArchimedeanSymplecticGroup F n)) [ν.IsHaarMeasure] {a} (ha : (spL _ n).Test a)
    {x : (piS hσ).E} (sm : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : ∃ φ : σ,
    iS hσ φ = ∫ g, a ((spL _ n).r g) • (piS hσ).ρ (archimedeanInclusionSp g) x ∂ν ∧ ∀ φ', iS hσ φ' = x → ∃ C, ∀ g, ‖φ.1 g‖ ≤ C := by
  obtain ⟨J, Jo, Jc, hJ⟩ := flI.lg _ sm
  obtain ⟨c, c0, hc⟩ := int3 (ur (piS hσ)) m.μ ν Jo Jc (x := x) hJ
  have t : IsJointlySmoothTestFunction fun g : GA F S0 n => (c⁻¹ * a ((spL _ n).r g.1.1)) * (J : Set _).indicator 1 (g.1.2, g.2) :=
    ⟨HasCompactSupport.intro ((ha.2.prod (Jc.image continuous_fst)).prod (Jc.image continuous_snd)) fun g hg => by
      by_contra h
      have h2 := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)
      exact hg ⟨⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)), _, h2, rfl⟩, _, h2, rfl⟩,
      fun y => c⁻¹ * a (eA y), J, contDiff_const.mul (ha.1.comp contDiff_eA), Jo, Jc, fun _ => rfl⟩
  obtain ⟨φ, e, h⟩ := ev_S hσ ((continuous_const.mul (ha.cont.comp (continuous_fst.comp continuous_fst))).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp (by fun_prop))) t.1 x
  refine ⟨φ, e.trans ((hc fun g => c⁻¹ * a ((spL _ n).r g)).trans ?_), fun φ' e' => ?_⟩
  · simp only [mul_smul, integral_smul]
    rw [smul_inv_smul₀ c0]; rfl
  · have c := hσ.1.1 φ'.2
    obtain ⟨B, hB⟩ := cuspForm_rapid_decay_symplectic m hn (inS0 F S0 n) φ' _ c.1 c.2.1 c.2.2.2 (l2Mod m _ c) t 0
    exact ⟨B, fun g => by obtain ⟨γ, e⟩ := hB g; rw [h φ' e']; rw [pow_zero, mul_one] at e; exact e⟩
unseal piS iS in
theorem exists_intertwiner_automorphicHilbertSpace (hσ : IsCusp m σ) : ∃ T : (piS hσ).E →L[ℂ] AutomorphicHilbertSpace m.fd, (∀ φ, Rep m.fd (T (iS hσ φ)) φ.1) ∧
    ∀ g x, T ((piS hσ).ρ g x) = π0 _ g (T x) := by
  have le : σ ≤ C2S (ΓG S0 n) m.μ m.D ∅ := fun φ h => let c := hσ.1.1 h; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
  obtain ⟨T, -, t1, t2⟩ := RestrictedProductFlath.exists_inc hσ.1 m.fd (cuspidalL2Space_closed_invariant m.fd) le
  exact ⟨T.toContinuousLinearMap, fun φ => ⟨le φ.2, t1 φ⟩, t2⟩
abbrev ArchimedeanCompactSetSp (F : Type) [Field F] (n : ℕ) : Set (ArchimedeanSymplecticGroup F n) := SymplecticRealProductCompact (InfinitePlace F) n
variable {E : URep (ArchimedeanSymplecticGroup F n)}
theorem exists_lift_intertwiner_automorphicHilbertSpace [IsFiniteMeasure (m.μ.restrict m.D)] (hn : 1 ≤ n) (hσ : IsCusp m σ) (ν : Measure (ArchimedeanSymplecticGroup F n)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) : ∃ ι' : E.E →L[ℂ] AutomorphicHilbertSpace m.fd, Gd m.fd archimedeanInclusionSp ν ι' ∧
      ∀ x φ, iS hσ φ = ι.1 x → Rep m.fd (ι' x) φ.1 := by
  obtain ⟨T, t1, t2⟩ := exists_intertwiner_automorphicHilbertSpace hσ
  have r : ∀ x φ, iS hσ φ = ι.1 x → Rep m.fd (T (ι.1 x)) φ.1 := fun x φ e => e ▸ t1 φ
  refine ⟨T.comp ι.1, ⟨fun g x => (congrArg T (ι.2.1 g x)).trans (t2 _ _),
    fun b c hb hc y => ?_⟩, r⟩
  have k : ∀ a, (spL _ n).Test a → ∀ y, ι.1 (op (spL _ n) ν (HarishChandraAdmissibility.boundedOperatorHom E) a y) =
      ∫ g, a ((spL _ n).r g) • (piS hσ).ρ (archimedeanInclusionSp g) (ι.1 y) ∂ν := fun a ha y => by
    rw [op, ← ι.1.integral_comp_comm (int_t ν ha ((isoE E).2 _))]
    simp only [map_smul]
    exact integral_congr_ae (.of_forall fun g => congrArg _ (ι.2.1 g _))
  obtain ⟨φ1, e1, -⟩ := testElement hn hσ ν hc (x := ι.1 y) (ι.2.2.mono fun _ h => h _)
  obtain ⟨φ2, e2, b2⟩ := testElement hn hσ ν hb (x := ι.1 (op (spL _ n) ν (HarishChandraAdmissibility.boundedOperatorHom E) c y)) (ι.2.2.mono fun _ h => h _)
  obtain ⟨C, hC⟩ := b2 φ1 (e1.trans (k c hc y).symm)
  exact ⟨ofNormedAddCommGroup _ (hσ.1.1 φ2.2).1 C hC, r _ φ2 (e2.trans (k b hb _).symm)⟩
theorem kf_rep (hn : 1 ≤ n) (hσ : IsCusp m σ) (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) {x} (hx : E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x) :
    ∃ φ, iS hσ φ = ι.1 x := by
  obtain ⟨φ, e, -⟩ := smooth_of hn hσ (x := ι.1 x) (IsKFiniteVector₂.map (π := ur E) (π' := ur (piS hσ)) hx ι.1.toLinearMap (by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (ι.2.1 k x).symm⟩)) (ι.2.2.mono fun _ h => h _)
  exact ⟨φ, e⟩
theorem unipotentCharacter_archimedean_inv (ψ : GlobalAddCharacter F S0) (u : ArchimedeanSymplecticGroup F n) : (ψ.N (archimedeanInclusionSp u : GA F S0 n))⁻¹ = symplecticGenericCharacter (-ψ.α) u := by
  simp [GlobalAddCharacter.N, archimedeanInclusionSp, symplecticGenericCharacter, GlobalAddCharacter.re, genericCharacterArg_one, ← Complex.exp_neg, ← Finset.prod_inv_distrib]
theorem exists_whittakerFunctional_archimedean_proportional (hJ : ArchimedeanWhittakerUniqueness) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ')
    (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) (ι' : JSp E (ur (piS hσ')) archimedeanInclusionSp nonarchimedeanInclusionSp) {x0 g0} (k0 : E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x0)
    (n0 : W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g0) (ι.1 x0)) ≠ 0) : ∃ c : ℂ, ∀ x, E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x → ∀ g,
      W0 hσ' ψ ((ur (piS hσ')).ρ (archimedeanInclusionSp g) (ι'.1 x)) = c * W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) := by
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by rw [Measure.restrict_apply_univ]; exact inVol hn m⟩
  have : (Measure.haar : Measure (Sp n ℝ)).IsMulRightInvariant := WhittakerFunctionals.symplecticReal_haar_isMulRightInvariant _ inferInstance
  let ν : Measure (ArchimedeanSymplecticGroup F n) := Measure.pi fun _ => Measure.haar
  obtain ⟨a, a1, a2⟩ := exists_lift_intertwiner_automorphicHilbertSpace hn hσ ν ι
  obtain ⟨b, b1, b2⟩ := exists_lift_intertwiner_automorphicHilbertSpace hn hσ' ν ι'
  have W1 : ∀ (φ : GA F S0 n → ℂ) g, Wφ ψ m (rt g φ) 1 = Wφ ψ m φ g := fun φ g => by simp [Wφ, rt]
  let w : (GA F S0 n →ᵇ ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => Wφ ψ m f 1
      map_add' := fun f g => WhittakerL2Bounds.W_add ψ m f.continuous g.continuous 1
      map_smul' := fun c f => WhittakerL2Bounds.W_smul ψ m c 1 } 1 fun f => by
      rw [one_mul]; exact WhittakerL2Bounds.W_le ψ m fun _ _ => f.norm_coe_le_norm _
  obtain ⟨φ0, e0⟩ := kf_rep hn hσ ι k0
  obtain ⟨c, hc⟩ := exists_Wf_rt_eq_const_mul hJ flI.c1 a1 b1 (α := -ψ.α) (fun w => neg_ne_zero.2 (ψ.neR w)) (fun f => Wφ ψ m f 1) w
    (fun _ => rfl) (fun u hu v f r => by
      rw [W1, ← unipotentCharacter_archimedean_inv, ← WhittakerL2Bounds.W_left ψ m (WhittakerFunctionals.inMeas_of m (inVol hn m)) r.choose.2.1
        (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨hu, fun _ => one_mem _, one_mem _⟩), mul_one]) k0 (a2 _ _ e0)
    (by rwa [W1, ← whittakerFunctional_translate_cuspEmbedding hσ, e0])
  refine ⟨c, fun x hx g => ?_⟩
  obtain ⟨φ, e⟩ := kf_rep hn hσ ι hx
  obtain ⟨φ', e'⟩ := kf_rep hn hσ' ι' hx
  have := hc x _ _ hx (a2 _ _ e) (b2 _ _ e') g
  rwa [W1, W1, ← whittakerFunctional_translate_cuspEmbedding hσ, ← whittakerFunctional_translate_cuspEmbedding hσ', e, e'] at this
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
open NumberField AdelicSymplecticBasics EisensteinContinuation.N GlobalFlathSymplectic
open ContinuousLinearMap (adjoint)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ σ' : Submodule ℂ (GA F S0 n → ℂ)}
open Classical in
variable (S0 n) in
def restrictedProductSymplectic : RestrictedProductData S0 (fun v => Sp n (Fv F v.1)) (GS F S0 n) where
  Kc v m := Kvc n v.1 m
  CompactOpenSubgroupIsOpen _ := Kvc_open
  CompactOpenSubgroupIsCompact _ := Kvc_compact
  CompactOpenSubgroupBasis _ _ := exists_Kvc
  ev v := Pi.evalMonoidHom _ v
  ev_cont v := continuous_apply v
  emb v := MonoidHom.mulSingle (fun v : S0 => Sp n (Fv F v.1)) v
  emb_cont v := (continuous_const (y := (1 : GS F S0 n))).update v continuous_id
  ev_emb v g := Pi.mulSingle_eq_same (M := fun v : S0 => Sp n (Fv F v.1)) v g
  ev_ne v v' g h := Pi.mulSingle_eq_of_ne (M := fun v : S0 => Sp n (Fv F v.1)) h g
  ext _ _ := funext
  ae h := by simp
  box_cpt m := isCompact_pi_infinite fun v => Kvc_compact (m v)
  box_open m _ := by simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun v => (Kvc_open _).preimage (continuous_apply v)
  basis U hU := by
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨S, -, t, ht, s⟩ := hU
    choose m hm using fun v : S0 => exists_Kvc (ht v)
    exact ⟨m, by simp, fun h hh => s fun v _ => hm v _ (hh v)⟩
abbrev i1 : ArchimedeanSymplecticGroup F n →* SAdicSymplecticGroup F S0 n := MonoidHom.inl _ _
abbrev i2 : GS F S0 n →* SAdicSymplecticGroup F S0 n := MonoidHom.inr _ _
theorem flK : Fl (i1 (F := F) (S0 := S0) (n := n)) i2 where
  c1 := Continuous.prodMk_left 1
  c2 := Continuous.prodMk_right 1
  comm a b := by simp
  surj h := ⟨h.1, h.2, by simp⟩
  lg := lgS
  nb J Jo := mem_of_superset ((Jo.preimage continuous_snd).mem_nhds J.one_mem) fun h hh => ⟨h.1, _, hh, by simp⟩
variable {E : URep (SAdicSymplecticGroup F S0 n)} {E1 : URep (ArchimedeanSymplecticGroup F n)}
theorem cp : CompatibleProductEmbeddings (archimedeanInclusionSp (F := F) (S0 := S0) (n := n)) nonarchimedeanInclusionSp jR finiteAdelicInclusionSp := ⟨fun _ => rfl, fun k => by simp [nonarchimedeanInclusionSp]; rfl⟩
def SemilocalBorelUnipotentSet (S0 : Finset (Pl F)) (n : ℕ) : Set (GS F S0 n) := {s | (((1, s), 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n)}
def χS (ψ : GlobalAddCharacter F S0) (s : GS F S0 n) : ℂ := (ψ.N (((1, s), 1) : GA F S0 n))⁻¹
theorem hasUniqueEquivariantFunctional_of_admissible (ψ : GlobalAddCharacter F S0) {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (GS F S0 n) Y}
    (a : Admis τ) (i : Irred τ) (u : IsUnitarizableSmooth τ) : HasUniqueEquivariantFunctional (SemilocalBorelUnipotentSet S0 n) (χS ψ) τ := fun Λ Λ' h h' y h0 => by
  classical
  have k : ∀ Λ : Y →ₗ[ℂ] ℂ, (∀ s ∈ SemilocalBorelUnipotentSet S0 n, ∀ y, Λ (τ s y) = χS ψ s * Λ y) → (restrictedProductSymplectic S0 n).IsWhittakerAtEveryPlace
      (fun v => unipotentRadicalSp (wtB n) (Fv F v.1)) (fun v u => (ψ.ψS v (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹) τ Λ := fun Λ h v u hu y => by
    refine (h _ (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => one_mem _, fun w => ?_, one_mem _⟩) y).trans (congrArg (·⁻¹ * _) (ψ.genericCharacter_sPlaceEmbeddingSp v u))
    show Pi.mulSingle (M := fun v : S0 => Sp n (Fv F v.1)) v u w ∈ _
    by_cases o : w = v
    · subst o; rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne o]; exact one_mem _
  obtain ⟨d, hd⟩ := ((restrictedProductSymplectic S0 n).restrictedProductWhittakerUniqueness_holds _ _ (fun v => GelfandKazhdan.whittakerUniqueSp_holds v.1 n _ (ψ.cont v) (ψ.neS v)) (by simp) Y τ a i u Λ (k Λ h)
    fun e => h0 (by simp [e])).1 Λ' (k Λ' h')
  exact ⟨d, fun y => by rw [hd]; rfl⟩
theorem exK {π : UnitaryContinuousRep (GA F S0 n)} (hc : CompactApproximateIdentity π m.μ) (hE : JSp E π jR finiteAdelicInclusionSp ≠ ⊥) :
    ∃ (E1 : URep (ArchimedeanSymplecticGroup F n)), ∃ ip, FlathSmoothTensorDecomposition flK.toGen2 (ur E) E1 ip := by
  have c : CompactApproximateIdentity (ur E) (Measure.haar : Measure (SAdicSymplecticGroup F S0 n)) := compactApproximateIdentity_of_JSp_ne_bot π m.μ hc _ hE
  have s := unitaryFlathProperty_holds _ _ _ _ flK E _ c
  exact s.1.imp fun E1 h1 => s.2 E1 (hom_ne_bot_of_multiplicitySpace_ne_bot h1)
theorem isLeftUnipotentEquivariant_whittakerFunctional (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) :
    IsLeftUnipotentEquivariant archimedeanInclusionSp nonarchimedeanInclusionSp jR {x : E1.E | E1.IsKFiniteVector (ArchimedeanCompactSetSp F n) x} (SemilocalBorelUnipotentSet S0 n) (χS ψ) (W0 hσ ψ) := fun ι x hx g a ha =>
  whittakerFunctional_unipotent_translate hσ ψ hn (rtX hσ _ _ (kf_rep hn hσ ι hx)) ha
theorem hasProportionalFunctionals_whittakerFunctional (hJ : ArchimedeanWhittakerUniqueness) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ') :
    HasProportionalFunctionals archimedeanInclusionSp nonarchimedeanInclusionSp {x : E1.E | E1.IsKFiniteVector (ArchimedeanCompactSetSp F n) x} (W0 hσ ψ) (W0 hσ' ψ) := fun ι ι' x0 k0 g0 => exists_whittakerFunctional_archimedean_proportional hJ hn ψ hσ hσ' ι ι' k0
theorem isSumOfIntertwinerImages_of_semilocal_kFinite {ip} (P : FlathSmoothTensorDecomposition flK.toGen2 (ur E) E1 ip) {u} (hu : E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u) :
    IsSumOfIntertwinerImages {x : E1.E | E1.IsKFiniteVector (ArchimedeanCompactSetSp F n) x} u :=
  isSumOfIntertwinerImages_of_kFinite lgS P (K1 := ArchimedeanCompactSetSp F n) (KR := WhittakerFunctionals.SemilocalMaximalCompact S0 n) (K2 := Subgroup.pi Set.univ fun v : S0 => Kv n v.1)
    ((isOpen_set_pi Set.finite_univ fun v _ => isOpen_Kv).mem_nhds fun _ _ => one_mem _)
    (fun k hk => ⟨fun w => hk w trivial, fun v => one_mem _, one_mem _⟩)
    (fun k hk => ⟨fun w => one_mem _, fun v => hk v trivial, one_mem _⟩) hu
theorem exists_whittakerFunctional_semilocal_proportional (hJ : ArchimedeanWhittakerUniqueness) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ')
    (hE : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp ≠ ⊥) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) {u0 g0} (k0 : E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u0)
    (n0 : W0 hσ ψ ((ur (piS hσ)).ρ (jR g0) (j.1 u0)) ≠ 0) (j' : JSp E (ur (piS hσ')) jR finiteAdelicInclusionSp) :
    ∃ d : ℂ, ∀ u, E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u → ∀ g,
      W0 hσ' ψ ((ur (piS hσ')).ρ (jR g) (j'.1 u)) = d * W0 hσ ψ ((ur (piS hσ)).ρ (jR g) (j.1 u)) := by
  obtain ⟨E1, ip, P⟩ := exK (compactApproximateIdentity₂ hn hσ) hE
  obtain ⟨d, hd⟩ := exists_proportional_on_sumOfIntertwinerImages cp (isLeftUnipotentEquivariant_whittakerFunctional hn ψ hσ) (isLeftUnipotentEquivariant_whittakerFunctional hn ψ hσ') (hasProportionalFunctionals_whittakerFunctional hJ hn ψ hσ hσ) (hasProportionalFunctionals_whittakerFunctional hJ hn ψ hσ hσ')
    (hasUniqueEquivariantFunctional_of_admissible ψ P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩) j (isSumOfIntertwinerImages_of_semilocal_kFinite P k0) n0 j'
  exact ⟨d, fun u hu => hd u (isSumOfIntertwinerImages_of_semilocal_kFinite P hu)⟩
theorem whittaker_eq_sum_whittakerFunctional_kFinite (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hE : BoundedIntertwiners E (ur (piS hσ)) jR ≠ ⊥) {φ} (h : φ ∈ σ)
    (k : IsSmoothKFiniteSp φ) (h0 : FiniteAdelicSymplecticGroup F S0 n) : ∃ (N : ℕ) (j : Fin N → JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) (u : Fin N → E.E),
    (∀ a, E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) (u a)) ∧
      ∀ g, Wφ ψ m φ (g, h0) = ∑ a, W0 hσ ψ ((ur (piS hσ)).ρ (jR g) ((j a).1 (u a))) := by
  obtain ⟨ip, P⟩ := (exR hn hσ).2 E hE
  have ks := (isKFiniteAndSmooth_cuspEmbedding_iff hσ ⟨φ, h⟩).2 k
  exact (decA (π := ur (piS hσ)) (K := WhittakerFunctionals.SemilocalMaximalCompact S0 n) lgf P (W0 hσ ψ) (x := iS hσ ⟨φ, h⟩) ks.2 (fun j => kf_adj hσ j ks) h0).imp
    fun N => Exists.imp fun j => Exists.imp fun u z => ⟨z.1, fun g => (whittakerFunctional_translate_mul_cuspEmbedding hσ ψ ⟨φ, h⟩ g h0).symm.trans (z.2 g)⟩
omit [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] in
theorem ex_kf {κ} (σ0 : Sigma0 F S0 n κ) (hn : 1 ≤ n) {ψ : GlobalAddCharacter F S0} (I : InputsAB ψ m) (h1 : IsCusp m σ)
    (h2 : Generic ψ m σ) : ∃ φ ∈ σ, IsSmoothKFiniteSp φ ∧ ∃ g h, Wφ ψ m φ (g, h) ≠ 0 := by
  have hd : StDense m := tDense F S0 n κ ψ m σ0 hn I (tCount F S0 n)
  by_contra! H
  obtain ⟨φ, a, b, c, d⟩ := WhittakerL2Bounds.exists_bdd ψ m hd h1 h2
  have Wc : Continuous fun g : SAdicSymplecticGroup F S0 n => Wφ ψ m φ (g, 1) :=
    (WhittakerL2Bounds.W_cont ψ m (h1.1.1 a).1).comp (continuous_id.prodMk continuous_const)
  obtain ⟨β, b1, -, b2, b3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : SAdicSymplecticGroup F S0 n)))
    isClosed_empty (Set.disjoint_empty _)
  have vc : Continuous fun g : SAdicSymplecticGroup F S0 n => starRingEnd ℂ (Wφ ψ m φ (g, 1)) * (β g : ℂ) :=
    (Complex.continuous_conj.comp Wc).mul (Complex.continuous_ofReal.comp β.continuous)
  have bs : HasCompactSupport fun g => (β g : ℂ) := b2.comp_left (g := Complex.ofReal) rfl
  have := E5.ext_W (ψ := ψ) WhittakerFunctionals.peterWeylDensity_holds I.meas h1 (vc.integrable_of_hasCompactSupport bs.mul_left)
    (fun W ⟨φ, q1, q2, h, e⟩ => by subst e; simp [H φ q1 q2]) ⟨a, b, c⟩
  simp only [← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_eq_zero] at this
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    ((Complex.continuous_normSq.comp Wc).mul β.continuous) b2.mul_left
    (fun g => mul_nonneg (Complex.normSq_nonneg _) (b3 g).1) ?_).ne' this
  have : β 1 = 1 := b1 rfl
  simpa [this, Prod.mk_one_one] using d
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics GlobalFlathSymplectic IntertwinerWhittakerLemmas NumberField
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem whittakerUniquenessArch_symplectic {κ} (hJ : ArchimedeanWhittakerUniqueness) (hn : 1 ≤ n) {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (σ0 : Sigma0 F S0 n κ)
    (I : InputsAB ψ m) : WhittakerUniquenessSemilocal ψ m σ0 := by
  classical
  intro σ 𝒲 h1 h2
  refine ⟨fun σ' h1' WR ⟨φ', p1, p2, h', e⟩ => ?_, whittakerFactorisation_symplectic hn ψ m σ0 σ 𝒲 h1 h2⟩
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  obtain ⟨E, hE⟩ := (exR hn h1.1).1
  obtain ⟨E', hE'⟩ := (exR hn h1'.1).1
  have hE2 := hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_forall_factor_hom_ne_bot pG surjective_pG (LocalRepresentationFamily σ0) E E' (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h1 hE) (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h1' hE')) (hom_ne_bot_of_multiplicitySpace_ne_bot hE')
  obtain ⟨φ0, q1, q2, g0, h0, q3⟩ := ex_kf σ0 hn I h1.1 h1.2.1
  obtain ⟨N, j, u, r1, r2⟩ := whittaker_eq_sum_whittakerFunctional_kFinite hn ψ h1.1 (hom_ne_bot_of_multiplicitySpace_ne_bot hE) q1 q2 h0
  rw [r2] at q3
  obtain ⟨a, -, na⟩ := Finset.exists_ne_zero_of_sum_ne_zero q3
  obtain ⟨N', j', u', s1, s2⟩ := whittaker_eq_sum_whittakerFunctional_kFinite hn ψ h1'.1 hE2 p1 p2 h'
  choose d hd using fun b => exists_whittakerFunctional_semilocal_proportional hJ hn ψ h1.1 h1'.1 hE (j a) (r1 a) na (j' b)
  have ks := isKFiniteAndSmooth_sum h1.1 _ fun b => isKFiniteAndSmooth_smul h1.1 (d b) (isKFiniteAndSmooth_intertwiner_apply h1.1 (j a) (s1 b))
  obtain ⟨φ, eφ, -⟩ := ks.smooth hn h1.1
  refine ⟨φ.1, φ.2, (isKFiniteAndSmooth_cuspEmbedding_iff h1.1 φ).1 (eφ ▸ ks), 1, e.trans (funext fun g => ?_)⟩
  refine (s2 g).trans (Eq.trans ?_ (whittakerFunctional_translate_cuspEmbedding h1.1 ψ φ (jR g)))
  rw [eφ]
  exact (Finset.sum_congr rfl fun b _ => hd b _ (s1 b) g).trans (functional_translate_sum_smul (π := ur (piS h1.1)) d (fun b => (j a).1 (u' b)) _).symm
end LocalHarmonicAnalysis
end
end
