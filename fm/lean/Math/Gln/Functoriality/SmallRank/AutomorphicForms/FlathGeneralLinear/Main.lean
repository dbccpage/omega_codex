import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.FinitePart
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FourierExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} [NeZero n] {ψ : GlobalAddCharacter F S0} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ)}
theorem projection_eq_normOneProjection (a : AdelicGL F S0 (Fin n)) : pj a = pG a := Subtype.ext (E2.normOneProjection_val a)
theorem extend_rightTranslate_finite (φ : SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ) (h) : ex (rt (finiteAdelicLiftGL h) φ) = rt (1, h) (ex φ) := by rw [← E2.extend_rightTranslate_normOneProjection, projection_eq_normOneProjection]; rfl
theorem fs_iff {φ : SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ} : FinSmooth (ex φ) ↔ ∀ᶠ h in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (finiteAdelicLiftGL h) φ = φ := by
  have i := E6.ex_injective (F := F) (S0 := S0) (Nat.pos_of_neZero n)
  refine ⟨fun h => mem_of_superset (h.mem_nhds (funext fun x => congrArg (ex φ) (mul_one x))) fun k hk => i ?_,
    fun h => E4.finSmooth_of (h.mono fun k hk => by rw [← extend_rightTranslate_finite, hk])⟩
  rw [extend_rightTranslate_finite]; exact hk
abbrev NN (v : Pf F S0) : Set (GL (Fin n) (Fv F v.1)) := {u | UniT u}
abbrev χχ (ψ : GlobalAddCharacter F S0) (v : Pf F S0) (u : GL (Fin n) (Fv F v.1)) : ℂ := ψ.loc v (supA u.val)
theorem sph_iff {v : Pf F S0} {W} : Sph ((restrictedProductGeneralLinear F S0 (Fin n)).Kc v 0) W ↔ IsNormalizedSphericalGL W := by
  rw [show (restrictedProductGeneralLinear F S0 (Fin n)).Kc v 0 = IntegralGLSubgroup v.1 (Fin n) from principalCongruenceSubgroupGL_zero]; rfl
theorem pure_iff {𝒰 : PMs S0 n} {W} : (restrictedProductGeneralLinear F S0 (Fin n)).Pure 𝒰 W ↔ IsPureWhittakerTensorGL 𝒰 W := by
  simp only [RestrictedProductData.Pure, sph_iff]; rfl
theorem span_eq (𝒰 : PMs S0 n) :
    (restrictedProductGeneralLinear F S0 (Fin n)).Span 𝒰 = Submodule.span ℂ {P | ∃ W, IsPureWhittakerTensorGL 𝒰 W ∧ P = whittakerEulerProduct W} := by
  simp only [RestrictedProductData.Span, pure_iff]; rfl
theorem exists_vector_whittaker_eq_prod_GL {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (FiniteAdelicGL₅ F S0 n) Y} (h1 : Admis τ)
    (h2 : Irred τ) (h3 : IsUnitarizableSmooth τ) {Λ : Y →ₗ[ℂ] ℂ} (h : (restrictedProductGeneralLinear F S0 (Fin n)).IsWhittakerAtEveryPlace NN (χχ ψ) τ Λ) (h0 : Λ ≠ 0) :
    (∀ Λ', (restrictedProductGeneralLinear F S0 (Fin n)).IsWhittakerAtEveryPlace NN (χχ ψ) τ Λ' → ∃ c : ℂ, Λ' = c • Λ) ∧
    (∃ 𝒰 : PMs S0 n, (∀ v, IrrAdmFn (𝒰 v) ∧ IsWhittakerSpace (ψ.loc v) (𝒰 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) ∧
      ∀ y, (fun h => Λ (τ h y)) ∈ Submodule.span ℂ {P | ∃ W, IsPureWhittakerTensorGL 𝒰 W ∧ P = whittakerEulerProduct W}) ∧
    ∀ 𝒰 : PMs S0 n, (∀ v, IrrAdmFn (𝒰 v)) →
      (∀ y, (fun h => Λ (τ h y)) ∈ Submodule.span ℂ {P | ∃ W, IsPureWhittakerTensorGL 𝒰 W ∧ P = whittakerEulerProduct W}) → ∀ W, IsPureWhittakerTensorGL 𝒰 W →
      ∃ y, ∀ h, Λ (τ h y) = whittakerEulerProduct W h := by
  have := (restrictedProductGeneralLinear F S0 (Fin n)).restrictedProductWhittakerUniqueness_holds NN (χχ ψ) (fun v => GelfandKazhdan.whittakerUniqueGL_holds v.1 (Fin n) _ (ψ.loc_cont v) (ψ.ne v))
    (ψ.unram.mono fun v hv 𝒲 a W b c d => GelfandKazhdan.sphOneGL v.1 n _ hv 𝒲 a.1 a.2 W b c
      ((show (restrictedProductGeneralLinear F S0 (Fin n)).Kc v 0 = IntegralGLSubgroup v.1 (Fin n) from principalCongruenceSubgroupGL_zero) ▸ d)) Y τ h1 h2 h3 Λ h h0
  simp only [span_eq, pure_iff, sph_iff] at this
  exact this
theorem WL_embP_unipotent_eq_mul (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ) (v : Pf F S0) {u} (hu : UniT u) (g) :
    WL ψ l (ex φ) (g, localToFiniteAdelicGL₂ v u) = ψ.loc v (supA u.val) * WL ψ l (ex φ) (g, 1) := by
  have e := finitePlaceEmbeddingGL_spec v u
  have a : ((1, localToFiniteAdelicGL₂ v u) : AdelicGL F S0 (Fin n)) ∈ LeviUnipotentRadical F S0 n := E6.mem_leviUnipotentRadical_iff_components.2 ⟨UniT.one, fun i j h => finiteAdelesAway_ext fun w => by
    have : UniT (GeneralLinearGroup.map (finiteAdeleEval w) (localToFiniteAdelicGL₂ v u)) := by
      by_cases o : w = v
      · subst o; rwa [e.1]
      · rw [e.2 w o]; exact UniT.one
    refine (this i j h).trans ?_
    by_cases o : i = j <;> simp [one_apply, o]⟩
  have := E6.whittaker_eq_char_mul_one (ψ := ψ) (l := l) (φ := (1 : ℂ) • rt (g, 1) (ex φ)) (fun γ a => by
    simp only [one_smul, rt, mul_assoc, E6.ex_rat (Nat.pos_of_neZero n) hρ hφ]) a
  rw [E6.leviWhittaker_smul_rightTranslate, E6.leviWhittaker_smul_rightTranslate, ← E6.ψL_N, E2.ψL_eq, GlobalAddCharacter.af, finprod_eq_single _ v fun w o => by
    rw [← superdiagonalSum_map₂]; exact (congrArg (fun x : GL _ _ => (ψ.loc w (supA x.val) : ℂ)) (e.2 w o)).trans (by simp)] at this
  rw [← superdiagonalSum_map₂] at this
  simpa [show (localToFiniteAdelicGL₂ v u).val.map (finiteAdeleEval v) = u.val from congrArg Units.val e.1] using this
theorem exists_finitePart_decomposition (hρ : l.Cusp ρ) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ (FiniteAdelicGL₅ F S0 n) Y),
    Admis τ ∧ Irred τ ∧ IsUnitarizableSmooth τ ∧ ∀ φ : ρ, (∀ᶠ h in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (finiteAdelicLiftGL h) φ.1 = φ.1) → ∃ (k : ℕ) (e : Fin k → Y)
      (ι : Fin k → Y →ₗ[ℂ] (SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ)), ∑ a, ι a (e a) = φ.1 ∧ ∀ a j, ι a j ∈ ρ ∧
      ι a j ∈ Submodule.span ℂ (Set.range fun h => rt (finiteAdelicLiftGL h) φ.1) ∧ ∀ h, ι a (τ h j) = rt (finiteAdelicLiftGL h) (ι a j) := by
  obtain ⟨E, ip, P⟩ := exists_smoothTensorDecomposition_cuspRep (m := l.m) hρ
  exact ⟨_, _, _, _, P.adm, P.irr, ⟨ip, P.pd.1, P.pd.2, P.inv⟩, core hρ.1 l.m.fd flR.lg P⟩
theorem dec (hρ : l.Cusp ρ) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ (FiniteAdelicGL₅ F S0 n) Y),
    Admis τ ∧ Irred τ ∧ IsUnitarizableSmooth τ ∧ ∀ φ ∈ ρ, FinSmooth (ex φ) → ∃ (k : ℕ) (e : Fin k → Y)
      (ι : Fin k → Y →ₗ[ℂ] (SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ)) (Λ : GL (Fin n) (RR F S0) → Fin k → Y →ₗ[ℂ] ℂ),
      (∀ g a, (restrictedProductGeneralLinear F S0 (Fin n)).IsWhittakerAtEveryPlace NN (χχ ψ) τ (Λ g a)) ∧
      (∀ g h, WL ψ l (ex φ) (g, h) = ∑ a, Λ g a (τ h (e a))) ∧ ∀ a y, ι a y ∈ ρ ∧ FinSmooth (ex (ι a y)) ∧
        ex (ι a y) ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : AdelicGL F S0 (Fin n)) (ex φ)) ∧
        ∀ g h, WL ψ l (ex (ι a y)) (g, h) = Λ g a (τ h y) := by
  obtain ⟨Y, _, _, τ, t1, t2, t3, h⟩ := exists_finitePart_decomposition hρ
  refine ⟨Y, _, _, τ, t1, t2, t3, fun φ hφ s => ?_⟩
  obtain ⟨k, e, ι, h1, h2⟩ := h ⟨φ, hφ⟩ (fs_iff.1 s)
  have c : ∀ a y, Continuous (ex (ι a y)) := fun a y => E2.ex_cont (hρ.1.1 (h2 a y).1).1
  let Λ := fun g a => ({ toFun := fun y => WL ψ l (ex (ι a y)) (g, 1)
                         map_add' := fun x y => by rw [map_add]; exact E4.whittaker_add₂ (c a x) (c a y) _
                         map_smul' := fun z x => by rw [map_smul]; exact E4.leviWhittaker_smul _ _ _ } : Y →ₗ[ℂ] ℂ)
  have k1 : ∀ a y g h, WL ψ l (ex (ι a y)) (g, h) = Λ g a (τ h y) := fun a y g h => by
    show _ = WL ψ l (ex (ι a _)) (g, 1)
    rw [(h2 a y).2.2, extend_rightTranslate_finite, ← one_smul ℂ (rt _ _), E6.leviWhittaker_smul_rightTranslate]; simp
  refine ⟨k, e, ι, Λ, fun g a v u hu y => (k1 a y g _).symm.trans (WL_embP_unipotent_eq_mul hρ (h2 a y).1 v hu g), fun g h => ?_,
    fun a y => ⟨(h2 a y).1, fs_iff.2 ((smooth_iff.1 t1.1 y).mono fun h z => by rw [← (h2 a y).2.2, z]), ?_, k1 a y⟩⟩
  · rw [show ex φ = ∑ a, ex (ι a (e a)) from funext fun x => by
      rw [Finset.sum_apply]; exact (congrFun h1 _).symm.trans (Finset.sum_apply _ _ _), E4.whittaker_finset_sum _ fun a => c a _]
    simp only [k1]
  · refine Submodule.span_induction (p := fun x _ => ex x ∈ _) ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun c _ _ => Submodule.smul_mem _ c) (h2 a y).2.1
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨h, (extend_rightTranslate_finite _ _).symm⟩
theorem flath_exists_local_components_levi (hρ : l.Cusp ρ) (gen : ∀ φ ∈ ρ, WL ψ l (ex φ) = 0 → φ = 0) : ∃ 𝒰, IsCompL ψ l ρ 𝒰 := by
  obtain ⟨Y, _, _, τ, t1, t2, t3, h⟩ := dec (ψ := ψ) hρ
  obtain ⟨φ, h0, sm⟩ := exists_smooth hρ.1 l.m.fd flR.c2 flR.lg hρ.2.1
  obtain ⟨k, e, ι, Λ, p1, p2, -⟩ := h φ.1 φ.2 (fs_iff.2 sm)
  obtain ⟨g, a, ha⟩ : ∃ g a, Λ g a ≠ 0 := by
    by_contra! z
    exact h0 (Subtype.ext (gen _ φ.2 (funext fun x => (p2 x.1 x.2).trans (by simp [z]))))
  obtain ⟨q1, ⟨𝒰, q2, q3, q4⟩, -⟩ := exists_vector_whittaker_eq_prod_GL t1 t2 t3 (p1 g a) ha
  refine ⟨𝒰, q2, q3, fun φ' hφ s g' => ?_⟩
  obtain ⟨k', e', ι', Λ', r1, r2, -⟩ := h φ' hφ s
  choose c hc using fun b => q1 _ (r1 g' b)
  have : (fun h => WL ψ l (ex φ') (g', h)) = ∑ b, c b • fun h => Λ g a (τ h (e' b)) := funext fun h => by
    simp [r2, hc]
  rw [this]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (q4 _)
theorem flath_whittaker_factorization_levi (hρ : l.Cusp ρ) {𝒰} (hU : IsCompL ψ l ρ 𝒰) {φ} (hφ : φ ∈ ρ) (s : FinSmooth (ex φ)) (h0 W)
    (hW : IsPureWhittakerTensorGL 𝒰 W) : ∃ φ' ∈ ρ,
    ex φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : AdelicGL F S0 (Fin n)) (ex φ)) ∧
    ∀ g h, WL ψ l (ex φ') (g, h) = WL ψ l (ex φ) (g, h0) * whittakerEulerProduct W h := by
  obtain ⟨Y, _, _, τ, t1, t2, t3, h⟩ := dec (ψ := ψ) hρ
  obtain ⟨k, e, ι, Λ, p1, p2, p3⟩ := h φ hφ s
  by_cases z : ∀ g a, Λ g a = 0
  · exact ⟨0, zero_mem _, zero_mem _, fun g h => by simp [p2, z]; simp [WL, ex]⟩
  push Not at z
  obtain ⟨g0, a0, ha⟩ := z
  obtain ⟨q1, -, q3⟩ := exists_vector_whittaker_eq_prod_GL t1 t2 t3 (p1 g0 a0) ha
  obtain ⟨y, hy⟩ := q3 𝒰 (fun v => (hU.1 v).1) (fun y => by
    simpa only [(p3 a0 y).2.2.2] using hU.2.2 _ (p3 a0 y).1 (p3 a0 y).2.1 g0) W hW
  have ee : ex (∑ a, ι a (Λ g0 a0 (τ h0 (e a)) • y)) = ∑ a, ex (ι a (Λ g0 a0 (τ h0 (e a)) • y)) :=
    funext fun x => by rw [Finset.sum_apply]; exact Finset.sum_apply _ _ _
  refine ⟨∑ a, ι a (Λ g0 a0 (τ h0 (e a)) • y), sum_mem fun a _ => (p3 a _).1, ee ▸ sum_mem fun a _ => (p3 a _).2.2.1,
    fun g h => ?_⟩
  choose c hc using fun b => q1 _ (p1 g b)
  rw [ee, E4.whittaker_finset_sum _ fun a => E2.ex_cont (hρ.1.1 (p3 a _).1).1, p2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(p3 a _).2.2.2, hc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hy]
  simp only [smul_eq_mul]; ring
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N HeckeIntegralRelation GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} [NeZero n] {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (SymplecticTransfer.NormOneAdelicGL F S0 n → ℂ)}
abbrev RealPlacesGeneralLinear (F : Type) [Field F] (n : ℕ) := InfinitePlace F → GL (Fin n) ℝ
abbrev GS' (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) := (v : S0) → GL (Fin n) (Fv F v.1)
def eR' : RealPlacesGeneralLinear F n × GS' F S0 n ≃ₜ* GL (Fin n) (RR F S0) where
  toFun := (WhittakerFunctionals.semilocalMatrixHom (F := F) (S0 := S0) (n := n)).toHomUnits
  invFun g := (fun w => GeneralLinearGroup.map (evR w) g, fun v => GeneralLinearGroup.map (evS v) g)
  left_inv _ := rfl
  right_inv _ := Units.ext rfl
  map_mul' := map_mul _
  continuous_toFun := by
    have : ∀ i j, Continuous fun p : RealPlacesGeneralLinear F n × GS' F S0 n => WhittakerFunctionals.semilocalMatrixHom p i j := fun i j =>
      (continuous_pi fun w => (gl_entry_cont i j).comp ((continuous_apply w).comp continuous_fst)).prodMk
        (continuous_pi fun w => (gl_entry_cont i j).comp ((continuous_apply w).comp continuous_snd))
    exact cont_gl this fun i j => (this i j).comp continuous_inv
  continuous_invFun := (continuous_pi fun w => glMap_cont ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w => glMap_cont ((continuous_apply w).comp continuous_snd))
def jE : RealPlacesGeneralLinear F n × GS' F S0 n →* SymplecticTransfer.NormOneAdelicGL F S0 n := jR.comp eR'.toMonoidHom
theorem continuous_jE : Continuous (jE : RealPlacesGeneralLinear F n × GS' F S0 n → _) := flR.c1.comp eR'.continuous
def archimedeanMapNormOne : RealPlacesGeneralLinear F n →* SymplecticTransfer.NormOneAdelicGL F S0 n := jE.comp (MonoidHom.inl _ _)
def jCompInr : GS' F S0 n →* SymplecticTransfer.NormOneAdelicGL F S0 n := jE.comp (MonoidHom.inr _ _)
def nonarchimedeanMapNormOne : GS' F S0 n × FiniteAdelicGL₅ F S0 n →* SymplecticTransfer.NormOneAdelicGL F S0 n :=
  pG.comp ((eR'.toMonoidHom.comp (MonoidHom.inr _ _)).prodMap (MonoidHom.id _))
theorem lgS : HasCompactOpenSubgroupBasis (GS' F S0 n) := LGrp.pi fun v U hU =>
  let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hU; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩
theorem jIF (a : RealPlacesGeneralLinear F n) (b : GS' F S0 n × FiniteAdelicGL₅ F S0 n) :
    archimedeanMapNormOne a * nonarchimedeanMapNormOne b = pG (eR' (a, b.1), b.2) ∧ nonarchimedeanMapNormOne b * archimedeanMapNormOne a = pG (eR' (a, b.1), b.2) := by
  constructor
  · show pG (eR' (a, 1), 1) * pG (eR' (1, b.1), b.2) = _
    rw [← map_mul, Prod.mk_mul_mk, ← map_mul]; simp
  · show pG (eR' (1, b.1), b.2) * pG (eR' (a, 1), 1) = _
    rw [← map_mul, Prod.mk_mul_mk, ← map_mul]; simp
theorem flI : Fl (archimedeanMapNormOne (F := F) (S0 := S0) (n := n)) nonarchimedeanMapNormOne where
  c1 := continuous_jE.comp (Continuous.prodMk_left 1)
  c2 := continuous_normOneProjection₃.comp ((eR'.continuous.comp (Continuous.prodMk_right 1)).prodMap continuous_id)
  comm a b := (jIF a b).1.trans (jIF a b).2.symm
  surj h := ⟨(eR'.symm h.1.1).1, ((eR'.symm h.1.1).2, h.1.2), by rw [(jIF _ _).1]; simp [pG_val_eq_self]⟩
  lg := LGrp.prod lgS flR.lg
  nb J Jo := mem_of_superset ((Jo.preimage (f := fun h : SymplecticTransfer.NormOneAdelicGL F S0 n => ((eR'.symm h.1.1).2, h.1.2))
    ((eR'.symm.continuous.comp continuous_subtype_val.fst).snd.prodMk continuous_subtype_val.snd)).mem_nhds (by
      simpa [Prod.mk_one_one] using J.one_mem)) fun h hh => ⟨(eR'.symm h.1.1).1, _, hh, by rw [(jIF _ _).1]; simp [pG_val_eq_self]⟩
theorem kf_of (hρ : l.Cusp ρ) (φ : ρ) (h : IsSmoothKFiniteGL (ex φ.1)) :
    IsKFiniteVector₂ (ur (piL hρ)) (jR '' MaxCompactSemilocalGL S0 n) (jH hρ.1 φ) := by
  have := h.2
  set V := Submodule.span ℂ ((fun k => rt ((k, 1) : AdelicGL F S0 (Fin n)) (ex φ.1)) '' MaxCompactSemilocalGL S0 n)
  let L : ρ →ₗ[ℂ] (AdelicGL F S0 (Fin n) → ℂ) := ⟨⟨fun x => ex x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : FiniteDimensional ℂ (V.comap L) := FiniteDimensional.of_injective (L.restrict (q := V) fun x hx => hx)
    fun a b e => Subtype.ext (Subtype.ext (E6.ex_injective (Nat.pos_of_neZero n) (congrArg Subtype.val e)))
  refine Submodule.finiteDimensional_of_le (S₂ := (V.comap L).map (jH hρ.1)) (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨rtL hρ.1 (jR k) φ, Submodule.subset_span ⟨k, hk, ?_⟩, (π0_j hρ.1 l.m.fd _ _).symm⟩
  show _ = ex (rt (pG (k, 1)) φ.1)
  rw [← projection_eq_normOneProjection, E2.extend_rightTranslate_normOneProjection]
theorem fix_fn (hρ : l.Cusp ρ) (φ : ρ) (h : IsSmoothKFiniteGL (ex φ.1)) (ν : Measure (RealPlacesGeneralLinear F n)) [ν.IsHaarMeasure] :
    (∀ᶠ s in 𝓝 (1 : GS' F S0 n), rt (jCompInr s) φ.1 = φ.1) ∧ ∃ a : (InfinitePlace F → Fin n → Fin n → ℝ) → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ HasCompactSupport (fun g : RealPlacesGeneralLinear F n => a fun w i j => (g w).val i j) ∧
      ∀ y, ∫ g, (a fun w i j => (g w).val i j) * φ.1 (y * archimedeanMapNormOne g) ∂ν = φ.1 y := by
  have kf := kf_of hρ φ h
  have cS : Continuous (jCompInr : GS' F S0 n → SymplecticTransfer.NormOneAdelicGL F S0 n) := continuous_jE.comp (Continuous.prodMk_right 1)
  have s1 := (mem_smoothVectors_iff_eventually_translate_eq hρ.1 l.m.fd φ).1 (nss lgS ((ur (piL hρ)).comp jCompInr cS)
    (K := Subgroup.pi Set.univ fun v : S0 => IntegralGLSubgroup v.1 (Fin n))
    ((isOpen_set_pi Set.finite_univ fun v _ => integralGLSubgroup_open).mem_nhds fun _ _ => one_mem _) (x := jH hρ.1 φ)
    (kf.map (π' := (ur (piL hρ)).comp jCompInr cS) LinearMap.id fun k hk =>
      ⟨_, ⟨eR' (1, k), ⟨fun w => (HarishChandraAdmissibility.RealOrthogonalSubgroup (Fin n)).one_mem, fun v => hk v trivial⟩, rfl⟩, rfl⟩))
  have ec : Continuous fun (g : RealPlacesGeneralLinear F n) w i j => (g w).val i j :=
    continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).comp (continuous_apply w)
  obtain ⟨a, a1, a2, a3⟩ := fix_abs flI (piL hρ) (compactApproximateIdentity₂ hρ) ec (fixing_testFunction_pi_GL _ (Fin n)) ν (x := jH hρ.1 φ)
    (kf.mono (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨eR' (k, 1), ⟨fun w => hk w trivial, fun v => one_mem _⟩, rfl⟩))
    ((mem_smoothVectors_iff_eventually_translate_eq hρ.1 l.m.fd φ).2 ((s1.prod_nhds (fs_iff.1 h.1)).mono fun k hk => funext fun x => by
      have : nonarchimedeanMapNormOne k = jCompInr k.1 * finiteAdelicLiftGL k.2 := by
        show _ = pG (eR' (1, k.1), 1) * pG (1, k.2)
        rw [← map_mul]; simp [nonarchimedeanMapNormOne]; rfl
      rw [rt, this, ← mul_assoc]
      exact (congrFun hk.2 _).trans (congrFun hk.1 x)))
  obtain ⟨m, e⟩ := integral_smul_rep_jH_eq_jH_conv hρ.1 l.m.fd ν flI.c1 (a1.continuous.comp ec) a2 φ
  exact ⟨s1, a, a1, a2, congrFun (congrArg Subtype.val (hilbertEmbedding_injective hρ.1 l.m.fd (e.symm.trans a3)))⟩
theorem exists_test_convolution_eq_self (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure] (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ)
    (h : IsSmoothKFiniteGL (ex φ)) : ∃ η, Test η ∧ conv μ (ex φ) η = ex φ := by
  classical
  obtain ⟨ν, hν, e⟩ := haar_prod' (μ.map eR'.symm) (Measure.haar : Measure (RealPlacesGeneralLinear F n))
  obtain ⟨s1, a, a1, a2, a3⟩ := fix_fn hρ ⟨φ, hφ⟩ h Measure.haar
  obtain ⟨J, Jo, Jc, hJ⟩ := lgS _ s1
  have c0 : ν.real J ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨(Jo.measure_pos ν ⟨1, J.one_mem⟩).ne', Jc.measure_lt_top.ne⟩
  have ac : Continuous fun g : RealPlacesGeneralLinear F n => a fun w i j => (g w).val i j := a1.continuous.comp
    (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).comp (continuous_apply w))
  let η : RealPlacesGeneralLinear F n × GS' F S0 n → ℂ := fun p => (a fun w i j => (p.1 w).val i j) *
    (J : Set (GS' F S0 n)).indicator (fun _ => ((ν.real J : ℝ) : ℂ)⁻¹) p.2
  refine ⟨η ∘ eR'.symm, ⟨((ac.comp continuous_fst).mul ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩
    continuous_const).comp continuous_snd)).comp eR'.symm.continuous, HasCompactSupport.comp_homeomorph
      (HasCompactSupport.intro (a2.prod Jc) fun g hg => ?_) eR'.symm.toHomeomorph, ⟨a, fun y =>
        if ∃ s ∈ J, y = fun v i j => (s v).val i j then ((ν.real J : ℝ) : ℂ)⁻¹ else 0, a1, fun g => ?_⟩,
    ((⊥ : Subgroup (RealPlacesGeneralLinear F n)).prod J).comap eR'.symm.toMonoidHom, fun j hj g => ?_, ?_⟩, funext fun x => ?_⟩
  · by_contra h
    exact hg ⟨subset_tsupport _ (left_ne_zero_of_mul h), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)⟩
  · refine congrArg (_ * ·) (if_congr ⟨fun h => ⟨_, h, rfl⟩, fun ⟨s, h1, h2⟩ => ?_⟩ rfl rfl)
    have : (eR'.symm g).2 = s := funext fun v => Units.ext (congrFun h2 v)
    rwa [this]
  · have h1 : (eR'.symm j).1 = 1 := hj.1
    have h2 : (eR'.symm j).2 ∈ J := hj.2
    simp only [Function.comp, η, map_mul, Prod.fst_mul, Prod.snd_mul, h1, one_mul, indicator, SetLike.mem_coe,
      J.mul_mem_cancel_left h2]
  · refine mem_nhdsWithin.2 ⟨_, Jo.preimage eR'.symm.continuous.snd, by simpa using J.one_mem, fun g hg =>
      ⟨funext fun w => Units.ext (Matrix.ext fun i j => ?_), hg.1⟩⟩
    have := congrFun (congrFun (congrFun hg.2 i) j) w
    refine this.trans ?_
    by_cases o : i = j <;> simp [one_apply, o]
  · have := integral_map_equiv (μ := μ) eR'.symm.toHomeomorph.toMeasurableEquiv
      fun p => φ (pj x * jE p) * η p
    refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) (this.symm.trans ?_)
    · show ex φ (x * (g, 1)) * _ = φ (pj x * pG (eR' (eR'.symm g), 1)) * _
      rw [eR'.apply_symm_apply, ex, E2.normOneProjection_mul, projection_eq_normOneProjection (g, 1)]; rfl
    refine (congrArg (fun m => ∫ p, φ (pj x * jE p) * η p ∂m) e).trans ?_
    have : ∀ p : RealPlacesGeneralLinear F n × GS' F S0 n, φ (pj x * jE p) * η p = ((a fun w i j => (p.1 w).val i j) * φ (pj x * archimedeanMapNormOne p.1)) *
        (J : Set (GS' F S0 n)).indicator (fun _ => ((ν.real J : ℝ) : ℂ)⁻¹) p.2 := fun p => by
      by_cases o : p.2 ∈ J
      · have : jE p = archimedeanMapNormOne p.1 * jCompInr p.2 := by simp [archimedeanMapNormOne, jCompInr, ← map_mul]
        rw [this, ← mul_assoc (pj x), show φ (pj x * archimedeanMapNormOne p.1 * jCompInr p.2) = _ from congrFun (hJ o) _]
        simp only [η]; ring
      · simp [η, o]
    simp only [this]
    rw [integral_prod_mul (fun g : RealPlacesGeneralLinear F n => (a fun w i j => (g w).val i j) * φ (pj x * archimedeanMapNormOne g)), a3,
      integral_indicator Jo.measurableSet]
    simp [c0, ex]
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open NumberField
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
theorem flathLocalFactorGL_holds : FlathLocalFactorGL F S0 n := RestrictedProductFlath.flathLocalFactorGL_finitePart n
theorem e4Spec : E4Spec F S0 n := RestrictedProductFlath.e4Spec n
theorem flathGL2_holds : MaassForm.FlathGL2 F S0 := RestrictedProductFlath.flathGL2_finitePart
theorem discrete_GL2_holds : MaassForm.GL2CuspidalDiscreteInnerProduct F S0 := RestrictedProductFlath.discrete_GL2_finitePart
theorem spec2 : MaassForm.GL2CuspidalSpectrumDiscrete F S0 := RestrictedProductFlath.spec2
variable {F S0 n}
theorem inBddL (hn : 1 ≤ n) (l : LeviMeasureData F S0 n) : InBddL l := fun μ hμ _ hρ φ hφ =>
  have : NeZero n := ⟨by omega⟩
  ⟨bddL1 hn (e2Siegel F S0) l μ hμ φ (hρ.1.1 hφ), RestrictedProductFlath.exists_test_convolution_eq_self μ hρ hφ⟩
theorem inFlathL (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n)
    (gen : ∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, WL ψ l (ex φ) = 0 → φ = 0) (hb : HalfBd ψ l) : FlathUniquenessGL ψ l := fun ρ hρ =>
  have : NeZero n := ⟨by omega⟩
  ⟨RestrictedProductFlath.flath_exists_local_components_levi hρ (gen ρ hρ), fun 𝒰 h => ⟨fun _ hφ s => RestrictedProductFlath.flath_whittaker_factorization_levi hρ h hφ s, hb ρ hρ 𝒰 h⟩⟩
end LocalHarmonicAnalysis
end
