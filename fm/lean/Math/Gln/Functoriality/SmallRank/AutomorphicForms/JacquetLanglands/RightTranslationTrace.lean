import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
variable {F : Type} [Field F] [NumberField F]
section gen
variable {H : Type} [Group H] (i : FiniteAdelicGL2 F →* H)
def IsRightTranslationStable (W : Submodule ℂ (H → ℂ)) : Prop := ∀ g, ∀ φ ∈ W, SymplecticTransfer.rt (i g) φ ∈ W
def IsIrreducibleStable (τ : Submodule ℂ (H → ℂ)) : Prop := τ ≠ ⊥ ∧ IsRightTranslationStable i τ ∧ ∀ τ' ≤ τ, IsRightTranslationStable i τ' → τ' = ⊥ ∨ τ' = τ
def rep (A : Submodule ℂ (H → ℂ)) (hA : IsRightTranslationStable i A) : Rp (FiniteAdelicGL2 F) where
  Y := A
  π :=
    { toFun := fun g =>
        { toFun := fun φ => ⟨SymplecticTransfer.rt (i g) φ.1, hA g _ φ.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        ext φ x
        show φ.1 (x * i 1) = φ.1 x
        simp
      map_mul' := fun a b => by
        ext φ x
        show φ.1 (x * i (a * b)) = φ.1 (x * i a * i b)
        rw [map_mul, mul_assoc] }
variable {i} {A : Submodule ℂ (H → ℂ)} (hA : IsRightTranslationStable i A)
abbrev cm (W : Submodule ℂ (H → ℂ)) : Submodule ℂ A := W.comap A.subtype
def cmV (W : Submodule ℂ (H → ℂ)) : Submodule ℂ (rep i A hA).Y := cm W
def mp (W : Submodule ℂ (rep i A hA).Y) : Submodule ℂ (H → ℂ) := Submodule.map A.subtype (id W : Submodule ℂ A)
theorem isRightTranslationStable_map {W : Submodule ℂ (rep i A hA).Y} (h : StV (rep i A hA) W) :
    IsRightTranslationStable i (mp hA W) := by
  rintro g _ ⟨φ, hφ, rfl⟩
  exact ⟨_, h g φ hφ, rfl⟩
theorem stable_comap_of_isRightTranslationStable {W : Submodule ℂ (H → ℂ)} (h : IsRightTranslationStable i W) : StV (rep i A hA) (cmV hA W) :=
  fun g φ hφ => h g _ hφ
theorem irr_cm {τ : Submodule ℂ (H → ℂ)} (hτ : τ ≤ A) (h : IsIrreducibleStable i τ) :
    IsIrreducibleSubrep (rep i A hA) (cmV hA τ) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun e => h0 ?_, stable_comap_of_isRightTranslationStable hA h1, fun W' hW hs => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
    have : (⟨φ, hτ hφ⟩ : A) ∈ (cm τ : Submodule ℂ A) := hφ
    have h3 : (⟨φ, hτ hφ⟩ : A) = 0 := (Submodule.eq_bot_iff _).1 e _ this
    exact congrArg Subtype.val h3
  · have hle : mp hA W' ≤ τ := by
      rintro _ ⟨φ, hφ, rfl⟩
      exact hW hφ
    rcases h2 _ hle (isRightTranslationStable_map hA hs) with e | e
    · left
      refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
      have : (φ : A).1 ∈ mp hA W' := ⟨φ, hφ, rfl⟩
      rw [e] at this
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
    · right
      refine le_antisymm hW fun φ hφ => ?_
      have h3 : (φ : A).1 ∈ mp hA W' := by
        rw [e]
        exact hφ
      obtain ⟨ψ, hψ, e'⟩ := h3
      have : ψ = φ := Subtype.ext e'
      exact this ▸ hψ
theorem nice_rep (sm : ∀ φ ∈ A, IsOpen {g | SymplecticTransfer.rt (i g) φ = φ})
    (adm : ∀ J : Subgroup (FiniteAdelicGL2 F), IsOpen (J : Set (FiniteAdelicGL2 F)) → ∃ B : Submodule ℂ (H → ℂ), FiniteDimensional ℂ B ∧
      ∀ φ ∈ A, (∀ j ∈ J, SymplecticTransfer.rt (i j) φ = φ) → φ ∈ B)
    (ss : ∀ W ≤ A, IsRightTranslationStable i W → W ≤ sSup {τ | IsIrreducibleStable i τ ∧ τ ≤ W} ∧ ∃ W' ≤ A, IsRightTranslationStable i W' ∧ Disjoint W W' ∧ W ⊔ W' = A) :
    Nice (rep i A hA) := by
  have hsm : SymplecticTransfer.Smooth (rep i A hA).π := fun ξ => by
    have := sm (ξ : A).1 (ξ : A).2
    convert this using 1
    ext g
    exact Subtype.ext_iff
  refine ⟨hsm, ⟨hsm, fun J hJ => ?_⟩, fun W hW => ?_⟩
  · obtain ⟨B, hB, hf⟩ := adm J hJ
    refine ⟨cmV hA B, ?_, fun ξ hξ => hf _ (ξ : A).2 fun j hj => congrArg Subtype.val (hξ j hj)⟩
    let e : (cm B : Submodule ℂ A) →ₗ[ℂ] B :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (FiniteDimensional.of_injective e fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : B => z.1) h)) :
      FiniteDimensional ℂ (cm B : Submodule ℂ A))
  · have hle : mp hA W ≤ A := by
      rintro _ ⟨φ, -, rfl⟩
      exact φ.2
    obtain ⟨s1, C, hC, hCs, hd, hc⟩ := ss _ hle (isRightTranslationStable_map hA hW)
    refine ⟨?_, cmV hA C, stable_comap_of_isRightTranslationStable hA hCs, ?_, ?_⟩
    · intro φ hφ
      let T : Set (Submodule ℂ (rep i A hA).Y) := {W'' | IsIrreducibleSubrep (rep i A hA) W'' ∧ W'' ≤ W}
      have h3 : sSup {τ | IsIrreducibleStable i τ ∧ τ ≤ mp hA W} ≤
          mp hA (sSup T) := by
        refine sSup_le fun τ ⟨hτ, hτW⟩ => ?_
        have hτA := hτW.trans hle
        intro x hx
        refine ⟨⟨x, hτA hx⟩, ?_, rfl⟩
        refine (le_sSup (a := (cmV hA τ)) ⟨irr_cm hA hτA hτ, ?_⟩ :
          _ ≤ sSup T) (show (⟨x, hτA hx⟩ : A) ∈ (cm τ : Submodule ℂ A) from hx)
        intro y hy
        obtain ⟨z, hz, e⟩ := hτW hy
        have : z = y := Subtype.ext e
        exact this ▸ hz
      obtain ⟨ψ, hψ, e⟩ := h3 (s1 ⟨φ, hφ, rfl⟩)
      have : ψ = φ := Subtype.ext e
      exact this ▸ hψ
    · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
      have : (x : A).1 ∈ mp hA W ⊓ C := ⟨⟨x, hx, rfl⟩, hx'⟩
      rw [hd.eq_bot] at this
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
    · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
      have hx : (x : A).1 ∈ mp hA W ⊔ C := by
        rw [hc]
        exact (x : A).2
      obtain ⟨a, ⟨a', ha', rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 hx
      have hbA : b ∈ A := by
        rw [← hc]
        exact Submodule.mem_sup_right hb
      have : x = a' + (⟨b, hbA⟩ : A) := Subtype.ext e.symm
      rw [this]
      exact Submodule.add_mem_sup ha' (show (⟨b, hbA⟩ : A) ∈ (cm C : Submodule ℂ A) from hb)
def ev : (rep i A hA).Y →ₗ[ℂ] (H → ℂ) := A.subtype
theorem ev_inj : Function.Injective (ev hA) := Subtype.val_injective
theorem ev_π (g : FiniteAdelicGL2 F) (y : (rep i A hA).Y) : ev hA ((rep i A hA).π g y) = SymplecticTransfer.rt (i g) (ev hA y) := rfl
theorem ev_mem (y : (rep i A hA).Y) : ev hA y ∈ A := Subtype.property (p := (· ∈ A)) y
theorem trace_rep_eq_of_hasTraceOnFiniteSpace [LG (FiniteAdelicGL2 F)] (mf : Measure (FiniteAdelicGL2 F)) [IsTwoSidedHaarMeasure mf] (hO : SimpleTraceFormula.SmoothOperatorCalculus) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGL2 F))
    (hs : SymplecticTransfer.Smooth (rep i A hA).π) {K : Subgroup (FiniteAdelicGL2 F)} {B : Submodule ℂ (H → ℂ)}
    (hB : ∀ φ, φ ∈ B ↔ φ ∈ A ∧ ∀ k ∈ K, SymplecticTransfer.rt (i k) φ = φ) {f : FiniteAdelicGL2 F → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hK : BiInv K f) {c : ℂ}
    (h : HasTraceOnFiniteSpace i mf B f c) : trR mf (rep i A hA) f = c := by
  obtain ⟨fd, Bo, hBo, rfl⟩ := h
  obtain ⟨-, h1⟩ := hO (FiniteAdelicGL2 F) mf td
  obtain ⟨isop, -, -, tr, -⟩ := h1 _ hs
  have hBA : B ≤ A := fun φ hφ => ((hB φ).1 hφ).1
  set T := opR mf (rep i A hA) f with hT
  have e1 : ∀ y x, ev hA (T y) x = ∫ h, f h * ev hA y (x * i h) ∂mf := fun y x =>
    isop f hf ((LinearMap.proj x).comp (ev hA)) y
  have e2 : ∀ y, ∀ k ∈ K, (rep i A hA).π k (T y) = T y := fun y k hk => by
    have := (tr f k hf).1
    have e : (fun x => f (k⁻¹ * x)) = f := funext fun x => (hK k⁻¹ (inv_mem hk) x).1
    rw [e] at this
    exact (LinearMap.congr_fun this y).symm
  have inB : ∀ y, ev hA (T y) ∈ B := fun y =>
    (hB _).2 ⟨ev_mem hA _, fun k hk => by rw [← ev_π, e2 y k hk]⟩
  let incl : B →ₗ[ℂ] (rep i A hA).Y := Submodule.inclusion hBA
  have ev_incl : ∀ φ : B, ev hA (incl φ) = φ.1 := fun _ => rfl
  let al : B →ₗ[ℂ] LinearMap.range T := T.rangeRestrict ∘ₗ incl
  let be : LinearMap.range T →ₗ[ℂ] B := LinearMap.codRestrict B (ev hA ∘ₗ (LinearMap.range T).subtype) (by
    rintro ⟨_, y, rfl⟩
    exact inB y)
  have hbe : Function.Injective be := fun x y h => Subtype.ext (ev_inj hA (congrArg (fun z : B => z.1) h))
  have fR : Module.Finite ℂ (LinearMap.range T) := Module.Finite.of_injective be hbe
  have c1 : be ∘ₗ al = Bo := by
    ext φ x
    rw [hBo φ x]
    exact (e1 (incl φ) x)
  have c2 : ∀ hh : ∀ x ∈ LinearMap.range T, T x ∈ LinearMap.range T, T.restrict hh = al ∘ₗ be := fun hh => by
    ext ⟨_, y, rfl⟩
    rfl
  show SimpleTraceFormula.finiteRankTrace₃ T = _
  rw [SimpleTraceFormula.finiteRankTrace₃]
  refine (congrArg _ (c2 _)).trans ?_
  rw [LinearMap.trace_comp_comm', c1]
end gen
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (cv adj LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ cp BiInv)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.RightTranslationTraceIdentity
section trf
variable {F : Type} [Field F] [NumberField F] [LG (FiniteAdelicGL2 F)] {H : Type} [Group H] {i : FiniteAdelicGL2 F →* H}
  {mf : Measure (FiniteAdelicGL2 F)} [mf.IsHaarMeasure] {V : Submodule ℂ (H → ℂ)} {K : Subgroup (FiniteAdelicGL2 F)}
theorem lc_right (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) {φ : H → ℂ} (hφ : ∀ k ∈ K, ∀ x, φ (x * i k) = φ x) (x : H) :
    IsLocallyConstant fun h => φ (x * i h) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun h => ⟨(fun y => h⁻¹ * y) ⁻¹' (K : Set (FiniteAdelicGL2 F)),
    hK.preimage (continuous_const.mul continuous_id), by simp [K.one_mem], fun h' hh' => ?_⟩
  have e : h' = h * (h⁻¹ * h') := by group
  show φ (x * i h') = φ (x * i h)
  rw [e, map_mul, ← mul_assoc, hφ _ hh']
theorem integrable_aux (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) {φ : H → ℂ} (hφ : ∀ k ∈ K, ∀ x, φ (x * i k) = φ x)
    {f : FiniteAdelicGL2 F → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (x : H) : Integrable (fun h => f h * φ (x * i h)) mf :=
  (hf.1.continuous.mul (lc_right hK hφ x).continuous).integrable_of_hasCompactSupport
    (hf.2.mul_right (f' := fun h => φ (x * i h)))
theorem hasTraceOnFiniteSpace_sum (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) (hV : ∀ φ ∈ V, ∀ k ∈ K, ∀ x, φ (x * i k) = φ x)
    {J : Type} [Fintype J] [Nonempty J] (A : J → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) (c : J → ℂ) (hf : ∀ j, IsLocallyConstantCompactSupport₂ (f j))
    (hc : ∀ j, HasTraceOnFiniteSpace i mf V (f j) (c j)) : HasTraceOnFiniteSpace i mf V (fun g => ∑ j, A j * f j g) (∑ j, A j * c j) := by
  obtain ⟨j0⟩ := ‹Nonempty J›
  choose B hB ht using fun j => (hc j).2
  refine ⟨(hc j0).1, ∑ j, A j • B j, fun φ x => ?_, ?_⟩
  · have e : ((∑ j, A j • B j) φ : V).1 x = ∑ j, A j * (B j φ).1 x := by
      simp [LinearMap.sum_apply, Finset.sum_apply]
    rw [e]
    simp_rw [hB]
    have e2 : ∀ h, (∑ j, A j * f j h) * φ.1 (x * i h) = ∑ j, A j * (f j h * φ.1 (x * i h)) := fun h => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    simp_rw [e2]
    rw [integral_finsetSum _ fun j _ => (integrable_aux hK (hV _ φ.2) (hf j) x).const_mul (A j)]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ht, smul_eq_mul]
theorem holomorphicForm_mul_right_of_mem_level {φ : AdelicGL2₂ F → ℂ} (h : φ ∈ HolomorphicFormsOfLevel K) : ∀ k ∈ K, ∀ x, φ (x * iF F k) = φ x := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => intro _ _ _; rfl
  | add a b _ _ ha hb =>
    intro k hk x
    show a (x * iF F k) + b (x * iF F k) = a x + b x
    rw [ha k hk x, hb k hk x]
  | smul c a _ ha =>
    intro k hk x
    show c • a (x * iF F k) = c • a x
    rw [ha k hk x]
end trf
section ten
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem component_localInclusion_self (v : Pl F) (x : GLv (Fin 2) v) : cp v (localToFiniteAdelicGL2 v x) = x := AutomorphicRepresentationsGL.Loc.cp_jF_snd v x
theorem component_localInclusion_of_ne₂ {u v : Pl F} (h : u ≠ v) (x : GLv (Fin 2) v) : cp u (localToFiniteAdelicGL2 v x) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h x
theorem component_awayFrom_of_ne {u v : Pl F} (h : u ≠ v) (g : FiniteAdelicGL2 F) : cp u (off v g) = cp u g := by
  simp [off, component_localInclusion_of_ne₂ h]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lcc_ten_of_lcc [LG (FiniteAdelicGL2 F)] {f : FiniteAdelicGL2 F → ℂ} {z : GLv (Fin 2) v → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hz : IsLocallyConstantCompactSupport₂ z) : IsLocallyConstantCompactSupport₂ (tensorAtPlace v f z) := by
  have cc : Continuous (cp (n := 2) (K := F) v) := AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v
  have cj : Continuous (localToFiniteAdelicGL2 (F := F) v) := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (K := F) (n := 2) v)
  have co : Continuous (off (F := F) v) := continuous_id.mul (cj.comp cc).inv
  refine ⟨(hf.1.comp_continuous co).mul (hz.1.comp_continuous cc), ?_⟩
  refine HasCompactSupport.intro (K := (fun p : FiniteAdelicGL2 F × GLv (Fin 2) v => p.1 * localToFiniteAdelicGL2 v p.2) ''
    (tsupport f ×ˢ tsupport z)) ((hf.2.isCompact.prod hz.2.isCompact).image
      (continuous_fst.mul (cj.comp continuous_snd))) fun g hg => ?_
  by_contra hne
  have h1 : f (off v g) ≠ 0 := fun h => hne (by simp [tensorAtPlace, h])
  have h2 : z (cp v g) ≠ 0 := fun h => hne (by simp [tensorAtPlace, h])
  exact hg ⟨(off v g, cp v g), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, by simp [off]⟩
theorem spherical_convolution {μ : Measure (GLv (Fin 2) v)} {x y : GLv (Fin 2) v → ℂ} (hy : IsSphericalTestFunction v y)
    (H : ∀ y, IsSphericalTestFunction v y → IsSphericalTestFunction v (cv μ y x)) (m : ℕ) : IsSphericalTestFunction v (iteratedConvolution₂ v μ y x m) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    show IsSphericalTestFunction v ((fun z => cv μ z x)^[m + 1] y)
    rw [Function.iterate_succ_apply']
    exact H _ ih
end ten
section poly
def ex : Multiplicative ℝ →* ℂ[X] where
  toFun m := C ((Real.exp m.toAdd : ℝ) : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [Real.exp_add]
theorem ex_ofAdd (t : ℝ) : ex (.ofAdd t) = C ((Real.exp t : ℝ) : ℂ) := rfl
theorem sum_lin (T : ℕ → ℂ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (n : ι → ℕ) :
    (∑ j ∈ s, C (c j) * X ^ n j : ℂ[X]).sum (fun m a => a * T m) = ∑ j ∈ s, c j * T (n j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.sum_add_index _ _ _ (by simp) (by intros; ring), ih,
      C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by simp)]
theorem exp_prod {W : Type} [Fintype W] (t : W → ℝ) :
    ∏ w, C ((Real.exp (t w) : ℝ) : ℂ) = (C ((Real.exp (∑ w, t w) : ℝ) : ℂ) : ℂ[X]) := by
  rw [← map_prod, Real.exp_sum]; push_cast; rfl
variable {F : Type} [Field F] [NumberField F]
theorem lvP_map_eq_prod_factors (α : Fˣ) (ε : RP F → Bool) :
    (X - C (2 * Real.cosh (∑ w, sg (ε w) * lg α w / 2) : ℝ)).map (algebraMap ℝ ℂ) =
      (X - ∏ w : RP F, ex (.ofAdd (sg (ε w) * lg α w / 2)) - ∏ w : RP F, ex (.ofAdd (-(sg (ε w) * lg α w / 2))) : ℂ[X]) := by
  simp_rw [ex_ofAdd]
  rw [exp_prod, exp_prod, sub_sub, ← C_add, Polynomial.map_sub, map_X, map_C, Finset.sum_neg_distrib,
    Real.cosh_eq]
  congr 2
  show (((2 * ((Real.exp _ + Real.exp _) / 2) : ℝ)) : ℂ) = _
  push_cast; ring
theorem monic_lvP (α : Fˣ) : (lvP α).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).map _
end poly
section real
theorem exists_bump : ∃ b : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ (∀ x, b (-x) = b x) ∧
    (∀ x, 0 ≤ b x) ∧ (∀ x, 1 ≤ |x| → b x = 0) ∧ b 0 = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, f.neg, f.nonneg', fun x hx => ?_, ?_⟩
  · refine f.zero_of_le_dist ?_
    show (1 : ℝ) ≤ _
    simpa [Real.dist_eq] using hx
  · refine f.one_of_mem_closedBall ?_
    simp [f]
def bp (b : ℝ → ℝ) (l ρ : ℝ) : ℝ := b (ρ - l) + b (ρ + l)
def gg (b : ℝ → ℝ) (l r ρ : ℝ) : ℝ := bp b l (ρ - r) + bp b l (ρ + r)
variable {b : ℝ → ℝ}
theorem cs_add (hs : HasCompactSupport b) (c : ℝ) : HasCompactSupport fun ρ => b (ρ + c) :=
  hs.comp_homeomorph (Homeomorph.addRight c)
theorem cs_sub (hs : HasCompactSupport b) (c : ℝ) : HasCompactSupport fun ρ => b (ρ - c) := by
  simpa [sub_eq_add_neg] using cs_add hs (-c)
theorem contDiff_comp_add_const (hd : ContDiff ℝ (⊤ : ℕ∞) b) (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun ρ => b (ρ + c) :=
  hd.comp (contDiff_id.add contDiff_const)
theorem contDiff_comp_sub_const (hd : ContDiff ℝ (⊤ : ℕ∞) b) (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun ρ => b (ρ - c) :=
  hd.comp (contDiff_id.sub contDiff_const)
theorem contDiff_bp (hd : ContDiff ℝ (⊤ : ℕ∞) b) (l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bp b l) := (contDiff_comp_sub_const hd l).add (contDiff_comp_add_const hd l)
theorem hasCompactSupport_bp (hs : HasCompactSupport b) (l : ℝ) : HasCompactSupport (bp b l) := (cs_sub hs l).add (cs_add hs l)
theorem contDiff_gg (hd : ContDiff ℝ (⊤ : ℕ∞) b) (l r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gg b l r) :=
  (contDiff_comp_sub_const (contDiff_bp hd l) r).add (contDiff_comp_add_const (contDiff_bp hd l) r)
theorem hasCompactSupport_gg (hs : HasCompactSupport b) (l r : ℝ) : HasCompactSupport (gg b l r) :=
  (cs_sub (hasCompactSupport_bp hs l) r).add (cs_add (hasCompactSupport_bp hs l) r)
theorem bp_neg_of_even (he : ∀ x, b (-x) = b x) (l x : ℝ) : bp b l (-x) = bp b l x := by
  unfold bp
  rw [show -x - l = -(x + l) by ring, show -x + l = -(x - l) by ring, he, he, add_comm]
theorem gg_neg_of_even (he : ∀ x, b (-x) = b x) (l r x : ℝ) : gg b l r (-x) = gg b l r x := by
  unfold gg
  rw [show -x - r = -(x + r) by ring, show -x + r = -(x - r) by ring, bp_neg_of_even he, bp_neg_of_even he, add_comm]
theorem gg_eq_zero_of_abs_lt_one (hz : ∀ x, 1 ≤ |x| → b x = 0) {l r ρ : ℝ} (hl : 2 + |r| < l) (hρ : |ρ| < 1) : gg b l r ρ = 0 := by
  have h1 := abs_lt.1 hρ
  have h2 := abs_le.1 (le_refl |r|)
  unfold gg bp
  rw [hz _ (le_abs.2 (Or.inr (by linarith))), hz _ (le_abs.2 (Or.inl (by linarith))),
    hz _ (le_abs.2 (Or.inr (by linarith))), hz _ (le_abs.2 (Or.inl (by linarith)))]
  simp
theorem cosh_int {p : ℝ → ℝ} (hc : Continuous p) (hs : HasCompactSupport p) (r : ℝ) :
    ∫ ρ, Real.cosh ρ * (p (ρ - r) + p (ρ + r)) = (Real.exp r + Real.exp (-r)) * ∫ ρ, Real.cosh ρ * p ρ := by
  have i0 : ∀ c, Integrable fun ρ => Real.cosh (ρ + c) * p ρ := fun c =>
    ((Real.continuous_cosh.comp (continuous_id.add continuous_const)).mul hc).integrable_of_hasCompactSupport hs.mul_left
  have e1 : ∫ ρ, Real.cosh ρ * p (ρ - r) = ∫ ρ, Real.cosh (ρ + r) * p ρ := by
    simpa using integral_sub_right_eq_self (fun ρ => Real.cosh (ρ + r) * p ρ) r
  have e2 : ∫ ρ, Real.cosh ρ * p (ρ + r) = ∫ ρ, Real.cosh (ρ + -r) * p ρ := by
    simpa using integral_add_right_eq_self (fun ρ => Real.cosh (ρ + -r) * p ρ) r
  have j1 : Integrable fun ρ => Real.cosh ρ * p (ρ - r) := by
    simpa using (i0 r).comp_sub_right r
  have j2 : Integrable fun ρ => Real.cosh ρ * p (ρ + r) := by
    simpa using (i0 (-r)).comp_add_right r
  simp_rw [mul_add]
  rw [integral_add j1 j2, e1, e2, ← integral_add (i0 r) (i0 (-r)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  show Real.cosh (ρ + r) * p ρ + Real.cosh (ρ + -r) * p ρ = (Real.exp r + Real.exp (-r)) * (Real.cosh ρ * p ρ)
  rw [Real.cosh_add, Real.cosh_add, Real.cosh_neg, Real.sinh_neg, Real.cosh_eq r]
  ring
theorem mass_int {t : RealGL2 → ℂ} {β g : ℝ → ℝ} (h : ∀ s ρ, AbelTransform₂ t s ρ = β s * g ρ) :
    ∫ s, mass t s = (((∫ s, β s) * ∫ ρ, Real.cosh ρ * g ρ : ℝ) : ℂ) := by
  have e : ∀ s, mass t s = ((β s * ∫ ρ, Real.cosh ρ * g ρ : ℝ) : ℂ) := fun s => by
    unfold mass
    simp_rw [h]
    have e' : ∀ r : ℝ, (Real.cosh r : ℂ) * (β s * g r) = ((β s * (Real.cosh r * g r) : ℝ) : ℂ) := fun r => by
      push_cast; ring
    simp_rw [e']
    rw [integral_complex_ofReal, integral_const_mul]
  simp_rw [e]
  rw [integral_complex_ofReal, integral_mul_const]
end real
end QuaternionJacquetLanglands.RightTranslationTraceIdentity
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (cv adj LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ cp BiInv)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.RightTranslationTraceIdentity
variable {F : Type} [Field F] [NumberField F]
def RealPlacesCoshProduct (r : RP F → ℝ) : ℂ := ∏ w, (((Real.exp (r w) : ℝ) : ℂ) + ((Real.exp (-r w) : ℝ) : ℂ))
theorem lvP_eq_sum_realPlacesCoshProduct {J : Type} [Fintype J] (α : Fˣ) (a : J → ℂ) (n : J → ℕ) (r : J → RP F → ℝ)
    (hL : ∑ j, a j • ((X : ℂ[X]) ^ n j * ∏ w, (ex (.ofAdd (r j w)) + ex (.ofAdd (-r j w)))) =
      ∏ ε : RP F → Bool, (X - ∏ w, ex (.ofAdd (sg (ε w) * lg α w / 2)) - ∏ w, ex (.ofAdd (-(sg (ε w) * lg α w / 2))))) :
    lvP α = ∑ j, C (a j * RealPlacesCoshProduct (r j)) * X ^ n j := by
  unfold lvP
  simp_rw [lvP_map_eq_prod_factors]
  rw [← hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [ex_ofAdd, ← C_add]
  rw [← map_prod, smul_eq_C_mul, C_mul]
  unfold RealPlacesCoshProduct
  ring
theorem vanish {W : Type} [Fintype W] [DecidableEq W] (l : W → ℝ) {R : Type} [CommRing R] (σ : W → Multiplicative ℝ →* R) :
    ∏ ε : W → Bool, ((∏ w, σ w (.ofAdd (l w / 2)) + ∏ w, σ w (.ofAdd (-(l w / 2)))) -
      ∏ w, σ w (.ofAdd (sg (ε w) * l w / 2)) - ∏ w, σ w (.ofAdd (-(sg (ε w) * l w / 2)))) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ fun _ => true) ?_
  have e : sg true = 1 := if_pos rfl
  simp only [e, one_mul]
  ring
theorem ti (hT0 : CuspidalKernelTraceIdentity) (hL2 : ConstantTermVanishingFamily) (hLV : SignProductSymmetricExpansion) (hAS : AbelSurjectivity) (hSK : SatakeTransformFacts) (hS : RealGL2BasicProperties) (hT : SimpleTraceFormula.AdelicGroupProperties) : HeckeTraceIdentity := by
  intro F _ _ _ hd Q mf K v u μ α h f x y hmf hK hμ hμ1 hh hAlf hf hx hy huv hsep hBi
  have : LG (FiniteAdelicGL2 F) := (hT F 2).lgF
  have := hmf
  obtain ⟨J, _, a, n, r, hL⟩ := hLV (RP F) (lg α)
  obtain ⟨b, bd, bs, be, bn, bz, b0⟩ := exists_bump
  set l₀ : ℝ := 3 + ∑ j, ∑ w, |r j w| with hl₀
  have hl : ∀ j w, 2 + |r j w| < l₀ := fun j w => by
    have h1 : |r j w| ≤ ∑ w, |r j w| :=
      Finset.single_le_sum (f := fun w => |r j w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    have h2 : ∑ w, |r j w| ≤ ∑ j, ∑ w, |r j w| :=
      Finset.single_le_sum (f := fun j => ∑ w, |r j w|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    linarith
  have ht : ∀ j w, ∃ t, SmP t ∧ ∀ β s ρ, AbelTransform₂ (t β) s ρ = (b (s - n j * lg α w) : ℝ) * (gg b l₀ (r j w) ρ : ℝ) :=
    fun j w => hAS (fun s => b (s - n j * lg α w)) (gg b l₀ (r j w)) 1 (contDiff_comp_sub_const bd _) (cs_sub bs _) (contDiff_gg bd _ _)
      (hasCompactSupport_gg bs _ _) (gg_neg_of_even be _ _) one_pos fun ρ hρ => gg_eq_zero_of_abs_lt_one bz (hl j w) hρ
  choose t htS htA using ht
  have hSat := (hSK F v μ hμ hμ1).2
  have hxs : IsSphericalTestFunction v x := hx.1
  have sp : ∀ m, IsSphericalTestFunction v (iteratedConvolution₂ v μ y x m) := spherical_convolution hy fun z hz => ((hSat x hxs).2.1 z hz).1
  have lc : ∀ m, IsLocallyConstantCompactSupport₂ (tensorAtPlace v f (iteratedConvolution₂ v μ y x m)) := fun m => lcc_ten_of_lcc hf (sp m).1
  have lca : ∀ j, IsLocallyConstantCompactSupport₂ (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) := fun j =>
    ⟨(lc (n j)).1.comp (fun z => a j • z), (lc (n j)).2.comp_left (g := fun z => a j • z) (smul_zero (a j))⟩
  have hCT : ∀ β : RP F → Bool, KernelConstantTermVanishes (∑ j, tn (fun w => t j w (β w)) (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j)))) := fun β => by
    refine hL2 F v μ α h f x y J a n r (fun _ p => ((b p.1 * bp b l₀ p.2 : ℝ) : ℂ)) β
      (fun j w => t j w (β w)) hμ hμ1 hh hAlf hf hx hy (fun R _ _ σ => ?_) fun j w => ⟨?_, fun s ρ => ?_⟩
    · rw [hL R σ]
      exact vanish _ σ
    · obtain ⟨G, g1, g2, g3⟩ := htS j w
      rw [g3]
      exact hS.2.2.2.1 G ⟨g1.continuous, g2⟩ _
    · rw [htA]
      simp only [gg]
      push_cast
      ring
  have hBi' : ∀ j, BiInv K (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) := fun j k hk z => by
    simp only [Pi.smul_apply, (hBi (n j) k hk z).1, (hBi (n j) k hk z).2, and_self]
  have hReg : ∀ j, Reg (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) := fun j => ⟨u, fun g hg => by
    have h1 : f (off v g) ≠ 0 := fun h0 => hg (by simp [tensorAtPlace, h0])
    have := hsep _ h1
    rwa [component_awayFrom_of_ne huv] at this⟩
  obtain ⟨c₁, c₂, hc, hE⟩ := hT0 F hd Q mf K J t (fun j => a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) hmf hK
    (fun j => ⟨htS j, lca j, hBi' j, hReg j⟩) hCT
  have hP := lvP_eq_sum_realPlacesCoshProduct α a n r (hL ℂ[X] (fun _ => ex) X)
  have hJ : Nonempty J := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (monic_lvP α).ne_zero (by rw [hP]; simp)
  have hM : ∀ j w, ∫ s, mass (t j w false) s = (((∫ s, b s) * ∫ ρ, Real.cosh ρ * bp b l₀ ρ : ℝ) : ℂ) *
      (((Real.exp (r j w) : ℝ) : ℂ) + ((Real.exp (-r j w) : ℝ) : ℂ)) := fun j w => by
    have e1 : ∫ s, b (s - n j * lg α w) = ∫ s, b s := integral_sub_right_eq_self b _
    have e2 := cosh_int (contDiff_bp bd l₀).continuous (hasCompactSupport_bp bs l₀) (r j w)
    rw [mass_int (β := fun s => b (s - n j * lg α w)) (g := gg b l₀ (r j w)) (htA j w false)]
    simp only [gg]
    rw [e1, e2]
    push_cast
    ring
  have p1 : 0 < ∫ s, b s :=
    bd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bs bn (x := 0) (by rw [b0]; norm_num)
  have p2 : 0 < ∫ ρ, Real.cosh ρ * bp b l₀ ρ := by
    have hn : ∀ ρ, 0 ≤ bp b l₀ ρ := fun ρ => add_nonneg (bn _) (bn _)
    refine (Real.continuous_cosh.mul (contDiff_bp bd l₀).continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_bp bs l₀).mul_left (fun ρ => mul_nonneg (Real.cosh_pos ρ).le (hn ρ)) (x := l₀) ?_
    have : 0 < bp b l₀ l₀ := by
      have := bn (l₀ + l₀)
      simp only [bp, sub_self, b0]
      linarith
    exact (mul_pos (Real.cosh_pos _) this).ne'
  set Cc : ℂ := (((∫ s, b s) * ∫ ρ, Real.cosh ρ * bp b l₀ ρ : ℝ) : ℂ) with hCc
  have hC : Cc ≠ 0 := by
    rw [hCc]
    exact_mod_cast (mul_pos p1 p2).ne'
  have hprod : ∀ j, ∏ w, ∫ s, mass (t j w false) s = Cc ^ Fintype.card (RP F) * RealPlacesCoshProduct (r j) := fun j => by
    simp_rw [hM]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  simp_rw [hprod] at hE
  have hE2 : ∑ j, RealPlacesCoshProduct (r j) * c₁ j = (-1) ^ Fintype.card (RP F) * ∑ j, RealPlacesCoshProduct (r j) * c₂ j := by
    refine mul_left_cancel₀ (pow_ne_zero (Fintype.card (RP F)) hC) ?_
    simp_rw [mul_assoc, ← Finset.mul_sum] at hE
    rw [hE]
    ring
  have hfun : (fun g => (lvP α).sum fun m c => c * tensorAtPlace v f (iteratedConvolution₂ v μ y x m) g) =
      fun g => ∑ j, RealPlacesCoshProduct (r j) * (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) g := by
    funext g
    rw [hP, sum_lin (fun m => tensorAtPlace v f (iteratedConvolution₂ v μ y x m) g)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  refine ⟨∑ j, RealPlacesCoshProduct (r j) * c₁ j, hasTraceOnFiniteSpace_sum hK.1 (fun φ hφ => holomorphicForm_mul_right_of_mem_level hφ) _ _ _ lca fun j => (hc j).1, ?_⟩
  have hs : (-1 : ℂ) ^ Fintype.card (RP F) * ∑ j, RealPlacesCoshProduct (r j) * c₁ j = ∑ j, RealPlacesCoshProduct (r j) * c₂ j := by
    rw [hE2, ← mul_assoc, ← mul_pow]
    simp
  rw [hs]
  exact hasTraceOnFiniteSpace_sum (V := FormsOfLevel₃ Q.Γ ℂ K) (i := MonoidHom.id _) hK.1
    (fun φ (hφ : φ ∈ FormsOfLevel₃ Q.Γ ℂ K) k hk z => (show _ ∧ _ from hφ).2 k hk z) _ _ _ lca fun j => (hc j).2
end QuaternionJacquetLanglands.RightTranslationTraceIdentity
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP reE)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.SpectralTestFunctions
variable {F : Type} [Field F] [NumberField F]
theorem coe_ne {a : 𝓞 F} (h : a ≠ 0) : (a : F) ≠ 0 := by simpa using h
theorem norm_unit_at_finitePlace (η : (𝓞 F)ˣ) (u : Pl F) : ‖toV u ((η : 𝓞 F) : F)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) (η : 𝓞 F)
  have h2 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have e : ((η : 𝓞 F) : F) * (((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul, Units.mul_inv, map_one]
  have h3 : ‖toV u ((η : 𝓞 F) : F)‖ * ‖toV u (((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)‖ = 1 := by
    rw [← norm_mul, ← map_mul, e, map_one, norm_one]
  nlinarith [norm_nonneg (toV u ((η : 𝓞 F) : F)), norm_nonneg (toV u (((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F))]
theorem beta_props (v : Pl F) : ∃ β : 𝓞 F, β ≠ 0 ∧ ‖toV v (β : F)‖ < 1 ∧
    ∀ u, u ≠ v → ‖toV u (β : F)‖ = 1 := by
  obtain ⟨π, hπ⟩ := CellEstimates.exists_pi v
  have c0 := classNumber_ne_zero F
  have π0 : π ≠ 0 := by
    rintro rfl; rw [Ideal.span_singleton_zero] at hπ; exact pow_ne_zero _ v.ne_bot hπ.symm
  refine ⟨π, π0, ?_, fun u hu => ?_⟩
  · rw [SymplecticTransfer.norm_toCompletion_lt_one_iff₂]
    have : π ∈ v.asIdeal ^ classNumber F := hπ ▸ Ideal.mem_span_singleton_self π
    exact Ideal.pow_le_self c0 this
  · refine le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one π) (not_lt.1 fun h => ?_)
    rw [SymplecticTransfer.norm_toCompletion_lt_one_iff₂] at h
    have h1 : v.asIdeal ^ classNumber F ≤ u.asIdeal := by
      rw [← hπ]; exact (Ideal.span_singleton_le_iff_mem _).2 h
    have h2 := (Ideal.IsPrime.pow_le_iff (hP := u.isPrime) c0).1 h1
    exact hu (HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top h2).symm)
theorem exists_pow (S : Finset (Pl F)) (N : ℕ) (γ : 𝓞 F) : ∃ i d : ℕ, 0 < d ∧
    ∀ u ∈ S, γ ^ (i + d) - γ ^ i ∈ u.asIdeal ^ N := by
  set I : Ideal (𝓞 F) := ∏ u ∈ S, u.asIdeal ^ N
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ u.ne_bot
  have := I.finiteQuotientOfFreeOfNeBot hI
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => Ideal.Quotient.mk I (γ ^ n)
  have le : ∀ u ∈ S, I ≤ u.asIdeal ^ N := fun u hu => by
    show (∏ u ∈ S, u.asIdeal ^ N) ≤ _
    rw [← Finset.mul_prod_erase _ _ hu]; exact Ideal.mul_le_inf.trans inf_le_left
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, j - i, by omega, fun u hu => le u hu ?_⟩
    rw [show i + (j - i) = j by omega]; exact Ideal.Quotient.eq.1 e.symm
  · refine ⟨j, i - j, by omega, fun u hu => le u hu ?_⟩
    rw [show j + (i - j) = i by omega]; exact Ideal.Quotient.eq.1 e
theorem exists_alpha [IsTotallyReal F] (v : Pl F) (S : Finset (Pl F)) (N : ℕ) (w₀ : RP F) :
    ∃ (α : F) (h : ℕ), α ≠ 0 ∧ 0 < h ∧ (∀ w, 0 < reE w α) ∧ ‖toV v α‖ = (SymplecticTransfer.qv v ^ h)⁻¹ ∧
      (∀ u, u ≠ v → ‖toV u α‖ = 1) ∧ (∀ u ∈ S, u ≠ v → ‖toV u α - 1‖ ≤ (SymplecticTransfer.qv u ^ N)⁻¹) ∧
      ∀ w, w ≠ w₀ → reE w α ≤ 1 := by
  obtain ⟨β, β0, βv, βu⟩ := beta_props v
  obtain ⟨η, hη⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit (K := F) w₀.1
  have η0 : ((η : 𝓞 F) : F) ≠ 0 := by simp
  have ev : ∀ᶠ k : ℕ in atTop, ∀ w : RP F, w ≠ w₀ →
      |reE w (β : F)| * |reE w ((η : 𝓞 F) : F)| ^ k ≤ 1 := by
    rw [eventually_all]
    intro w
    by_cases hw : w = w₀
    · exact Eventually.of_forall fun _ h => (h hw).elim
    · have hl : |reE w ((η : 𝓞 F) : F)| < 1 := by
        rw [AutomorphicRepresentationsGL.abs_realEmbedding_eq_place]
        exact (Real.log_neg_iff (InfinitePlace.pos_iff.2 η0)).1 (hη w.1 fun h => hw (Subtype.ext h))
      have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hl).const_mul |reE w (β : F)|
      rw [mul_zero] at t
      filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with k hk _
      exact hk.le
  obtain ⟨k, hk⟩ := ev.exists
  set γ : 𝓞 F := β * (η : 𝓞 F) ^ k with hγ
  have γF : (γ : F) = (β : F) * ((η : 𝓞 F) : F) ^ k := by rw [hγ]; push_cast; rfl
  have γ0 : (γ : F) ≠ 0 := by rw [γF]; exact mul_ne_zero (coe_ne β0) (pow_ne_zero _ η0)
  have nγ : ∀ u, ‖toV u (γ : F)‖ = ‖toV u (β : F)‖ := fun u => by
    rw [γF, map_mul, map_pow, norm_mul, norm_pow, norm_unit_at_finitePlace, one_pow, mul_one]
  obtain ⟨i, d, d0, hd⟩ := exists_pow S N γ
  set α : F := ((γ : F) ^ d) ^ 2 with hα
  have α0 : α ≠ 0 := pow_ne_zero _ (pow_ne_zero _ γ0)
  have nα : ∀ u, ‖toV u α‖ = ‖toV u (β : F)‖ ^ (2 * d) := fun u => by
    rw [hα, map_pow, map_pow, norm_pow, norm_pow, nγ, ← pow_mul, mul_comm]
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow (v := v) ((map_ne_zero (toV v)).2 α0)
  have hlt : ‖toV v α‖ < 1 := by
    rw [nα]; exact pow_lt_one₀ (norm_nonneg _) βv (by omega)
  have m0 : m < 0 := by
    rw [hm] at hlt; exact (zpow_lt_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 hlt
  refine ⟨α, (-m).toNat, α0, by omega, fun w => ?_, ?_, fun u hu => ?_, fun u hu huv => ?_, fun w hw => ?_⟩
  · have : reE w ((γ : F) ^ d) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ γ0)
    rw [hα, map_pow]; positivity
  · rw [hm, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  · rw [nα, βu u hu, one_pow]
  · have h1 := UnitaryWhittaker.AdelicUnitaryHeight.norm_mem_pow u N (hd u hu)
    have e1 : ((γ ^ (i + d) - γ ^ i : 𝓞 F) : F) = (γ : F) ^ i * ((γ : F) ^ d - 1) := by push_cast; ring
    rw [e1, map_mul, norm_mul, map_pow, norm_pow, nγ, βu u huv, one_pow, one_mul] at h1
    have h2 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) (γ ^ d + 1)
    have e2 : ((γ ^ d + 1 : 𝓞 F) : F) = (γ : F) ^ d + 1 := by push_cast; rfl
    rw [e2] at h2
    have e3 : α - 1 = ((γ : F) ^ d - 1) * ((γ : F) ^ d + 1) := by rw [hα]; ring
    rw [← map_one (toV u), ← map_sub, e3, map_mul, norm_mul]
    calc _ ≤ (SymplecticTransfer.qv u ^ N)⁻¹ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.2 (pow_nonneg (SymplecticTransfer.residueCard_pos₃ u).le _))
      _ = _ := mul_one _
  · have h1 := hk w hw
    have e : reE w α = (|reE w (γ : F)| ^ 2) ^ d := by
      rw [hα, map_pow, map_pow, sq_abs, ← pow_mul, ← pow_mul, mul_comm]
    have h2 : |reE w (γ : F)| ≤ 1 := by rw [γF, map_mul, map_pow, abs_mul, abs_pow]; exact h1
    rw [e]; exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) h2)
end QuaternionJacquetLanglands.SpectralTestFunctions
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP CP reE)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.SpectralTestFunctions
variable {F : Type} [Field F] [NumberField F]
theorem prod_re [IsTotallyReal F] {x : F} (hx : x ≠ 0) :
    (∏ w : RP F, |reE w x|) * ∏ᶠ v : Pl F, ‖toV v x‖ = 1 := by
  have h := NumberField.prod_abs_eq_one hx
  rw [AutomorphicRepresentationsGL.prod_inf, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  have e : ∏ w : CP F, w.1 x ^ w.1.mult = 1 := Finset.prod_eq_one fun w _ =>
    absurd w.2 (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal _))
  rw [e, mul_one] at h
  rw [← h]
  refine congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) rfl
  rw [InfinitePlace.mult_isReal, pow_one]; exact AutomorphicRepresentationsGL.abs_realEmbedding_eq_place w x
theorem sum_log_realPlaces_eq_mul_log_residueCard [IsTotallyReal F] (v : Pl F) (α : Fˣ) (h : ℕ) (hpos : ∀ w, 0 < reE w (α : F))
    (hv : ‖toV v (α : F)‖ = (SymplecticTransfer.qv v ^ h)⁻¹) (hu : ∀ u, u ≠ v → ‖toV u (α : F)‖ = 1) :
    ∑ w, lg α w = h * Real.log (SymplecticTransfer.qv v) := by
  have p := prod_re α.ne_zero
  rw [finprod_eq_single _ v hu, hv] at p
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have e : ∏ w : RP F, reE w (α : F) = SymplecticTransfer.qv v ^ h := by
    rw [← mul_inv_eq_one₀ (pow_ne_zero _ q0.ne'), ← p]
    congr 1; exact Finset.prod_congr rfl fun w _ => (abs_of_pos (hpos w)).symm
  simp only [lg]
  rw [← Real.log_prod (fun w _ => (hpos w).ne'), e, Real.log_pow]
theorem half_mul_log_residueCard_le_abs_signed_sum [IsTotallyReal F] (v : Pl F) (α : Fˣ) (h : ℕ) (w₀ : RP F) (hpos : ∀ w, 0 < reE w (α : F))
    (hv : ‖toV v (α : F)‖ = (SymplecticTransfer.qv v ^ h)⁻¹) (hu : ∀ u, u ≠ v → ‖toV u (α : F)‖ = 1)
    (hw : ∀ w, w ≠ w₀ → reE w (α : F) ≤ 1) (ε : RP F → Bool) :
    h * Real.log (SymplecticTransfer.qv v) / 2 ≤ |∑ w, sg (ε w) * lg α w / 2| := by
  have s1 : h * Real.log (SymplecticTransfer.qv v) / 2 ≤ sg (ε w₀) * ∑ w, sg (ε w) * lg α w / 2 := by
    rw [← sum_log_realPlaces_eq_mul_log_residueCard v α h hpos hv hu, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases e : w = w₀
    · subst e; cases ε w <;> simp [sg] <;> linarith
    · have l0 : lg α w ≤ 0 := Real.log_nonpos (hpos w).le (hw w e)
      cases ε w₀ <;> cases ε w <;> simp [sg] <;> linarith
  refine s1.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  have : |sg (ε w₀)| = 1 := by cases ε w₀ <;> simp [sg]
  rw [this, one_mul]
theorem norm_lt (q : ℝ) (hq : 1 < q) (h : ℕ) (h0 : 0 < h) (a b : ℂ) (hab : ‖a * b‖ = 1) (ha : ‖a‖ ^ 2 < q)
    (hb : ‖b‖ ^ 2 < q) : ‖a ^ h + b ^ h‖ < 2 * Real.cosh (h * Real.log q / 2) := by
  have a0 : 0 < ‖a‖ := by
    rcases (norm_nonneg a).lt_or_eq with h | h
    · exact h
    · rw [norm_mul, ← h, zero_mul] at hab; exact absurd hab zero_ne_one
  set t := Real.log ‖a‖
  have ea : ‖a‖ = Real.exp t := (Real.exp_log a0).symm
  have eb : ‖b‖ = Real.exp (-t) := by
    rw [Real.exp_neg, ← ea]; rw [norm_mul] at hab; field_simp; linarith
  have lq := Real.log_pos hq
  have t1 : 2 * t < Real.log q := by
    have := Real.log_lt_log (by positivity) ha
    rwa [ea, ← Real.exp_nat_mul, Real.log_exp] at this
  have t2 : -(2 * t) < Real.log q := by
    have := Real.log_lt_log (by rw [eb]; positivity) hb
    rw [eb, ← Real.exp_nat_mul, Real.log_exp] at this; push_cast at this; linarith
  calc ‖a ^ h + b ^ h‖ ≤ ‖a‖ ^ h + ‖b‖ ^ h := by
        rw [← norm_pow, ← norm_pow]; exact norm_add_le _ _
    _ = 2 * Real.cosh (h * t) := by
        rw [ea, eb, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.cosh_eq]; ring_nf
    _ < _ := by
        have hh : (0 : ℝ) < h := by exact_mod_cast h0
        have : |(h : ℝ) * t| < |h * Real.log q / 2| := by
          rw [abs_mul, abs_of_pos hh, abs_of_pos (div_pos (mul_pos hh lq) two_pos)]
          have : |t| < Real.log q / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
          have := mul_lt_mul_of_pos_left this hh
          linarith
        linarith [Real.cosh_lt_cosh.2 this]
theorem eval_ne [IsTotallyReal F] (v : Pl F) (α : Fˣ) (h : ℕ) (w₀ : RP F) (h0 : 0 < h)
    (hpos : ∀ w, 0 < reE w (α : F)) (hv : ‖toV v (α : F)‖ = (SymplecticTransfer.qv v ^ h)⁻¹)
    (hu : ∀ u, u ≠ v → ‖toV u (α : F)‖ = 1) (hw : ∀ w, w ≠ w₀ → reE w (α : F) ≤ 1) (a b : ℂ)
    (hab : ‖a * b‖ = 1) (ha : ‖a‖ ^ 2 < SymplecticTransfer.qv v) (hb : ‖b‖ ^ 2 < SymplecticTransfer.qv v) :
    (lvP α).eval (a ^ h + b ^ h) ≠ 0 := by
  have hn := norm_lt _ (SymplecticTransfer.one_lt_residueCard₇ v) h h0 a b hab ha hb
  simp only [lvP, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun ε _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  intro e
  rw [sub_eq_zero] at e
  have c1 : Real.cosh (h * Real.log (SymplecticTransfer.qv v) / 2) ≤ Real.cosh (∑ w, sg (ε w) * lg α w / 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by have := Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v); positivity)]
    exact half_mul_log_residueCard_le_abs_signed_sum v α h w₀ hpos hv hu hw ε
  rw [e] at hn
  have : ‖(algebraMap ℝ ℂ (2 * Real.cosh (∑ w, sg (ε w) * lg α w / 2)))‖ =
      2 * Real.cosh (∑ w, sg (ε w) * lg α w / 2) := by
    rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this] at hn
  linarith
end QuaternionJacquetLanglands.SpectralTestFunctions
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
theorem continuous_compactSupport_of_locallyConstant {f : G → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ f := ⟨h.1.continuous, h.2⟩
theorem doubleCosetIndicator_one (K : Subgroup G) (x : G) : doubleCosetIndicator₄ K 1 x = if x ∈ K then 1 else 0 := by
  unfold SimpleTraceFormula.doubleCosetIndicator₄
  congr 1
  refine propext ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun h => ⟨x, h, 1, one_mem _, by simp⟩⟩
  rw [e, mul_one]
  exact mul_mem ha hb
theorem locallyConstantCompact_doubleCosetIndicator_one {K : Subgroup G} (hK : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ K 1) := by
  have e : doubleCosetIndicator₄ K 1 = (K : Set G).indicator 1 := funext fun x => by
    rw [doubleCosetIndicator_one]
    by_cases h : x ∈ K <;> simp [h]
  rw [e]
  refine ⟨?_, ?_⟩
  · exact IsLocallyConstant.iff_isOpen_fiber.2 fun c => by
      have hcl : IsClosed (K : Set G) := Subgroup.isClosed_of_isOpen _ hK
      by_cases h1 : c = 1
      · by_cases h0 : (1 : ℂ) = 0
        · exact absurd h0 one_ne_zero
        · convert hK using 1
          ext x
          by_cases hx : x ∈ K <;> simp [hx, h1, Set.indicator]
      · by_cases h0 : c = 0
        · convert hcl.isOpen_compl using 1
          ext x
          by_cases hx : x ∈ K <;> simp [hx, h0, Set.indicator]
        · convert isOpen_empty using 1
          ext x
          by_cases hx : x ∈ K <;> simp [hx, Set.indicator, Ne.symm h1, Ne.symm h0]
  · exact HasCompactSupport.intro hc fun x hx => Set.indicator_of_notMem hx _
theorem convolution_indicator_subgroup_of_rightInvariant {K : Subgroup G} (hK : IsOpen (K : Set G)) (h1 : μ K = 1) {y : G → ℂ}
    (hy : ∀ k ∈ K, ∀ x, y (x * k) = y x) : cv μ y (doubleCosetIndicator₄ K 1) = y := by
  ext g
  simp only [SimpleTraceFormula.cv]
  rw [← integral_mul_left_eq_self _ g]
  have e : ∀ s, y (g * s) * doubleCosetIndicator₄ K 1 ((g * s)⁻¹ * g) = (K : Set G).indicator (fun _ => y g) s := fun s => by
    have : (g * s)⁻¹ * g = s⁻¹ := by group
    rw [this, doubleCosetIndicator_one]
    by_cases hs : s ∈ K
    · rw [Set.indicator_of_mem hs, hy s hs, if_pos (inv_mem hs), mul_one]
    · rw [Set.indicator_of_notMem hs, if_neg (fun h => hs (by simpa using inv_mem h)), mul_zero]
  simp_rw [e]
  rw [integral_indicator_const _ hK.measurableSet, measureReal_def, h1]
  simp
theorem convolution_finset_sum_right {y : G → ℂ} (hy : IsLocallyConstantCompactSupport₂ y) (s : Finset ℕ) (c : ℕ → ℂ) (z : ℕ → G → ℂ) (hz : ∀ n, IsLocallyConstantCompactSupport₂ (z n)) :
    cv μ y (fun g => ∑ n ∈ s, c n * z n g) = fun g => ∑ n ∈ s, c n * cv μ y (z n) g := by
  ext g
  simp only [SimpleTraceFormula.cv, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul]
    congr 1
    ext t
    ring
  · intro n _
    refine Continuous.integrable_of_hasCompactSupport ?_ (hy.2.mul_right)
    exact hy.1.continuous.mul (continuous_const.mul ((hz n).1.continuous.comp (by fun_prop)))
end gen
section v
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [LG (GLv (Fin 2) v)] {μ : Measure (GLv (Fin 2) v)} [IsTwoSidedHaarMeasure μ]
abbrev K1 (v : Pl F) : GLv (Fin 2) v → ℂ := doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1
theorem spherical_indicator_integralGL2 : IsSphericalTestFunction v (K1 v) := by
  refine ⟨locallyConstantCompact_doubleCosetIndicator_one SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact, fun k hk x => ?_⟩
  simp only [K1, doubleCosetIndicator_one]
  refine ⟨?_, ?_⟩
  · by_cases h : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
    · rw [if_pos (mul_mem hk h), if_pos h]
    · rw [if_neg h, if_neg fun h' => h (by simpa using mul_mem (inv_mem hk) h')]
  · by_cases h : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
    · rw [if_pos (mul_mem h hk), if_pos h]
    · rw [if_neg h, if_neg fun h' => h (by simpa using mul_mem h' (inv_mem hk))]
theorem iteratedConvolution_succ (y x : GLv (Fin 2) v → ℂ) (n : ℕ) : iteratedConvolution₂ v μ y x (n + 1) = cv μ (iteratedConvolution₂ v μ y x n) x :=
  Function.iterate_succ_apply' _ _ _
theorem convolution_cc {y x : GLv (Fin 2) v → ℂ} (hy : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ y) (hx : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ x) : ∀ n, SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ (iteratedConvolution₂ v μ y x n)
  | 0 => hy
  | n + 1 => by
    rw [iteratedConvolution_succ]
    exact (convolution_cc hy hx n).cv hx
theorem convolution_one (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {y x : GLv (Fin 2) v → ℂ} (hy : IsSphericalTestFunction v y) (hx : IsLocallyConstantCompactSupport₂ x) :
    ∀ n, cv μ y (iteratedConvolution₂ v μ (K1 v) x n) = iteratedConvolution₂ v μ y x n
  | 0 => convolution_indicator_subgroup_of_rightInvariant SymplecticTransfer.integralGLSubgroup_open h1 fun k hk g => (hy.2 k hk g).2
  | n + 1 => by
    rw [iteratedConvolution_succ, iteratedConvolution_succ, ← SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (continuous_compactSupport_of_locallyConstant hy.1) (convolution_cc (continuous_compactSupport_of_locallyConstant spherical_indicator_integralGL2.1) (continuous_compactSupport_of_locallyConstant hx) n) (continuous_compactSupport_of_locallyConstant hx),
      convolution_one h1 hy hx n]
theorem spherical_finset_sum (s : Finset ℕ) (c : ℕ → ℂ) (z : ℕ → GLv (Fin 2) v → ℂ) (hz : ∀ n, IsSphericalTestFunction v (z n)) :
    IsSphericalTestFunction v (fun g => ∑ n ∈ s, c n * z n g) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨⟨l1, c1⟩, b1⟩ := hz a
    obtain ⟨⟨l2, c2⟩, b2⟩ := ih
    refine ⟨⟨((IsLocallyConstant.const (c a)).mul l1).add l2, (c1.mul_left (f := fun _ => c a)).add c2⟩,
      fun k hk x => ⟨?_, ?_⟩⟩
    · have := (b2 k hk x).1
      simp only at this ⊢
      rw [(b1 k hk x).1, this]
    · have := (b2 k hk x).2
      simp only at this ⊢
      rw [(b1 k hk x).2, this]
def pP (μ : Measure (GLv (Fin 2) v)) (α : Fˣ) (x : GLv (Fin 2) v → ℂ) : GLv (Fin 2) v → ℂ :=
  fun g => (lvP α).sum fun n a => a * iteratedConvolution₂ v μ (K1 v) x n g
theorem spherical_convolution (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {y x : GLv (Fin 2) v → ℂ}
    (hy : IsSphericalTestFunction v y) (hx : IsSphericalTestFunction v x) : ∀ n, IsSphericalTestFunction v (iteratedConvolution₂ v μ y x n)
  | 0 => hy
  | n + 1 => by
    rw [iteratedConvolution_succ]
    exact (((hS F v μ hμ h1).2 x hx).2.1 _ (spherical_convolution hS hμ h1 hy hx n)).1
theorem spherical_pP (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) (α : Fˣ)
    {x : GLv (Fin 2) v → ℂ} (hx : IsSphericalTestFunction v x) : IsSphericalTestFunction v (pP μ α x) := by
  unfold pP
  simp only [Polynomial.sum_def]
  exact spherical_finset_sum _ _ _ fun n => spherical_convolution hS hμ h1 spherical_indicator_integralGL2 hx n
theorem cv_pP_eq_sum_cvn (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) (α : Fˣ)
    {y x : GLv (Fin 2) v → ℂ} (hy : IsSphericalTestFunction v y) (hx : IsSphericalTestFunction v x) :
    cv μ y (pP μ α x) = fun g => (lvP α).sum fun n a => a * iteratedConvolution₂ v μ y x n g := by
  unfold pP
  simp only [Polynomial.sum_def]
  rw [convolution_finset_sum_right hy.1 _ _ _ fun n => (spherical_convolution hS hμ h1 spherical_indicator_integralGL2 hx n).1]
  funext g
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [convolution_one h1 hy hx.1 n]
end v
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [LG (GLv (Fin 2) v)] {μ : Measure (GLv (Fin 2) v)} [IsTwoSidedHaarMeasure μ]
theorem locallyConstant_compactSupport_finset_sum (s : Finset ℕ) (c : ℕ → ℂ) (z : ℕ → GLv (Fin 2) v → ℂ) (hz : ∀ n, IsLocallyConstantCompactSupport₂ (z n)) :
    IsLocallyConstantCompactSupport₂ (fun g => ∑ n ∈ s, c n * z n g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | insert b t hb ih' =>
    simp only [Finset.sum_insert hb]
    exact ⟨((IsLocallyConstant.const (c b)).mul (hz b).1).add ih'.1,
      ((hz b).2.mul_left (f := fun _ => c b)).add ih'.2⟩
theorem heckeOperator_finset_sum (hO : SimpleTraceFormula.SmoothOperatorCalculus) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) {ρ : Rp (GLv (Fin 2) v)} (hρ : SymplecticTransfer.Smooth ρ.π)
    (s : Finset ℕ) (c : ℕ → ℂ) (z : ℕ → GLv (Fin 2) v → ℂ) (hz : ∀ n, IsLocallyConstantCompactSupport₂ (z n)) :
    opR μ ρ (fun g => ∑ n ∈ s, c n * z n g) = ∑ n ∈ s, c n • opR μ ρ (z n) := by
  obtain ⟨-, h1⟩ := hO _ μ td
  obtain ⟨-, -, lin, -⟩ := h1 ρ hρ
  have l0 : IsLocallyConstantCompactSupport₂ (0 : GLv (Fin 2) v → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := (lin 0 0 1 l0 l0).1
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs := locallyConstant_compactSupport_finset_sum s c z hz
    rw [← ih, ← (lin (z a) _ (c a) (hz a) hs).1]
    rfl
theorem heckeOperator_indicator_apply_of_fixed (hO : SimpleTraceFormula.SmoothOperatorCalculus) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {ρ : Rp (GLv (Fin 2) v)}
    (hρ : SymplecticTransfer.Smooth ρ.π) {y : ρ.Y} (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y) : opR μ ρ (K1 v) y = y := by
  obtain ⟨-, h2⟩ := hO _ μ td
  obtain ⟨isop, -⟩ := h2 ρ hρ
  have e : ∀ l : Module.Dual ℂ ρ.Y, l (opR μ ρ (K1 v) y - y) = 0 := fun l => by
    rw [map_sub, isop _ spherical_indicator_integralGL2.1 l y, sub_eq_zero]
    have : ∀ g, K1 v g * l (ρ.π g y) = ((SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _).indicator (fun _ => l y)) g := fun g => by
      simp only [K1, doubleCosetIndicator_one]
      by_cases hg : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
      · rw [if_pos hg, Set.indicator_of_mem hg, hy g hg, one_mul]
      · rw [if_neg hg, Set.indicator_of_notMem hg, zero_mul]
    simp_rw [this]
    rw [integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet, measureReal_def, h1]
    simp
  exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 e)
theorem heckeOperator_iteratedConvolution_eq_pow_smul (hO : SimpleTraceFormula.SmoothOperatorCalculus) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure)
    (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {ρ : Rp (GLv (Fin 2) v)} (hρ : SymplecticTransfer.Smooth ρ.π) {x : GLv (Fin 2) v → ℂ}
    (hx : IsSphericalTestFunction v x) {y : ρ.Y} (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {l : ℂ} (hl : opR μ ρ x y = l • y) :
    ∀ n, opR μ ρ (iteratedConvolution₂ v μ (K1 v) x n) y = l ^ n • y
  | 0 => by
    rw [pow_zero, one_smul]
    exact heckeOperator_indicator_apply_of_fixed hO td h1 hρ hy
  | n + 1 => by
    obtain ⟨-, h2⟩ := hO _ μ td
    obtain ⟨-, -, lin, -⟩ := h2 ρ hρ
    rw [iteratedConvolution_succ]
    have := (lin (iteratedConvolution₂ v μ (K1 v) x n) x 1 (spherical_convolution hS hμ h1 spherical_indicator_integralGL2 hx n).1 hx.1).2.2
    rw [show cv μ (iteratedConvolution₂ v μ (K1 v) x n) x = fun g => ∫ t, iteratedConvolution₂ v μ (K1 v) x n t * x (t⁻¹ * g) ∂μ from rfl, this,
      Module.End.mul_apply, hl, map_smul, heckeOperator_iteratedConvolution_eq_pow_smul hO td hS hμ h1 hρ hx hy hl n, smul_smul, pow_succ']
theorem eval_satakeTransform_eq_powerSum {h : ℕ} {x : GLv (Fin 2) v → ℂ} (hx : HasPowerSumSatakeTransform v h x) (a : Fin 2 → ℂ) :
    (∑ᶠ m : Fin 2 → ℤ, LocalSatakeTransform v x m * ∏ i, a i ^ m i) = a 0 ^ h + a 1 ^ h := by
  simp_rw [hx.2, add_mul, ite_mul, one_mul, zero_mul]
  have fin : ∀ A : Fin 2 → ℤ, (Function.support fun m : Fin 2 → ℤ => if m = A then ∏ i, a i ^ m i else 0).Finite :=
    fun A => (Set.finite_singleton A).subset fun m hm => by
      by_contra h'
      exact hm (if_neg h')
  rw [finsum_add_distrib (fin _) (fin _), finsum_eq_single _ ![(h : ℤ), 0] fun m hm => if_neg hm,
    finsum_eq_single _ ![0, (h : ℤ)] fun m hm => if_neg hm, if_pos rfl, if_pos rfl]
  simp [Fin.prod_univ_two]
theorem heckeOperator_pP_ne_zero (hO : SimpleTraceFormula.SmoothOperatorCalculus) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure)
    (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {h : ℕ} {x : GLv (Fin 2) v → ℂ} (hx : HasPowerSumSatakeTransform v h x) (α : Fˣ)
    (hA : ∀ a b : ℂ, ‖a * b‖ = 1 → ‖a‖ ^ 2 < SymplecticTransfer.qv v → ‖b‖ ^ 2 < SymplecticTransfer.qv v → (lvP α).eval (a ^ h + b ^ h) ≠ 0)
    (ρ : Rp (GLv (Fin 2) v)) (a : Fin 2 → ℂ) (hρ : ρ.Good) (ha : AutomorphicRepresentationsGL.HeckeM ρ a) (h2 : ‖a 0 * a 1‖ = 1)
    (h3 : ∀ i, ‖a i‖ ^ 2 < SymplecticTransfer.qv v) : opR μ ρ (pP μ α x) ≠ 0 := by
  obtain ⟨y, y0, hy⟩ := ha.1
  have hl := ((hS F v μ hμ h1).2 x hx.1).2.2 ρ a hρ ha y hy
  rw [eval_satakeTransform_eq_powerSum hx] at hl
  intro e
  have : opR μ ρ (pP μ α x) y = (lvP α).eval (a 0 ^ h + a 1 ^ h) • y := by
    unfold pP
    simp only [Polynomial.sum_def]
    rw [heckeOperator_finset_sum hO td hρ.1 _ _ _ fun n => (spherical_convolution hS hμ h1 spherical_indicator_integralGL2 hx.1 n).1, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, heckeOperator_iteratedConvolution_eq_pow_smul hO td hS hμ h1 hρ.1 hx.1 hy hl, smul_smul, ← Finset.sum_smul]
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [e, LinearMap.zero_apply] at this
  exact hA _ _ h2 (h3 0) (h3 1) ((smul_eq_zero.1 this.symm).resolve_right y0)
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
variable {F : Type} [Field F] [NumberField F] {u : Pl F}
theorem separable_charpoly_of_discriminant_ne_zero {K : Type} [Field K] {M : Matrix (Fin 2) (Fin 2) K} (h : M.trace ^ 2 - 4 * M.det ≠ 0) :
    M.charpoly.Separable := by
  rw [Matrix.charpoly_fin_two, separable_def']
  set t := M.trace
  set d := M.det
  set c := t ^ 2 - 4 * d
  have hd : derivative (X ^ 2 - C t * X + C d : K[X]) = 2 * X - C t := by
    have h2 : (C 2 : K[X]) = 2 := map_ofNat C 2
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
    simp [h2]
  have key : (2 * X - C t) ^ 2 - 4 * (X ^ 2 - C t * X + C d) = (C c : K[X]) := by
    simp only [c, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have e1 : (C (1 / c) : K[X]) * C c = 1 := by rw [← map_mul, one_div_mul_cancel h, map_one]
  have e2 : (C (-4 / c) : K[X]) = -4 * C (1 / c) := by
    rw [← map_ofNat C 4, ← map_neg, ← map_mul]
    congr 1
    ring
  refine ⟨C (-4 / c), C (1 / c) * (2 * X - C t), ?_⟩
  rw [hd]
  linear_combination (X ^ 2 - C t * X + C d) * e2 + C (1 / c) * key + e1
theorem norm_add_eq_one_of_norm_lt_one {x r : Fv F u} (hx : ‖x‖ = 1) (hr : ‖r‖ < 1) : ‖x + r‖ = 1 := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le hr.le)
  · by_contra h
    push Not at h
    have := IsUltrametricDist.norm_add_le_max (x + r) (-r)
    rw [add_neg_cancel_right, norm_neg, hx] at this
    exact lt_irrefl _ (this.trans_lt (max_lt h hr))
theorem norm_add_lt_one_of_lt_one {x y : Fv F u} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
theorem lt3 {x y z : Fv F u} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) (hz : ‖z‖ ≤ 1) : ‖x * y * z‖ < 1 := by
  rw [norm_mul, norm_mul]
  calc ‖x‖ * ‖y‖ * ‖z‖ ≤ 1 * ‖y‖ * 1 := by gcongr
    _ < 1 := by simpa using hy
theorem u11 {A : Matrix (Fin 2) (Fin 2) (Fv F u)} (hA : SymplecticTransfer.IsIntegralMatrix₃ u A) (hd : ‖A.det‖ = 1) (h10 : ‖A 1 0‖ < 1) :
    ‖A 1 1‖ = 1 := by
  rw [Matrix.det_fin_two] at hd
  have h1 : ‖A 0 1 * A 1 0‖ < 1 := by simpa using lt3 (hA 0 1) h10 (le_refl (‖(1 : Fv F u)‖) |>.trans (by simp))
  have h2 : 1 ≤ ‖A 0 0 * A 1 1‖ := by
    by_contra h
    push Not at h
    have := norm_add_lt_one_of_lt_one h (show ‖-(A 0 1 * A 1 0)‖ < 1 by rwa [norm_neg])
    rw [← sub_eq_add_neg, hd] at this
    exact lt_irrefl _ this
  rw [norm_mul] at h2
  refine le_antisymm (hA 1 1) ?_
  nlinarith [hA 0 0, hA 1 1, norm_nonneg (A 0 0), norm_nonneg (A 1 1)]
theorem separable_charpoly_of_mem_iwahori_doubleCoset (hI : SimpleTraceFormula.IwahoriBruhatDecomposition) {m : ℕ} (hm : 0 < m) {g : GLv (Fin 2) u}
    (hg : doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0]) g ≠ 0) : g.val.charpoly.Separable := by
  obtain ⟨-, -, mI, -⟩ := hI F u 2 (SymplecticTransfer.unif u) (SymplecticTransfer.norm_unif u)
  have : ∃ a ∈ AutomorphicRepresentationsGL.Iw u 2, ∃ b ∈ AutomorphicRepresentationsGL.Iw u 2, g = a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b := by
    by_contra h
    exact hg (by unfold SimpleTraceFormula.doubleCosetIndicator₄; rw [if_neg h])
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  obtain ⟨ka, la⟩ := (mI a).1 ha
  obtain ⟨kb, lb⟩ := (mI b).1 hb
  obtain ⟨ia, da⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 ka
  obtain ⟨ib, db⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 kb
  have a10 := la 1 0 (by decide)
  have b10 := lb 1 0 (by decide)
  set s : Fv F u := ((SymplecticTransfer.unif u ^ (m : ℤ) : (Fv F u)ˣ) : Fv F u) with hs
  have ns : ‖s‖ < 1 := by
    rw [hs, SymplecticTransfer.norm_unif_zpow]
    exact zpow_lt_one_of_neg₀ (SymplecticTransfer.one_lt_residueCard₇ u) (by omega)
  have eT : (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0]).val = diagonal ![s, 1] := by
    show diagonal _ = _
    congr 1
    ext i
    fin_cases i <;> simp [hs]
  have htr : ((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).trace =
      (a.val 1 1 * b.val 1 1) + (a.val 0 0 * s * b.val 0 0 + a.val 0 1 * b.val 1 0 + a.val 1 0 * s * b.val 0 1) := by
    simp only [Units.val_mul, eT, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have hdet : ‖((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).det‖ < 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, da, db, SymplecticTransfer.tμ_det]
    simpa [Fin.sum_univ_two, hs] using ns
  have ntr : ‖((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).trace‖ = 1 := by
    rw [htr]
    refine norm_add_eq_one_of_norm_lt_one ?_ (norm_add_lt_one_of_lt_one (norm_add_lt_one_of_lt_one (lt3 (ia 0 0) ns (ib 0 0)) ?_) (lt3 (ia 1 0) ns (ib 0 1)))
    · rw [norm_mul, u11 ia da a10, u11 ib db b10, one_mul]
    · simpa using lt3 (ia 0 1) b10 (le_of_eq (norm_one (α := Fv F u)))
  refine separable_charpoly_of_discriminant_ne_zero fun e => ?_
  have e' : ((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).trace ^ 2 = 4 * ((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).det :=
    sub_eq_zero.1 e
  have := congrArg norm e'
  rw [norm_pow, ntr, one_pow, norm_mul] at this
  have h4 : ‖(4 : Fv F u)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one (Fv F u) 4
  nlinarith [norm_nonneg (4 : Fv F u), norm_nonneg ((a * SymplecticTransfer.tμ 2 u ![(m : ℤ), 0] * b).val).det]
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG HasTr IsLocallyConstantCompactSupport₂ Op BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
section hilb
variable {H : Type} [Group H] [TopologicalSpace H]
theorem commute_invariant_projection (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (Z : Set H) (P : π.E →L[ℂ] π.E) (hP : IsFixedVectorProjection π Z P) (hZ : ∀ z ∈ Z, z⁻¹ ∈ Z)
    (B : π.E →L[ℂ] π.E) (hB : ∀ z ∈ Z, ∀ x, B (π.ρ z x) = π.ρ z (B x)) : Commute B P := by
  have key : ∀ C : π.E →L[ℂ] π.E, (∀ z ∈ Z, ∀ x, C (π.ρ z x) = π.ρ z (C x)) → P * C * P = C * P := fun C hC => by
    ext x
    simp only [ContinuousLinearMap.mul_apply]
    exact hP.2.2 _ fun z hz => by rw [← hC z hz, hP.2.1 x z hz]
  have hs : ∀ z ∈ Z, ∀ x, star B (π.ρ z x) = π.ρ z (star B x) := fun z hz x => by
    refine ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    calc ⟪B y, π.ρ z x⟫_ℂ = ⟪π.ρ z⁻¹ (B y), x⟫_ℂ := by rw [LocalHarmonicAnalysis.UnitaryContinuousRep.adj, inv_inv]
      _ = ⟪B (π.ρ z⁻¹ y), x⟫_ℂ := by rw [hB _ (hZ z hz)]
      _ = ⟪π.ρ z⁻¹ y, ContinuousLinearMap.adjoint B x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = _ := by rw [LocalHarmonicAnalysis.UnitaryContinuousRep.adj, inv_inv]
  have h1 := key B hB
  have h2 := congrArg star (key (star B) hs)
  simp only [star_mul, star_star, hP.1.star_eq] at h2
  simp only [mul_assoc] at h1 h2
  exact h1.symm.trans h2
end hilb
section cen
variable {F : Type} [Field F] [NumberField F]
theorem realScalarDiagonal_comm (s : ℝ) (x : RealGL2) : dg s 0 * x = x * dg s 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem diagonalElement_mul_neg_eq_one (s : ℝ) : dg s 0 * dg (-s) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring_nf
theorem zI_mul_comm (s : RP F → ℝ) (g : AdelicGL2₂ F) : zI s * g = g * zI s :=
  Prod.ext (Prod.ext (funext fun w => realScalarDiagonal_comm _ _) (by simp [zI])) (by simp [zI])
theorem zI_inv_eq_zI_neg (s : RP F → ℝ) : (zI s)⁻¹ = zI (-s) :=
  inv_eq_of_mul_eq_one_right (Prod.ext (Prod.ext (funext fun w => diagonalElement_mul_neg_eq_one _) (by simp [zI])) (by simp [zI]))
theorem continuous_realPlaceInclusion (w : RP F) : Continuous (jR (K := F) (ι := Fin 2) w) := by
  have e : ⇑(jR (K := F) (ι := Fin 2) w) =
      fun g : RealGL2 => ((Pi.mulSingle (M := fun _ : RP F => RealGL2) w g, (1 : CP F → GL (Fin 2) ℂ)), (1 : GL (Fin 2) (FiniteAdeles₄ F))) := by
    funext g; simp [jR]
  rw [e]
  exact ((continuous_mulSingle (A := fun _ : RP F => RealGL2) w).prodMk continuous_const).prodMk continuous_const
end cen
section eJ
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
  {J : Subgroup G}
theorem convolution_idempotent_left_of_leftInvariant (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G)) {F : G → ℂ} (h : ∀ k ∈ J, ∀ x, F (k * x) = F x) :
    cv m (SimpleTraceFormula.TensorTestFunction.eJ m J) F = F := by
  have ha : ∀ k ∈ J, ∀ x, adj F (x * k) = adj F x := fun k hk x => by
    simp only [adj, _root_.mul_inv_rev, h _ (J.inv_mem hk)]
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.adj_adj (cv m _ F), SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, SimpleTraceFormula.TensorTestFunction.adjoint_subgroupIdempotent, SimpleTraceFormula.TensorTestFunction.cv_eJ_eq_self_of_right_invariant o c ha, SimpleTraceFormula.SimpleTraceFormulaKernel.adj_adj]
theorem integral_idempotent_mul_eq_apply_one (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G)) (F : G → ℂ) (h : ∀ k ∈ J, F k = F 1) :
    ∫ y, SimpleTraceFormula.TensorTestFunction.eJ m J y * F y ∂m = F 1 := by
  have : ∀ y, SimpleTraceFormula.TensorTestFunction.eJ m J y * F y = (J : Set G).indicator (fun _ => (m.real J : ℂ)⁻¹ * F 1) y := fun y => by
    by_cases hy : y ∈ J <;> simp [SimpleTraceFormula.TensorTestFunction.eJ, hy, h]
  simp only [this]
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (SimpleTraceFormula.TensorTestFunction.vol_ne o c), one_mul]
theorem biInvariant_subgroupIdempotent : BiInv J (SimpleTraceFormula.TensorTestFunction.eJ m J) := fun k hk x => by
  constructor <;> by_cases h : x ∈ J <;> simp [SimpleTraceFormula.TensorTestFunction.eJ, h, J.mul_mem_cancel_left hk, J.mul_mem_cancel_right hk]
end eJ
variable {F : Type} [Field F] [NumberField F]
theorem levelIdempotent_eq_subgroupIdempotent (mf : Measure (FiniteAdelicGL2 F)) (K : Subgroup (FiniteAdelicGL2 F)) : eK mf K = SimpleTraceFormula.TensorTestFunction.eJ mf K := by
  funext g
  have : (∃ a ∈ K, ∃ b ∈ K, g = a * 1 * b) ↔ g ∈ K := ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ K.mul_mem (K.mul_mem ha K.one_mem) hb,
    fun h => ⟨g, h, 1, K.one_mem, by simp⟩⟩
  simp only [eK, doubleCosetIndicator₄, SimpleTraceFormula.TensorTestFunction.eJ, this, Set.indicator_apply, SetLike.mem_coe]
  split_ifs <;> simp [div_eq_inv_mul]
end QuaternionJacquetLanglands.S10
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
section gr
variable {μ : Measure RealGL2} [LG RealGL2] [IsTwoSidedHaarMeasure μ]
def RR (μ : Measure RealGL2) (E : RealGL2 → ℂ) (f : Bool → RealGL2 → ℂ) : Prop :=
  IsContinuousCompactSupport₈ (f true) ∧ IsContinuousCompactSupport₈ (f false) ∧ cv μ (f true) E = cv μ E (f false)
def LL (μ : Measure RealGL2) (E : RealGL2 → ℂ) (f : Bool → RealGL2 → ℂ) : Prop :=
  IsContinuousCompactSupport₈ (f true) ∧ IsContinuousCompactSupport₈ (f false) ∧ cv μ E (f true) = cv μ (f false) E
theorem RR_convolution {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {f f' : Bool → RealGL2 → ℂ} (h : RR μ E f) (h' : RR μ E f') :
    RR μ E fun b => cv μ (f b) (f' b) := by
  refine ⟨SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv h.1 h'.1, SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv h.2.1 h'.2.1, ?_⟩
  show cv μ (cv μ (f true) (f' true)) E = cv μ E (cv μ (f false) (f' false))
  rw [SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) h.1 h'.1 hE, h'.2.2, ← SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) h.1 hE h'.2.1, h.2.2,
    SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) hE h.2.1 h'.2.1]
theorem LL_convolution {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {f f' : Bool → RealGL2 → ℂ} (h : LL μ E f) (h' : LL μ E f') :
    LL μ E fun b => cv μ (f b) (f' b) := by
  refine ⟨SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv h.1 h'.1, SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv h.2.1 h'.2.1, ?_⟩
  show cv μ E (cv μ (f true) (f' true)) = cv μ (cv μ (f false) (f' false)) E
  rw [← SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) hE h.1 h'.1, h.2.2, SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) h.2.1 hE h'.1, h'.2.2,
    ← SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := μ) h.2.1 h'.2.1 hE]
theorem RR_sq_of_RR {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {ε : Bool → RealGL2 → ℂ} (h : RR μ E ε) : RR μ E (sq μ ε) := RR_convolution hE h h
theorem convolution_relation_square {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {ε : Bool → RealGL2 → ℂ} (h : LL μ E ε) : LL μ E (sq μ ε) := LL_convolution hE h h
theorem RR_snd_of_RR {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {ε t : Bool → RealGL2 → ℂ} (h : RR μ E ε) (ht : RR μ E t) :
    RR μ E (snd μ ε t) := RR_convolution hE (RR_sq_of_RR hE h) (RR_convolution hE ht (RR_sq_of_RR hE h))
theorem LL_snd_of_LL {E : RealGL2 → ℂ} (hE : IsContinuousCompactSupport₈ E) {ε t : Bool → RealGL2 → ℂ} (h : LL μ E ε) (ht : LL μ E t) :
    LL μ E (snd μ ε t) := LL_convolution hE (convolution_relation_square hE h) (LL_convolution hE ht (convolution_relation_square hE h))
end gr
theorem hasWeightType_of_isPair (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : IsPair t) (b : Bool) : HasWeightType₂ (kw b) (kw b) (t b) := by
  obtain ⟨G, hG, e⟩ := h
  rw [e b]; exact hS.2.2.2.1 G hG b
theorem isPair_of_smoothPair (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : SmP t) : IsPair t := (hS.2.2.2.2.1 t h).1
theorem pair_cc (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : IsPair t) (b : Bool) : IsContinuousCompactSupport₈ (t b) := (hasWeightType_of_isPair hS h b).cc
theorem sq_pair (hP : PairConvolutionClosed) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {ε : Bool → RealGL2 → ℂ} (h : IsPair ε) :
    IsPair (sq μ ε) := hP μ hμ ε ε h h
theorem snd_pair (hP : PairConvolutionClosed) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {ε t : Bool → RealGL2 → ℂ} (h : IsPair ε)
    (ht : IsPair t) : IsPair (snd μ ε t) :=
  hP μ hμ _ _ (sq_pair hP hμ h) (hP μ hμ _ _ ht (sq_pair hP hμ h))
section chain
variable (hS : RealGL2BasicProperties) (hC : ChainRelation) (hC2 : ChainRelationConvolution) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure)
  {ε : Bool → RealGL2 → ℂ} (hε : SmP ε)
include hS hC hC2 hμ hε
theorem E_cc : IsContinuousCompactSupport₈ (dL 1 (ε false)) := (hC ε hε).1.cc
theorem RR_dL_of_smP {t : Bool → RealGL2 → ℂ} (ht : SmP t) : RR μ (dL 1 (ε false)) t :=
  ⟨pair_cc hS (isPair_of_smoothPair hS ht) true, pair_cc hS (isPair_of_smoothPair hS ht) false, (hC2 μ hμ ε t hε ht).1⟩
theorem LL_adj_dL_of_smP {t : Bool → RealGL2 → ℂ} (ht : SmP t) : LL μ (adj (dL 1 (ε false))) t := by
  have : LG RealGL2 := hS.1
  have : IsTwoSidedHaarMeasure μ := hS.2.1 μ hμ
  have h := congrArg adj (hC2 μ hμ ε _ hε (hS.2.2.2.2.2.2.1 t ht)).1
  rw [SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, SimpleTraceFormula.SimpleTraceFormulaKernel.adj_adj, SimpleTraceFormula.SimpleTraceFormulaKernel.adj_adj] at h
  exact ⟨pair_cc hS (isPair_of_smoothPair hS ht) true, pair_cc hS (isPair_of_smoothPair hS ht) false, h⟩
end chain
theorem int_conv {A B : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B) :
    ∫ s, ∫ s', A s' * B (s - s') = (∫ s, A s) * ∫ s, B s := by
  have := integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (ν := volume) hA hB
  simpa [convolution_mul] using this
theorem integral_mt_cv_eq_mul (hM : MassConvolution) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {κ : ℝ} (hκ : Pol μ κ) {f f' : Bool → RealGL2 → ℂ}
    (h : IsPair f) (h' : IsPair f') :
    ∫ s, mt κ (fun b => cv μ (f b) (f' b)) s = (∫ s, mt κ f s) * ∫ s, mt κ f' s := by
  have H := hM μ hμ κ hκ f f' h h'
  have c := (hM μ hμ κ hκ f f' h h').1
  have c' := (hM μ hμ κ hκ f' f h' h).1
  simp only [H.2.1]
  exact int_conv (c.1.integrable_of_hasCompactSupport c.2) (c'.1.integrable_of_hasCompactSupport c'.2)
theorem integral_mt_sq_ne_zero (hM : MassConvolution) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {κ : ℝ} (hκ : Pol μ κ) (κ0 : 0 < κ)
    {ε : Bool → RealGL2 → ℂ} (h : IsPair ε) (hm : ∫ s, mass (ε false) s ≠ 0) : ∫ s, mt κ (sq μ ε) s ≠ 0 := by
  show ∫ s, mt κ (fun b => cv μ (ε b) (ε b)) s ≠ 0
  rw [integral_mt_cv_eq_mul hM hμ hκ h h]
  have : ∫ s, mt κ ε s ≠ 0 := by
    simp only [mt]
    rw [integral_const_mul]
    refine mul_ne_zero ?_ hm
    have : (0 : ℝ) < κ / (2 * Real.pi) := by positivity
    exact_mod_cast this.ne'
  exact mul_ne_zero this this
end QuaternionJacquetLanglands.S10
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ Op BiInv LC AdelicUnipotentRadicals)
open AutomorphicRepresentationsGL (GA RP jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
theorem RR.cc {μ : Measure RealGL2} {E : RealGL2 → ℂ} {f : Bool → RealGL2 → ℂ} (h : RR μ E f) (b : Bool) : IsContinuousCompactSupport₈ (f b) := by
  cases b; exacts [h.2.1, h.1]
theorem LL.cc {μ : Measure RealGL2} {E : RealGL2 → ℂ} {f : Bool → RealGL2 → ℂ} (h : LL μ E f) (b : Bool) : IsContinuousCompactSupport₈ (f b) := by
  cases b; exacts [h.2.1, h.1]
section ops
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)
theorem cc_int {a : AdelicGL2₂ F → ℂ} (h : IsContinuousCompactSupport₈ a) : Integrable a m.μ := h.1.integrable_of_hasCompactSupport h.2
theorem Op_finset_sum (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F)) {J : Type} [Fintype J] {G : J → AdelicGL2₂ F → ℂ} (h : ∀ j, IsContinuousCompactSupport₈ (G j)) :
    Op π m.μ (∑ j, G j) = ∑ j, Op π m.μ (G j) := by
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_sum π Finset.univ fun j => cc_int (h j)]
  congr 1; funext g; simp [Finset.sum_apply]
variable (hPR : TensorFunctionCalculus)
include hPR
theorem op_pureTensor_mul_realPlace_op (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F)) {a a' : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (ha' : ∀ w, IsContinuousCompactSupport₈ (a' w))
    (hf : IsContinuousCompactSupport₈ f) (w : RP F) {e : RealGL2 → ℂ} (he : IsContinuousCompactSupport₈ e) (hs : ∀ u, u ≠ w → a u = a' u)
    (hr : cv (m.mw w) (a w) e = cv (m.mw w) e (a' w)) :
    Op π m.μ (tn a f) * Op (π.comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) e =
      Op (π.comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) e * Op π m.μ (tn a' f) := by
  obtain ⟨-, -, -, h4⟩ := hPR F m a f ha hf
  obtain ⟨-, -, -, h4'⟩ := hPR F m a' f ha' hf
  rw [(h4 π continuous_realPlaceInclusion w e he).2.1, (h4' π continuous_realPlaceInclusion w e he).1, hr]
  congr 2
  funext u
  by_cases hu : u = w
  · subst hu; simp
  · simp [Function.update_of_ne hu, hs u hu]
theorem realPlace_op_mul_op_pureTensor (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F)) {a a' : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (ha' : ∀ w, IsContinuousCompactSupport₈ (a' w))
    (hf : IsContinuousCompactSupport₈ f) (w : RP F) {e : RealGL2 → ℂ} (he : IsContinuousCompactSupport₈ e) (hs : ∀ u, u ≠ w → a u = a' u)
    (hr : cv (m.mw w) e (a w) = cv (m.mw w) (a' w) e) :
    Op (π.comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) e * Op π m.μ (tn a f) =
      Op π m.μ (tn a' f) * Op (π.comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) e := by
  obtain ⟨-, -, -, h4⟩ := hPR F m a f ha hf
  obtain ⟨-, -, -, h4'⟩ := hPR F m a' f ha' hf
  rw [(h4 π continuous_realPlaceInclusion w e he).1, (h4' π continuous_realPlaceInclusion w e he).2.1, hr]
  congr 2
  funext u
  by_cases hu : u = w
  · subst hu; simp
  · simp [Function.update_of_ne hu, hs u hu]
end ops
section cen
variable {F : Type} [Field F] [NumberField F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)
theorem cen_rho (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F)) (s : RP F → ℝ) (g : AdelicGL2₂ F) (x : π.E) :
    π.ρ (zI s) (π.ρ g x) = π.ρ g (π.ρ (zI s) x) := by
  rw [← π.mul, ← π.mul, zI_mul_comm]
theorem rng_inv : ∀ z ∈ Set.range (zI (F := F)), z⁻¹ ∈ Set.range (zI (F := F)) := by
  rintro _ ⟨s, rfl⟩; exact ⟨-s, (zI_inv_eq_zI_neg s).symm⟩
theorem opP {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
    {a : AdelicGL2₂ F → ℂ} (ha : Integrable a m.μ) : Commute (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ a) P := by
  refine commute_invariant_projection _ _ P hP rng_inv _ ?_
  rintro _ ⟨s, rfl⟩ x
  have h1 := SimpleTraceFormula.SimpleTraceFormulaKernel.Op_left (LC (AdelicUnipotentRadicals F 2) hD) ha (zI s)
  have h2 := SimpleTraceFormula.SimpleTraceFormulaKernel.Op_right (LC (AdelicUnipotentRadicals F 2) hD) ha (zI s)
  have e : (fun x => a ((zI s)⁻¹ * x)) = fun x => a (x * (zI s)⁻¹) := funext fun x => by rw [zI_inv_eq_zI_neg, zI_mul_comm]
  rw [e, h2] at h1
  have := DFunLike.congr_fun h1 x
  simp only [ContinuousLinearMap.mul_apply] at this
  exact this
theorem eP {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
    (w : RP F) {e : RealGL2 → ℂ} (he : Integrable e (m.mw w)) :
    Commute (Op ((LC (AdelicUnipotentRadicals F 2) hD).comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) e) P := by
  refine commute_invariant_projection _ _ P hP rng_inv _ ?_
  rintro _ ⟨s, rfl⟩ x
  have h := SimpleTraceFormula.TensorProductTrace.Op_comm ((LC (AdelicUnipotentRadicals F 2) hD).comp (jR w) (continuous_realPlaceInclusion w)) he ((LC (AdelicUnipotentRadicals F 2) hD).L (zI s))
    fun g v => cen_rho (LC (AdelicUnipotentRadicals F 2) hD) s _ v
  have := DFunLike.congr_fun h.eq x
  simp only [ContinuousLinearMap.mul_apply] at this
  exact this.symm
end cen
end QuaternionJacquetLanglands.S10
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ Op BiInv LC AdelicUnipotentRadicals)
open AutomorphicRepresentationsGL (GA RP jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
section defs
variable {F : Type} [Field F] [NumberField F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) {J : Type} [Fintype J]
def eo (ε : RP F → Bool → RealGL2 → ℂ) (w : RP F) : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E :=
  Op ((LC (AdelicUnipotentRadicals F 2) hD).comp (jR w) (continuous_realPlaceInclusion w)) (m.mw w) (dL 1 (ε w false))
def SquareTestOperator (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F)) (b : RP F → Bool) :
    (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E :=
  Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K))
def SandwichTestOperator (ε : RP F → Bool → RealGL2 → ℂ) (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) (b : RP F → Bool) :
    (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E :=
  Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (∑ j, tn (fun w => snd (m.mw w) (ε w) (t j w) (b w)) (f j))
def ConvolvedTestOperator (ε : RP F → Bool → RealGL2 → ℂ) (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) (b : RP F → Bool) :
    (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E :=
  Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (∑ j, tn (fun w => cv (m.mw w) (sq (m.mw w) (ε w) (b w)) (t j w (b w))) (f j))
end defs
section rel
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)
  (hS : RealGL2BasicProperties) (hC : ChainRelation) (hC2 : ChainRelationConvolution) (hPR : TensorFunctionCalculus) (hAB : AbelMultiplicativity) (hPC : PairConvolutionClosed)
  {ε : RP F → Bool → RealGL2 → ℂ} (hε : Eps ε) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
  {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
  (ht : ∀ j, (∀ w, SmP (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j))
omit [LG (AdelicGL2₂ F)] [Countable (ΓA F)] [IsTwoSidedHaarMeasure m.μ] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] in
theorem Ecc (hC : ChainRelation) (hε : Eps ε) (w : RP F) : IsContinuousCompactSupport₈ (dL 1 (ε w false)) := (hC _ (hε w).1).1.cc
omit [LG (AdelicGL2₂ F)] [Countable (ΓA F)] [IsTwoSidedHaarMeasure m.μ] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] in
theorem compactSupport_adjoint_left_derivative (hC : ChainRelation) (hε : Eps ε) (w : RP F) : IsContinuousCompactSupport₈ (adj (dL 1 (ε w false))) :=
  have h := Ecc hC hε w
  ⟨SimpleTraceFormula.TensorTestFunction.adj_cont h.1, SimpleTraceFormula.TensorTestFunction.adj_cs h.2⟩
include hS hC hC2 hε
theorem Rε (w : RP F) : RR (m.mw w) (dL 1 (ε w false)) (ε w) := RR_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 (hε w).1
theorem Lε (w : RP F) : LL (m.mw w) (adj (dL 1 (ε w false))) (ε w) := LL_adj_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 (hε w).1
theorem Rsq (w : RP F) : RR (m.mw w) (dL 1 (ε w false)) (sq (m.mw w) (ε w)) :=
  RR_sq_of_RR (Ecc hC hε w) (Rε hS hC hC2 hε w)
theorem Lsq (w : RP F) : LL (m.mw w) (adj (dL 1 (ε w false))) (sq (m.mw w) (ε w)) :=
  convolution_relation_square (compactSupport_adjoint_left_derivative hC hε w) (Lε hS hC hC2 hε w)
include ht
theorem Rsn (j : J) (w : RP F) : RR (m.mw w) (dL 1 (ε w false)) (snd (m.mw w) (ε w) (t j w)) :=
  RR_snd_of_RR (Ecc hC hε w) (Rε hS hC hC2 hε w) (RR_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 ((ht j).1 w))
theorem Lsn (j : J) (w : RP F) : LL (m.mw w) (adj (dL 1 (ε w false))) (snd (m.mw w) (ε w) (t j w)) :=
  LL_snd_of_LL (compactSupport_adjoint_left_derivative hC hε w) (Lε hS hC hC2 hε w) (LL_adj_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 ((ht j).1 w))
theorem Rst (j : J) (w : RP F) (b : Bool) : IsContinuousCompactSupport₈ (cv (m.mw w) (sq (m.mw w) (ε w) b) (t j w b)) :=
  SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv ((Rsq hS hC hC2 hε w).cc b) ((RR_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 ((ht j).1 w)).cc b)
omit hS hC hC2 hε ht
include hK
theorem compactSupport_level_idempotent : IsContinuousCompactSupport₈ (eK m.mf K) := by
  have h := SimpleTraceFormula.TensorTestFunction.lcc_eJ (m := m.mf) hK.1 hK.2
  rw [← levelIdempotent_eq_subgroupIdempotent] at h
  exact ⟨h.1.continuous, h.2⟩
theorem convolution_levelIdempotent_right {g : FiniteAdelicGL2 F → ℂ} (h : BiInv K g) : cv m.mf g (eK m.mf K) = g := by
  rw [levelIdempotent_eq_subgroupIdempotent]; exact SimpleTraceFormula.TensorTestFunction.cv_eJ_eq_self_of_right_invariant hK.1 hK.2 fun k hk x => (h k hk x).2
theorem convolution_levelIdempotent_left {g : FiniteAdelicGL2 F → ℂ} (h : BiInv K g) : cv m.mf (eK m.mf K) g = g := by
  rw [levelIdempotent_eq_subgroupIdempotent]; exact convolution_idempotent_left_of_leftInvariant hK.1 hK.2 fun k hk x => (h k hk x).1
omit hK
include hS hC hC2 hε hK hPR
theorem Xcc (b : RP F → Bool) : IsContinuousCompactSupport₈ (tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K)) :=
  (hPR F m _ _ (fun w => (Rsq hS hC hC2 hε w).cc _) (compactSupport_level_idempotent hK)).1
theorem rel_S (b : RP F → Bool) (w : RP F) (hb : b w = false) :
    SquareTestOperator hD ε K (Function.update b w true) * eo hD ε w = eo hD ε w * SquareTestOperator hD ε K b := by
  refine op_pureTensor_mul_realPlace_op hPR _ (fun u => (Rsq hS hC hC2 hε u).cc _) (fun u => (Rsq hS hC hC2 hε u).cc _) (compactSupport_level_idempotent hK) w
    (Ecc hC hε w) (fun u hu => ?_) ?_
  · simp [Function.update_of_ne hu]
  · simp only [Function.update_self, hb]; exact (Rsq hS hC hC2 hε w).2.2
omit hK
include ht
theorem Ycc (b : RP F → Bool) (j : J) : IsContinuousCompactSupport₈ (tn (fun w => snd (m.mw w) (ε w) (t j w) (b w)) (f j)) :=
  (hPR F m _ _ (fun w => (Rsn hS hC hC2 hε ht j w).cc _) ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩).1
theorem Zcc (b : RP F → Bool) (j : J) :
    IsContinuousCompactSupport₈ (tn (fun w => cv (m.mw w) (sq (m.mw w) (ε w) (b w)) (t j w (b w))) (f j)) :=
  (hPR F m _ _ (fun w => Rst hS hC hC2 hε ht j w _) ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩).1
theorem rel_T (b : RP F → Bool) (w : RP F) (hb : b w = false) :
    SandwichTestOperator hD ε t f (Function.update b w true) * eo hD ε w = eo hD ε w * SandwichTestOperator hD ε t f b := by
  unfold SandwichTestOperator
  rw [Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht _), Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine op_pureTensor_mul_realPlace_op hPR _ (fun u => (Rsn hS hC hC2 hε ht j u).cc _) (fun u => (Rsn hS hC hC2 hε ht j u).cc _)
    ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩ w (Ecc hC hε w) (fun u hu => ?_) ?_
  · simp [Function.update_of_ne hu]
  · simp only [Function.update_self, hb]; exact (Rsn hS hC hC2 hε ht j w).2.2
theorem star_mul_sandwichTestOperator_update (b : RP F → Bool) (w : RP F) (hb : b w = false) :
    star (eo hD ε w) * SandwichTestOperator hD ε t f (Function.update b w true) = SandwichTestOperator hD ε t f b * star (eo hD ε w) := by
  have hE := Ecc hC hε w
  unfold SandwichTestOperator eo
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (hE.1.integrable_of_hasCompactSupport hE.2), Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht _),
    Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine realPlace_op_mul_op_pureTensor hPR _ (fun u => (Rsn hS hC hC2 hε ht j u).cc _) (fun u => (Rsn hS hC hC2 hε ht j u).cc _)
    ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩ w (compactSupport_adjoint_left_derivative hC hε w) (fun u hu => ?_) ?_
  · simp [Function.update_of_ne hu]
  · simp only [Function.update_self, hb]; exact (Lsn hS hC hC2 hε ht j w).2.2
omit ht
theorem comm_e (w w' : RP F) (h : w ≠ w') : Commute (eo hD ε w) (eo hD ε w') ∧ Commute (eo hD ε w) (star (eo hD ε w')) := by
  have hE' := Ecc hC hε w'
  have H := (hPR F m _ (0 : FiniteAdelicGL2 F → ℂ) (Ecc hC hε) ⟨continuous_zero, HasCompactSupport.zero⟩).2.2.2 (LC (AdelicUnipotentRadicals F 2) hD) continuous_realPlaceInclusion w _
    (Ecc hC hε w)
  refine ⟨H.2.2.2 w' _ h.symm hE', ?_⟩
  unfold eo
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (hE'.1.integrable_of_hasCompactSupport hE'.2)]
  exact H.2.2.2 w' _ h.symm (compactSupport_adjoint_left_derivative hC hε w')
end rel
end QuaternionJacquetLanglands.S10
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ Op BiInv LC AdelicUnipotentRadicals)
open AutomorphicRepresentationsGL (GA RP jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
section lin
variable {M E : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]
theorem exB (Φ : M →ₗ[ℂ] E) (hi : Function.Injective Φ) (O : E →ₗ[ℂ] E)
    (hO : ∀ x ∈ LinearMap.range Φ, O x ∈ LinearMap.range Φ) :
    ∃ B : M →ₗ[ℂ] M, (∀ φ, Φ (B φ) = O (Φ φ)) ∧
      LinearMap.trace ℂ M B = LinearMap.trace ℂ (LinearMap.range Φ) (O.restrict hO) := by
  let Ψ := LinearEquiv.ofInjective Φ hi
  refine ⟨Ψ.symm.conj (O.restrict hO), fun φ => ?_, LinearMap.trace_conj' _ _⟩
  have : Ψ (Ψ.symm.conj (O.restrict hO) φ) = (O.restrict hO) (Ψ φ) := by
    simp [LinearEquiv.conj_apply_apply]
  simpa [Ψ] using congrArg Subtype.val this
theorem tr_sum (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (hT : ∀ x ∈ V, T x ∈ V) {J : Type} [Fintype J] (O : J → E →ₗ[ℂ] E)
    (hO : ∀ j, ∀ x ∈ V, O j x ∈ V) (d : J → ℂ) (h : ∀ x ∈ V, T x = ∑ j, d j • O j x) :
    LinearMap.trace ℂ V (T.restrict hT) = ∑ j, d j * LinearMap.trace ℂ V ((O j).restrict (hO j)) := by
  have : T.restrict hT = ∑ j, d j • (O j).restrict (hO j) := by
    ext ⟨x, hx⟩
    simp [LinearMap.restrict_apply, h x hx, LinearMap.sum_apply]
  rw [this, map_sum]
  simp
end lin
section rel
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)
  (hS : RealGL2BasicProperties) (hC : ChainRelation) (hC2 : ChainRelationConvolution) (hPR : TensorFunctionCalculus) (hAB : AbelMultiplicativity) (hPC : PairConvolutionClosed)
  {ε : RP F → Bool → RealGL2 → ℂ} (hε : Eps ε) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
  {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
  (ht : ∀ j, (∀ w, SmP (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j))
  {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
include hS hC hC2 hPR hε hK
theorem X_sa (b : RP F → Bool) : star (SquareTestOperator hD ε K b) = SquareTestOperator hD ε K b := by
  have hX := Xcc (m := m) hS hC hC2 hPR hε hK b
  unfold SquareTestOperator
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (cc_int hX), (hPR F m _ _ (fun w => (Rsq hS hC hC2 hε w).cc _) (compactSupport_level_idempotent hK)).2.1]
  have e1 : (fun w => adj (sq (m.mw w) (ε w) (b w))) = fun w => sq (m.mw w) (ε w) (b w) := funext fun w => by
    show adj (cv (m.mw w) (ε w (b w)) (ε w (b w))) = cv (m.mw w) (ε w (b w)) (ε w (b w))
    rw [SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, (hε w).2.1]
  have e2 : adj (eK m.mf K) = eK m.mf K := by rw [levelIdempotent_eq_subgroupIdempotent, SimpleTraceFormula.TensorTestFunction.adjoint_subgroupIdempotent]
  rw [e1, e2]
include ht hAB hPC
theorem squareTestOperator_mul_sandwichTestOperator_comm (b : RP F → Bool) : SquareTestOperator hD ε K b * SandwichTestOperator hD ε t f b = SandwichTestOperator hD ε t f b * SquareTestOperator hD ε K b := by
  have hX := Xcc (m := m) hS hC hC2 hPR hε hK b
  unfold SquareTestOperator SandwichTestOperator
  rw [Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht b), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hY := Ycc (m := m) hS hC hC2 hPR hε ht b j
  have haX := fun w => (Rsq (m := m) hS hC hC2 hε w).cc (b w)
  have haY := fun w => (Rsn (m := m) hS hC hC2 hε ht j w).cc (b w)
  have hf : IsContinuousCompactSupport₈ (f j) := ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.integratedOperator_convolution _ (cc_int hX) (cc_int hY), ← SimpleTraceFormula.SimpleTraceFormulaKernel.integratedOperator_convolution _ (cc_int hY) (cc_int hX),
    (hPR F m _ _ haX (compactSupport_level_idempotent hK)).2.2.1 _ _ haY hf, (hPR F m _ _ haY hf).2.2.1 _ _ haX (compactSupport_level_idempotent hK),
    convolution_levelIdempotent_left hK (ht j).2.2, convolution_levelIdempotent_right hK (ht j).2.2]
  have e3 : (fun w => cv (m.mw w) (sq (m.mw w) (ε w) (b w)) (snd (m.mw w) (ε w) (t j w) (b w))) =
      fun w => cv (m.mw w) (snd (m.mw w) (ε w) (t j w) (b w)) (sq (m.mw w) (ε w) (b w)) := funext fun w => by
    have h1 := sq_pair hPC (m.hw w).1 (isPair_of_smoothPair hS (hε w).1)
    have h2 := snd_pair hPC (m.hw w).1 (isPair_of_smoothPair hS (hε w).1) (isPair_of_smoothPair hS ((ht j).1 w))
    exact (hAB _ (m.hw w).1 _ (m.hw w).2.2 (b w) _ _ (hasWeightType_of_isPair hS h1 _) (hasWeightType_of_isPair hS h2 _)).1
  rw [e3]
omit hAB hPC
theorem convolvedTestOperator_mul_squareTestOperator (b : RP F → Bool) : ConvolvedTestOperator hD ε t f b * SquareTestOperator hD ε K b = SandwichTestOperator hD ε t f b := by
  have hX := Xcc (m := m) hS hC hC2 hPR hε hK b
  unfold SquareTestOperator SandwichTestOperator ConvolvedTestOperator
  rw [Op_finset_sum _ (Zcc hS hC hC2 hPR hε ht b), Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hZ := Zcc (m := m) hS hC hC2 hPR hε ht b j
  have haX := fun w => (Rsq (m := m) hS hC hC2 hε w).cc (b w)
  have haZ := fun w => Rst (m := m) hS hC hC2 hε ht j w (b w)
  have hf : IsContinuousCompactSupport₈ (f j) := ⟨(ht j).2.1.1.continuous, (ht j).2.1.2⟩
  rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.integratedOperator_convolution _ (cc_int hZ) (cc_int hX), (hPR F m _ _ haZ hf).2.2.1 _ _ haX (compactSupport_level_idempotent hK), convolution_levelIdempotent_right hK (ht j).2.2]
  have e4 : (fun w => cv (m.mw w) (cv (m.mw w) (sq (m.mw w) (ε w) (b w)) (t j w (b w))) (sq (m.mw w) (ε w) (b w))) =
      fun w => snd (m.mw w) (ε w) (t j w) (b w) := funext fun w =>
    SimpleTraceFormula.SpectralComparison.convolution_assoc_of_compactSupport (m := m.mw w) ((Rsq hS hC hC2 hε w).cc _)
      ((RR_dL_of_smP hS hC hC2 (m.hw w).1 (hε w).1 ((ht j).1 w)).cc _) ((Rsq hS hC hC2 hε w).cc _)
  rw [e4]
omit hS hC hC2 hPR hε hK ht
include hP
theorem PP : P * P = P := by
  ext x
  exact hP.2.2 _ fun z hz => hP.2.1 x z hz
include hS hC hC2 hPR hε hK
theorem squareTestOperator_comm (b : RP F → Bool) : SquareTestOperator hD ε K b * P = P * SquareTestOperator hD ε K b :=
  (opP hD hP (cc_int (Xcc hS hC hC2 hPR hε hK b))).eq
omit hK
include ht
theorem sandwichTestOperator_mul_comm (b : RP F → Bool) : SandwichTestOperator hD ε t f b * P = P * SandwichTestOperator hD ε t f b := by
  have : Commute (SandwichTestOperator hD ε t f b) P := by
    unfold SandwichTestOperator
    rw [Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht b)]
    exact Commute.sum_left _ _ _ fun j _ => opP hD hP (cc_int (Ycc hS hC hC2 hPR hε ht b j))
  exact this.eq
theorem convolvedTestOperator_comm (b : RP F → Bool) : ConvolvedTestOperator hD ε t f b * P = P * ConvolvedTestOperator hD ε t f b := by
  have : Commute (ConvolvedTestOperator hD ε t f b) P := by
    unfold ConvolvedTestOperator
    rw [Op_finset_sum _ (Zcc hS hC hC2 hPR hε ht b)]
    exact Commute.sum_left _ _ _ fun j _ => opP hD hP (cc_int (Zcc hS hC hC2 hPR hε ht b j))
  exact this.eq
omit hS hC2 hPR ht
theorem realPlaceOperator_mul_comm (w : RP F) : eo hD ε w * P = P * eo hD ε w :=
  have h := Ecc hC hε w
  (eP hD hP w (h.1.integrable_of_hasCompactSupport h.2)).eq
theorem Pes (w : RP F) : star (eo hD ε w) * P = P * star (eo hD ε w) := by
  have := congrArg star (realPlaceOperator_mul_comm hD hC hε hP w)
  simpa only [star_mul, hP.1.star_eq] using this.symm
end rel
end QuaternionJacquetLanglands.S10
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ Op BiInv LC AdelicUnipotentRadicals HasTr)
open AutomorphicRepresentationsGL (GA RP jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S10
section alg
variable {R : Type} [Monoid R] {P X Y Z e X' Y' : R}
theorem idempotent_mul_eq_mul_of_commute (pp : P * P = P) (pz : Z * P = P * Z) (zx : Z * X = Y) : P * Y = (P * Z) * (P * X) := by
  rw [mul_assoc, ← mul_assoc Z, pz, mul_assoc P Z, ← mul_assoc P P, pp, zx]
theorem idempotent_mul_comm_of_commute (pp : P * P = P) (px : X * P = P * X) (py : Y * P = P * Y) (xy : X * Y = Y * X) :
    P * X * (P * Y) = P * Y * (P * X) := by
  rw [mul_assoc P X, ← mul_assoc X P, px, mul_assoc P X, ← mul_assoc P P, pp,
    mul_assoc P Y, ← mul_assoc Y P, py, mul_assoc P Y, ← mul_assoc P P, pp, xy]
theorem mul_intertwine_right_of_commute (pe : e * P = P * e) (r : X' * e = e * X) : (P * X') * e = e * (P * X) := by
  rw [mul_assoc, r, ← mul_assoc, ← pe, mul_assoc]
theorem mul_intertwine_left_of_commute (pe : e * P = P * e) (r : e * Y' = Y * e) : e * (P * Y') = (P * Y) * e := by
  rw [← mul_assoc, pe, mul_assoc, r, ← mul_assoc]
end alg
section rel
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)
  (hS : RealGL2BasicProperties) (hC : ChainRelation) (hC2 : ChainRelationConvolution) (hPR : TensorFunctionCalculus) (hAB : AbelMultiplicativity) (hPC : PairConvolutionClosed)
  {ε : RP F → Bool → RealGL2 → ℂ} (hε : Eps ε) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
  {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
  (ht : ∀ j, (∀ w, SmP (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j))
  {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
theorem locallyConstant_compactSupport_levelIdempotent (hK : IsCompactOpenSubgroup K) : IsLocallyConstantCompactSupport₂ (eK m.mf K) := by
  rw [levelIdempotent_eq_subgroupIdempotent]; exact SimpleTraceFormula.TensorTestFunction.lcc_eJ hK.1 hK.2
theorem isCompactOperator_level_operator (hS : RealGL2BasicProperties) (hε : Eps ε) (hK : IsCompactOpenSubgroup K) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hSM : TensorSmoothing) (hSo : SimpleTraceFormula.AdelicGroupProperties) (b : RP F → Bool) :
    IsCompactOperator (SquareTestOperator hD ε K b) := by
  have so := hSo F 2
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have fin : m.μ D < ⊤ := (so.fd (by norm_num) _ l2 m.μ m.hμ).2 D hD
  have dsc := so.disc (by norm_num) _ l2
  show IsCompactOperator (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => cv (m.mw w) (ε w (b w)) (ε w (b w))) (eK m.mf K)))
  refine (hA (AdelicGL2₂ F) (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) hD fin dsc).2.2.2.2.2.2 _
    (hSM F m D hD (fun w => ε w (b w)) (fun w => ε w (b w)) (eK m.mf K) (fun w => ?_) (locallyConstant_compactSupport_levelIdempotent hK))
  have h := hS.2.2.2.2.1 _ (hε w).1
  have hc := pair_cc hS h.1 (b w)
  exact ⟨h.2 _, hc.2, hc⟩
include hS hC hC2 hPR hAB hPC hε hK ht hP
theorem projected_testOperators_factor_and_commute (b : RP F → Bool) (hcp : IsCompactOperator (SquareTestOperator hD ε K b)) {c : ℂ} (hc : HasTr (P * SandwichTestOperator hD ε t f b) c) :
    IsSelfAdjoint (P * SquareTestOperator hD ε K b) ∧ IsCompactOperator (P * SquareTestOperator hD ε K b) ∧ HasTr (P * SandwichTestOperator hD ε t f b) c ∧
      P * SandwichTestOperator hD ε t f b = (P * ConvolvedTestOperator hD ε t f b) * (P * SquareTestOperator hD ε K b) ∧
      Commute (P * SquareTestOperator hD ε K b) (P * SandwichTestOperator hD ε t f b) := by
  have pp := PP hD hP
  have px := squareTestOperator_comm hD hS hC hC2 hPR hε hK hP b
  have py := sandwichTestOperator_mul_comm hD hS hC hC2 hPR hε ht hP b
  have pz := convolvedTestOperator_comm hD hS hC hC2 hPR hε ht hP b
  refine ⟨?_, hcp.clm_comp P, hc, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_mul, X_sa hD hS hC hC2 hPR hε hK b, hP.1.star_eq, px]
  · exact idempotent_mul_eq_mul_of_commute pp pz (convolvedTestOperator_mul_squareTestOperator hD hS hC hC2 hPR hε hK ht b)
  · exact idempotent_mul_comm_of_commute pp px py (squareTestOperator_mul_sandwichTestOperator_comm hD hS hC hC2 hPR hAB hPC hε hK ht b)
theorem projected_sandwichTestOperator_intertwine (b : RP F → Bool) (w : RP F) (hb : b w = false) :
    (P * SquareTestOperator hD ε K (Function.update b w true)) * eo hD ε w = eo hD ε w * (P * SquareTestOperator hD ε K b) ∧
    (P * SandwichTestOperator hD ε t f (Function.update b w true)) * eo hD ε w = eo hD ε w * (P * SandwichTestOperator hD ε t f b) ∧
    star (eo hD ε w) * (P * SandwichTestOperator hD ε t f (Function.update b w true)) = (P * SandwichTestOperator hD ε t f b) * star (eo hD ε w) := by
  have pe := realPlaceOperator_mul_comm hD hC hε hP w
  have pes := Pes hD hC hε hP w
  exact ⟨mul_intertwine_right_of_commute pe (rel_S hD hS hC hC2 hPR hε hK b w hb), mul_intertwine_right_of_commute pe (rel_T hD hS hC hC2 hPR hε ht b w hb),
    mul_intertwine_left_of_commute pes (star_mul_sandwichTestOperator_update hD hS hC hC2 hPR hε ht b w hb)⟩
end rel
end QuaternionJacquetLanglands.S10
namespace QuaternionJacquetLanglands
open _root_.QuaternionJacquetLanglands.S10
set_option maxHeartbeats 1600000 in
theorem spec_main (hSUP : SupertraceChainMaps) (hH : CuspidalHolomorphicVectors) (hPR : TensorFunctionCalculus) (hSM : TensorSmoothing) (hMC : MassConvolution) (hC : ChainRelation) (hC2 : ChainRelationConvolution)
    (hAB : AbelMultiplicativity) (hPC : PairConvolutionClosed) (hS : RealGL2BasicProperties) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hSo : SimpleTraceFormula.AdelicGroupProperties) : GL2SpectralSide := by
  intro F _ _ _ _ _ m _ D hD ε K P J _ t f c hε hK hP ht hc
  have : LG RealGL2 := hS.1
  have : ∀ w, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  have : LG (FiniteAdelicGL2 F) := (hSo F 2).lgF
  have : IsTwoSidedHaarMeasure m.mf := (hSo F 2).uhF _ m.hf
  obtain ⟨h1, h2, h3, h4⟩ := hH F m D hD continuous_realPlaceInclusion ε K P hε hK hP
  have hle : HolomorphicFormsOfLevel K ≤ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := fun φ hφ => (h3 φ hφ).2.2
  let Φ : HolomorphicFormsOfLevel K →ₗ[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E := (EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD)).comp (Submodule.inclusion hle)
  have hi : Function.Injective Φ := (EisensteinContinuation.N.hilbertEmbedding_injective (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD).comp (Submodule.inclusion_injective hle)
  have act : ∀ (φ : HolomorphicFormsOfLevel K) (τ : RP F → Bool → RealGL2 → ℂ) (g : FiniteAdelicGL2 F → ℂ), (∀ w, IsPair (τ w)) → IsLocallyConstantCompactSupport₂ g → BiInv K g →
      ∃ ψ : HolomorphicFormsOfLevel K, (∀ y, ψ.1 y = ∫ h, g h * φ.1 (y * iF F h) ∂m.mf) ∧ P (Φ ψ) = Φ ψ ∧
        Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => τ w true) g) (Φ φ) = (∏ w, ∫ s, mt (m.κ w) (τ w) s) • Φ ψ := by
    intro φ τ g hτ hg hb
    obtain ⟨ψ, hψ, e1, e2⟩ := (h4 ⟨φ.1, hle φ.2⟩ φ.2).2.2 τ g hτ hg hb
    exact ⟨⟨ψ.1, hψ⟩, e1, (h4 ψ hψ).1, e2⟩
  have eKb : BiInv K (eK m.mf K) := by rw [levelIdempotent_eq_subgroupIdempotent]; exact biInvariant_subgroupIdempotent
  have fix : ∀ (φ : HolomorphicFormsOfLevel K) y, ∫ h, eK m.mf K h * φ.1 (y * iF F h) ∂m.mf = φ.1 y := fun φ y => by
    rw [levelIdempotent_eq_subgroupIdempotent]
    refine (integral_idempotent_mul_eq_apply_one (m := m.mf) hK.1 hK.2 (fun h => φ.1 (y * iF F h)) fun k hk => ?_).trans (by simp only [map_one, mul_one])
    simp only [map_one, mul_one]
    exact (h3 φ.1 φ.2).2.1 k hk y
  have hτ0 : ∀ w, IsPair (sq (m.mw w) (ε w)) := fun w => sq_pair hPC (m.hw w).1 (isPair_of_smoothPair hS (hε w).1)
  have hl0 : (∏ w, ∫ s, mt (m.κ w) (sq (m.mw w) (ε w)) s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ =>
    integral_mt_sq_ne_zero hMC (m.hw w).1 (m.hw w).2.2 (m.hw w).2.1 (isPair_of_smoothPair hS (hε w).1) (hε w).2.2
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = ∏ w, ∫ s, mt (m.κ w) (sq (m.mw w) (ε w)) s := ⟨_, rfl⟩
  rw [← hl₀] at hl0
  have eig : ∀ φ : HolomorphicFormsOfLevel K, (P * SquareTestOperator hD ε K fun _ => true) (Φ φ) = l₀ • Φ φ := fun φ => by
    obtain ⟨ψ, e1, e2, e3⟩ := act φ _ _ hτ0 (locallyConstant_compactSupport_levelIdempotent hK) eKb
    have : ψ = φ := Subtype.ext (funext fun y => by rw [e1, fix])
    subst this
    show P (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K)) (Φ ψ)) = _
    rw [e3, map_smul, e2, hl₀]
  have hV : ∀ x, x ∈ LinearMap.range Φ ↔ (P * SquareTestOperator hD ε K fun _ => true) x = l₀ • x ∧ ∀ w, star (eo hD ε w) x = 0 := fun x =>
    ⟨by rintro ⟨φ, rfl⟩; exact ⟨eig φ, fun w => (h4 ⟨φ.1, hle φ.2⟩ φ.2).2.1 w⟩, fun ⟨a, b⟩ => by
      obtain ⟨φ, hφ, rfl⟩ := h2 l₀ x hl0 a b
      exact ⟨⟨φ.1, hφ⟩, rfl⟩⟩
  have hU : ∀ (l : ℂ) x, l ≠ 0 → x ≠ 0 → (P * SquareTestOperator hD ε K fun _ => true) x = l • x → (∀ w, star (eo hD ε w) x = 0) →
      l = l₀ := fun l x hl hx a b => by
    obtain ⟨φ, hφ, rfl⟩ := h2 l x hl a b
    exact smul_left_injective ℂ hx (a.symm.trans (eig ⟨φ.1, hφ⟩))
  obtain ⟨hfd, hinv, htr⟩ := hSUP (LC (AdelicUnipotentRadicals F 2) hD).E (RP F) (fun b => P * SquareTestOperator hD ε K b) (fun b => P * SandwichTestOperator hD ε t f b)
    (fun b => P * ConvolvedTestOperator hD ε t f b) (eo hD ε) c l₀
    (fun b => projected_testOperators_factor_and_commute hD hS hC hC2 hPR hAB hPC hε hK ht hP b (isCompactOperator_level_operator hD hS hε hK hA hSM hSo b) (hc b))
    (fun b w hb => by
      obtain ⟨x1, x2, x3⟩ := projected_sandwichTestOperator_intertwine hD hS hC hC2 hPR hAB hPC hε hK ht hP b w hb
      exact ⟨x1, x2, x3, fun l x hl hx he => h1 b w l x hb hl hx he⟩)
    (fun w w' h => comm_e hD hS hC hC2 hPR hε w w' h) hl0 hU (LinearMap.range Φ) hV
  let O : J → (LC (AdelicUnipotentRadicals F 2) hD).E →ₗ[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E := fun j =>
    (l₀⁻¹ • Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (f j))).toLinearMap
  have hOa : ∀ j (φ : HolomorphicFormsOfLevel K), ∃ ψ : HolomorphicFormsOfLevel K, (∀ y, ψ.1 y = ∫ h, f j h * φ.1 (y * iF F h) ∂m.mf) ∧ P (Φ ψ) = Φ ψ ∧
      O j (Φ φ) = Φ ψ := fun j φ => by
    obtain ⟨ψ, e1, e2, e3⟩ := act φ _ _ hτ0 (ht j).2.1 (ht j).2.2
    refine ⟨ψ, e1, e2, ?_⟩
    show l₀⁻¹ • Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (f j)) (Φ φ) = _
    rw [e3, ← hl₀, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  have hO : ∀ j, ∀ x ∈ LinearMap.range Φ, O j x ∈ LinearMap.range Φ := by
    rintro j _ ⟨φ, rfl⟩
    obtain ⟨ψ, -, -, e⟩ := hOa j φ
    exact ⟨ψ, e.symm⟩
  choose B hB1 hB2 using fun j => S10.exB Φ hi (O j) (hO j)
  have hfd' : FiniteDimensional ℂ (HolomorphicFormsOfLevel K) := (LinearEquiv.ofInjective Φ hi).symm.finiteDimensional
  refine ⟨fun j => LinearMap.trace ℂ (HolomorphicFormsOfLevel K) (B j), fun j => ⟨hfd', B j, fun φ x => ?_, rfl⟩, ?_⟩
  · obtain ⟨ψ, e1, -, e⟩ := hOa j φ
    rw [show B j φ = ψ from hi ((hB1 j φ).trans e), e1]
  · have key : ∀ x ∈ LinearMap.range Φ, (P * SandwichTestOperator hD ε t f fun _ => true).toLinearMap x =
        ∑ j, (∏ w, ∫ s, mt (m.κ w) (snd (m.mw w) (ε w) (t j w)) s) • O j x := by
      rintro _ ⟨φ, rfl⟩
      show P (SandwichTestOperator hD ε t f (fun _ => true) (Φ φ)) = _
      unfold SandwichTestOperator
      rw [Op_finset_sum _ (Ycc hS hC hC2 hPR hε ht _), ContinuousLinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨ψ, e1, e2, e⟩ := hOa j φ
      obtain ⟨ψ', e1', -, e3⟩ := act φ (fun w => snd (m.mw w) (ε w) (t j w)) (f j)
        (fun w => snd_pair hPC (m.hw w).1 (isPair_of_smoothPair hS (hε w).1) (isPair_of_smoothPair hS ((ht j).1 w))) (ht j).2.1 (ht j).2.2
      have : ψ' = ψ := Subtype.ext (funext fun y => by rw [e1, e1'])
      subst this
      rw [e, ← e2, ← map_smul, ← e3]
    have t1 := S10.tr_sum (LinearMap.range Φ) (P * SandwichTestOperator hD ε t f fun _ => true).toLinearMap hinv O hO _ key
    have t2 : ∑ j, (∏ w, ∫ s, mt (m.κ w) (snd (m.mw w) (ε w) (t j w)) s) * LinearMap.trace ℂ (HolomorphicFormsOfLevel K) (B j) =
        ∑ j, (∏ w, ∫ s, mt (m.κ w) (snd (m.mw w) (ε w) (t j w)) s) *
          LinearMap.trace ℂ (LinearMap.range Φ) ((O j).restrict (hO j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hB2 j]
    exact htr.trans (t1.trans t2.symm)
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
variable {F : Type} [Field F] [NumberField F]
theorem mem_prodK_iff {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {g : FiniteAdelicGL2 F} :
    g ∈ productLevelSubgroup K ↔ ∀ v, cp v g ∈ K v ∧ cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  simp [productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_inf]
theorem oc_prodK_of_lev (hT : SimpleTraceFormula.AdelicGroupProperties) {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} (hK : Lev K) : IsCompactOpenSubgroup (productLevelSubgroup K) := by
  obtain ⟨h1, h2⟩ := hK
  have fin := eventually_cofinite.1 h2
  have e : (productLevelSubgroup K : Set (FiniteAdelicGL2 F)) = (productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2) : Set (FiniteAdelicGL2 F)) ∩
      ⋂ w ∈ fin.toFinset, cp w ⁻¹' (K w : Set (GLv (Fin 2) w)) := by
    ext g
    simp only [SetLike.mem_coe, mem_prodK_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨fun w => ⟨(h w).2, (h w).2⟩, fun w _ => (h w).1⟩, fun ⟨a, b⟩ w => ⟨?_, (a w).1⟩⟩
    by_cases hw : K w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2)
    · rw [hw]
      exact (a w).1
    · exact b w hw
  have ho : IsOpen (productLevelSubgroup K : Set (FiniteAdelicGL2 F)) := by
    rw [e]
    exact UnitaryQuadraticExtension.isOpen_prod_integralGL2.inter (fin.toFinset.finite_toSet.isOpen_biInter fun w _ =>
      (h1 w).1.preimage ((hT F 2).continuousLocalComponent w))
  refine ⟨ho, UnitaryQuadraticExtension.isCompact_prod_integralGL2.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) fun g hg => ?_⟩
  exact UnitaryQuadraticExtension.mem_prod_integralGL2_iff.2 fun w => ((mem_prodK_iff.1 hg) w).2
theorem tenS_mul_of_mem_prodK (S : Finset (Pl F)) {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {f : ∀ w : Pl F, GLv (Fin 2) w → ℂ}
    (hf : ∀ w ∈ S, BiInv (K w) (f w)) {k : FiniteAdelicGL2 F} (hk : k ∈ productLevelSubgroup K) (g : FiniteAdelicGL2 F) :
    tensorUnramifiedOutside S f (k * g) = tensorUnramifiedOutside S f g ∧ tensorUnramifiedOutside S f (g * k) = tensorUnramifiedOutside S f g := by
  have hk' := mem_prodK_iff.1 hk
  unfold tensorUnramifiedOutside
  simp only [map_mul]
  refine ⟨?_, ?_⟩
  · congr 1
    · exact Finset.prod_congr rfl fun w hw => ((hf w hw) _ (hk' w).1 _).1
    · congr 1
      exact propext (forall_congr' fun w => imp_congr_right fun _ =>
        ⟨fun h => by simpa using mul_mem (inv_mem (hk' w).2) h, fun h => mul_mem (hk' w).2 h⟩)
  · congr 1
    · exact Finset.prod_congr rfl fun w hw => ((hf w hw) _ (hk' w).1 _).2
    · congr 1
      exact propext (forall_congr' fun w => imp_congr_right fun _ =>
        ⟨fun h => by simpa using mul_mem h (inv_mem (hk' w).2), fun h => mul_mem h (hk' w).2⟩)
theorem biInv_prodK_tenS (S : Finset (Pl F)) {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {f : ∀ w : Pl F, GLv (Fin 2) w → ℂ}
    (hf : ∀ w ∈ S, BiInv (K w) (f w)) : BiInv (productLevelSubgroup K) (tensorUnramifiedOutside S f) := fun k hk g => tenS_mul_of_mem_prodK S hf hk g
theorem cp_off_eq_ite {v w : Pl F} (g : FiniteAdelicGL2 F) : cp w (off v g) = if w = v then 1 else cp w g := by
  unfold off
  rw [map_mul, map_inv]
  by_cases h : w = v
  · subst h
    rw [QuaternionStrongApproximation.localComponent_localEmbedding_self₂, mul_inv_cancel, if_pos rfl]
  · rw [QuaternionStrongApproximation.localComponent_localEmbedding_eq_one h, inv_one, mul_one, if_neg h]
theorem ten_tenS_update {S : Finset (Pl F)} {v : Pl F} (hv : v ∈ S) (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ)
    (z : GLv (Fin 2) v → ℂ) : tensorAtPlace v (tensorUnramifiedOutside S (Function.update f v (RightTranslationTrace.K1 v))) z = tensorUnramifiedOutside S (Function.update f v z) := by
  funext g
  unfold tensorAtPlace tensorUnramifiedOutside
  rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv]
  simp only [Function.update_self, cp_off_eq_ite, RightTranslationTrace.K1]
  have e1 : ∀ w ∈ S.erase v, Function.update f v (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1) w (if w = v then 1 else cp w g) =
      Function.update f v z w (cp w g) := fun w hw => by
    have := Finset.ne_of_mem_erase hw
    rw [if_neg this, Function.update_of_ne this, Function.update_of_ne this]
  rw [Finset.prod_congr rfl e1]
  have e2 : (∀ w ∉ S, (if w = v then 1 else cp w g) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ ∀ w ∉ S, cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) :=
    forall_congr' fun w => imp_congr_right fun hw => by
      have hwv : w ≠ v := fun h => hw (h ▸ hv)
      rw [if_neg hwv]
  have e3 : doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1 (if True then 1 else cp v g) = 1 := by
    rw [if_pos trivial]
    unfold SimpleTraceFormula.doubleCosetIndicator₄
    exact if_pos ⟨1, one_mem _, 1, one_mem _, by simp⟩
  simp only [e2]
  rw [e3]
  ring
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace RightTranslationTrace
variable {F : Type} [Field F] [NumberField F]
theorem stab_open {H : Type} [Group H] (i : FiniteAdelicGL2 F →* H) [IsTopologicalGroup (FiniteAdelicGL2 F)] {φ : H → ℂ} {K : Subgroup (FiniteAdelicGL2 F)}
    (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) (h : ∀ k ∈ K, SymplecticTransfer.rt (i k) φ = φ) : IsOpen {g | SymplecticTransfer.rt (i g) φ = φ} := by
  let St : Subgroup (FiniteAdelicGL2 F) :=
    { carrier := {g | SymplecticTransfer.rt (i g) φ = φ}
      one_mem' := by
        funext x
        simp [SymplecticTransfer.rt]
      mul_mem' := fun {a b} ha hb => by
        funext x
        have h1 : ∀ y, φ (y * i a) = φ y := fun y => congrFun ha y
        have h2 : ∀ y, φ (y * i b) = φ y := fun y => congrFun hb y
        show φ (x * i (a * b)) = φ x
        rw [map_mul, ← mul_assoc, h2, h1]
      inv_mem' := fun {a} ha => by
        funext x
        have h1 : ∀ y, φ (y * i a) = φ y := fun y => congrFun ha y
        show φ (x * i a⁻¹) = φ x
        rw [← h1 (x * i a⁻¹), mul_assoc, ← map_mul]
        simp }
  exact Subgroup.isOpen_mono (H₁ := K) (H₂ := St) h hK
theorem isRightTranslationStable_formsOfOpenLevel [IsTopologicalGroup (FiniteAdelicGL2 F)] (Q : Quat F)
    (h : ∀ f, f ∈ FormsOfOpenLevel Q.Γ ℂ ↔ ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ IsCompact (K : Set (FiniteAdelicGL2 F)) ∧ f ∈ FormsOfLevel₃ Q.Γ ℂ K) :
    IsRightTranslationStable (MonoidHom.id (FiniteAdelicGL2 F)) (FormsOfOpenLevel Q.Γ ℂ) := fun g f hf => by
  obtain ⟨K, ho, hc, hl, hr⟩ := (h f).1 hf
  let J : Subgroup (FiniteAdelicGL2 F) := K.map (MulAut.conj g).toMonoidHom
  have hJ : (J : Set (FiniteAdelicGL2 F)) = (fun x => g⁻¹ * x * g) ⁻¹' K := by
    ext x
    simp only [J, Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [mul_assoc] using hk
    · intro hx
      exact ⟨_, hx, by simp [mul_assoc]⟩
  have hJc : IsCompact (J : Set (FiniteAdelicGL2 F)) := hc.image (f := MulAut.conj g) (by
    show Continuous fun x => g * x * g⁻¹
    fun_prop)
  refine (h _).2 ⟨J, ?_, hJc, fun γ hγ x => ?_, ?_⟩
  · rw [hJ]
    exact ho.preimage (by fun_prop)
  · show f (γ * x * g) = f (x * g)
    rw [mul_assoc]
    exact hl γ hγ _
  · rintro _ ⟨k, hk, rfl⟩ x
    show f (x * (g * k * g⁻¹) * g) = f (x * g)
    have : x * (g * k * g⁻¹) * g = x * g * k := by group
    rw [this]
    exact hr k hk _
theorem nice_rep_holomorphicForms (hH : HolomorphicFormsSemisimple) (hD : HolomorphicFormsFiniteDimensional) [IsTotallyReal F] (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGL2 F)) [IsTopologicalGroup (FiniteAdelicGL2 F)]
    (h1 : IsRightTranslationStable (iF F) (SHa F)) : Nice (rep (iF F) (SHa F) h1) := by
  obtain ⟨-, c2, c3, c4, -⟩ := hH F
  refine nice_rep h1 (fun φ hφ => ?_) (fun J hJ => ?_) fun W hW hs => ?_
  · obtain ⟨K, hK, hm⟩ := (c2 φ).1 hφ
    exact stab_open _ hK.1 ((c3 K φ hK.1).1 hm).2
  · obtain ⟨J', ho, hc, hs⟩ := td _ (hJ.mem_nhds (one_mem J))
    refine ⟨HolomorphicFormsOfLevel J', hD F J' ⟨ho, hc⟩, fun φ hφ hf => (c3 J' φ ho).2 ⟨hφ, fun k hk => hf k (hs hk)⟩⟩
  · obtain ⟨a, b⟩ := c4 W hW hs
    refine ⟨a.trans (sSup_le_sSup fun τ hτ => ⟨⟨hτ.1.2.1, hτ.1.2.2.1, hτ.1.2.2.2⟩, hτ.2⟩), b⟩
theorem mem_sk_iff (Q : Quat F) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsOpen (K : Set (FiniteAdelicGL2 F)))
    (h : ∀ f, f ∈ FormsOfOpenLevel Q.Γ ℂ ↔ ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ IsCompact (K : Set (FiniteAdelicGL2 F)) ∧ f ∈ FormsOfLevel₃ Q.Γ ℂ K)
    (φ : FiniteAdelicGL2 F → ℂ) : φ ∈ FormsOfLevel₃ Q.Γ ℂ K ↔ φ ∈ FormsOfOpenLevel Q.Γ ℂ ∧ ∀ k ∈ K, SymplecticTransfer.rt (MonoidHom.id (FiniteAdelicGL2 F) k) φ = φ := by
  constructor
  · intro hφ
    refine ⟨?_, fun k hk => funext fun x => hφ.2 k hk x⟩
    have : FormsOfLevel₃ Q.Γ ℂ K ≤ FormsOfOpenLevel Q.Γ ℂ := le_iSup₂_of_le (f := fun (K : Subgroup (FiniteAdelicGL2 F)) (_ : K ∈ {K : Subgroup (FiniteAdelicGL2 F) | IsOpen (K : Set (FiniteAdelicGL2 F))}) => FormsOfLevel₃ Q.Γ ℂ K) K hK le_rfl
    exact this hφ
  · rintro ⟨hφ, hk⟩
    obtain ⟨K', -, -, hl, -⟩ := (h φ).1 hφ
    exact ⟨hl, fun k h' x => congrFun (hk k h') x⟩
theorem nice_rep_formsOfOpenLevel (hS : FormsAdmissibleSemisimple) [IsTotallyReal F] (Q : Quat F) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGL2 F)) [IsTopologicalGroup (FiniteAdelicGL2 F)]
    (h2 : IsRightTranslationStable (MonoidHom.id (FiniteAdelicGL2 F)) (FormsOfOpenLevel Q.Γ ℂ)) : Nice (rep (MonoidHom.id (FiniteAdelicGL2 F)) (FormsOfOpenLevel Q.Γ ℂ) h2) := by
  obtain ⟨c1, c2, c3, -⟩ := hS F Q
  refine nice_rep h2 (fun φ hφ => ?_) (fun J hJ => ?_) fun W hW hs => ?_
  · obtain ⟨K, ho, -, -, hr⟩ := (c1 φ).1 hφ
    exact stab_open _ ho fun k hk => funext fun x => hr k hk x
  · exact ⟨FormsOfLevel₃ Q.Γ ℂ J, c2 J hJ, fun φ hφ hf => (mem_sk_iff Q hJ c1 φ).2 ⟨hφ, hf⟩⟩
  · obtain ⟨a, b⟩ := c3 W hW hs
    refine ⟨a.trans (sSup_le_sSup fun τ hτ => ⟨⟨hτ.1.2.1, hτ.1.2.2.1, hτ.1.2.2.2⟩, hτ.2⟩), b⟩
theorem lcc_tenS_of_forall_lcc (hE : TensorFunctionTrace) (hT : SimpleTraceFormula.AdelicGroupProperties) {mf : Measure (FiniteAdelicGL2 F)} (hmf : mf.IsHaarMeasure) (S : Finset (Pl F))
    (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ) (h : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w)) : IsLocallyConstantCompactSupport₂ (tensorUnramifiedOutside S f) := by
  have hL := (hT F 2).hasCompactOpenSubgroupBasis_local
  let μ : ∀ w : Pl F, Measure (GLv (Fin 2) w) := fun w => haveI := hL w; Measure.haar
  have hμ : ∀ w, (μ w).IsHaarMeasure := fun w => by
    have := hL w
    exact Measure.isHaarMeasure_haarMeasure _
  obtain ⟨c, -, hc⟩ := hE F mf μ S hmf hμ
  exact (hc f h).1
theorem separable_charpoly_cp_of_tenS_ne_zero (hI : SimpleTraceFormula.IwahoriBruhatDecomposition) {S : Finset (Pl F)} {f : ∀ w : Pl F, GLv (Fin 2) w → ℂ} {u : Pl F} {m : ℕ} (hu : u ∈ S)
    (hm : 0 < m) (hf : f u = doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0])) {g : FiniteAdelicGL2 F} (hg : tensorUnramifiedOutside S f g ≠ 0) :
    (cp u g).val.charpoly.Separable := by
  refine separable_charpoly_of_mem_iwahori_doubleCoset hI hm ?_
  rw [← hf]
  unfold tensorUnramifiedOutside at hg
  exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hg) u hu
end RightTranslationTrace
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology Polynomial
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR IsOp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
open RightTranslationTrace
theorem traceIdentityOnModels_of (hTI : HeckeTraceIdentity) (hAl : ExistsPositiveLevelElement) (hSK : SatakeTransformFacts) (hTE : TensorFunctionTrace) (hH : HolomorphicFormsSemisimple) (hFD : HolomorphicFormsFiniteDimensional) (hSS : FormsAdmissibleSemisimple) (hO : SimpleTraceFormula.SmoothOperatorCalculus)
    (hI : SimpleTraceFormula.IwahoriBruhatDecomposition) (hT : SimpleTraceFormula.AdelicGroupProperties) : TraceIdentityOnModels := by
  intro F _ _ _ hd Q
  have sf := hT F 2
  have : LG (FiniteAdelicGL2 F) := sf.lgF
  have td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGL2 F) := sf.tdF
  have h1 : IsRightTranslationStable (iF F) (SHa F) := (hH F).1
  have h2 := isRightTranslationStable_formsOfOpenLevel Q (hSS F Q).1
  have n1 := nice_rep_holomorphicForms hH hFD td h1
  have n2 := nice_rep_formsOfOpenLevel hSS Q td h2
  obtain ⟨-, c2, c3, -⟩ := hH F
  refine ⟨rep _ _ h1, rep _ _ h2, ev h1, ev h2, (-1) ^ Fintype.card (AutomorphicRepresentationsGL.RP F), ?_, n1, n2, ev_inj h1, ?_,
    fun _ _ => rfl, ⟨ev_inj h2, ?_, fun _ _ => rfl⟩, ?_⟩
  · simp
  · exact (SHa F).range_subtype
  · exact (FormsOfOpenLevel Q.Γ ℂ).range_subtype
  intro mf u v K μ hmf hμ m1 huv hL hKu hKv
  have : IsTwoSidedHaarMeasure mf := sf.uhF mf hmf
  have : LG (GLv (Fin 2) v) := sf.hasCompactOpenSubgroupBasis_local v
  have : IsTwoSidedHaarMeasure μ := sf.localHaarTwoSided v μ hμ
  have hOC := oc_prodK_of_lev hT hL
  obtain ⟨α, h, hh, hAlf, hAev⟩ := hAl F v (productLevelSubgroup K) hOC.1
  obtain ⟨x, hx⟩ := (hSK F v μ hμ m1).1 h hh
  refine ⟨pP μ α x, spherical_pP hSK hμ m1 α hx.1, ?_,
    fun ρ a hρ ha e1 e2 => heckeOperator_pP_ne_zero hO SimpleTraceFormula.lGrp_GLv hSK hμ m1 hx α hAev ρ a hρ ha e1 e2⟩
  intro S f y m huS hvS hKS hf hy hfv hm hfu
  have hKw : ∀ w ∈ S, ∀ z : GLv (Fin 2) v → ℂ, IsSphericalTestFunction v z →
      IsLocallyConstantCompactSupport₂ (Function.update f v z w) ∧ BiInv (K w) (Function.update f v z w) := fun w hw z hz => by
    by_cases e : w = v
    · subst e
      rw [Function.update_self, hKv]
      exact hz
    · rw [Function.update_of_ne e]
      exact hf w hw
  set f' := tensorUnramifiedOutside S (Function.update f v (K1 v)) with hf'
  have bi' : BiInv (productLevelSubgroup K) f' := biInv_prodK_tenS S fun w hw => (hKw w hw _ spherical_indicator_integralGL2).2
  have lc' : IsLocallyConstantCompactSupport₂ f' := lcc_tenS_of_forall_lcc hTE hT hmf S _ fun w hw => (hKw w hw _ spherical_indicator_integralGL2).1
  have biz : ∀ z, IsSphericalTestFunction v z → BiInv (productLevelSubgroup K) (tensorAtPlace v f' z) := fun z hz => by
    rw [hf', ten_tenS_update hvS]
    exact biInv_prodK_tenS S fun w hw => (hKw w hw z hz).2
  have hsep : ∀ g, f' g ≠ 0 → (cp u g).val.charpoly.Separable := fun g hg =>
    separable_charpoly_cp_of_tenS_ne_zero hI huS hm (by rw [Function.update_of_ne huv]; exact hfu) hg
  obtain ⟨c, t1, t2⟩ := hTI F hd Q mf (productLevelSubgroup K) v u μ α h f' x y hmf hOC hμ m1 hh
    (hAlf f' fun k hk g => (bi' k hk g).2) lc' hx hy huv hsep fun n => biz _ (spherical_convolution hSK hμ m1 hy hx.1 n)
  have e : (fun g => (lvP α).sum fun n a => a * tensorAtPlace v f' (iteratedConvolution₂ v μ y x n) g) = tensorUnramifiedOutside S f := by
    funext g
    have e1 : tensorUnramifiedOutside S f = tensorAtPlace v f' (f v) := by
      rw [hf', ten_tenS_update hvS, Function.update_eq_self]
    rw [e1, hfv, cv_pP_eq_sum_cvn hSK hμ m1 α hy hx.1]
    simp only [Polynomial.sum_def, tensorAtPlace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e] at t1 t2
  have lc := lcc_tenS_of_forall_lcc hTE hT hmf S f fun w hw => (hf w hw).1
  have bi : BiInv (productLevelSubgroup K) (tensorUnramifiedOutside S f) := biInv_prodK_tenS S fun w hw => (hf w hw).2
  have r1 := trace_rep_eq_of_hasTraceOnFiniteSpace h1 mf hO td n1.1 (fun φ => c3 _ φ hOC.1) lc bi t1
  have r2 := trace_rep_eq_of_hasTraceOnFiniteSpace h2 mf hO td n2.1 (mem_sk_iff Q hOC.1 (hSS F Q).1) lc bi t2
  rw [r1, r2, ← mul_assoc, ← mul_pow]
  simp
end QuaternionJacquetLanglands
end
end
