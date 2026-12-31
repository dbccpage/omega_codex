import Gln.Functoriality.Statements.AutomorphicForms.Level.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
open NumberField Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeilDeligneDictionary
namespace OpenSubgroupFixedVectors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open RamanujanSelberg.FiniteVectorLocalAveraging (tv localRightTranslate_apply coset IsLocalComponentMap FixedVectorGeneratedPart fin_lev tv_eq_self_of_mem_AL mem_fin_of_mem_AL tv_mem_fin adj localRightTranslate_comm_of_ne fin_sum ev_fix)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FxU (v : Pl K) (U : Subgroup (GLv (Fin n) v)) (ψ : RamanujanSelberg.GK K n → ℂ) : Prop := ∀ k ∈ U, tv v k ψ = ψ
theorem finite_quotient_open_subgroup {v : Pl K} {U U' : Subgroup (GLv (Fin n) v)} (ho : IsOpen (U : Set (GLv (Fin n) v)))
    (hk : U ≤ IntegralGLSubgroup v (Fin n)) (ho' : IsOpen (U' : Set (GLv (Fin n) v))) : Finite (U ⧸ U'.subgroupOf U) := by
  have hc : IsCompact (U : Set (GLv (Fin n) v)) :=
    (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin n)).of_isClosed_subset (U.isClosed_of_isOpen ho) hk
  have := isCompact_iff_compactSpace.1 hc
  exact Subgroup.quotient_finite_of_isOpen _ (ho'.preimage continuous_subtype_val)
theorem exists_translate_average_ne_zero₂ (π : Cusp K (Fin n)) (v : Pl K) {U0 : Subgroup (GLv (Fin n) v)} (Uo0 : IsOpen (U0 : Set (GLv (Fin n) v)))
    (Uk0 : U0 ≤ IntegralGLSubgroup v (Fin n)) (y0 : (π.loc v).Y) (y00 : y0 ≠ 0) (fy : ∀ k ∈ U0, (π.loc v).π k y0 = y0)
    {ψ : RamanujanSelberg.GK K n → ℂ} (h : ψ ∈ π.fin) (h0 : ψ ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → GLv (Fin n) v), (∑ i, tv v (t i) ψ) ≠ 0 ∧ FxU v U0 (∑ i, tv v (t i) ψ) := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective π.1.subtype (Submodule.ker_subtype _)
  let I : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] D.E.E := D.i ∘ₗ r
  have hI : ∀ φ (m : φ ∈ π.1), I φ = D.i ⟨φ, m⟩ := fun φ m => congrArg D.i (LinearMap.congr_fun hr ⟨φ, m⟩)
  have hI0 : ∀ φ ∈ π.1, φ ≠ 0 → I φ ≠ 0 := fun φ m n0 e => by
    rw [hI φ m] at e
    exact n0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  have hIg : ∀ g, ∀ φ ∈ π.1, I (rt g φ) = Complex.exp (D.s * AutomorphicRepresentationsGL.tG g) • D.E.ρ g (I φ) := fun g φ m => by
    rw [hI _ (π.rinv g _ m), hI _ m]
    exact D.eqv g ⟨φ, m⟩
  have hIk : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ φ ∈ π.1, I (tv v k φ) = D.E.ρ (finitePlaceEmbeddingGL v k) (I φ) := fun k hk φ m => by
    rw [localRightTranslate_apply, hIg _ _ m, LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)]; simp
  let l : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] ℂ := (innerₛₗ ℂ (I ψ)) ∘ₗ I
  have hl : ∀ φ, l φ = ⟪I ψ, I φ⟫_ℂ := fun φ => rfl
  have l0 : l ψ ≠ 0 := by
    rw [hl]; exact inner_self_ne_zero.2 (hI0 ψ h.1 h0)
  obtain ⟨U1, -, -, m0⟩ := fin_lev π v h
  obtain ⟨j, y, hj, hy⟩ : ∃ j y, IsLocalComponentMap π v j ∧ l (j y) ≠ 0 := by
    by_contra! c
    refine l0 ((Submodule.span_le (p := LinearMap.ker l)).2 ?_ m0)
    rintro _ ⟨j, y, a, -, rfl⟩
    exact c j y a
  have irr := (LocalHarmonicAnalysis.locAll.1 K n π v).1.1.2
  let W : Submodule ℂ (π.loc v).Y := Submodule.span ℂ (range fun g => (π.loc v).π g y0)
  have hW : W = ⊤ := by
    refine (irr.2 W fun g ξ hξ => (Submodule.span_le (p := W.comap ((π.loc v).π g))).2 ?_ hξ).resolve_left fun e => ?_
    · rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨g * x, ?_⟩
      simp
    · have : y0 ∈ W := Submodule.subset_span ⟨1, by simp⟩
      rw [e] at this
      exact y00 ((Submodule.mem_bot ℂ).1 this)
  obtain ⟨g, hg⟩ : ∃ g, l (j ((π.loc v).π g y0)) ≠ 0 := by
    by_contra! c
    refine hy ((Submodule.span_le (p := LinearMap.ker (l ∘ₗ j))).2 ?_ (hW ▸ Submodule.mem_top : y ∈ W))
    rintro _ ⟨x, rfl⟩
    exact c x
  have hx := hj.1 y0
  have fx : FxU v U0 (j y0) := fun k hk => by rw [← hj.2, fy k hk]
  rw [hj.2] at hg
  have m1 := tv_mem_fin v g⁻¹ h
  have e1 : ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ ≠ 0 := by
    have a1 := hIg (finitePlaceEmbeddingGL v g⁻¹) ψ h.1
    have a2 := hIg (finitePlaceEmbeddingGL v g) _ hx.1
    rw [hl, localRightTranslate_apply, a2, inner_smul_right] at hg
    rw [localRightTranslate_apply, a1, inner_smul_left, map_inv, adj]
    refine mul_ne_zero ?_ (right_ne_zero_of_mul hg)
    simp [Complex.exp_ne_zero]
  obtain ⟨U, Uo, Uk, mU⟩ := fin_lev π v m1
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (tv (n := n) v) U0 U (finite_quotient_open_subgroup Uo0 Uk0 Uo)
  have hs1 : ∀ i, ⟪I (tv v (t i) (tv v g⁻¹ ψ)), I (j y0)⟫_ℂ = ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ := fun i => by
    have := congrArg I (fx _ (tK i))
    rw [hIk _ (Uk0 (tK i)) _ hx.1] at this
    rw [hIk _ (Uk0 (tK i)) _ m1.1]
    conv_lhs => rw [← this]
    rw [LinearIsometryEquiv.inner_map_map]
  refine ⟨ι, inferInstance, fun i => t i * g⁻¹, fun e => ?_, fun k hk => ?_⟩
  · simp only [map_mul, Module.End.mul_apply] at e
    have := congrArg (fun f => ⟪I f, I (j y0)⟫_ℂ) e
    simp only [map_sum, sum_inner, hs1, Finset.sum_const, map_zero, inner_zero_left] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_univ.trans_ne Fintype.card_ne_zero)) e1) this
  · simp only [map_mul, Module.End.mul_apply]
    exact ht _ (fun u hu => tv_eq_self_of_mem_AL mU hu) k hk
theorem fixed_sum_translates_of_place_ne {v w : Pl K} (h : w ≠ v) {U : Subgroup (GLv (Fin n) w)} {ι : Type} [Fintype ι] (t : ι → GLv (Fin n) v)
    {ψ : RamanujanSelberg.GK K n → ℂ} (f : FxU w U ψ) : FxU w U (∑ i, tv v (t i) ψ) := fun k hk => by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [localRightTranslate_comm_of_ne h, f k hk]
theorem locFix (π : Cusp K (Fin n)) (v : Pl K) {U : Subgroup (GLv (Fin n) v)} (Uo : IsOpen (U : Set (GLv (Fin n) v)))
    (Uk : U ≤ IntegralGLSubgroup v (Fin n)) {ψ : RamanujanSelberg.GK K n → ℂ} (m : ψ ∈ π.fin) (n0 : ψ ≠ 0) (f : FxU v U ψ) :
    ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ U, (π.loc v).π k y = y := by
  obtain ⟨U1, Uo1, -, mU⟩ := fin_lev π v m
  have mU2 : ψ ∈ FixedVectorGeneratedPart π v (U1 ⊓ U) := RamanujanSelberg.FiniteVectorLocalAveraging.AL_antitone inf_le_left mU
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (π.loc v).π U (U1 ⊓ U) (finite_quotient_open_subgroup Uo Uk (Uo1.inter Uo))
  let e : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ) := ∑ i, tv v (t i)
  have k : ∀ φ ∈ FixedVectorGeneratedPart π v (U1 ⊓ U), e φ ∈ FixedVectorGeneratedPart π v U := fun φ hφ => by
    refine (Submodule.span_le (p := (FixedVectorGeneratedPart π v U).comap e)).2 ?_ hφ
    rintro _ ⟨j, y, a, b, rfl⟩
    have e1 : e (j y) = j (∑ i, (π.loc v).π (t i) y) := by
      simp only [e, LinearMap.sum_apply, map_sum, a.2]
    show e (j y) ∈ FixedVectorGeneratedPart π v U
    rw [e1]
    exact Submodule.subset_span ⟨j, _, a, ht y b, rfl⟩
  have e0 : e ψ = (Fintype.card ι : ℂ) • ψ := by
    simp only [e, LinearMap.sum_apply, f _ (tK _), Finset.sum_const, Nat.cast_smul_eq_nsmul, Finset.card_univ]
  have c0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have k0 := k ψ mU2
  rw [e0] at k0
  have k1 : ψ ∈ FixedVectorGeneratedPart π v U := (Submodule.smul_mem_iff _ c0).1 k0
  by_contra! c
  refine n0 ((Submodule.mem_bot ℂ).1 ((Submodule.span_le (p := (⊥ : Submodule ℂ (RamanujanSelberg.GK K n → ℂ)))).2 ?_ k1))
  rintro _ ⟨j, y, a, b, rfl⟩
  by_cases y0 : y = 0
  · simp [y0]
  · obtain ⟨k, hk, hn⟩ := c y y0
    exact absurd (b k hk) hn
theorem exists_global_fixed_vector (π : Cusp K (Fin n)) (U : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
    (hU : ∀ v, IsOpen (U v : Set (GLv (Fin n) v)) ∧ U v ≤ IntegralGLSubgroup v (Fin n))
    (hy : ∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ U v, (π.loc v).π k y = y) :
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ v, FxU v (U v) ψ := by
  classical
  obtain ⟨ψ0, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have F := ev_fix π h0
  let B := (Filter.eventually_cofinite.1 F).toFinset
  have key : ∀ S : Finset (Pl K), ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ (∀ v, v ∉ B → FxU v (U v) ψ) ∧ ∀ v ∈ S, FxU v (U v) ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨ψ0, h0, n0, fun v hv k hk => ?_, by simp⟩
      by_contra c
      refine hv ((Filter.eventually_cofinite.1 F).mem_toFinset.2 fun f => c (f k ((hU v).2 hk)))
    | insert a S ha ih =>
      obtain ⟨ψ, m, n1, f1, f2⟩ := ih
      obtain ⟨y0, y00, fy⟩ := hy a
      obtain ⟨ι, _, t, e0, e1⟩ := exists_translate_average_ne_zero₂ π a (hU a).1 (hU a).2 y0 y00 fy m n1
      refine ⟨_, fin_sum a t m, e0, fun v hv => ?_, fun v hv => ?_⟩
      · by_cases e : v = a
        · exact e ▸ e1
        · exact fixed_sum_translates_of_place_ne e t (f1 v hv)
      · by_cases e : v = a
        · exact e ▸ e1
        · exact fixed_sum_translates_of_place_ne e t (f2 v ((Finset.mem_insert.1 hv).resolve_left e))
  obtain ⟨ψ, m, n1, f1, f2⟩ := key B
  refine ⟨ψ, m, n1, fun v => ?_⟩
  by_cases hv : v ∈ B
  · exact f2 v hv
  · exact f1 v hv
end OpenSubgroupFixedVectors
theorem local_global_fixed_vectors : LocalGlobalFixedVectors := fun K _ _ n π U hU =>
  ⟨fun hy => OpenSubgroupFixedVectors.exists_global_fixed_vector π U hU hy, fun ψ m n0 v f => OpenSubgroupFixedVectors.locFix π v (hU v).1 (hU v).2 m n0 f⟩
end WeilDeligneDictionary
