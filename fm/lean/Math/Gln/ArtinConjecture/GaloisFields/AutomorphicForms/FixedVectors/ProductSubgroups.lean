import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
set_option autoImplicit false
open NumberField Matrix Set Filter
open scoped InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.LocalToGlobalFixedVectors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open RamanujanSelberg hiding Pl
open RamanujanSelberg.FiniteVectorLocalAveraging
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def IsFixedAtPlace (v : Pl K) (V : Subgroup (GLv (Fin n) v)) (ψ : GK K n → ℂ) : Prop := ∀ k ∈ V, tv v k ψ = ψ

theorem fd_sum {v w : Pl K} (h : w ≠ v) {ι : Type} [Fintype ι] (t : ι → GLv (Fin n) v) {V : Subgroup (GLv (Fin n) w)}
    {ψ : GK K n → ℂ} (f : IsFixedAtPlace w V ψ) : IsFixedAtPlace w V (∑ i, tv v (t i) ψ) := fun k hk => by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [localRightTranslate_comm_of_ne h, f k hk]

theorem quot {v : Pl K} {V U : Subgroup (GLv (Fin n) v)} (hV : IsCompact (V : Set (GLv (Fin n) v)))
    (hU : IsOpen (U : Set (GLv (Fin n) v))) : Finite (V ⧸ U.subgroupOf V) := by
  have := isCompact_iff_compactSpace.1 hV
  exact Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)

theorem step (π : Cusp K (Fin n)) (v : Pl K) (V : Subgroup (GLv (Fin n) v))
    (hV : IsCompact (V : Set (GLv (Fin n) v))) {y0 : (π.loc v).Y} (y00 : y0 ≠ 0)
    (fy : ∀ k ∈ V, (π.loc v).π k y0 = y0) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) (h0 : ψ ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → GLv (Fin n) v), (∑ i, tv v (t i) ψ) ≠ 0 ∧ IsFixedAtPlace v V (∑ i, tv v (t i) ψ) := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective π.1.subtype (Submodule.ker_subtype _)
  let I : (GK K n → ℂ) →ₗ[ℂ] D.E.E := D.i ∘ₗ r
  have hI : ∀ φ (m : φ ∈ π.1), I φ = D.i ⟨φ, m⟩ := fun φ m => congrArg D.i (LinearMap.congr_fun hr ⟨φ, m⟩)
  have hI0 : ∀ φ ∈ π.1, φ ≠ 0 → I φ ≠ 0 := fun φ m n0 e => by
    rw [hI φ m] at e
    exact n0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  have hIg : ∀ g, ∀ φ ∈ π.1, I (rt g φ) = Complex.exp (D.s * AutomorphicRepresentationsGL.tG g) • D.E.ρ g (I φ) := fun g φ m => by
    rw [hI _ (π.rinv g _ m), hI _ m]
    exact D.eqv g ⟨φ, m⟩
  let l : (GK K n → ℂ) →ₗ[ℂ] ℂ := (innerₛₗ ℂ (I ψ)) ∘ₗ I
  have hl : ∀ φ, l φ = ⟪I ψ, I φ⟫_ℂ := fun φ => rfl
  have l0 : l ψ ≠ 0 := by
    rw [hl]; exact inner_self_ne_zero.2 (hI0 ψ h.1 h0)
  obtain ⟨U0, -, -, m0⟩ := fin_lev π v h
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
  have fx : IsFixedAtPlace v V (j y0) := fun k hk => by rw [← hj.2, fy k hk]
  rw [hj.2] at hg
  have m1 := tv_mem_fin v g⁻¹ h
  have e1 : ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ ≠ 0 := by
    have a1 := hIg (finitePlaceEmbeddingGL v g⁻¹) ψ h.1
    have a2 := hIg (finitePlaceEmbeddingGL v g) _ hx.1
    rw [hl, localRightTranslate_apply, a2, inner_smul_right] at hg
    rw [localRightTranslate_apply, a1, inner_smul_left, map_inv, adj]
    refine mul_ne_zero ?_ (right_ne_zero_of_mul hg)
    simp [Complex.exp_ne_zero]
  have b0 : I (j y0) ≠ 0 := fun e => e1 (by rw [e, inner_zero_right])
  have inv : ∀ k ∈ V, ∀ φ ∈ π.1, ⟪I (tv v k φ), I (j y0)⟫_ℂ = ⟪I φ, I (j y0)⟫_ℂ := fun k hk φ m => by
    have a1 := hIg (finitePlaceEmbeddingGL v k) φ m
    have a2 := hIg (finitePlaceEmbeddingGL v k) _ hx.1
    rw [← localRightTranslate_apply, fx k hk] at a2
    have nc : ‖Complex.exp (D.s * AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v k))‖ = 1 := by
      have := congrArg (fun z => ‖z‖) a2
      rw [norm_smul, LinearIsometryEquiv.norm_map] at this
      exact (mul_left_eq_self₀.1 this.symm).resolve_right (norm_ne_zero_iff.2 b0)
    conv_lhs => rw [localRightTranslate_apply, a1, a2]
    rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc, Complex.conj_mul', nc]
    simp
  obtain ⟨U, Uo, -, mU⟩ := fin_lev π v m1
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (tv (n := n) v) V U (quot hV Uo)
  refine ⟨ι, inferInstance, fun i => t i * g⁻¹, fun e => ?_, fun k hk => ?_⟩
  · simp only [map_mul, Module.End.mul_apply] at e
    have := congrArg (fun f => ⟪I f, I (j y0)⟫_ℂ) e
    simp only [map_sum, sum_inner, inv _ (tK _) _ m1.1, Finset.sum_const, map_zero, inner_zero_left] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_univ.trans_ne Fintype.card_ne_zero)) e1) this
  · simp only [map_mul, Module.End.mul_apply]
    exact ht _ (fun u hu => tv_eq_self_of_mem_AL mU hu) k hk

theorem exists_fixed (π : Cusp K (Fin n)) (V : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
    (hV : ∀ v, IsCompact (V v : Set (GLv (Fin n) v))) (hK : ∀ᶠ v in cofinite, V v = IntegralGLSubgroup v (Fin n) ∧ (π.loc v).Sph)
    (hy : ∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ V v, (π.loc v).π k y = y) :
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ v, IsFixedAtPlace v (V v) ψ := by
  classical
  let B := (Filter.eventually_cofinite.1 hK).toFinset
  have hB : ∀ v, v ∉ B → V v = IntegralGLSubgroup v (Fin n) ∧ (π.loc v).Sph := fun v hv => by
    by_contra c
    exact hv ((Filter.eventually_cofinite.1 hK).mem_toFinset.2 c)
  obtain ⟨ψ0, m0, n0, f0⟩ := upV K n π
  have key : ∀ S : Finset (Pl K), ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ v, v ∉ B ∨ v ∈ S → IsFixedAtPlace v (V v) ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨ψ0, m0, n0, fun v hv k hk => ?_⟩
      obtain ⟨e, s⟩ := hB v (hv.resolve_right (by simp))
      exact f0 v s k (e ▸ hk)
    | insert a S ha ih =>
      obtain ⟨ψ, m, n1, f⟩ := ih
      obtain ⟨y, y0, fy⟩ := hy a
      obtain ⟨ι, _, t, e0, e1⟩ := step π a (V a) (hV a) y0 fy m n1
      refine ⟨_, fin_sum a t m, e0, fun v hv => ?_⟩
      by_cases e : v = a
      · exact e ▸ e1
      · exact fd_sum e t (f v (hv.imp id fun h => (Finset.mem_insert.1 h).resolve_left e))
  obtain ⟨ψ, m, n1, f⟩ := key B
  exact ⟨ψ, m, n1, fun v => f v (em' _)⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem fixed_prod (π : Cusp K (Fin n)) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) (V : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
    (hK : ∀ᶠ v in cofinite, V v = IntegralGLSubgroup v (Fin n)) (hf : ∀ v, IsFixedAtPlace v (V v) ψ) (a : GK K n) (a1 : a.1 = 1)
    (a2 : ∀ v, LocalHarmonicAnalysis.NumberFieldFlath.cA v a ∈ V v) (g : GK K n) : ψ (g * a) = ψ g := by
  classical
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
  obtain ⟨T, hT⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact.diff Jo).elim_finite_subfamily_closed (fun v : Pl K => AutomorphicRepresentationsGL.Loc.cp v ⁻¹' {1})
    (fun v => isClosed_singleton.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v)) (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g ⟨a, b⟩ => a.2 (by
      rw [show g = 1 from AutomorphicRepresentationsGL.Loc.gl_ext fun v => (mem_iInter.1 b v).trans (map_one _).symm]; exact J.one_mem))
  let B := T ∪ (Filter.eventually_cofinite.1 hK).toFinset
  have key : ∀ S : Finset (Pl K), ∀ a : GK K n, a.1 = 1 → (∀ v, LocalHarmonicAnalysis.NumberFieldFlath.cA v a ∈ V v) →
      (∀ v ∈ B, v ∉ S → LocalHarmonicAnalysis.NumberFieldFlath.cA v a = 1) → ∀ g, ψ (g * a) = ψ g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro a a1 a2 a3 g
      have mK : a ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.2 ⟨by rw [a1]; exact one_mem _, fun v => by
        by_cases hv : v ∈ B
        · rw [a3 v hv (by simp)]; exact one_mem _
        · have : V v = IntegralGLSubgroup v (Fin n) := by
            by_contra c
            exact hv (Finset.mem_union_right _ ((Filter.eventually_cofinite.1 hK).mem_toFinset.2 c))
          exact this ▸ a2 v⟩
      have mJ : a.2 ∈ J := by
        by_contra c
        exact Set.eq_empty_iff_forall_notMem.1 (Set.disjoint_iff_inter_eq_empty.1 hT) a.2 ⟨⟨(LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 mK).2, c⟩, mem_iInter₂.2 fun w hw =>
          a3 w (Finset.mem_union_left _ hw) (by simp)⟩
      rw [show a = ((1, a.2) : GK K n) from Prod.ext a1 rfl]
      exact hJ _ mJ g
    | insert v S hv ih =>
      intro a a1 a2 a3 g
      let b : GK K n := (finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v a))⁻¹ * a
      have b2 : ∀ w, LocalHarmonicAnalysis.NumberFieldFlath.cA w b = if w = v then 1 else LocalHarmonicAnalysis.NumberFieldFlath.cA w a := fun w => by
        split_ifs with e
        · rw [e]; simp [b, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self]
        · simp [b, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne e]
      have := ih b (by simp [b, a1, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (fun w => by
        rw [b2]; split_ifs with e
        · exact one_mem _
        · exact a2 w) (fun w hw hw' => by
        rw [b2]; split_ifs with e
        · rfl
        · exact a3 w hw (by simp [e, hw'])) (g * finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v a))
      rw [show g * finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v a) * b = g * a by simp [b, mul_assoc]] at this
      exact this.trans (congrFun (hf v _ (a2 v)) g)
  exact key B a a1 a2 (fun v hv hv' => absurd hv hv') g

end ArtinGaloisProofs.LocalToGlobalFixedVectors
