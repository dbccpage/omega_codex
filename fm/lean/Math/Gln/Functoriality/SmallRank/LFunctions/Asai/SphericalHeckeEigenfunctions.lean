import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.KFinitePetersson
open NumberField Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A
namespace SphericalHeckeEigenfunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open RamanujanSelberg.FiniteVectorLocalAveraging
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def SphericalFiniteVectors {π : Cusp K (Fin n)} (v : Pl K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) : Submodule ℂ D.E.E :=
  Submodule.span ℂ {x | ∃ φ : π.1, φ.1 ∈ π.fin ∧ IsFixedByIntegralGL v φ.1 ∧ D.i φ = x}
theorem integralGL_fixes_closure_sphericalFiniteVectors {π : Cusp K (Fin n)} (v : Pl K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) {x}
    (hx : x ∈ (SphericalFiniteVectors v D).topologicalClosure) : D.E.ρ (finitePlaceEmbeddingGL v k) x = x := by
  have c : IsClosed {x | D.E.ρ (finitePlaceEmbeddingGL v k) x = x} := isClosed_eq (D.E.ρ _).continuous continuous_id
  have s : (SphericalFiniteVectors v D : Set D.E.E) ⊆ {x | D.E.ρ (finitePlaceEmbeddingGL v k) x = x} := fun x hx => by
    refine Submodule.span_induction (p := fun x _ => D.E.ρ (finitePlaceEmbeddingGL v k) x = x) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) hx
    rintro _ ⟨φ, a, b, rfl⟩
    rw [← D.i_K (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk) φ]
    exact congrArg D.i (Subtype.ext (b k hk))
  exact closure_minimal s c hx
theorem mem_cl {π : Cusp K (Fin n)} (v : Pl K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) {ψ} (m : ψ ∈ π.1) (f : IsFixedByIntegralGL v ψ) :
    D.i ⟨ψ, m⟩ ∈ (SphericalFiniteVectors v D).topologicalClosure := by
  set S := (SphericalFiniteVectors v D).topologicalClosure with hS
  have : CompleteSpace S := (SphericalFiniteVectors v D).isClosed_topologicalClosure.completeSpace_coe
  have x0K : ∀ k ∈ IntegralGLSubgroup v (Fin n), D.E.ρ (finitePlaceEmbeddingGL v k) (D.i ⟨ψ, m⟩) = D.i ⟨ψ, m⟩ := fun k hk => by
    rw [← D.i_K (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk) ⟨ψ, m⟩]
    exact congrArg D.i (Subtype.ext (f k hk))
  set w := D.i ⟨ψ, m⟩ - S.starProjection (D.i ⟨ψ, m⟩) with hw
  have wo : w ∈ Sᗮ := S.sub_starProjection_mem_orthogonal _
  have wS : ∀ y ∈ S, ⟪w, y⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 wo
  have wK : ∀ k ∈ IntegralGLSubgroup v (Fin n), D.E.ρ (finitePlaceEmbeddingGL v k) w = w := fun k hk => by
    rw [hw, map_sub, x0K k hk, integralGL_fixes_closure_sphericalFiniteVectors v D hk (S.starProjection_apply_mem _)]
  have w0 : w = 0 := (WhittakerFunctionals.dense_kFinite_vectors D.E (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄).eq_zero_of_inner_left (𝕜 := ℂ) fun y hy => by
    obtain ⟨φ, rfl⟩ := D.range LocalHarmonicAnalysis.NumberFieldFlath.tp hy
    have hφ : φ.1 ∈ π.fin := (D.fin_iff φ).2 hy
    obtain ⟨U, Uo, Uk, mU⟩ := fin_lev π v hφ
    obtain ⟨ι, _, _, t, tK, ht⟩ := coset (tv (n := n) v) (IntegralGLSubgroup v (Fin n)) U (fin_quot Uo)
    have sφ := fin_sum v t hφ
    have fx : IsFixedByIntegralGL v (∑ i, tv v (t i) φ.1) := fun k hk => ht _ (fun u hu => tv_eq_self_of_mem_AL mU hu) k hk
    have e : D.i ⟨_, sφ.1⟩ = ∑ i, D.E.ρ (finitePlaceEmbeddingGL v (t i)) (D.i φ) := by
      have : (⟨_, sφ.1⟩ : π.1) = ∑ i, (⟨rt (finitePlaceEmbeddingGL v (t i)) φ.1, π.rinv _ _ φ.2⟩ : π.1) :=
        Subtype.ext (by simp [localRightTranslate_apply])
      rw [this, map_sum]
      exact Finset.sum_congr rfl fun i _ => D.i_K (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral (tK i)) φ
    have z : ⟪w, D.i ⟨_, sφ.1⟩⟫_ℂ = 0 :=
      wS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, sφ, fx, rfl⟩))
    have each : ∀ i, ⟪w, D.E.ρ (finitePlaceEmbeddingGL v (t i)) (D.i φ)⟫_ℂ = ⟪w, D.i φ⟫_ℂ := fun i => by
      conv_lhs => rw [← wK _ (tK i)]
      exact LinearIsometryEquiv.inner_map_map _ _ _
    rw [e, inner_sum] at z
    simp only [each, Finset.sum_const, Finset.card_univ] at z
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have := sub_eq_zero.1 w0
  rw [this]
  exact S.starProjection_apply_mem _
theorem eig {π : Cusp K (Fin n)} (v : Pl K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) {Q : Type} (O : Finset Q) (p : Q → GLv (Fin n) v) (c : ℂ)
    (hO : ∀ φ ∈ π.fin, IsFixedByIntegralGL v φ → ∑ h ∈ O, tv v (p h) φ = c • φ) {ψ} (m : ψ ∈ π.1) (f : IsFixedByIntegralGL v ψ) :
    ∑ h ∈ O, tv v (p h) ψ = c • ψ := by
  let TE : D.E.E →L[ℂ] D.E.E := ∑ h ∈ O, Complex.exp (D.s * tG (finitePlaceEmbeddingGL v (p h))) •
    ((D.E.ρ (finitePlaceEmbeddingGL v (p h))).toContinuousLinearEquiv : D.E.E →L[ℂ] D.E.E)
  have sm : ∀ φ ∈ π.1, ∑ h ∈ O, tv v (p h) φ ∈ π.1 := fun φ hφ => Submodule.sum_mem _ fun h _ => π.rinv _ _ hφ
  have hT : ∀ φ (hφ : φ ∈ π.1), D.i ⟨_, sm φ hφ⟩ = TE (D.i ⟨φ, hφ⟩) := fun φ hφ => by
    have : (⟨_, sm φ hφ⟩ : π.1) = ∑ h ∈ O, (⟨rt (finitePlaceEmbeddingGL v (p h)) φ, π.rinv _ _ hφ⟩ : π.1) :=
      Subtype.ext (by simp [localRightTranslate_apply])
    rw [this, map_sum]
    simp only [TE, _root_.sum_apply, _root_.smul_apply]
    exact Finset.sum_congr rfl fun h _ => D.eqv (finitePlaceEmbeddingGL v (p h)) ⟨φ, hφ⟩
  have c1 : IsClosed {x | TE x = c • x} := isClosed_eq TE.continuous (continuous_const_smul c)
  have s1 : (SphericalFiniteVectors v D : Set D.E.E) ⊆ {x | TE x = c • x} := fun x hx => by
    refine Submodule.span_induction (p := fun x _ => TE x = c • x) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun d a _ ha => by simp [ha, smul_comm c d]) hx
    rintro _ ⟨φ, a, b, rfl⟩
    rw [← hT φ.1 φ.2, ← map_smul]
    exact congrArg D.i (Subtype.ext (hO _ a b))
  have e := closure_minimal s1 c1 (mem_cl v D m f)
  have e2 : D.i ⟨_, sm ψ m⟩ = D.i (c • ⟨ψ, m⟩) := by
    rw [hT ψ m, map_smul]; exact e
  exact congrArg Subtype.val (D.inj e2)
end SphericalHeckeEigenfunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SphericalHeckeEigenfunctions RamanujanSelberg.FiniteVectorLocalAveraging
theorem hkE : HkE := fun K _ _ n π v α hn hu hα ψ m _ f ϖ hϖ i hi g => by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨e1, -, -, h⟩ := RamanujanSelberg.hkL K n v
  have hU : RamanujanSelberg.Unif v ϖ := (GT.Loc.unif_iff' ϖ).1 ((GT.Loc.unif_iff ϖ).2 hϖ)
  obtain ⟨ho, hy⟩ := h ϖ hU i hi
  have ed : (RamanujanSelberg.blockScalarDiagonal i ϖ : AutomorphicComparison.GLv (Fin n) v) = SymplecticTransfer.dg fun a : Fin n => if a.val < i then ϖ else 1 := by
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.diagonal _
    congr 1
    funext a
    by_cases c : a.val < i <;> simp [c]
  rw [ed] at ho hy
  rw! [e1] at ho hy
  rw [finsum_mem_eq_finite_toFinset_sum _ ho]
  have := SphericalHeckeEigenfunctions.eig v D ho.toFinset (fun h : GL (Fin n) (AdelicSymplecticBasics.Fv K v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n) => h.out) _
    (fun φ mφ fφ => heckeFix π v ho.toFinset _ _ (fun y hy' => by
      rw [← finsum_mem_eq_finite_toFinset_sum (fun h : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n) => (π.loc v).π h.out y) ho]
      exact hy _ α y hα fun k hk' => hy' k (e1 ▸ hk')) mφ fφ) m f
  have := congrFun this g
  simpa [LinearMap.sum_apply, localRightTranslate_apply, SymplecticTransfer.rt, mul_assoc, RamanujanSelberg.q, SymplecticTransfer.qv] using this
end CyclicBaseChange.A
