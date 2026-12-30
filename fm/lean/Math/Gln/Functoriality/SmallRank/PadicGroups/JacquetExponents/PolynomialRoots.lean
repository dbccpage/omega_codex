import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.SpectralPairing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.AdjointVector
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.MatrixCoefficientDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.JacquetShalikaExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace JacquetExponentRoots
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
section lin
variable {M : Type} [AddCommGroup M] [Module ℂ M] {W : Submodule ℂ M} {T : Module.End ℂ M}

theorem aeval_mem_of_invariant (h : ∀ w ∈ W, T w ∈ W) (p : Polynomial ℂ) : ∀ w ∈ W, Polynomial.aeval T p w ∈ W := by
  have hp : ∀ m : ℕ, ∀ w ∈ W, (T ^ m) w ∈ W := by
    intro m
    induction m with
    | zero => intro w hw; simpa using hw
    | succ k ih => intro w hw; rw [pow_succ', Module.End.mul_apply]; exact h _ (ih w hw)
  induction p using Polynomial.induction_on' with
  | add p q hp' hq' => intro w hw; rw [map_add, LinearMap.add_apply]; exact W.add_mem (hp' w hw) (hq' w hw)
  | monomial m a =>
    intro w hw
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact W.smul_mem _ (hp m w hw)

theorem root_of (h : ∀ w ∈ W, T w ∈ W) {p : Polynomial ℂ} {c : ℂ} {y : M} (p0 : p ≠ 0) (hy : y ∉ W)
    (he : T y - c • y ∈ W) (hq : Polynomial.aeval T p y ∈ W) : c ∈ p.roots := by
  obtain ⟨q, hq'⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have e : p = q * (Polynomial.X - Polynomial.C c) + Polynomial.C (p.eval c) := by
    rw [mul_comm, ← hq']; ring
  have e2 : Polynomial.aeval T p y = Polynomial.aeval T q (T y - c • y) + p.eval c • y := by
    conv_lhs => rw [e]
    simp [map_add, map_mul, Module.End.mul_apply, Module.algebraMap_end_apply]
  have e3 : p.eval c • y ∈ W := by
    have := W.sub_mem hq (aeval_mem_of_invariant h q _ he)
    rwa [e2, add_sub_cancel_left] at this
  by_contra hc
  have : p.eval c ≠ 0 := fun h0 => hc ((Polynomial.mem_roots p0).2 h0)
  exact hy ((W.smul_mem_iff this).1 e3)

def PolynomialKilledModulo (W : Submodule ℂ M) (T : Module.End ℂ M) (good : ℂ → Prop) (hW : ∀ w ∈ W, T w ∈ W) : Submodule ℂ M where
  carrier := {y | ∃ p : Polynomial ℂ, p ≠ 0 ∧ (∀ c ∈ p.roots, good c) ∧ Polynomial.aeval T p y ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p, p0, pr, pa⟩ ⟨q, q0, qr, qb⟩
    refine ⟨p * q, mul_ne_zero p0 q0, fun c hc => ?_, ?_⟩
    · rcases Multiset.mem_add.1 (by rwa [Polynomial.roots_mul (mul_ne_zero p0 q0)] at hc) with h | h
      · exact pr c h
      · exact qr c h
    · rw [map_add]
      refine W.add_mem ?_ ?_
      · rw [mul_comm, map_mul, Module.End.mul_apply]; exact aeval_mem_of_invariant hW q _ pa
      · rw [map_mul, Module.End.mul_apply]; exact aeval_mem_of_invariant hW p _ qb
  smul_mem' := by
    rintro t a ⟨p, p0, pr, pa⟩
    exact ⟨p, p0, pr, by rw [map_smul]; exact W.smul_mem _ pa⟩
end lin

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {y : ρ.Y}

theorem blockScalarDiagonal_mul_unipotentOfBlock_local {i : ℕ} (ϖ : (v.adicCompletion K)ˣ) (u : Blk n i → v.adicCompletion K) :
    (blockScalarDiagonal i ϖ * uni u : GLv (Fin n) v) = uni (fun p => ϖ.val * u p) * blockScalarDiagonal i ϖ := by
  apply Units.ext
  show diagonal _ * (1 + blk u) = (1 + blk _) * diagonal _
  rw [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : a.val < i ∧ i ≤ b.val
  · have h2 : ¬ b.val < i := by omega
    simp [blk, h, h2]
  · simp [blk, h]

theorem jacquetModuleKernel_stable_blockScalarDiagonal {i : ℕ} (ϖ : (v.adicCompletion K)ˣ) (w : ρ.Y) (hw : w ∈ JacquetModuleKernel ρ i) :
    ρ.π (blockScalarDiagonal i ϖ) w ∈ JacquetModuleKernel ρ i := by
  have : JacquetModuleKernel ρ i ≤ (JacquetModuleKernel ρ i).comap (ρ.π (blockScalarDiagonal i ϖ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, z, rfl⟩
    refine Submodule.subset_span ⟨fun p => ϖ.val * u p, ρ.π (blockScalarDiagonal i ϖ) z, ?_⟩
    rw [map_sub, ← Module.End.mul_apply, ← map_mul, blockScalarDiagonal_mul_unipotentOfBlock_local, map_mul, Module.End.mul_apply]
  exact this hw

theorem avg (ha : Ann φ v ρ y) {i : ℕ} {ϖ : (v.adicCompletion K)ˣ} (p : Polynomial ℂ)
    (s : Finset (Blk n i → v.adicCompletion K)) (ne : s.Nonempty) (h : GLv (Fin n) v)
    (hs : ∀ g, ∑ x ∈ s, p.sum (fun m a => a * φ (g * finitePlaceEmbedding v (uni x * blockScalarDiagonal i ϖ ^ m * h))) = 0) :
    Polynomial.aeval (ρ.π (blockScalarDiagonal i ϖ)) p (ρ.π h y) ∈ JacquetModuleKernel ρ i := by
  set T := ρ.π (blockScalarDiagonal i ϖ) with hT
  set z := ρ.π h y with hz
  set P := Polynomial.aeval T p z with hP
  have e0 := ha (↥(s ×ˢ p.support)) (fun j => p.coeff j.1.2) (fun j => uni j.1.1 * blockScalarDiagonal i ϖ ^ j.1.2 * h) (fun x => by
    rw [Finset.sum_coe_sort (s ×ˢ p.support) (fun j => p.coeff j.2 * φ (x * finitePlaceEmbedding v (uni j.1 * blockScalarDiagonal i ϖ ^ j.2 * h))),
      Finset.sum_product]
    simpa [Polynomial.sum_def] using hs x)
  rw [Finset.sum_coe_sort (s ×ˢ p.support) (fun j => p.coeff j.2 • ρ.π (uni j.1 * blockScalarDiagonal i ϖ ^ j.2 * h) y),
    Finset.sum_product] at e0
  have hPs : P = ∑ m ∈ p.support, p.coeff m • (T ^ m) z := by
    rw [hP, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Module.End.mul_apply, Module.algebraMap_end_apply]
  have e1 : ∀ x : Blk n i → v.adicCompletion K,
      ∑ m ∈ p.support, p.coeff m • ρ.π (uni x * blockScalarDiagonal i ϖ ^ m * h) y = ρ.π (uni x) P := by
    intro x
    rw [hPs, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_mul, map_mul, map_pow, Module.End.mul_apply, Module.End.mul_apply]
  have e2 : ∑ x ∈ s, ρ.π (uni x) P = 0 := by
    rw [← e0]; exact Finset.sum_congr rfl fun x _ => (e1 x).symm
  have e3 : (s.card : ℂ) • P = ∑ x ∈ s, (P - ρ.π (uni x) P) := by
    rw [Finset.sum_sub_distrib, e2]; simp [Nat.cast_smul_eq_nsmul]
  have c0 : (s.card : ℂ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  refine ((JacquetModuleKernel ρ i).smul_mem_iff c0).1 ?_
  rw [e3]
  refine (JacquetModuleKernel ρ i).sum_mem fun x _ => ?_
  rw [← neg_sub]
  exact (JacquetModuleKernel ρ i).neg_mem (Submodule.subset_span ⟨x, P, rfl⟩)
end JacquetExponentRoots

theorem JacquetExponentRoots.jacquetExponent_isRoot : LocalUnitarySupportTransfer := fun hu K _ _ n φ π v hl hs => by
  obtain ⟨y, y0, hy⟩ := hl.1 v hs.1
  obtain ⟨ϖ, hϖ, hb⟩ := hs.2
  obtain ⟨hg, -, -, -⟩ := hu K n π v
  refine ⟨ϖ, hϖ, fun i hi hi' z c hz hc => ?_⟩
  let ρ := π.loc v
  let T := ρ.π (blockScalarDiagonal i ϖ)
  have hW : ∀ w ∈ JacquetModuleKernel ρ i, T w ∈ JacquetModuleKernel ρ i := JacquetExponentRoots.jacquetModuleKernel_stable_blockScalarDiagonal ϖ
  let S : Submodule ℂ ρ.Y := Submodule.span ℂ (Set.range fun h : AutomorphicComparison.GLv (Fin n) v => ρ.π h y)
  have inv : ∀ h, ∀ ξ ∈ S, ρ.π h ξ ∈ S := fun h ξ hξ => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hξ
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨h * g, by simp [map_mul, Module.End.mul_apply]⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
    · intro t a _ ha; rw [map_smul]; exact S.smul_mem _ ha
  have top : S = ⊤ := (hg.2.2 S inv).resolve_left fun e => y0 (by
    have : y ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this; simpa using this)
  have le : S ≤ JacquetExponentRoots.PolynomialKilledModulo (JacquetModuleKernel ρ i) T (fun c => ‖c‖ * √(q v) ^ (i * (n - i)) = 1) hW := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    obtain ⟨p, s, p0, ne, pr, h0⟩ := hb i hi hi' h
    exact ⟨p, p0, pr, JacquetExponentRoots.avg hy p s ne h h0⟩
  obtain ⟨p, p0, pr, pz⟩ := le (top ▸ Submodule.mem_top : z ∈ S)
  exact pr c (JacquetExponentRoots.root_of hW p0 hz hc pz)
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
theorem locU : LocalUnitarySupportTransfer := JacquetExponentRoots.jacquetExponent_isRoot

theorem asDn' : AsDn' := by
  intro dn hL sU lD jE lU K _ _ f
  obtain ⟨π, hU, hl⟩ := dn K f
  have hd := fun v => lD hL sU K f.n f.φ π v hl
  have hI := hl.2
  refine ⟨⟨⟨f.n, π⟩, f.pos, hU⟩, rfl, fun v h => lU sU K f.n f.φ π v hl h, fun hT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT
  unfold Form.Bounds
  refine ⟨fun v a h z hz => ?_, fun v i c hi hi' h => ?_, fun τ l h z hz => ?_⟩
  · obtain ⟨hs, ha⟩ := (hd v).1 a h
    exact (h1 v hs).2 z (by show z ∈ satR π v; rw [ha]; exact hz)
  · exact jE K f.n v _ (sU K f.n π v).1.1 (h2 v) i c hi hi' ((hd v).2.2 i c h)
  · exact h3 τ z (by show z ∈ π.inf τ; rw [hI τ l h]; exact hz)
end RamanujanSelberg
end
end
section
open NumberField
namespace RamanujanSelberg
theorem fin_inf (K : Type) [Field K] [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) : ∀ ψ ∈ π.fin, ∀ τ, HasInfCharProductModel τ ψ (π.inf τ) :=
  kFiniteVectorInfChar capAlg capCalc capelliOnPrincipalSeries_holds stdS smT K n π
theorem down : Down := asD exists_adelicModelComparison isoB isoC infE cuspFormPairsWithCuspidal_holds spec2 finV jAll fin_inf capCalc weak smFam smT pairedInfCharTransfer_holds
theorem up : Up := asU exists_adelicModelComparison isoB sanDom isoD infE bdd hkL satakeLocalComponentProperties_holds upV upH fin_inf
theorem dnF_of (c : QuotientMeasurePeterssonProduct) (l : L2I) : DnF :=
  asF down hkL satakeLocalComponentProperties_holds linkedFormLocalComparison_holds jacquetContractingOperatorEigenvalueBound_holds locU exists_adelicModelComparison isoB sanDom isoD bdd spec2 upH c temperedAtOfKFiniteVector_holds l2F l2G l halfIntegralExponentsVanish_holds
end RamanujanSelberg
end
