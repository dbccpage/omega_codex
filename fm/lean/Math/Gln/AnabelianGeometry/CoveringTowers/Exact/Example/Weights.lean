import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Homothety
import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology
import Gln.AnabelianGeometry.CoveringTowers.Surface.Automorphisms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open Matrix Tower.Profinite

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem firstCohomologyMap_eq_natCast {N : Subgroup E} [N.Normal] (hN : IsClosed (N : Set E)) {a : E} {c : ℕ}
    (ha : ∀ x ∈ N, (x ^ c)⁻¹ * (a * x * a⁻¹) ∈ derived N 1) : firstCohomologyMap p N a = c := by
  ext f x
  have : T2Space (Multiplicative (PadicAlgCl p)) := inferInstanceAs (T2Space (PadicAlgCl p))
  have : f.1 (MulAut.conjNormal a x) = f.1 (x ^ c) := (firstCohomology.toHom f).toMonoidHom.eq_iff.2 <|
    derived_one_le_ker _ ⊤ ((mem_derived_top_iff hN).2 (ha x x.2))
  exact this.trans (firstCohomology.apply_pow f x c)

theorem continuous_apply_firstCohomologyMap {N : Subgroup E} [N.Normal] [IsTopologicallyFG N]
    (φ : Module.Dual (PadicAlgCl p) (firstCohomology p N)) (f : firstCohomology p N) :
    Continuous fun e => φ (firstCohomologyMap p N e f) := by
  obtain ⟨S, hS, h⟩ := IsTopologicallyFG.exists_finite (H := N)
  have := hS.to_subtype
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (firstCohomology.values_injective (p := p) h))
  have : Continuous fun e (x : S) => (firstCohomologyMap p N e f).1 x :=
    continuous_pi fun x => f.2.1.comp
      (Continuous.subtype_mk (by fun_prop : Continuous fun e : E => e * x.1 * e⁻¹) _)
  exact ((φ ∘ₗ l).continuous_on_pi.comp this).congr fun e =>
    congrArg φ (LinearMap.congr_fun hl (firstCohomologyMap p N e f))

theorem exists_representation_eq_natCast {N : Subgroup E} [N.Normal] [IsTopologicallyFG N] {a : E} {c : ℕ}
    (hc : firstCohomologyMap p N a = c) : ∃ (n : ℕ) (r : E →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ e, homologyTrace p N e = (r e).trace) ∧ r a = c := by
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (PadicAlgCl p) (firstCohomology p N)) :=
    ⟨_, ⟨Module.finBasis (PadicAlgCl p) (firstCohomology p N)⟩⟩
  let r (e : E) := (LinearMap.toMatrix b b (firstCohomologyMap p N e))ᵀ
  have ha : r a = c := by
    rw [transpose_eq_natCast, hc]
    exact map_natCast (LinearMap.toMatrixAlgEquiv b) c
  refine ⟨n, ⟨⟨⟨r, ?_⟩, fun e e' => ?_⟩, continuous_matrix fun i j => ?_⟩,
    fun e => (homologyTrace_eq e).trans (LinearMap.trace_eq_matrix_trace (PadicAlgCl p) b _), ha⟩
  · simp [r, firstCohomologyMap_of_mem N.one_mem]
  · simp [r, firstCohomologyMap_mul, LinearMap.toMatrix_mul]
  · exact (continuous_apply_firstCohomologyMap (b.coord j) (b i)).congr fun e =>
      (LinearMap.toMatrix_apply b b (firstCohomologyMap p N e) j i).symm

theorem hasNonzeroWeights (hg : 2 ≤ g) {i : SurfaceGroup p g ≃ₜ* Φ.kernel}
    (hi : Function.Surjective (ContinuousAut.conjugation i)) : HasNonzeroWeights Φ (homologyTrace p) := by
  intro N _ hN
  let j : SurfaceGroup p g →ₜ* Φ.group := (subtypeMap _).comp (i : SurfaceGroup p g →ₜ* Φ.kernel)
  obtain ⟨c, α, hc, hα⟩ := exists_homothety (one_le_two.trans hg) (hN.isOpen_comap j fun x => (i x).2)
  obtain ⟨e, he⟩ := hi (.of α)
  have := IsTopologicallyFG.of_surjective (i : SurfaceGroup p g →ₜ* Φ.kernel) i.surjective
  have := hN.isTopologicallyFG (isClosed_ker _)
  obtain ⟨n, r, hr, hre⟩ := exists_representation_eq_natCast (p := p) (a := e) (c := c) <|
    firstCohomologyMap_eq_natCast (hN.isClosed (isClosed_ker _)) fun x hx => by
      obtain ⟨y, rfl⟩ : ∃ y, j y = x := (i.surjective ⟨x, hN.le hx⟩).imp fun _ => congrArg Subtype.val
      have h : j (α y) = e * j y * e⁻¹ := ContinuousAut.conjugation_eq_iff.1 he y
      simpa [h] using map_mem_derived j (U' := N) (fun _ h => h) (hα y hx)
  refine ⟨n, r, hr, e, fun k hk => ?_⟩
  rw [show r e ^ k - 1 = ((c : PadicAlgCl p) ^ k - 1) • 1 by simp [hre, Algebra.smul_def], det_smul,
    det_one, mul_one]
  exact pow_ne_zero _ (sub_ne_zero.2 (mod_cast (Nat.one_lt_pow hk.ne' hc).ne'))

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
