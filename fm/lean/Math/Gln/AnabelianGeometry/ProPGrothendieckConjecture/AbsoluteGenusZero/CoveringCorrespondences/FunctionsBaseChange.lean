import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Polynomial TensorProduct
variable {K L V : Type} [Field K] [Field L] [Algebra K L] [CharZero L] [AddCommGroup V] [Module K V] {n : ℕ} {θ : L} {A : End K V}
theorem v1_rank [IsAlgClosed L] [FiniteDimensional K V] (n0 : 0 < n) (ir : Irreducible (cyclotomic n K)) (h : aeval A (cyclotomic n K) = 0) (t : IsPrimitiveRoot θ n) :
    finrank K V = finrank L (End.eigenspace (A.baseChange L) θ) * n.totient := by
  have : NeZero (n : L) := ⟨Nat.cast_ne_zero.2 n0.ne'⟩
  have : NeZero (n : K) := ⟨fun e => NeZero.ne (n : L) (by rw [← map_natCast (algebraMap K L), e, map_zero])⟩
  have h' : aeval (A.baseChange L) (cyclotomic n L) = 0 := by
    rw [← map_cyclotomic n (algebraMap K L), aeval_map_algebraMap]
    exact (aeval_algHom_apply (End.baseChangeHom K L V) A _).trans (by rw [h, map_zero])
  have s := separable_cyclotomic n L
  rw [← (End.isSemisimple_of_squarefree_aeval_eq_zero s.squarefree h').isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq, LinearMap.charpoly_baseChange]
  obtain ⟨r, f, nd, e⟩ := WfDvdMonoid.max_power_factor A.charpoly_monic.ne_zero ir
  have f0 : f ≠ 0 := fun o => nd (o ▸ dvd_zero _)
  have nr : ∀ z, ¬ (f.map (algebraMap K L)).IsRoot z := fun z o => nd (by
    have : End.HasEigenvalue (A.baseChange L) z := by
      rw [End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, e, Polynomial.map_mul]
      exact root_mul_left_of_isRoot _ o
    obtain ⟨x, hx⟩ := this.exists_hasEigenvector
    have k := End.aeval_apply_of_hasEigenvector (p := cyclotomic n L) hx
    rw [h', LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hx.2] at k
    rw [(isRoot_cyclotomic_iff.1 k).minpoly_eq_cyclotomic_of_irreducible ir]
    exact minpoly.dvd K z (by rwa [aeval_def, ← eval_map]))
  have dg : f.natDegree = 0 := by
    by_contra o
    obtain ⟨z, k⟩ := IsAlgClosed.exists_root (f.map (algebraMap K L)) (by rw [degree_map]; exact fun a => o (natDegree_eq_of_degree_eq_some a))
    exact nr z k
  have c0 := cyclotomic_ne_zero n L
  have m1 : rootMultiplicity θ (cyclotomic n L) = 1 := (rootMultiplicity_le_one_of_separable s θ).antisymm ((rootMultiplicity_pos c0).2 (t.isRoot_cyclotomic n0))
  have mp : ∀ r : ℕ, rootMultiplicity θ (cyclotomic n L ^ r) = r := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ c0) c0), ih, m1]
  rw [← A.charpoly_natDegree, e, natDegree_mul (pow_ne_zero _ ir.ne_zero) f0, dg, natDegree_pow, natDegree_cyclotomic, Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ c0) (Polynomial.map_ne_zero f0)), mp, rootMultiplicity_eq_zero (nr θ), add_zero, add_zero]
theorem v1_span (n0 : 0 < n) (h : A ^ n = 1) (t : θ ^ n = 1) :
    End.eigenspace (A.baseChange L) θ = Submodule.span L (Set.range fun v => ∑ i ∈ Finset.range n, (θ⁻¹ ^ i) ⊗ₜ[K] (A ^ i) v) := by
  have t0 : θ ≠ 0 := fun o => by simp [o, n0.ne'] at t
  set B : End L _ := θ⁻¹ • A.baseChange L with hB
  have b : B ^ n = 1 := by rw [hB, _root_.smul_pow, ← LinearMap.baseChange_pow, h, inv_pow, t, inv_one, one_smul, LinearMap.baseChange_one]
  have e : ∀ v, ∑ i ∈ Finset.range n, (θ⁻¹ ^ i) ⊗ₜ[K] (A ^ i) v = (∑ i ∈ Finset.range n, B ^ i) (1 ⊗ₜ v) := fun v => by
    simp [hB, _root_.smul_pow, ← LinearMap.baseChange_pow, smul_tmul']
  have m : ∀ x, x ∈ End.eigenspace (A.baseChange L) θ ↔ B x = x := fun x => by
    rw [End.mem_eigenspace_iff, hB, LinearMap.smul_apply, inv_smul_eq_iff₀ t0]
  simp only [e]
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have k : ∀ i : ℕ, (B ^ i) x = x := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, End.mul_apply, (m x).1 hx, ih]
    have : (∑ i ∈ Finset.range n, B ^ i) x = (n : L) • x := by simp [k, Nat.cast_smul_eq_nsmul]
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n0.ne' : (n : L) ≠ 0), ← this]
    clear this k hx
    induction x with
    | zero => simp
    | tmul c v =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    | add x y a b => rw [map_add]; exact add_mem a b
  · rintro _ ⟨v, rfl⟩
    have := mul_geom_sum B n
    rw [b, sub_self, sub_mul, one_mul, sub_eq_zero] at this
    exact (m _).2 (LinearMap.congr_fun this _)
variable {G : Type} (ι : V →ₗ[K] G → K)
variable (L) in
def functionsBaseChange : L ⊗[K] V →ₗ[L] G → L := ((Algebra.linearMap K L).compLeft G ∘ₗ ι).liftBaseChange L
omit [CharZero L] in
theorem functionsBaseChange_tmul (c : L) (v : V) (x : G) : functionsBaseChange L ι (c ⊗ₜ v) x = ι v x • c := by
  simp [functionsBaseChange, Algebra.smul_def, mul_comm]
omit [CharZero L] in
theorem functionsBaseChange_injective [FiniteDimensional K V] (h : Function.Injective ι) : Function.Injective (functionsBaseChange L ι) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let b := finBasis K V
  let c := (Algebra.TensorProduct.basis L b).repr x
  have e : x = ∑ i, c i ⊗ₜ b i := ((Algebra.TensorProduct.basis L b).sum_repr x).symm.trans (by simp [c, smul_tmul'])
  have : ∀ i, c i = 0 := fun i => (forall_dual_apply_eq_zero_iff K _).1 fun f => by
    refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => f (c i)) (h (funext fun z => ?_)) i
    have := congrArg f (congrFun hx z)
    rw [e] at this
    simpa [functionsBaseChange_tmul, mul_comm] using this
  simp [e, this]
omit [CharZero L] in
theorem functionsBaseChange_baseChange_comp {D : G → G} (h : ∀ v, ι (A v) = ι v ∘ D) (x) : functionsBaseChange L ι (A.baseChange L x) = functionsBaseChange L ι x ∘ D := by
  induction x with
  | zero => simp
  | tmul c v => exact funext fun z => by simp [functionsBaseChange_tmul, h]
  | add x y a b => simp only [map_add, a, b, Pi.add_comp]
end ProPGrothendieck.AbsoluteGenusZero.N
