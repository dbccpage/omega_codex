import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.TraceBoundStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap2_trZ : traceThroughLattice p := by
  intro P M _ _ _ _ _ _ Z S G G' hS hG hint hker hsat
  letI : Module ℤ_[p] M := Module.compHom M (algebraMap ℤ_[p] ℚ_[p])
  have hsm : ∀ (a : ℤ_[p]) (m : M), a • m = (a : ℚ_[p]) • m := fun a m => by
    show algebraMap ℤ_[p] ℚ_[p] a • m = _
    rw [PadicInt.algebraMap_apply]
  haveI : IsScalarTower ℤ_[p] ℚ_[p] M := ⟨fun a q m => by
    rw [hsm a (q • m), Algebra.smul_def, PadicInt.algebraMap_apply, mul_smul]⟩
  haveI : Module.IsTorsionFree ℤ_[p] M := Module.IsTorsionFree.of_smul_eq_zero fun a m h => by
    rw [hsm] at h
    rcases smul_eq_zero.mp h with h | h
    · left; exact Subtype.ext (by rw [h, PadicInt.coe_zero])
    · right; exact h
  let S' : Z →ₗ[ℤ_[p]] M :=
    { toFun := S, map_add' := S.map_add, map_smul' := fun a z => by rw [hS, RingHom.id_apply, hsm] }
  haveI : Module.Finite ℤ_[p] Z := inferInstance
  haveI : Module.Free ℤ_[p] Z := inferInstance
  haveI : Module.Finite ℤ_[p] (LinearMap.range S') := inferInstance
  haveI : Module.Free ℤ_[p] (LinearMap.range S') := inferInstance
  let G₀ : P →ₗ[ℤ_[p]] Z := G.codRestrict Z hG
  let H : Z →ₗ[ℤ_[p]] Z := G₀ ∘ₗ Z.subtype
  have htr1 : LinearMap.trace ℤ_[p] P G = LinearMap.trace ℤ_[p] Z H := by
    have e : G = Z.subtype ∘ₗ G₀ := by ext v; rfl
    rw [e, LinearMap.trace_comp_comm']
  have hkle : LinearMap.ker S' ≤ LinearMap.ker H := fun z hz => by
    rw [LinearMap.mem_ker] at hz ⊢
    exact Subtype.ext (hker z hz)
  let Hh : LinearMap.range S' →ₗ[ℤ_[p]] Z :=
    (LinearMap.ker S').liftQ H hkle ∘ₗ S'.quotKerEquivRange.symm.toLinearMap
  let S₀ : Z →ₗ[ℤ_[p]] LinearMap.range S' := S'.rangeRestrict
  have hfac : H = Hh ∘ₗ S₀ := by
    refine LinearMap.ext fun z => ?_
    show H z = (LinearMap.ker S').liftQ H hkle
      (S'.quotKerEquivRange.symm ⟨S' z, LinearMap.mem_range_self S' z⟩)
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have htr2 : LinearMap.trace ℤ_[p] Z H =
      LinearMap.trace ℤ_[p] (LinearMap.range S') (S₀ ∘ₗ Hh) := by
    rw [hfac, LinearMap.trace_comp_comm']
  have hHL : ∀ l : LinearMap.range S',
      (((S₀ ∘ₗ Hh) l : LinearMap.range S') : M) = G' (l : M) := by
    intro l
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp l.2
    have el : l = S₀ z := Subtype.ext hz.symm
    have e2 : (S₀ ∘ₗ Hh) (S₀ z) = S₀ (H z) := by rw [hfac]; rfl
    rw [el, e2]
    exact hint z
  let b := Module.Free.chooseBasis ℤ_[p] (LinearMap.range S')
  classical
  have hli : LinearIndependent ℚ_[p] (fun i => ((b i : LinearMap.range S') : M)) := by
    rw [← LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]]
    exact b.linearIndependent.map' (LinearMap.range S').subtype (Submodule.ker_subtype _)
  have hspan : ⊤ ≤ Submodule.span ℚ_[p]
      (Set.range (fun i => ((b i : LinearMap.range S') : M))) := by
    intro μ _
    obtain ⟨k, z, hkz⟩ := hsat μ
    have h2 : S z = ∑ i, ((b.repr (S₀ z) i : ℤ_[p]) : ℚ_[p]) •
        ((b i : LinearMap.range S') : M) := by
      have e := congrArg (Subtype.val : LinearMap.range S' → M) (b.sum_repr (S₀ z)).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul, hsm] at e
      exact e
    have hz : S z ∈ Submodule.span ℚ_[p]
        (Set.range (fun i => ((b i : LinearMap.range S') : M))) := by
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hp : ((p : ℚ_[p]) ^ k) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have e3 : μ = ((p : ℚ_[p]) ^ k)⁻¹ • S z := by
      rw [← hkz, smul_smul, inv_mul_cancel₀ hp, one_smul]
    rw [e3]
    exact Submodule.smul_mem _ _ hz
  let B : Module.Basis _ ℚ_[p] M := Module.Basis.mk hli hspan
  have hBi : ∀ j, B j = ((b j : LinearMap.range S') : M) := fun j => Module.Basis.mk_apply hli hspan j
  refine ⟨Module.Finite.of_basis B, ?_⟩
  have hc : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ_[p] (LinearMap.range S')))
      (f : Module.Free.ChooseBasisIndex ℤ_[p] (LinearMap.range S') → ℤ_[p]),
      ((∑ i ∈ s, f i : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ s, (f i : ℚ_[p]) :=
    fun s f => map_sum PadicInt.Coe.ringHom f s
  rw [htr1, htr2, LinearMap.trace_eq_matrix_trace ℤ_[p] b,
    LinearMap.trace_eq_matrix_trace ℚ_[p] B, Matrix.trace, Matrix.trace, hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hG'i : G' (B i) = ∑ j, ((b.repr ((S₀ ∘ₗ Hh) (b i)) j : ℤ_[p]) : ℚ_[p]) • B j := by
    simp only [hBi]
    rw [← hHL (b i)]
    conv_lhs => rw [← b.sum_repr ((S₀ ∘ₗ Hh) (b i))]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hsm]
  rw [hG'i, B.repr_sum_self]

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
