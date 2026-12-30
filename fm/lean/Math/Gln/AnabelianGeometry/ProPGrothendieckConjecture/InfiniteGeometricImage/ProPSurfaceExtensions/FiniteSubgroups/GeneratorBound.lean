import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.InvariantForms

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E : Type} [Group E] (α : E →* Multiplicative ℤ_[p]) (U : Subgroup E) (σ : E)
def kernelFormsModPKilling : Submodule (ZMod p) (α.ker → ZMod p) where
  carrier := {f | (∀ x y, f (x * y) = f x + f y) ∧ ∀ u : α.ker, u.1 ∈ U → f u = 0}
  add_mem' := fun {f g} hf hg => ⟨fun x y => by simp only [Pi.add_apply, hf.1 x y, hg.1 x y]; abel, fun u hu => by simp only [Pi.add_apply, hf.2 u hu, hg.2 u hu, add_zero]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun x y => by simp only [Pi.smul_apply, hf.1 x y, smul_add], fun u hu => by simp only [Pi.smul_apply, hf.2 u hu, smul_zero]⟩
def mxT : Module.End (ZMod p) (α.ker → ZMod p) := LinearMap.funLeft (ZMod p) (ZMod p) (MulAut.conjNormal σ : MulAut α.ker)
theorem mxT_sub (f : α.ker → ZMod p) (x : α.ker) : (mxT α σ - 1) f x = f (MulAut.conjNormal σ x) - f x := rfl
variable {α U σ}
theorem sub_one_mem_kernelFormsModPKilling [nU : U.Normal] {f : α.ker → ZMod p} (h : f ∈ kernelFormsModPKilling α U) : (mxT α σ - 1) f ∈ kernelFormsModPKilling α U :=
  ⟨fun x y => by simp only [mxT_sub, map_mul, h.1]; abel, fun u hu => by
    rw [mxT_sub, h.2 u hu, h.2 _ (show (MulAut.conjNormal σ u : α.ker).1 ∈ U by rw [MulAut.conjNormal_apply]; exact nU.conj_mem _ hu σ), sub_zero]⟩
variable [TopologicalSpace E] [MeasureValuedCocycles.Pf E]
theorem finiteDimensional_kernelFormsModPKilling (cα : Continuous α) (oU : IsOpen (U : Set E)) : FiniteDimensional (ZMod p) (kernelFormsModPKilling α U) := by
  have := profinite_of_isClosed₃ (U := α.ker) ((isClosed_singleton (x := (1 : Multiplicative ℤ_[p]))).preimage cα)
  have fq : Finite (α.ker ⧸ U.subgroupOf α.ker) := (U.subgroupOf α.ker).quotient_finite_of_isOpen (oU.preimage continuous_subtype_val)
  have le : kernelFormsModPKilling α U ≤ LinearMap.range (LinearMap.funLeft (ZMod p) (ZMod p) (QuotientGroup.mk : α.ker → α.ker ⧸ U.subgroupOf α.ker)) := fun f hf => ⟨fun q => f q.out, funext fun x => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf α.ker) x
    rw [LinearMap.funLeft_apply, hu, hf.1, hf.2 _ u.2, add_zero]⟩
  exact Submodule.finiteDimensional_of_le le
theorem finrank_invariant_kernelForms_le_card (pr : ProP p E) (cα : Continuous α) (hσ : α σ = ofAdd 1) (oU : IsOpen (U : Set E)) {t : Finset E} (de : Dense (Subgroup.closure (t : Set E) : Set E)) :
    Module.finrank (ZMod p) (kernelFormsModPKilling α U ⊓ LinearMap.ker (mxT α σ - 1) : Submodule (ZMod p) (α.ker → ZMod p)) ≤ t.card := by
  obtain ⟨θ, cθ, hθ, zθ⟩ := exists_section_of_surjective_form pr α cα hσ
  have hr : ∀ e, e * (θ (α e))⁻¹ ∈ α.ker := fun e => by rw [MonoidHom.mem_ker, map_mul, map_inv, hθ, mul_inv_cancel]
  have inj : Function.Injective ((LinearMap.funLeft (ZMod p) (ZMod p) (fun x : t => (⟨_, hr x.1⟩ : α.ker))).domRestrict (kernelFormsModPKilling α U ⊓ LinearMap.ker (mxT α σ - 1))) := by
    refine (injective_iff_map_eq_zero _).2 fun f e => Subtype.ext ?_
    have cf : Continuous (MonoidHom.mk' (fun x => ofAdd (f.1 x)) fun x y => congrArg ofAdd (f.2.1.1 x y) : α.ker →* Multiplicative (ZMod p)) :=
      continuous_of_continuousAt_one _ ((continuousAt_const (y := (1 : Multiplicative (ZMod p)))).congr
        (Filter.eventually_of_mem ((oU.preimage continuous_subtype_val).mem_nhds U.one_mem) fun u hu => (congrArg ofAdd (f.2.1.2 u hu)).symm))
    obtain ⟨χ', c', e'⟩ := exists_character_extend_invariant α cα θ cθ hθ _ cf fun a x => form_conj_invariant_closure_zpowers α _ cf (fun x => congrArg ofAdd (sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 f.2.2) x))) _ (zθ a) x
    have h1 : χ' = 1 := hom_ext_of_dense_closure de ((IsLocallyConstant.iff_continuous _).2 c') (IsLocallyConstant.const 1) fun x hx => by
      rw [e' x (hr x)]; exact congrArg ofAdd (congrFun e ⟨x, hx⟩)
    funext x
    have h2 := e' x.1 (hr x.1)
    rw [h1] at h2
    have h3 : (⟨_, hr x.1⟩ : α.ker) = x := Subtype.ext (by
      show x.1 * (θ (α x.1))⁻¹ = x.1
      rw [show α x.1 = 1 from x.2, map_one, inv_one, mul_one])
    rw [h3] at h2
    exact h2.symm
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
end
end ProPGrothendieck.SO.D
