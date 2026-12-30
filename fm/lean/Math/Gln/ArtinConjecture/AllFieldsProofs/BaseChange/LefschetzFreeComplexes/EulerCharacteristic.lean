import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.LefschetzTraceInvariance
open CategoryTheory TensorProduct

section field
variable {K A V B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B]

theorem trace_add_of_exact [FiniteDimensional K V] (a : A →ₗ[K] V) (b : V →ₗ[K] B) (ha : Function.Injective a)
    (hb : Function.Surjective b) (h : Function.Exact a b) (fA : A →ₗ[K] A) (f : V →ₗ[K] V) (fB : B →ₗ[K] B)
    (ca : f ∘ₗ a = a ∘ₗ fA) (cb : fB ∘ₗ b = b ∘ₗ f) :
    LinearMap.trace K V f = LinearMap.trace K A fA + LinearMap.trace K B fB := by
  have : FiniteDimensional K A := Module.Finite.of_injective a ha
  have : FiniteDimensional K B := Module.Finite.of_surjective b hb
  obtain ⟨l, hl⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ha)
  obtain ⟨s, hs⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hb)
  set q : V →ₗ[K] A := l ∘ₗ (LinearMap.id - s ∘ₗ b) with hq
  have hla : ∀ x, l (a x) = x := fun x => LinearMap.congr_fun hl x
  have hbs : ∀ x, b (s x) = x := fun x => LinearMap.congr_fun hs x
  have key : a ∘ₗ q + s ∘ₗ b = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, hx⟩ := (h (v - s (b v))).1 (by rw [map_sub, hbs, sub_self])
    have e : v = a x + s (b v) := by rw [hx, sub_add_cancel]
    simp [hq, ← hx, hla]
    exact e.symm
  have hqa : q ∘ₗ a = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [hq, h.apply_apply_eq_zero, hla]
  have e : f = a ∘ₗ (q ∘ₗ f) + s ∘ₗ (b ∘ₗ f) := by
    refine LinearMap.ext fun v => ?_
    exact (LinearMap.congr_fun key (f v)).symm
  conv_lhs => rw [e]
  rw [map_add, LinearMap.trace_comp_comm' (q ∘ₗ f) a, LinearMap.trace_comp_comm' (b ∘ₗ f) s,
    LinearMap.comp_assoc, ca, ← LinearMap.comp_assoc, hqa, LinearMap.id_comp, ← cb, LinearMap.comp_assoc, hs,
    LinearMap.comp_id]

end field

variable {W : Type} [CommRing W] [IsDomain W]
variable {A M N : Type} [AddCommGroup A] [Module W A] [AddCommGroup M] [Module W M] [AddCommGroup N] [Module W N]

def fractionFieldTrace (f : M →ₗ[W] M) : FractionRing W :=
  LinearMap.trace (FractionRing W) (FractionRing W ⊗[W] M) (f.baseChange (FractionRing W))

theorem genericTrace_add_of_exact [Module.Finite W M] (a : A →ₗ[W] M) (b : M →ₗ[W] N) (ha : Function.Injective a)
    (hb : Function.Surjective b) (h : Function.Exact a b) (fA : A →ₗ[W] A) (f : M →ₗ[W] M) (fN : N →ₗ[W] N)
    (ca : f ∘ₗ a = a ∘ₗ fA) (cb : fN ∘ₗ b = b ∘ₗ f) : fractionFieldTrace f = fractionFieldTrace fA + fractionFieldTrace fN := by
  have : Module.Flat W (FractionRing W) := IsLocalization.flat _ (nonZeroDivisors W)
  refine trace_add_of_exact (a.baseChange (FractionRing W)) (b.baseChange (FractionRing W)) ?_ ?_ ?_ _ _ _ ?_ ?_
  · exact Module.Flat.lTensor_preserves_injective_linearMap a ha
  · exact LinearMap.lTensor_surjective _ hb
  · exact lTensor_exact _ h hb
  · rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ca]
  · rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, cb]

theorem genericTrace_of_subsingleton [Subsingleton M] (f : M →ₗ[W] M) : fractionFieldTrace f = 0 := by
  have : f = 0 := Subsingleton.elim _ _
  simp [fractionFieldTrace, this]

theorem genericTrace_eq_trace_of_free [Module.Free W M] [Module.Finite W M] (f : M →ₗ[W] M) :
    fractionFieldTrace f = algebraMap W (FractionRing W) (LinearMap.trace W M f) :=
  LinearMap.trace_baseChange f _

theorem genericTrace_eq_zero_of_torsion (h : ∀ x : M, ∃ a : W, a ≠ 0 ∧ a • x = 0) (f : M →ₗ[W] M) : fractionFieldTrace f = 0 := by
  have h0 : ∀ z : FractionRing W ⊗[W] M, z = 0 := by
    intro z
    induction z with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul c x =>
      obtain ⟨a, ha, hax⟩ := h x
      have ha' : algebraMap W (FractionRing W) a ≠ 0 := by
        simpa using (IsFractionRing.injective W (FractionRing W)).ne ha
      have e : c = a • (c * (algebraMap W (FractionRing W) a)⁻¹) := by
        rw [Algebra.smul_def]; field_simp
      rw [e, TensorProduct.smul_tmul, hax, TensorProduct.tmul_zero]
  have : Subsingleton (FractionRing W ⊗[W] M) := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  have : f.baseChange (FractionRing W) = 0 := Subsingleton.elim _ _
  simp [fractionFieldTrace, this]

open ArtinAllFields.Tr in
theorem algebraMap_tr [IsPrincipalIdealRing W] [Module.Finite W M] (f : M →ₗ[W] M) :
    algebraMap W (FractionRing W) (tr f) = fractionFieldTrace f := by
  let T := Submodule.torsion W M
  have hT : ∀ x ∈ T, f x ∈ T := by
    rintro x ⟨a, ha⟩
    exact ⟨a, by rw [Submonoid.smul_def] at ha ⊢; rw [← map_smul, ha, map_zero]⟩
  let fbar : M ⧸ T →ₗ[W] M ⧸ T := T.mapQ T f hT
  have e := genericTrace_add_of_exact T.subtype T.mkQ T.injective_subtype T.mkQ_surjective (LinearMap.exact_subtype_mkQ T)
    (f.restrict hT) f fbar rfl rfl
  rw [genericTrace_eq_zero_of_torsion (fun x => ?_) (f.restrict hT), zero_add] at e
  swap
  · obtain ⟨⟨a, ha0⟩, ha⟩ := x.2
    exact ⟨a, nonZeroDivisors.ne_zero ha0, Subtype.ext ha⟩
  rw [e, genericTrace_eq_trace_of_free]
  congr 1
  let δ : Module.Dual W (M ⧸ T) ≃ₗ[W] Module.Dual W M := LinearEquiv.ofBijective T.mkQ.dualMap
    ⟨LinearMap.dualMap_injective_of_surjective T.mkQ_surjective, fun φ => by
      suffices hle : T ≤ LinearMap.ker φ from ⟨T.liftQ φ hle, T.liftQ_mkQ φ hle⟩
      rintro x ⟨a, ha⟩
      rw [LinearMap.mem_ker]
      have : (a : W) * φ x = 0 := by
        rw [← smul_eq_mul, ← map_smul, show (a : W) • x = 0 from ha, map_zero]
      exact (mul_eq_zero.1 this).resolve_left (nonZeroDivisors.ne_zero a.2)⟩
  have hδ : f.dualMap = δ.conj fbar.dualMap := by
    refine LinearMap.ext fun φ => ?_
    obtain ⟨ψ, rfl⟩ := δ.surjective φ
    rw [LinearEquiv.conj_apply_apply, δ.symm_apply_apply]
    rfl
  rw [ArtinAllFields.Tr.tr, hδ, LinearMap.trace_conj']
  exact LinearMap.trace_transpose' fbar

theorem telescope {K : Type} [CommRing K] (b : ℕ → K) (d : ℕ) :
    ∑ i ∈ Finset.range d, (-1) ^ i * (b i + b (i + 1)) = b 0 - (-1) ^ d * b d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem range_d_le {K : CochainComplex (ModuleCat.{0} W) ℕ} (φ : K ⟶ K) (i j : ℕ) :
    ∀ x ∈ LinearMap.range (K.d i j).hom, (φ.f j).hom x ∈ LinearMap.range (K.d i j).hom := by
  rintro _ ⟨x, rfl⟩
  refine ⟨φ.f i x, ?_⟩
  exact ConcreteCategory.congr_hom (φ.comm i j) x

theorem euler [IsPrincipalIdealRing W] (K : CochainComplex (ModuleCat.{0} W) ℕ) (hfin : ∀ i, Module.Finite W (K.X i))
    (d : ℕ) (hd : ∀ i, d ≤ i → Subsingleton (K.X i)) (φ : K ⟶ K) :
    ∑ i ∈ Finset.range d, (-1) ^ i * fractionFieldTrace (φ.f i).hom =
      ∑ i ∈ Finset.range d, (-1) ^ i * fractionFieldTrace (HomologicalComplex.homologyMap φ i).hom := by
  have := hfin
  let bnd : ℕ → ℕ → FractionRing W := fun j i => fractionFieldTrace ((φ.f i).hom.restrict (range_d_le φ j i))
  have h1 : ∀ i, fractionFieldTrace (φ.f i).hom = fractionFieldTrace (HomologicalComplex.cyclesMap φ i).hom + bnd i (i + 1) := by
    intro i
    refine genericTrace_add_of_exact (K.iCycles i).hom (K.d i (i + 1)).hom.rangeRestrict ((ModuleCat.mono_iff_injective _).1 inferInstance)
      (LinearMap.surjective_rangeRestrict _) ?_ _ _ _ ?_ ?_
    · intro x
      constructor
      · intro hx
        have := (ShortComplex.moduleCat_exact_iff _).1
          (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (K.iCycles_d i (i + 1)))
            (K.cyclesIsKernel i (i + 1) (by simp))) x (congrArg Subtype.val hx)
        exact this
      · rintro ⟨z, rfl⟩
        exact Subtype.ext (ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z)
    · exact (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i φ i)).symm
    · refine LinearMap.ext fun x => Subtype.ext ?_
      exact (ConcreteCategory.congr_hom (φ.comm i (i + 1)) x).symm
  have h2 : ∀ i, fractionFieldTrace (HomologicalComplex.cyclesMap φ i).hom =
      bnd ((ComplexShape.up ℕ).prev i) i + fractionFieldTrace (HomologicalComplex.homologyMap φ i).hom := by
    intro i
    set j := (ComplexShape.up ℕ).prev i
    have : Module.Finite W (K.cycles i) :=
      Module.Finite.of_injective (K.iCycles i).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
    have hinj : Function.Injective (K.iCycles i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
    have hto : ∀ x, (K.iCycles i).hom ((K.toCycles j i).hom x) = (K.d j i).hom x := fun x =>
      ConcreteCategory.congr_hom (K.toCycles_i j i) x
    have hle : ∀ x : LinearMap.range (K.d j i).hom, (x : K.X i) ∈ LinearMap.range (K.iCycles i).hom := by
      rintro ⟨_, x, rfl⟩
      exact ⟨_, hto x⟩
    let a : LinearMap.range (K.d j i).hom →ₗ[W] K.cycles i :=
      (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ (Submodule.subtype _) hle
    have ha : ∀ x, (K.iCycles i).hom (a x) = x := fun x => by
      show (K.iCycles i).hom ((LinearEquiv.ofInjective _ hinj).symm ⟨(x : K.X i), hle x⟩) = x
      exact congrArg Subtype.val ((LinearEquiv.ofInjective (K.iCycles i).hom hinj).apply_symm_apply ⟨(x : K.X i), hle x⟩)
    refine genericTrace_add_of_exact a (K.homologyπ i).hom (fun x y h => Subtype.ext ?_)
      ((ModuleCat.epi_iff_surjective _).1 inferInstance) ?_ _ _ _ ?_ ?_
    · rw [← ha x, ← ha y, h]
    · intro z
      constructor
      · intro hz
        obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
          (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ j i))
            (K.homologyIsCokernel j i rfl)) z hz
        refine ⟨⟨_, x, rfl⟩, hinj ?_⟩
        rw [ha, ← hx]
        exact (hto x).symm
      · rintro ⟨⟨_, x, rfl⟩, rfl⟩
        have : a ⟨_, x, rfl⟩ = (K.toCycles j i).hom x := hinj (by rw [ha, hto])
        rw [this]
        exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ j i) x
    · refine LinearMap.ext fun x => hinj ?_
      simp only [LinearMap.comp_apply]
      rw [ha]
      have := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ i) (a x)
      simp only [CategoryTheory.comp_apply] at this
      exact this.trans (congrArg (φ.f i).hom (ha x))
    · exact (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality φ i))
  let b : ℕ → FractionRing W := fun i => bnd ((ComplexShape.up ℕ).prev i) i
  have h : ∀ i, fractionFieldTrace (φ.f i).hom = fractionFieldTrace (HomologicalComplex.homologyMap φ i).hom + (b i + b (i + 1)) := by
    intro i
    have : (ComplexShape.up ℕ).prev (i + 1) = i := by simp
    rw [h1, h2]
    show _ = _ + (b i + bnd ((ComplexShape.up ℕ).prev (i + 1)) (i + 1))
    rw [this]; ring
  simp only [h, mul_add, Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  have e0 : b 0 = 0 := by
    have : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
    have : Subsingleton (LinearMap.range (K.d ((ComplexShape.up ℕ).prev 0) 0).hom) := by
      rw [this]; simp; infer_instance
    exact genericTrace_of_subsingleton _
  have ed : b d = 0 := by
    have := hd d le_rfl
    exact genericTrace_of_subsingleton _
  simp only [mul_add, Finset.sum_add_distrib]
  have := telescope b d
  simp only [mul_add, Finset.sum_add_distrib, e0, ed] at this
  simp at this
  linear_combination this

end ArtinAllFieldsProofs.LefschetzTraceInvariance
