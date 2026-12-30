import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct

namespace ArtinAllFieldsProofs.ArtinianMinimalModel
open CategoryTheory IsLocalRing TensorProduct

section Basic
variable {R : Type} [CommRing R] [IsLocalRing R] {M N : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem mem_of_one_tmul_eq_zero {y : M} (h : (1 : ResidueField R) ⊗ₜ[R] y = 0) :
    y ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  have h' : TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)
      ((Ideal.Quotient.mk (maximalIdeal R) 1) ⊗ₜ[R] y) = 0 := by
    rw [map_one]; exact (congrArg _ h).trans (map_zero _)
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h'
  exact (Submodule.Quotient.mk_eq_zero _).1 h'

theorem exists_one_tmul (z : ResidueField R ⊗[R] M) : ∃ y : M, (1 : ResidueField R) ⊗ₜ[R] y = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, tmul_zero _ _⟩
  | tmul c y =>
    obtain ⟨a, rfl⟩ := residue_surjective c
    refine ⟨a • y, ?_⟩
    rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]; rfl
  | add z w hz hw =>
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨y', rfl⟩ := hw
    exact ⟨y + y', tmul_add _ _ _⟩

theorem ext_one_tmul {P : Type} [AddCommGroup P] [Module (ResidueField R) P]
    {φ ψ : ResidueField R ⊗[R] M →ₗ[ResidueField R] P} (h : ∀ y : M, φ (1 ⊗ₜ y) = ψ (1 ⊗ₜ y)) : φ = ψ :=
  LinearMap.ext fun z => by obtain ⟨y, rfl⟩ := exists_one_tmul z; exact h y

theorem exists_lift [Module.Free R M]
    (g : ResidueField R ⊗[R] M →ₗ[ResidueField R] ResidueField R ⊗[R] N) :
    ∃ f : M →ₗ[R] N, f.baseChange (ResidueField R) = g := by
  let b := Module.Free.chooseBasis R M
  choose y hy using fun i => exists_one_tmul (R := R) (g (1 ⊗ₜ b i))
  refine ⟨b.constr R y, ext_one_tmul fun m => ?_⟩
  have e : (TensorProduct.mk R (ResidueField R) N 1) ∘ₗ b.constr R y =
      (g.restrictScalars R) ∘ₗ (TensorProduct.mk R (ResidueField R) M 1) :=
    b.ext fun i => by simp [hy]
  rw [LinearMap.baseChange_tmul]
  exact LinearMap.congr_fun e m

theorem exists_maximalIdeal_pow_eq_bot [IsArtinianRing R] : ∃ K : ℕ, maximalIdeal R ^ K = ⊥ := by
  obtain ⟨K, h⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  exact ⟨K, h.trans Ideal.zero_eq_bot⟩

theorem le_of_le_sup_smul [IsArtinianRing R] {E L : Submodule R M} (h : E ≤ L ⊔ maximalIdeal R • E) :
    E ≤ L := by
  obtain ⟨K, hK⟩ := exists_maximalIdeal_pow_eq_bot (R := R)
  have key : ∀ j : ℕ, E ≤ L ⊔ maximalIdeal R ^ j • E := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans (sup_le le_sup_left ((Submodule.smul_mono le_rfl h).trans ?_))
      rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ]
      exact sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right
  simpa [hK] using key K

theorem range_le_of_baseChange_eq_zero {f : M →ₗ[R] N} (h : f.baseChange (ResidueField R) = 0) :
    LinearMap.range f ≤ maximalIdeal R • ⊤ := by
  rintro _ ⟨y, rfl⟩
  apply mem_of_one_tmul_eq_zero
  rw [← LinearMap.baseChange_tmul, h, LinearMap.zero_apply]

omit [IsLocalRing R] in
theorem range_mul_mul_le {I : Ideal R} {e w : Module.End R M} (he : LinearMap.range e ≤ I • ⊤) :
    LinearMap.range (e * (e * w)) ≤ (I * I) • ⊤ := by
  rw [Module.End.mul_eq_comp, LinearMap.range_comp, Submodule.mul_smul]
  calc Submodule.map e (LinearMap.range (e * w)) ≤ Submodule.map e (I • ⊤) :=
        Submodule.map_mono ((LinearMap.range_comp_le_range w e).trans he)
    _ = I • LinearMap.range e := by rw [Submodule.map_smul'', Submodule.map_top]
    _ ≤ I • I • ⊤ := Submodule.smul_mono le_rfl he

end Basic

section Field
variable {K V₀ V₁ V₂ : Type} [Field K] [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

theorem exists_apply_generalizedInverse_apply (φ : V₀ →ₗ[K] V₁) : ∃ ψ : V₁ →ₗ[K] V₀, ∀ v, φ (ψ (φ v)) = φ v := by
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict φ)
  obtain ⟨l, hl⟩ := (LinearMap.range φ).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ l, fun v => ?_⟩
  have e1 : l (φ v) = φ.rangeRestrict v := LinearMap.congr_fun hl (φ.rangeRestrict v)
  have e2 := congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict v))
  simp only [LinearMap.comp_apply, e1]
  simpa using e2

theorem exists_idem (δ : V₀ →ₗ[K] V₁) (d : V₁ →ₗ[K] V₂) (hdd : ∀ v, d (δ v) = 0) :
    ∃ (α : V₁ →ₗ[K] V₀) (β : V₂ →ₗ[K] V₁),
      (∀ y, ((LinearMap.id : V₁ →ₗ[K] V₁) - δ ∘ₗ α - β ∘ₗ d) (((LinearMap.id : V₁ →ₗ[K] V₁) - δ ∘ₗ α - β ∘ₗ d) y) =
        ((LinearMap.id : V₁ →ₗ[K] V₁) - δ ∘ₗ α - β ∘ₗ d) y) ∧
      (∀ y, d (((LinearMap.id : V₁ →ₗ[K] V₁) - δ ∘ₗ α - β ∘ₗ d) y) = 0) ∧ ∀ v, ((LinearMap.id : V₁ →ₗ[K] V₁) - δ ∘ₗ α - β ∘ₗ d) (δ v) = 0 := by
  obtain ⟨α, hα⟩ := exists_apply_generalizedInverse_apply δ
  obtain ⟨β₀, hβ⟩ := exists_apply_generalizedInverse_apply d
  refine ⟨α, β₀ - δ ∘ₗ α ∘ₗ β₀, ?_⟩
  set e := LinearMap.id - δ ∘ₗ α - (β₀ - δ ∘ₗ α ∘ₗ β₀) ∘ₗ d with he
  have ee : ∀ y, e y = y - δ (α y) - β₀ (d y) + δ (α (β₀ (d y))) := fun y => by
    simp only [he, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]; abel
  have h3 : ∀ v, e (δ v) = 0 := fun v => by simp [ee, hdd, hα]
  have h4 : ∀ y, e (β₀ (d y)) = 0 := fun y => by rw [ee, hβ]; abel
  refine ⟨fun y => ?_, fun y => ?_, h3⟩
  · conv_lhs => rw [ee y]
    simp only [map_add, map_sub, h3, h4, sub_zero, add_zero]
  · rw [ee]; simp [hdd, hβ]

end Field

section Key
variable {R : Type} [CommRing R] [IsLocalRing R] {M₀ M₁ M₂ : Type} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

def xOf (δ : M₀ →ₗ[R] M₁) (d : M₁ →ₗ[R] M₂) (p : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁)) : Module.End R M₁ :=
  1 - δ ∘ₗ p.1 - p.2 ∘ₗ d

def yOf (d : M₁ →ₗ[R] M₂) (b : M₂ →ₗ[R] M₁) : Module.End R M₂ := 1 - d ∘ₗ b

def stepOf (δ : M₀ →ₗ[R] M₁) (d : M₁ →ₗ[R] M₂) (p : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁)) :
    (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁) :=
  (p.1 ∘ₗ ((1 - xOf δ d p) * (1 + 2 * xOf δ d p)), p.2 ∘ₗ ((1 - yOf d p.2) * (1 + 2 * yOf d p.2)))

variable {δ : M₀ →ₗ[R] M₁} {d : M₁ →ₗ[R] M₂}

omit [IsLocalRing R] in
theorem d_xOf (hdd : ∀ z, d (δ z) = 0) (p : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁)) (y : M₁) :
    d (xOf δ d p y) = yOf d p.2 (d y) := by
  simp [xOf, yOf, hdd]

omit [IsLocalRing R] in
theorem d_poly (hdd : ∀ z, d (δ z) = 0) (p : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁)) (y : M₁) :
    d (((1 - xOf δ d p) * (1 + 2 * xOf δ d p)) y) = ((1 - yOf d p.2) * (1 + 2 * yOf d p.2)) (d y) := by
  simp only [two_mul, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply,
    map_sub, map_add, d_xOf hdd]

omit [IsLocalRing R] in
theorem xOf_step (hdd : ∀ z, d (δ z) = 0) (p : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁)) :
    xOf δ d (stepOf δ d p) = 3 * xOf δ d p ^ 2 - 2 * xOf δ d p ^ 3 := by
  have hu := d_poly hdd p
  have e : xOf δ d (stepOf δ d p) = 1 - (1 - xOf δ d p) * ((1 - xOf δ d p) * (1 + 2 * xOf δ d p)) := by
    unfold stepOf
    generalize (1 - xOf δ d p) * (1 + 2 * xOf δ d p) = u at hu ⊢
    generalize (1 - yOf d p.2) * (1 + 2 * yOf d p.2) = u' at hu ⊢
    ext y
    simp only [xOf, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply, hu]
    abel
  rw [e]; noncomm_ring

omit [IsLocalRing R] in
theorem sq_sub_step (x : Module.End R M₁) :
    (3 * x ^ 2 - 2 * x ^ 3) ^ 2 - (3 * x ^ 2 - 2 * x ^ 3) = (x ^ 2 - x) * ((x ^ 2 - x) * (4 * x ^ 2 - 4 * x - 3)) := by
  noncomm_ring

theorem range_iter (hdd : ∀ z, d (δ z) = 0) (p₀ : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁))
    (h0 : LinearMap.range (xOf δ d p₀ ^ 2 - xOf δ d p₀) ≤ maximalIdeal R • ⊤) (j : ℕ) :
    LinearMap.range (xOf δ d ((stepOf δ d)^[j] p₀) ^ 2 - xOf δ d ((stepOf δ d)^[j] p₀)) ≤
      maximalIdeal R ^ (j + 1) • ⊤ := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Function.iterate_succ_apply', xOf_step hdd, sq_sub_step]
    refine (range_mul_mul_le ih).trans (Submodule.smul_mono ?_ le_rfl)
    rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)

theorem baseChange_iter (hdd : ∀ z, d (δ z) = 0) (p₀ : (M₁ →ₗ[R] M₀) × (M₂ →ₗ[R] M₁))
    (e : Module.End (ResidueField R) (ResidueField R ⊗[R] M₁)) (he : e * e = e)
    (h0 : Module.End.baseChangeHom R (ResidueField R) M₁ (xOf δ d p₀) = e) (j : ℕ) :
    Module.End.baseChangeHom R (ResidueField R) M₁ (xOf δ d ((stepOf δ d)^[j] p₀)) = e := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Function.iterate_succ_apply', xOf_step hdd, map_sub, map_mul, map_mul, map_pow, map_pow, ih,
      map_ofNat, map_ofNat]
    have h2 : e ^ 2 = e := by rw [sq, he]
    have h3 : e ^ 3 = e := by rw [pow_succ, h2, he]
    rw [h2, h3]; noncomm_ring

theorem key [IsArtinianRing R] [Module.Free R M₁] [Module.Free R M₂] (hdd : ∀ z, d (δ z) = 0) (r : ℕ)
    (hH : ∀ W : Submodule (ResidueField R) (ResidueField R ⊗[R] M₁),
      W ≤ LinearMap.ker (d.baseChange (ResidueField R)) →
      Disjoint W (LinearMap.range (δ.baseChange (ResidueField R))) →
      Module.Finite (ResidueField R) W ∧ Module.finrank (ResidueField R) W ≤ r) :
    ∃ (a : M₁ →ₗ[R] M₀) (b : M₂ →ₗ[R] M₁) (s : M₁ →ₗ[R] (Fin r → R)) (t : (Fin r → R) →ₗ[R] M₁),
      ∀ y, y - δ (a y) - b (d y) = t (s y) := by
  have hdd' : ∀ v, d.baseChange (ResidueField R) (δ.baseChange (ResidueField R) v) = 0 := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show d ∘ₗ δ = 0 from LinearMap.ext hdd,
      LinearMap.baseChange_zero, LinearMap.zero_apply]
  obtain ⟨α, β, hi, hd, hδ⟩ := exists_idem _ _ hdd'
  obtain ⟨a₀, ha⟩ := exists_lift (M := M₁) (N := M₀) α
  obtain ⟨b₀, hb⟩ := exists_lift (M := M₂) (N := M₁) β
  set ē := (LinearMap.id : ResidueField R ⊗[R] M₁ →ₗ[ResidueField R] ResidueField R ⊗[R] M₁) -
    δ.baseChange (ResidueField R) ∘ₗ α - β ∘ₗ d.baseChange (ResidueField R) with hē
  have h0 : Module.End.baseChangeHom R (ResidueField R) M₁ (xOf δ d (a₀, b₀)) = ē := by
    change (xOf δ d (a₀, b₀)).baseChange (ResidueField R) = ē
    simp only [xOf, Module.End.one_eq_id, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
      LinearMap.baseChange_id, ha, hb, hē]
  have hee : ē * ē = ē := LinearMap.ext hi
  obtain ⟨K, hK⟩ := exists_maximalIdeal_pow_eq_bot (R := R)
  set p := (stepOf δ d)^[K] (a₀, b₀) with hp
  set x := xOf δ d p with hx
  have hxk : x.baseChange (ResidueField R) = ē := baseChange_iter hdd _ ē hee h0 K
  have hxx : x * x = x := by
    have h0' : LinearMap.range (xOf δ d (a₀, b₀) ^ 2 - xOf δ d (a₀, b₀)) ≤ maximalIdeal R • ⊤ := by
      apply range_le_of_baseChange_eq_zero
      change Module.End.baseChangeHom R (ResidueField R) M₁ _ = 0
      rw [map_sub, map_pow, h0, sq, hee, sub_self]
    have hr := range_iter hdd (a₀, b₀) h0' K
    have : LinearMap.range (x ^ 2 - x) = ⊥ := le_bot_iff.1 (hr.trans (by simp [pow_succ, hK]))
    rw [LinearMap.range_eq_bot, sub_eq_zero, sq] at this
    exact this
  obtain ⟨hfin, hrk⟩ := hH (LinearMap.range ē) (by rintro _ ⟨y, rfl⟩; exact hd y)
    (Submodule.disjoint_def.2 fun v hv hv' => by
      obtain ⟨y, rfl⟩ := hv
      obtain ⟨w, hw⟩ := hv'
      rw [← hi y, ← hw, hδ])
  let B := Module.finBasis (ResidueField R) (LinearMap.range ē)
  let Gb : (Fin r → ResidueField R) →ₗ[ResidueField R] ResidueField R ⊗[R] M₁ :=
    (LinearMap.range ē).subtype ∘ₗ B.equivFun.symm.toLinearMap ∘ₗ
      LinearMap.funLeft (ResidueField R) (ResidueField R) (Fin.castLE hrk)
  have hGb : ∀ w ∈ LinearMap.range ē, ∃ c, Gb c = w := by
    intro w hw
    obtain ⟨c, hc⟩ := LinearMap.funLeft_surjective_of_injective (ResidueField R) (ResidueField R) _
      (Fin.castLE_injective hrk) (B.equivFun ⟨w, hw⟩)
    exact ⟨c, by simp [Gb, hc]⟩
  choose yv hyv using fun i : Fin r => exists_one_tmul (R := R) (Gb (Pi.single i 1))
  let G := (Pi.basisFun R (Fin r)).constr R yv
  have hG : ∀ c : Fin r → R,
      (1 : ResidueField R) ⊗ₜ[R] G c = Gb (⇑(algebraMap R (ResidueField R)) ∘ c) := by
    have e : (TensorProduct.mk R (ResidueField R) M₁ 1) ∘ₗ G =
        (Gb.restrictScalars R) ∘ₗ LinearMap.compLeft (Algebra.linearMap R (ResidueField R)) (Fin r) := by
      refine (Pi.basisFun R (Fin r)).ext fun i => ?_
      have : (⇑(Algebra.linearMap R (ResidueField R)) ∘ Pi.single i (1 : R)) = Pi.single i 1 := by
        funext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      simp [G, hyv]
      exact congrArg Gb this.symm
    exact fun c => LinearMap.congr_fun e c
  have hsurj : Function.Surjective (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]; exact residue_surjective
  have hEL : LinearMap.range x ≤ LinearMap.range (x ∘ₗ G) := by
    apply le_of_le_sup_smul
    rintro _ ⟨y, rfl⟩
    obtain ⟨cb, hcb⟩ := hGb _ ⟨(1 : ResidueField R) ⊗ₜ[R] y, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj.comp_left cb
    have hz : x y - G c ∈ maximalIdeal R • (⊤ : Submodule R M₁) := by
      apply mem_of_one_tmul_eq_zero
      rw [tmul_sub, hG, hcb, ← hxk, LinearMap.baseChange_tmul, sub_self]
    have hm : x (x y - G c) ∈ maximalIdeal R • LinearMap.range x := by
      have := Submodule.mem_map_of_mem (f := x) hz
      rwa [Submodule.map_smul'', Submodule.map_top] at this
    have hxy : x (x y) = x y := LinearMap.congr_fun hxx y
    refine Submodule.mem_sup.2 ⟨x (G c), ⟨c, rfl⟩, x (x y - G c), hm, ?_⟩
    rw [map_sub, hxy]; abel
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (x ∘ₗ G).rangeRestrict
    (x.codRestrict (LinearMap.range (x ∘ₗ G)) fun y => hEL ⟨y, rfl⟩) (LinearMap.surjective_rangeRestrict _)
  refine ⟨p.1, p.2, s, x ∘ₗ G, fun y => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs y)
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply] at this
  rw [LinearMap.comp_apply]
  refine Eq.trans ?_ this.symm
  simp [hx, xOf]

end Key

section Homology
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem finite_of_homology (Y : ArtinAllFields.OperatorCalculus.Cx R) (n : ℤ) (r : ℕ)
    (fib : Module.Finite (ResidueField R) (((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj Y).homology n) ∧
      Module.finrank (ResidueField R) (((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj Y).homology n) ≤ r)
    (W : Submodule (ResidueField R) (ResidueField R ⊗[R] Y.X n))
    (hW : W ≤ LinearMap.ker ((Y.d n (n + 1)).hom.baseChange (ResidueField R)))
    (hD : Disjoint W (LinearMap.range ((Y.d (n - 1) n).hom.baseChange (ResidueField R)))) :
    Module.Finite (ResidueField R) W ∧ Module.finrank (ResidueField R) W ≤ r := by
  let Kc := (ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj Y
  let S := Kc.sc' (n - 1) n (n + 1)
  let e : Kc.homology n ≅ S.moduleCatLeftHomologyData.H :=
    Kc.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  obtain ⟨hf, hr⟩ := fib
  have : Module.Finite (ResidueField R) S.moduleCatLeftHomologyData.H := Module.Finite.equiv e.toLinearEquiv
  let φ : W →ₗ[ResidueField R] S.moduleCatLeftHomologyData.H :=
    (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ Submodule.inclusion hW
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have : Submodule.inclusion hW w ∈ LinearMap.range S.moduleCatToCycles := (Submodule.Quotient.mk_eq_zero _).1 hw
    obtain ⟨z, hz⟩ := this
    have hz' : (Y.d (n - 1) n).hom.baseChange (ResidueField R) z = w := congrArg Subtype.val hz
    exact Subtype.ext (Submodule.disjoint_def.1 hD w w.2 ⟨z, hz'⟩)
  have : FiniteDimensional (ResidueField R) W := FiniteDimensional.of_injective φ inj
  refine ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
  rw [← e.toLinearEquiv.finrank_eq]; exact hr

end Homology
