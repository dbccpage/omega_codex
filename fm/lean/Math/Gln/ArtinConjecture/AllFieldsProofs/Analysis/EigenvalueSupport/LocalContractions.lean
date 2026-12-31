import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.LocalContractions
open CategoryTheory TensorProduct

variable {R : Type} [CommRing R]

theorem kill_of_fibre (K : Type) [Field K] [Algebra R K] (N : Type) [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Subsingleton (K ⊗[R] N)] :
    ∃ s : R, algebraMap R K s ≠ 0 ∧ ∀ x : N, s • x = 0 := by
  let P : Ideal R := RingHom.ker (algebraMap R K)
  have : P.IsPrime := RingHom.ker_isPrime _
  let f : P.ResidueField →+* K := Ideal.ResidueField.lift P (algebraMap R K) le_rfl (by
    intro x hx
    exact isUnit_iff_ne_zero.2 hx)
  let : Algebra P.ResidueField K := f.toAlgebra
  have : IsScalarTower R P.ResidueField K :=
    IsScalarTower.of_algebraMap_eq fun x => (Ideal.ResidueField.lift_algebraMap _ _ _ _ x).symm
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R P.ResidueField P.ResidueField K N
  have : Subsingleton (K ⊗[P.ResidueField] (P.ResidueField ⊗[R] N)) := e.toEquiv.subsingleton
  have h0 : Subsingleton (P.ResidueField ⊗[R] N) :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right P.ResidueField K).1 inferInstance
  have h1 : ⟨P, inferInstance⟩ ∉ Module.support R N := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact h0
  rw [Module.mem_support_iff_of_finite] at h1
  obtain ⟨s, hs, hsP⟩ := SetLike.not_le_iff_exists.1 h1
  exact ⟨s, hsP, fun x => Module.mem_annihilator.1 hs x⟩

def Contract (Q : ArtinAllFields.OperatorCalculus.Cx R) (P : Ideal R) (j : ℤ) : Prop :=
  ∃ c ∉ P, ∃ (a : Q.X (j + 1) →ₗ[R] Q.X j) (b : Q.X (j + 1 + 1) →ₗ[R] Q.X (j + 1)),
    ∀ x, (Q.d j (j + 1)).hom (a x) + b ((Q.d (j + 1) (j + 1 + 1)).hom x) = c • x

theorem contract_all {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q) (P : Ideal R) [hP : P.IsPrime]
    (H : ∀ (j : ℤ) (e : Q.X (j + 1) →ₗ[R] Q.X (j + 1)) (c : R), c ∉ P →
      (∀ x, (Q.d (j + 1) (j + 1 + 1)).hom (e x) = 0) →
      (∀ w, e ((Q.d j (j + 1)).hom w) = c • (Q.d j (j + 1)).hom w) →
      (∀ x, e (e x) = c • e x) →
      ∃ s ∉ P, ∀ x, s • e x ∈ LinearMap.range (Q.d j (j + 1)).hom) :
    ∀ j, Contract Q P j := by
  obtain ⟨a, b, hab⟩ := hQ.bdd
  suffices h : ∀ (k : ℕ) (j : ℤ), b < j + 1 + k → Contract Q P j from
    fun j => h (b - j).toNat j (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    have := hab (j + 1) (Or.inr (by omega))
    exact ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), 0, 0, fun x => Subsingleton.elim _ _⟩
  | succ k ih =>
    intro j hj
    obtain ⟨c, hc, α, β, h⟩ := ih (j + 1) (by omega)
    let e : Q.X (j + 1) →ₗ[R] Q.X (j + 1) :=
      c • LinearMap.id - α ∘ₗ (Q.d (j + 1) (j + 1 + 1)).hom
    have ee : ∀ x, e x = c • x - α ((Q.d (j + 1) (j + 1 + 1)).hom x) := fun x => rfl
    have dd : ∀ (p q r : ℤ) (w : Q.X p), (Q.d q r).hom ((Q.d p q).hom w) = 0 := fun p q r w => by
      rw [← ModuleCat.comp_apply, Q.d_comp_d]
      rfl
    have he : ∀ x, (Q.d (j + 1) (j + 1 + 1)).hom (e x) = 0 := fun x => by
      have := h ((Q.d (j + 1) (j + 1 + 1)).hom x)
      rw [dd, map_zero, add_zero] at this
      rw [ee, map_sub, map_smul, this, sub_self]
    have hd : ∀ w, e ((Q.d j (j + 1)).hom w) = c • (Q.d j (j + 1)).hom w := fun w => by
      rw [ee, dd, map_zero, sub_zero]
    have hee : ∀ x, e (e x) = c • e x := fun x => by
      rw [ee (e x), he, map_zero, sub_zero]
    obtain ⟨s, hs, hse⟩ := H j e c hc he hd hee
    have := hQ.proj (j + 1)
    obtain ⟨α', hα'⟩ := Module.projective_lifting_property (Q.d j (j + 1)).hom.rangeRestrict
      ((s • e).codRestrict _ hse) (LinearMap.surjective_rangeRestrict _)
    refine ⟨s * c, fun h => (hP.mem_or_mem h).elim hs hc, α', s • α, fun x => ?_⟩
    have hx : (Q.d j (j + 1)).hom (α' x) = s • e x := congrArg Subtype.val (LinearMap.congr_fun hα' x)
    rw [hx, LinearMap.smul_apply, ← smul_add, ee, sub_add_cancel, mul_smul]

theorem fibre_exact_of_contract {Q : ArtinAllFields.OperatorCalculus.Cx R} (K : Type) [Field K] [Algebra R K] {j : ℤ}
    (h : Contract Q (RingHom.ker (algebraMap R K)) j) (y : K ⊗[R] Q.X (j + 1))
    (hy : (Q.d (j + 1) (j + 1 + 1)).hom.baseChange K y = 0) :
    y ∈ LinearMap.range ((Q.d j (j + 1)).hom.baseChange K) := by
  obtain ⟨c, hc, a, b, h⟩ := h
  have hh : (Q.d j (j + 1)).hom ∘ₗ a + b ∘ₗ (Q.d (j + 1) (j + 1 + 1)).hom = c • LinearMap.id :=
    LinearMap.ext h
  have := LinearMap.congr_fun (congrArg (LinearMap.baseChange K) hh) y
  simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, LinearMap.add_apply, LinearMap.comp_apply, hy, map_zero, add_zero,
    LinearMap.smul_apply, LinearMap.id_apply] at this
  have hu : algebraMap R K c ≠ 0 := hc
  refine ⟨(algebraMap R K c)⁻¹ • a.baseChange K y, ?_⟩
  rw [map_smul, this, ← algebraMap_smul K c y, inv_smul_smul₀ hu]

theorem kill_of_fibre_exact [IsNoetherianRing R] {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q) (K : Type) [Field K]
    [Algebra R K] (j : ℤ)
    (hex : ∀ y : K ⊗[R] Q.X (j + 1), (Q.d (j + 1) (j + 1 + 1)).hom.baseChange K y = 0 →
      y ∈ LinearMap.range ((Q.d j (j + 1)).hom.baseChange K))
    (e : Q.X (j + 1) →ₗ[R] Q.X (j + 1)) (c : R) (hc : c ∉ RingHom.ker (algebraMap R K))
    (he : ∀ x, (Q.d (j + 1) (j + 1 + 1)).hom (e x) = 0)
    (hd : ∀ w, e ((Q.d j (j + 1)).hom w) = c • (Q.d j (j + 1)).hom w)
    (hee : ∀ x, e (e x) = c • e x) :
    ∃ s ∉ RingHom.ker (algebraMap R K), ∀ x, s • e x ∈ LinearMap.range (Q.d j (j + 1)).hom := by
  let B := LinearMap.range (Q.d j (j + 1)).hom
  let f : Q.X (j + 1) →ₗ[R] Q.X (j + 1) ⧸ B := B.mkQ ∘ₗ e
  let π := f.rangeRestrict
  have hπ : B ≤ LinearMap.ker π := by
    rintro _ ⟨w, rfl⟩
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    change B.mkQ (e ((Q.d j (j + 1)).hom w)) = 0
    rw [hd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact B.smul_mem c ⟨w, rfl⟩
  let ρ := B.liftQ π hπ
  have hρ : ρ ∘ₗ (B.mkQ ∘ₗ e) = c • π := LinearMap.ext fun x => Subtype.ext (by
    change B.mkQ (e (e x)) = c • B.mkQ (e x)
    rw [hee, map_smul])
  have hu : algebraMap R K c ≠ 0 := hc
  have h0 : ∀ y : K ⊗[R] Q.X (j + 1), π.baseChange K y = 0 := by
    intro y
    have hz : (Q.d (j + 1) (j + 1 + 1)).hom ∘ₗ e = 0 := LinearMap.ext he
    have h1 : (Q.d (j + 1) (j + 1 + 1)).hom.baseChange K (e.baseChange K y) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero]
      rfl
    obtain ⟨w, hw⟩ := hex _ h1
    have h2 : (B.mkQ ∘ₗ e).baseChange K y = 0 := by
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ← hw, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, LinearMap.range_mkQ_comp, LinearMap.baseChange_zero]
      rfl
    have h3 := LinearMap.congr_fun (congrArg (LinearMap.baseChange K) hρ) y
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, h2, map_zero, LinearMap.baseChange_smul,
      LinearMap.smul_apply, ← algebraMap_smul K c] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hu
  have := hQ.fin (j + 1)
  have : Subsingleton (K ⊗[R] LinearMap.range f) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K f.surjective_rangeRestrict z
    exact h0 y
  obtain ⟨s, hs, hkill⟩ := kill_of_fibre (R := R) K (LinearMap.range f)
  refine ⟨s, hs, fun x => ?_⟩
  have := congrArg Subtype.val (hkill (π x))
  change s • B.mkQ (e x) = 0 at this
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

theorem mem_annihilator_iff (Q : ArtinAllFields.OperatorCalculus.Cx R) (j : ℤ) (s : R) :
    s ∈ Module.annihilator R (Q.homology (j + 1)) ↔
      ∀ z, (Q.d (j + 1) (j + 1 + 1)).hom z = 0 → s • z ∈ LinearMap.range (Q.d j (j + 1)).hom := by
  let S := Q.sc' j (j + 1) (j + 1 + 1)
  let i : Q.homology (j + 1) ≅ ModuleCat.of R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    ShortComplex.homologyMapIso (Q.isoSc' j (j + 1) (j + 1 + 1) (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
  rw [i.toLinearEquiv.annihilator_eq, Module.mem_annihilator]
  constructor
  · intro h z hz
    have := h (Submodule.Quotient.mk ⟨z, hz⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, congrArg Subtype.val hw⟩
  · intro h q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨w, hw⟩ := h z.1 z.2
    change Submodule.Quotient.mk (s • z) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, Subtype.ext hw⟩

theorem subsingleton_fibre_iff (Q : ArtinAllFields.OperatorCalculus.Cx R) (K : Type) [Field K] (g : R →+* K) (j : ℤ) :
    let := g.toAlgebra
    Subsingleton (((ArtinAllFields.OperatorCalculus.tens g).cx.obj Q).homology (j + 1)) ↔
      ∀ y : K ⊗[R] Q.X (j + 1), (Q.d (j + 1) (j + 1 + 1)).hom.baseChange K y = 0 →
        y ∈ LinearMap.range ((Q.d j (j + 1)).hom.baseChange K) := by
  let := g.toAlgebra
  rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

end ArtinAllFieldsProofs.InducedTowerSupport.LocalContractions
