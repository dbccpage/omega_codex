import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.DescentAtP
open LocalCorrespondence (lf WD)

theorem exists_small {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ t : v.adicCompletion F, t ≠ 0 ∧ ‖t‖ < 1 := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨FinitePlace.embedding v (algebraMap (𝓞 F) F z), ?_, (FinitePlace.norm_lt_one_iff_mem F v z).2 hz⟩
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hz0)

@[instance_reducible]
def nontriviallyNormedFieldStructure {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    NontriviallyNormedField (v.adicCompletion F) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨t, h0, h1⟩ := exists_small v
    exact ⟨t, h0, h1.ne⟩)

section inv
variable {x y z : LocalCorrespondence.LF}

theorem ext_surj (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  intro c
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 h c
  exact ⟨a, by rwa [Algebra.smul_def, mul_one] at ha⟩

def feq (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : x.K ≃+* y.K :=
  RingEquiv.ofBijective e.f ⟨e.f.injective, ext_surj e h⟩

theorem cont_symm (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : Continuous (feq e h).symm := by
  letI : NontriviallyNormedField x.K := nontriviallyNormedFieldStructure x.v
  let _ := e.f.toAlgebra
  have : FiniteDimensional x.K y.K := Module.finite_of_finrank_eq_succ h
  let L : y.K →ₗ[x.K] x.K :=
    { toFun := (feq e h).symm
      map_add' := map_add _
      map_smul' := fun a b => by
        apply (feq e h).injective
        simp only [RingEquiv.apply_symm_apply, map_mul, RingHom.id_apply, Algebra.smul_def]
        rfl }
  have : ContinuousSMul x.K y.K := ⟨by
    show Continuous fun p : x.K × y.K => e.f p.1 * p.2
    exact (e.cont.comp continuous_fst).mul continuous_snd⟩
  exact L.continuous_of_finiteDimensional

theorem deg_of_surj (e : LocalCorrespondence.Ext x y) (h : Function.Surjective e.f) : e.deg = 1 := by
  let _ := e.f.toAlgebra
  show Module.finrank x.K y.K = 1
  refine (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).2 fun c => ?_
  obtain ⟨a, rfl⟩ := h c
  exact ⟨a, by rw [Algebra.smul_def, mul_one]; rfl⟩

def extInv (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : LocalCorrespondence.Ext y x where
  f := (feq e h).symm.toRingHom
  cont := cont_symm e h
  b := e.b.symm
  comm a := by
    apply e.b.injective
    rw [RingEquiv.apply_symm_apply, e.comm]
    congr 1
    exact ((feq e h).apply_symm_apply a).symm

theorem extInv_deg (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : (extInv e h).deg = 1 :=
  deg_of_surj _ (feq e h).symm.surjective

theorem extInv_f (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) (a : x.K) : (extInv e h).f (e.f a) = a :=
  (feq e h).symm_apply_apply a

theorem extInv_im (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) {g : x.W} {g' : y.W} (hg : e.Im g' g) :
    (extInv e h).Im g g' := fun c => by
  show e.b.symm (g'.1.1 c) = g.1.1 (e.b.symm c)
  apply e.b.injective
  rw [RingEquiv.apply_symm_apply, hg, RingEquiv.apply_symm_apply]

theorem im_of_inv (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) {a : x.W} {b : y.W} (hi : (extInv e h).Im a b) : e.Im b a :=
  fun z => by
    have := hi (e.b z)
    change e.b.symm (b.1.1 (e.b z)) = a.1.1 (e.b.symm (e.b z)) at this
    rw [RingEquiv.symm_apply_apply] at this
    rw [← this, RingEquiv.apply_symm_apply]

theorem isRes_inv (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) {n : ℕ} {V : WD x n} {U : WD y n}
    (hr : WD.IsRes e V U) : WD.IsRes (extInv e h) U V := by
  obtain ⟨X, hN, hρ⟩ := hr
  have e1 : (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e2 : X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, B * X.val = X.val * A →
      A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * B := fun A B hAB => by
    calc A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * (X.val * A) * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
      _ = (X⁻¹ : GL (Fin n) ℂ).val * B := by
          rw [← hAB, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]
  exact ⟨X⁻¹, conj _ _ hN, fun a b hi => conj _ _ (hρ b a (im_of_inv e h hi))⟩

theorem isRes_of_inv (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) {n : ℕ} {V : WD x n} {U : WD y n}
    (hr : WD.IsRes (extInv e h) U V) : WD.IsRes e V U := by
  obtain ⟨X, hN, hρ⟩ := hr
  have e1 : (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e2 : X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, B * X.val = X.val * A →
      A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * B := fun A B hAB => by
    calc A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * (X.val * A) * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
      _ = (X⁻¹ : GL (Fin n) ℂ).val * B := by
          rw [← hAB, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]
  exact ⟨X⁻¹, conj _ _ hN, fun b a hi => conj _ _ (hρ a b (extInv_im e h hi))⟩

def extComp (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e.f.comp j.f
  cont := e.cont.comp j.cont
  b := j.b.trans e.b
  comm a := by
    show e.b (j.b (algebraMap _ _ a)) = algebraMap _ _ (e.f (j.f a))
    rw [j.comm, e.comm]

theorem isRes_comp (hS : LocalCorrespondence.LocalDataNonempty) (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) {n : ℕ} {V : WD x n}
    {V' : WD y n} {U : WD z n} (h1 : WD.IsRes j V V') (h2 : WD.IsRes e V' U) : WD.IsRes (extComp j e) V U := by
  obtain ⟨X, hXN, hXρ⟩ := h1
  obtain ⟨Y, hYN, hYρ⟩ := h2
  refine ⟨Y * X, ?_, fun g'' g hg => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYN, Matrix.mul_assoc, hXN, Matrix.mul_assoc]
  · obtain ⟨g', hg'⟩ := (hS.2.1 y z e g'').exists
    have hj : j.Im g' g := fun c => by
      apply e.b.injective
      rw [hg' (j.b c)]
      exact hg c
    rw [Units.val_mul, ← Matrix.mul_assoc, hYρ g'' g' hg', Matrix.mul_assoc, hXρ g' g hj, Matrix.mul_assoc]

theorem extComp_deg (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) (hj : j.deg = 1) (he : e.deg = 1) :
    (extComp j e).deg = 1 :=
  deg_of_surj _ ((ext_surj e he).comp (ext_surj j hj))

theorem extComp_f (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) (a : x.K) : (extComp j e).f a = e.f (j.f a) := rfl

end inv
end ArtinGaloisProofs.DescentAtP
