import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
namespace ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
open CategoryTheory ArtinAllFields.Ch Function

section
variable {R K Y Y' : Type} [CommRing R] [AddCommGroup K] [Module R K] [DifferentialGrading K] [AddCommGroup Y] [Module R Y] [DifferentialGrading Y]
  [AddCommGroup Y'] [Module R Y'] [DifferentialGrading Y']

theorem castDeg {m n : ℤ} {x : Y} (k : x ∈ DifferentialGrading.X m) (e : m = n) : x ∈ DifferentialGrading.X n := e ▸ k

theorem exists_inv (hK : IsDifferentialGraded R K) (hY : IsDifferentialGraded R Y) (hY' : IsDifferentialGraded R Y') [Module.Projective R Y'] (i : K →ₗ[R] Y) (r : Y →ₗ[R] Y')
    (hi : IsHom 0 i) (hr : IsHom 0 r) (inj : Injective i) (ex : Exact i r) (surj : Surjective r) (c : R)
    (z : Htpy R 0 (fun x : K => c • x) 0) :
    ∃ g : Y' →ₗ[R] Y, IsHom 0 g ∧ (∀ y, r (g y) = c • y) ∧ Htpy R 0 (fun x => g (r x)) (fun x => c • x) := by
  obtain ⟨h, dh, eh⟩ := z
  replace eh : ∀ x, c • x = d (h x) + h (d x) := fun x => by simpa using eh x
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property r (.id : Y' →ₗ[R] Y') surj
  replace hs₀ : ∀ y, r (s₀ y) = y := fun y => LinearMap.congr_fun hs₀ y
  obtain ⟨s, hs⟩ := hY'.exists_glue fun n => hY.part n ∘ₗ s₀
  have ds : ∀ {n y}, y ∈ DifferentialGrading.X n → s y ∈ DifferentialGrading.X n := fun {n y} m => by rw [hs n y m]; exact hY.part_mem n _
  have rs : ∀ y, r (s y) = y := fun y => hY'.induct (p := fun z => r (s z) = z) (fun n y m => by
    have e := hr.deg.map_part hY hY' n (s₀ y)
    simp only [hs n y m, LinearMap.comp_apply, add_zero, hs₀, hY'.part_self m] at e ⊢
    exact e) (fun x y a b => by simp only [map_add, a, b]) y
  have ri : ∀ k, r (i k) = 0 := fun k => ex.apply_apply_eq_zero k
  have hu : ∀ x, x - s (r x) ∈ LinearMap.range i := fun x => (ex _).1 (by rw [map_sub, rs, sub_self])
  obtain ⟨P, hP⟩ : ∃ P : Y →ₗ[R] K, ∀ x, i (P x) = x - s (r x) := by
    refine ⟨(LinearEquiv.ofInjective i inj).symm.toLinearMap ∘ₗ (LinearMap.id - s ∘ₗ r).codRestrict (LinearMap.range i) hu, fun x => ?_⟩
    exact congrArg Subtype.val ((LinearEquiv.ofInjective i inj).apply_symm_apply
      ((LinearMap.id - s ∘ₗ r).codRestrict (LinearMap.range i) hu x))
  have Pi' : ∀ k, P (i k) = k := fun k => inj (by rw [hP, ri, map_zero, sub_zero])
  have dP : ∀ {n x}, x ∈ DifferentialGrading.X n → P x ∈ DifferentialGrading.X n := fun {n x} m => by
    have k : i (P x) ∈ DifferentialGrading.X n := by rw [hP]; exact sub_mem m (ds (by simpa using hr.deg m))
    have e := hi.deg.map_part hK hY n (P x)
    simp only [add_zero, hY.part_self k] at e
    have : hK.part n (P x) = P x := inj e
    exact this ▸ hK.part_mem n _
  let D : Y →ₗ[R] Y := hY.dLin
  have hD : ∀ x, D x = d x := fun _ => rfl
  let g : Y' →ₗ[R] Y := c • s - i ∘ₗ h ∘ₗ P ∘ₗ D ∘ₗ s
  have hg : ∀ y, g y = c • s y - i (h (P (d (s y)))) := fun y => rfl
  have key : ∀ x, g (r x) - c • x = d (-i (h (P x))) + -i (h (P (d x))) := fun x => by
    have e := congrArg i (eh (P x))
    have e' : h (P (d (s (r x)))) = h (P (d x)) - h (d (P x)) := by
      have : s (r x) = x - i (P x) := by rw [hP, sub_sub_cancel]
      rw [this, map_sub, map_sub, hi.comm, Pi', map_sub]
    rw [map_smul, map_add, hP, ← hi.comm, smul_sub] at e
    rw [hg, e', map_sub, map_neg, ← sub_eq_zero]
    rw [← sub_eq_zero] at e
    rw [← neg_eq_zero, ← e]
    abel
  refine ⟨g, ⟨fun n y m => ?_, fun y => ?_⟩, fun y => ?_, ⟨-(i ∘ₗ h ∘ₗ P), fun n x m => ?_, fun x => key x⟩⟩
  · rw [hg, add_zero]
    refine sub_mem (hY.smul_mem c (ds m)) (castDeg (hi.deg (dh (dP (hY.d_mem (ds m))))) ?_)
    omega
  · obtain ⟨x, rfl⟩ := surj y
    rw [hr.comm]
    have a := congrArg d (key x)
    have b := key (d x)
    simp only [map_sub, map_add, map_neg, hY.d_smul, hY.dd, map_zero] at a b
    rw [sub_eq_iff_eq_add] at a b
    rw [a, b]
    abel
  · rw [hg, map_sub, map_smul, rs, ri, sub_zero]
  · exact neg_mem (castDeg (hi.deg (dh (dP m))) (by omega))

theorem isog (hK : IsDifferentialGraded R K) (hY : IsDifferentialGraded R Y) (hY' : IsDifferentialGraded R Y') [Module.Projective R Y'] (i : K →ₗ[R] Y) (r : Y →ₗ[R] Y')
    (hi : IsHom 0 i) (hr : IsHom 0 r) (inj : Injective i) (ex : Exact i r) (surj : Surjective r) (c : R)
    (z : Htpy R 0 (fun x : K => c • x) 0) : ArtinAllFields.EF.Sh.Isog c (hY.toHom hY' r) := by
  obtain ⟨g, hg, rg, H⟩ := exists_inv hK hY hY' i r hi hr inj ex surj c z
  refine ⟨hY'.toHom hY g, hY.homotopy hY H (fun j x => ?_) (fun j x => ?_), ⟨.ofEq ?_⟩⟩
  · exact (hY'.val_toHom hY hg _).trans (congrArg g (hY.val_toHom hY' hr x))
  · exact map_smul (hY.val j) c x
  · ext j x
    apply hY'.val_injective
    exact ((hY.val_toHom hY' hr _).trans (congrArg r (hY'.val_toHom hY hg x))).trans ((rg _).trans (map_smul (hY'.val j) c x).symm)
end

end ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
