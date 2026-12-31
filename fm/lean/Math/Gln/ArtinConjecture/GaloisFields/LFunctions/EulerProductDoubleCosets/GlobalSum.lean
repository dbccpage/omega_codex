import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.QuotientRestrictedProduct
set_option autoImplicit false
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)

theorem glob [inst : ∀ w, DecidableEq (LocalLevelQuotient Λ w)] (φ : ∀ w, LocalLevelQuotient Λ w → ℂ) (h1 : ∀ w ∉ Λ.S, φ w (o Λ w) = 1) (hs : ∀ w, Summable fun y => ‖φ w y‖)
    (hg : Summable fun j : PlaceOutsideS Λ => ∑' y, if y = oo Λ j then 0 else ‖φ j.1 y‖) :
    HasProd (fun j : PlaceOutsideS Λ => ∑' y, φ j.1 y) (∑' x : FinitelySupportedFamilies (oo Λ), ∏ᶠ j, φ j.1 (x.1 j)) ∧
    HasSum (fun a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => ∏ᶠ w, φ w (θ Λ a.out w))
      ((∏ w ∈ Λ.S, ∑' y, φ w y) * ∑' x : FinitelySupportedFamilies (oo Λ), ∏ᶠ j, φ j.1 (x.1 j)) := by
  have h1' : ∀ j : PlaceOutsideS Λ, φ j.1 (oo Λ j) = 1 := fun j => h1 j.1 j.2
  have hip := @ip (PlaceOutsideS Λ) (fun j => LocalLevelQuotient Λ j.1) (oo Λ) (fun j => inst j.1) (fun j => φ j.1) h1'
    (fun j => hs j.1) hg
  refine ⟨hip, ?_⟩
  have hA : HasSum (fun z : (∀ w : Λ.S, LocalLevelQuotient Λ w.1) => ∏ w, φ w.1 (z w)) (∏ w : Λ.S, ∑' y, φ w.1 y) :=
    fp (fun (w : Λ.S) y => φ w.1 y) (fun w => hs w.1)
  have hAn : Summable fun z : (∀ w : Λ.S, LocalLevelQuotient Λ w.1) => ‖∏ w, φ w.1 (z w)‖ := by
    have := (fp (fun (w : Λ.S) y => ‖φ w.1 y‖) (fun w => by simpa using hs w.1)).summable
    refine this.congr fun z => ?_
    exact (norm_prod _ _).symm
  have hBn : Summable fun x : FinitelySupportedFamilies (oo Λ) => ‖∏ᶠ j, φ j.1 (x.1 j)‖ :=
    @summable_norm_finprod (PlaceOutsideS Λ) (fun j => LocalLevelQuotient Λ j.1) (oo Λ) (fun j => inst j.1) (fun j => φ j.1) h1' (fun j => hs j.1) hg
  have hB : HasSum (fun x : FinitelySupportedFamilies (oo Λ) => ∏ᶠ j, φ j.1 (x.1 j)) (∑' x : FinitelySupportedFamilies (oo Λ), ∏ᶠ j, φ j.1 (x.1 j)) :=
    hBn.of_norm.hasSum
  have hm := summable_mul_of_summable_norm hAn hBn
  have hprod := hA.mul hB hm
  let e := Equiv.ofBijective (Θ Λ) (Θ_bij Λ)
  have he := (e.hasSum_iff).2 hprod
  have hv : (∏ w ∈ Λ.S, ∑' y, φ w y) = ∏ w : Λ.S, ∑' y, φ w.1 y :=
    (Finset.prod_coe_sort Λ.S (fun w => ∑' y, φ w y)).symm
  rw [hv]
  refine he.congr_fun ?_
  intro a; exact split Λ φ h1 a.out

end ArtinGaloisProofs.z6eul
