import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.AlgebraicClosureCase
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.TransportStatement

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

def trA {K Om : Type} [Field K] [Field Om] [Algebra K Om] (φ : Om ≃ₐ[K] AlgebraicClosure K) (l : ℕ) :
    ((AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → ZMod l) ≃ₗ[ZMod l] ((Om ≃ₐ[K] Om) → ZMod l) where
  toFun ka g := ka (φ.autCongr g)
  invFun ka g := ka (φ.autCongr.symm g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ka := funext fun g => congrArg ka (MulEquiv.apply_symm_apply _ _)
  right_inv ka := funext fun g => congrArg ka (MulEquiv.symm_apply_apply _ _)

theorem kummerDescription_of_transport (hT : KummerCharacterTransport.ClosureIsomorphismTransport) : KummerDescription := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om _ _ ep y ga hG
  haveI : IsAlgClosure K Om := ⟨hG.1.1, hG.1.2.1⟩
  let φ : Om ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K Om (AlgebraicClosure K)
  let io1 : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod 1 :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  have hG' := (hT p kk K Om φ om (Nat.card kk ^ n) 1 io1 ep y ga).2.2 b hG
  obtain ⟨L1, fL1, aL1, ι, y', s, hOD, hrest⟩ :=
    KummerConstantField.core_cl p kk K hK om n hn b hb (fun x => ep (φ.symm x)) (φ y) (φ.autCongr ga) hG'
  refine ⟨L1, fL1, aL1, ι, y', s, hOD, fun hd => ?_⟩
  obtain ⟨l₀, hl₀⟩ := hrest hd
  refine ⟨l₀, fun l hl hll hl1 io => ?_⟩
  obtain ⟨M0', h0', hM0', e', he', hre', hPe'⟩ := hl₀ l hl hll hl1 io
  obtain ⟨hHH, hPh, -⟩ := hT p kk K Om φ om (Nat.card kk ^ n) l io ep y ga
  set A := trA φ l with hA
  have hAs : ∀ ka g, A.symm ka g = ka (φ.autCongr.symm g) := fun _ _ => rfl
  have hAa : ∀ ka g, A ka g = ka (φ.autCongr g) := fun _ _ => rfl
  have hPhA : ∀ x, A.symm (TwistedConjugationOperator om io ep y ga x) =
      TwistedConjugationOperator om io (fun x => ep (φ.symm x)) (φ y) (φ.autCongr ga) (A.symm x) := by
    intro x
    have h1 := hPh (A.symm x)
    have h2 : (fun g => A.symm x (φ.autCongr g)) = x := funext fun g => by
      rw [hAs, MulEquiv.symm_apply_apply]
    rw [h2] at h1
    rw [h1]
    funext g
    rw [hAs, MulEquiv.apply_symm_apply]
  set M0 := M0'.map (A : ((AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → ZMod l) →ₗ[ZMod l] ((Om ≃ₐ[K] Om) → ZMod l)) with hM0
  have hmem : ∀ x, x ∈ M0 ↔ A.symm x ∈ M0' := fun x => Submodule.mem_map_equiv (p := M0') (e := A)
  have h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0 := fun x hx => by
    rw [hmem] at hx ⊢
    rw [hPhA]
    exact h0' _ hx
  have hcoe : (M0 : Set ((Om ≃ₐ[K] Om) → ZMod l)) = ContinuousModLCharacterSet om io ep y ∅ := by
    ext x
    rw [SetLike.mem_coe, hmem, ← SetLike.mem_coe, hM0']
    have h1 := (hHH ∅ (A.symm x))
    have h2 : (fun g => A.symm x (φ.autCongr g)) = x := funext fun g => by
      rw [hAs, MulEquiv.symm_apply_apply]
    rw [h2] at h1
    exact h1.symm
  let f : M0 →+ M0' :=
    { toFun := fun x => ⟨A.symm (x : (Om ≃ₐ[K] Om) → ZMod l), (hmem x).1 x.2⟩
      map_zero' := Subtype.ext (map_zero A.symm)
      map_add' := fun a b => Subtype.ext (map_add A.symm (a : (Om ≃ₐ[K] Om) → ZMod l) b) }
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (A.symm.injective (by simpa [f] using congrArg Subtype.val h))
  have hfs : Function.Surjective f := fun z =>
    ⟨⟨A z, (hmem _).2 (by rw [LinearEquiv.symm_apply_apply]; exact z.2)⟩,
      Subtype.ext (LinearEquiv.symm_apply_apply A z)⟩
  refine ⟨M0, h0, hcoe, e'.comp f, he'.comp hf, ?_, fun x => ?_⟩
  · rw [AddMonoidHom.coe_comp, Set.range_comp, hfs.range_eq, Set.image_univ, hre']
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hPe']
    congr 1
    apply Subtype.ext
    exact hPhA x

end LFunctionModPrime
end G
end PadicSections
