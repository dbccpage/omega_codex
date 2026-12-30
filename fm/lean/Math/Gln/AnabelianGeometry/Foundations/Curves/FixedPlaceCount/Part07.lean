import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.OrbitCounting
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceFibres
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceStabilisers
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceCountPart07

open B GeometricTowerFields GeometricPlaceAction PlaceRestrictionFrobenius PlaceBelowConstantExt

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
  (h1 : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)

theorem exists_const_eq_frobenius_pow_apply (ph0 : HE.GK K) (q m : ℕ) (hph : ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ q)
    (c : kk p K) : ∃ c2 : kk p K, (ph0 ^ m) (c : HE.Cl K) = c2 :=
  ⟨c ^ (q ^ m), by rw [FrobeniusPlaceStabilizer.galois_pow_apply_constant_eq_pow ph0 q hph m c]; simp⟩

include h1 in
theorem cnt_v (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : B.IsFunField ka K) {Γ : Type} [Group Γ] [Fintype Γ] {lift : Γ → HE.GK K}
    (hD : Dat (p := p) L' Γ lift) (U : Subgroup (HE.GK K)) (hU : ∀ u ∈ U, ∀ a ∈ L', u a = a)
    (hls : ∀ σ ∈ HE.barPart p ⊤, ∃ γ, (lift γ)⁻¹ * σ ∈ U) (ph0 : HE.GK K) (m : ℕ) (hm : 1 ≤ m)
    (hk1 : ∀ a ∈ L', (ph0 ^ m) a ∈ L') (hk2 : ∀ a ∈ L', ∃ b ∈ L', (ph0 ^ m) b = a)
    (hph : ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka)
    (hkeep : ∀ γ, ∀ a ∈ L', (lift γ * ph0 ^ m) a ∈ L') (v : B.HPlace ka K) (hv : v.deg ∣ m) :
    ∑ γ : Γ, {x : HPlace (kk p K) L' | x.1.comap (algebraMap K L') = v.1 ∧
      x.1.comap (restrictAutToStableSubfield L' (lift γ * ph0 ^ m) (hkeep γ)) = x.1}.ncard = v.deg * Fintype.card Γ := by
  classical
  let _ := geometricPlaceAction₂ L' h1 hD
  have hLL := GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1
  have hφc := exists_const_eq_frobenius_pow_apply ph0 (Nat.card ka) m hph
  set Φ := Phi L' (ph0 ^ m) hk1 hk2 hφc h1 with hΦ
  set Yv : Set (ValuationSubring (LL p K)) :=
    Subtype.val '' {y : HPlace (kk p K) (LL p K) | piK p K y = v.1} with hYvd
  obtain ⟨-, exists_place_above₆⟩ := PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
  have hdeg1 : 1 ≤ v.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK v
  have hdF := PlaceFiberCount.residueDegree_eq_place_deg ka K v hdeg1
  have hvt : v.1 ≠ ⊤ := v.2.2
  obtain ⟨hfin, hcard, -⟩ := exists_place_above₆ v.1 hvt
  have hYv : Yv.Finite := hfin.image _
  have hYn : Yv.ncard = v.deg := by
    rw [hYvd, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hcard.trans hdF
  have hmemY : ∀ x : HPlace (kk p K) L', prj L' hLL x ∈ Yv ↔ x.1.comap (algebraMap K L') = v.1 := by
    intro x; constructor
    · rintro ⟨y, hy, hyx⟩
      have : yP L' h1 x = y := Subtype.ext (by rw [yP_val_eq_prj]; exact hyx.symm)
      rw [← piK_yP_eq_comap L' h1, this]; exact hy
    · intro hx
      exact ⟨yP L' h1 x, by show piK p K (yP L' h1 x) = v.1; rw [piK_yP_eq_comap]; exact hx, rfl⟩
  have htr : ∀ x x' : HPlace (kk p K) L', prj L' hLL x ∈ Yv → prj L' hLL x = prj L' hLL x' →
      ∃ g : Γ, g • x = x' := by
    intro x x' _ he
    obtain ⟨γ, hγ⟩ := FunctionFieldLFunctionRoots.liftsTransitiveOnValuationRings_holds p K L' hLL Γ lift U hU hls x.1 x'.1 he
    refine ⟨γ, Subtype.ext ?_⟩
    ext b
    show b ∈ (pl L' h1 hD γ x).1 ↔ b ∈ x'.1
    rw [mem_place_restrictedAut_aux]
    refine hγ _ _ ?_
    rw [coe_restrictAut_apply, ← hD.2.1 _ _ _ b.2, mul_inv_cancel, hD.2.2.1 _ b.2]
  have hsurj : ∀ y ∈ Yv, ∃ x, prj L' hLL x = y := by
    rintro y ⟨y0, -, rfl⟩
    exact exists_of_prj L' h1 y0
  have hφL : ∀ a : LL p K, (ph0 ^ m) (a : HE.Cl K) ∈ LL p K :=
    FrobeniusPlaceStabilizer.aut_apply_mem_compositum (ph0 ^ m) (Nat.card ka ^ m)
      (FrobeniusPlaceStabilizer.galois_pow_apply_constant_eq_pow ph0 _ hph m)
  have hSt := FrobeniusPlaceStabilizer.holds_of_fib PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
    ph0 hph m hm
  have hΦπ : ∀ z, prj L' hLL z ∈ Yv → prj L' hLL (Φ z) = prj L' hLL z := by
    intro z hz
    refine prj_Phi L' (ph0 ^ m) hk1 hk2 hφc h1 hLL hφL z ?_
    have hz' := (hmemY z).1 hz
    have hd : EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K (yP L' h1 z)) ∣ m := by
      rw [piK_yP_eq_comap, hz', hdF]; exact hv
    exact (hSt (yP L' h1 z)).2 hd
  have key := FiberStabilizerCount.count Φ (Phi_inj L' (ph0 ^ m) hk1 hk2 hφc h1) (prj L' hLL)
    (fun g x => proj_place_frobenius_aux L' h1 hD hLL g x) Yv hYv htr hsurj hΦπ
  rw [hYn] at key
  rw [← key]
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [hmemY, fix_eq L' h1 hD (ph0 ^ m) hk1 hk2 hφc γ (hkeep γ) x]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, Subtype.ext b⟩
  · rintro ⟨a, b⟩; exact ⟨a, congrArg Subtype.val b⟩

end FixedPlaceCountPart07
end G
end PadicSections
