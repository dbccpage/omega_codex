import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Character
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem fixes_fixedField_ker_of_char_eq_one (H : Subgroup (towerGaloisGroup₂ k L A l S))
    {n : ℕ} (ch : H →* Multiplicative (ZMod n)) (g : H)
    (hg : ch g = 1) (m : IntermediateField.fixedField (ch.ker.map H.subtype)) :
    (g : towerGaloisGroup₂ k L A l S) (m : twT k L A l S) = m :=
  ((IntermediateField.mem_fixedField_iff _ _).mp m.2) g ⟨g, hg, rfl⟩

theorem char_eq_one_of_fixes_fixedField_ker (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    {n : ℕ} (ch : H →* Multiplicative (ZMod n)) (hker : IsOpen (ch.ker : Set H)) (g : H)
    (hg : ∀ m : IntermediateField.fixedField (ch.ker.map H.subtype),
      (g : towerGaloisGroup₂ k L A l S) (m : twT k L A l S) = m) : ch g = 1 := by
  have := isGalois_proLTower k L A l S
  set N' := ch.ker.map H.subtype with hN'
  have hop : IsOpen (N' : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [hN', Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hker
  have hfix := InfiniteGalois.fixingSubgroup_fixedField ⟨N', Subgroup.isClosed_of_isOpen N' hop⟩
  have hmem : (g : towerGaloisGroup₂ k L A l S) ∈ (IntermediateField.fixedField N').fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => hg ⟨x, hx⟩
  rw [hfix] at hmem
  obtain ⟨g', hg', he⟩ := hmem
  have : g' = g := Subtype.ext he
  rw [← this]; exact hg'

def kerFixedFieldEvalHom (H : Subgroup (towerGaloisGroup₂ k L A l S)) {n : ℕ} (ch : H →* Multiplicative (ZMod n))
    (g : H) : IntermediateField.fixedField (ch.ker.map H.subtype) →* twT k L A l S where
  toFun m := (g : towerGaloisGroup₂ k L A l S) (m : twT k L A l S)
  map_one' := by simp
  map_mul' a b := by simp

theorem exists_resolvent_eigenvector_tower_of_isOpen_ker (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (ch : H →* Multiplicative (ZMod (l ^ c))) (hker : IsOpen (ch.ker : Set H)) :
    ∃ y : twT k L A l S, y ≠ 0 ∧ ∀ h : H, (h : towerGaloisGroup₂ k L A l S) y =
      algebraMap L _ (algebraMap k L (z c)) ^ (Multiplicative.toAdd (ch h)).val * y := by
  classical
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hζ := isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c
  set ζ := algebraMap L (twT k L A l S) (algebraMap k L (z c)) with hζdef
  let R := ch.range
  have : Fintype R := Fintype.ofFinite R
  have hrep : ∀ r : R, ∃ h : H, ch h = r := fun r => r.2
  let rep : R → H := fun r => (hrep r).choose
  have hrep' : ∀ r, ch (rep r) = r := fun r => (hrep r).choose_spec
  let M := IntermediateField.fixedField (ch.ker.map H.subtype)
  let φ : R → (M →* twT k L A l S) := fun r => kerFixedFieldEvalHom H ch (rep r)
  have hinj : Function.Injective φ := by
    intro r r' hrr
    have h1 : ch ((rep r)⁻¹ * rep r') = 1 := by
      apply char_eq_one_of_fixes_fixedField_ker H hH ch hker
      intro m
      have e : (rep r : towerGaloisGroup₂ k L A l S) m = (rep r' : towerGaloisGroup₂ k L A l S) m :=
        DFunLike.congr_fun hrr m
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
      rw [← e]
      exact AlgEquiv.symm_apply_apply _ _
    rw [map_mul, map_inv, hrep', hrep', inv_mul_eq_one] at h1
    exact Subtype.ext h1
  have hLI := (linearIndependent_monoidHom M (twT k L A l S)).comp φ hinj
  let cf : R → twT k L A l S := fun r =>
    ζ ^ (Multiplicative.toAdd ((r : Multiplicative (ZMod (l ^ c)))⁻¹)).val
  have hcf : ∀ r, cf r ≠ 0 := fun r => pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))
  obtain ⟨m, hm⟩ : ∃ m : M, ∑ r, cf r * φ r m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ r, cf r • ((φ r : M →* twT k L A l S) : M → twT k L A l S) = 0 := by
      funext m
      simpa [Finset.sum_apply] using hcon m
    obtain ⟨r0⟩ : Nonempty R := ⟨⟨1, one_mem _⟩⟩
    exact hcf r0 (Fintype.linearIndependent_iff.mp hLI cf hsum r0)
  refine ⟨_, hm, fun h => ?_⟩
  let a : R := ⟨ch h, MonoidHom.mem_range.mpr ⟨h, rfl⟩⟩
  have hmove : ∀ r : R, (h : towerGaloisGroup₂ k L A l S) (φ r m) = φ (a * r) m := by
    intro r
    have hg : ch ((rep (a * r))⁻¹ * h * rep r) = 1 := by
      rw [map_mul, map_mul, map_inv, hrep', hrep']
      show ((ch h * (r : Multiplicative (ZMod (l ^ c)))))⁻¹ * ch h * r = 1
      rw [mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
    have e := fixes_fixedField_ker_of_char_eq_one H ch _ hg m
    have e2 := congrArg (fun x => (rep (a * r) : towerGaloisGroup₂ k L A l S) x) e
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply] at e2
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at e2
    exact e2
  have hcoef : ∀ r : R, cf r = ζ ^ (Multiplicative.toAdd (ch h)).val * cf (a * r) := by
    intro r
    simp only [cf]
    rw [← primitiveRoot_pow_val_add hζ, ← toAdd_mul]
    congr 3
    show _ = ch h * (ch h * (r : Multiplicative (ZMod (l ^ c))))⁻¹
    rw [mul_inv_rev, mul_comm (r : Multiplicative (ZMod (l ^ c)))⁻¹, ← mul_assoc, mul_inv_cancel,
      one_mul]
  have hfixc : ∀ r : R, (h : towerGaloisGroup₂ k L A l S) (cf r) = cf r := by
    intro r; simp only [cf, hζdef, map_pow, tower_aut_fixes_const]
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun r => ?_)
  rw [map_mul, hmove, hfixc, hcoef r, Equiv.coe_mulLeft]
  ring

end G
end PadicSections

end
