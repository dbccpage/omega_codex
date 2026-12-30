import Mathlib

namespace PadicSections.G.HR

structure residueMapData (K L : Type) [Field K] [Field L] where
  S : Subring K
  Φ : K → L
  map_one : Φ 1 = 1
  map_add : ∀ x ∈ S, ∀ y ∈ S, Φ (x + y) = Φ x + Φ y
  map_mul : ∀ x ∈ S, ∀ y ∈ S, Φ (x * y) = Φ x * Φ y
  inv_mem : ∀ x ∈ S, Φ x ≠ 0 → x⁻¹ ∈ S
  val : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S
  surj : ∀ y : L, ∃ x ∈ S, Φ x = y

namespace residueMapData

variable {K L F : Type} [Field K] [Field L] [Field F] (D : residueMapData K L)

theorem map_zero' : D.Φ 0 = 0 := by
  have h := D.map_add 0 D.S.zero_mem 0 D.S.zero_mem
  simp only [add_zero] at h
  linear_combination -h

theorem map_neg' (x : K) (hx : x ∈ D.S) : D.Φ (-x) = - D.Φ x := by
  have h := D.map_add x hx (-x) (D.S.neg_mem hx)
  rw [add_neg_cancel, D.map_zero'] at h
  linear_combination -h

theorem ne_zero_of (x : K) (h : D.Φ x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h D.map_zero'

theorem map_inv' (x : K) (hx : x ∈ D.S) (h : D.Φ x ≠ 0) : D.Φ x⁻¹ = (D.Φ x)⁻¹ := by
  have h1 := D.map_mul x hx x⁻¹ (D.inv_mem x hx h)
  rw [mul_inv_cancel₀ (D.ne_zero_of x h), D.map_one] at h1
  exact (inv_eq_of_mul_eq_one_right h1.symm).symm

theorem val' (x : K) : x ∈ D.S ∨ (x⁻¹ ∈ D.S ∧ D.Φ x⁻¹ = 0) := by
  rcases D.val x with hx | hx
  · exact Or.inl hx
  · by_cases h : D.Φ x⁻¹ = 0
    · exact Or.inr ⟨hx, h⟩
    · left
      have := D.inv_mem x⁻¹ hx h
      rwa [inv_inv] at this

def toValuationSubring₂ : ValuationSubring K :=
  { toSubring := D.S, mem_or_inv_mem' := D.val }

theorem mem_toValuationSubring_iff_mem_S (x : K) : x ∈ D.toValuationSubring₂ ↔ x ∈ D.S := Iff.rfl

def hom : D.toValuationSubring₂ →+* L where
  toFun x := D.Φ x
  map_one' := D.map_one
  map_mul' x y := D.map_mul _ x.2 _ y.2
  map_zero' := D.map_zero'
  map_add' x y := D.map_add _ x.2 _ y.2

theorem isUnit_iff (x : D.toValuationSubring₂) : IsUnit x ↔ D.Φ x ≠ 0 := by
  constructor
  · intro h
    exact (h.map D.hom).ne_zero
  · intro h
    have hx0 := D.ne_zero_of _ h
    refine ⟨⟨x, ⟨(x : K)⁻¹, D.inv_mem _ x.2 h⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
    · show (x : K)⁻¹ * (x : K) = 1
      exact inv_mul_cancel₀ hx0

theorem ker_eq : RingHom.ker D.hom = IsLocalRing.maximalIdeal D.toValuationSubring₂ := by
  ext x
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, D.isUnit_iff, not_not]
  rfl

theorem hom_surj : Function.Surjective D.hom := by
  intro y
  obtain ⟨x, hx, rfl⟩ := D.surj y
  exact ⟨⟨x, hx⟩, rfl⟩

noncomputable def resEquiv : IsLocalRing.ResidueField D.toValuationSubring₂ ≃+* L :=
  (Ideal.quotEquivOfEq D.ker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective D.hom_surj)

theorem resEquiv_apply (x : K) (hx : x ∈ D.toValuationSubring₂) :
    D.resEquiv (IsLocalRing.residue D.toValuationSubring₂ ⟨x, hx⟩) = D.Φ x := rfl

theorem exists_unit (x : K) (hx : x ∈ D.S) (h : D.Φ x ≠ 0) :
    ∃ u : D.toValuationSubring₂.unitGroup, ((u : Kˣ) : K) = x := by
  have hu : IsUnit (⟨x, hx⟩ : D.toValuationSubring₂) := (D.isUnit_iff _).2 h
  refine ⟨D.toValuationSubring₂.unitGroupMulEquiv.symm hu.unit, ?_⟩
  rw [ValuationSubring.coe_unitGroupMulEquiv_symm_apply]
  rfl

def compositeSubring (W : residueMapData L F) : Subring K where
  carrier := {x | x ∈ D.S ∧ D.Φ x ∈ W.S}
  mul_mem' := fun {a b} ha hb => ⟨D.S.mul_mem ha.1 hb.1, by
    rw [D.map_mul a ha.1 b hb.1]; exact W.S.mul_mem ha.2 hb.2⟩
  one_mem' := ⟨D.S.one_mem, by rw [D.map_one]; exact W.S.one_mem⟩
  add_mem' := fun {a b} ha hb => ⟨D.S.add_mem ha.1 hb.1, by
    rw [D.map_add a ha.1 b hb.1]; exact W.S.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨D.S.zero_mem, by rw [D.map_zero']; exact W.S.zero_mem⟩
  neg_mem' := fun {a} ha => ⟨D.S.neg_mem ha.1, by rw [D.map_neg' a ha.1]; exact W.S.neg_mem ha.2⟩

theorem mem_compositeSubring (W : residueMapData L F) (x : K) : x ∈ D.compositeSubring W ↔ x ∈ D.S ∧ D.Φ x ∈ W.S := Iff.rfl

def comp (W : residueMapData L F) : residueMapData K F where
  S := D.compositeSubring W
  Φ := fun x => W.Φ (D.Φ x)
  map_one := by rw [D.map_one, W.map_one]
  map_add x hx y hy := by rw [D.map_add x hx.1 y hy.1, W.map_add _ hx.2 _ hy.2]
  map_mul x hx y hy := by rw [D.map_mul x hx.1 y hy.1, W.map_mul _ hx.2 _ hy.2]
  inv_mem x hx h := by
    have hg : D.Φ x ≠ 0 := fun h0 => h (by rw [h0, W.map_zero'])
    refine ⟨D.inv_mem x hx.1 hg, ?_⟩
    rw [D.map_inv' x hx.1 hg]
    exact W.inv_mem _ hx.2 h
  val x := by
    rcases D.val' x with hx | hx
    · by_cases hg : D.Φ x = 0
      · exact Or.inl ⟨hx, by rw [hg]; exact W.S.zero_mem⟩
      · rcases W.val (D.Φ x) with hw | hw
        · exact Or.inl ⟨hx, hw⟩
        · exact Or.inr ⟨D.inv_mem x hx hg, by rw [D.map_inv' x hx hg]; exact hw⟩
    · exact Or.inr ⟨hx.1, by rw [hx.2]; exact W.S.zero_mem⟩
  surj y := by
    obtain ⟨w, hw, rfl⟩ := W.surj y
    obtain ⟨x, hx, rfl⟩ := D.surj w
    exact ⟨x, ⟨hx, hw⟩, rfl⟩

theorem comp_S (W : residueMapData L F) (x : K) : x ∈ (D.comp W).S ↔ x ∈ D.S ∧ D.Φ x ∈ W.S := Iff.rfl

theorem comp_Φ (W : residueMapData L F) (x : K) : (D.comp W).Φ x = W.Φ (D.Φ x) := rfl

end residueMapData

end PadicSections.G.HR
