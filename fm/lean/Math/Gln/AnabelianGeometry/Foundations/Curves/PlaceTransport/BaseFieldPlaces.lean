import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace BaseFieldIsoTransport

open B

variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
  (φ : k ≃+* k') (hc : ∀ x, algebraMap k L x = algebraMap k' L (φ x))

include hc in
theorem hc' (y : k') : algebraMap k' L y = algebraMap k L (φ.symm y) := by
  rw [hc, RingEquiv.apply_symm_apply]

include hc in
theorem range_eq : Set.range (algebraMap k L) = Set.range (algebraMap k' L) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨φ x, (hc x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨φ.symm x, (hc' φ hc x).symm⟩

def hpTo (V : HPlace k' L) : HPlace k L :=
  ⟨V.1, fun c => by rw [hc]; exact V.2.1 _, V.2.2⟩

def hpOf (V : HPlace k L) : HPlace k' L :=
  ⟨V.1, fun c => by rw [hc' φ hc]; exact V.2.1 _, V.2.2⟩

def hpEquiv : HPlace k' L ≃ HPlace k L where
  toFun := hpTo φ hc
  invFun := hpOf φ hc
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hpEquiv_val (V : HPlace k' L) : (hpEquiv φ hc V).1 = V.1 := rfl

include hc in
theorem mem_adjoin_iff (s : Set L) (y : L) :
    y ∈ IntermediateField.adjoin k s ↔ y ∈ IntermediateField.adjoin k' s := by
  rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, range_eq φ hc]

include hc in
theorem adjoin_top_iff (s : Set L) :
    IntermediateField.adjoin k s = ⊤ ↔ IntermediateField.adjoin k' s = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro y _
    exact (mem_adjoin_iff φ hc s y).1 (h ▸ IntermediateField.mem_top)
  · intro h
    rw [eq_top_iff]
    intro y _
    exact (mem_adjoin_iff φ hc s y).2 (h ▸ IntermediateField.mem_top)

include hc in
theorem comp_eq : (algebraMap k' L).comp φ.toRingHom = (RingHom.id L).comp (algebraMap k L) := by
  ext x
  simp [hc]

include hc in
theorem isAlgebraic_iff (a : L) : IsAlgebraic k a ↔ IsAlgebraic k' a :=
  (isAlgebraic_ringHom_iff_of_comp_eq φ (RingHom.id L) Function.injective_id (comp_eq φ hc)).symm

include hc in
theorem transcendental_iff (a : L) : Transcendental k a ↔ Transcendental k' a :=
  not_congr (isAlgebraic_iff φ hc a)

def adjEqv (s : Set L) : IntermediateField.adjoin k s ≃+* IntermediateField.adjoin k' s where
  toFun y := ⟨y.1, (mem_adjoin_iff φ hc s y.1).1 y.2⟩
  invFun y := ⟨y.1, (mem_adjoin_iff φ hc s y.1).2 y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

include hc in
theorem isAlg_adjoin_iff (s : Set L) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k s) L ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin k' s) L :=
  (Algebra.isAlgebraic_ringHom_iff_of_comp_eq (adjEqv φ hc s) (RingEquiv.refl L)
    (by ext y; rfl)).symm

include hc in
theorem isFunField_iff : IsFunField k L ↔ IsFunField k' L := by
  unfold IsFunField
  have h1 : (⊤ : IntermediateField k L).FG ↔ (⊤ : IntermediateField k' L).FG := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (adjoin_top_iff φ hc _).1 ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (adjoin_top_iff φ hc _).2 ht⟩
  rw [h1, range_eq φ hc]
  simp only [transcendental_iff φ hc, isAlg_adjoin_iff φ hc, isAlgebraic_iff φ hc]

def submoduleAlongBaseIso (P : Submodule k' L) : Submodule k L where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    have := P.smul_mem (φ c) hx
    rw [Algebra.smul_def] at this ⊢
    rw [hc]
    exact this

def submoduleAlongBaseIsoSymm (P : Submodule k L) : Submodule k' L where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    have := P.smul_mem (φ.symm c) hx
    rw [Algebra.smul_def] at this ⊢
    rw [hc' φ hc]
    exact this

include hc in
theorem span_eq (X : Set L) : (Submodule.span k X : Set L) = Submodule.span k' X := by
  apply Set.Subset.antisymm
  · exact (Submodule.span_le (p := submoduleAlongBaseIso φ hc (Submodule.span k' X))).2 Submodule.subset_span
  · exact (Submodule.span_le (p := submoduleAlongBaseIsoSymm φ hc (Submodule.span k X))).2 Submodule.subset_span

theorem rank_tr {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M']
    (j : M ≃+ M') (hj : ∀ (c : k) m, j (c • m) = φ c • j m) :
    Module.rank k M = Module.rank k' M' :=
  rank_eq_of_equiv_equiv φ j φ.bijective hj

theorem finrank_tr {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M']
    (j : M ≃+ M') (hj : ∀ (c : k) m, j (c • m) = φ c • j m) :
    Module.finrank k M = Module.finrank k' M' := by
  unfold Module.finrank
  rw [rank_tr φ j hj]

theorem fd_tr {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M']
    (j : M ≃+ M') (hj : ∀ (c : k) m, j (c • m) = φ c • j m) :
    FiniteDimensional k M ↔ FiniteDimensional k' M' := by
  show Module.Finite k M ↔ Module.Finite k' M'
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_tr φ j hj]

end BaseFieldIsoTransport
end G
end PadicSections
