import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SurfaceGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂

@[ext] structure Heisenberg (n : ℕ) where
  x : ZMod n
  y : ZMod n
  z : ZMod n

namespace Heisenberg
variable {n : ℕ}

@[simps] instance instMul : Mul (Heisenberg n) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
@[simps] instance instOne : One (Heisenberg n) := ⟨⟨0, 0, 0⟩⟩
@[simps] instance instInv : Inv (Heisenberg n) := ⟨fun a => ⟨-a.x, -a.y, a.x * a.y - a.z⟩⟩

instance instGroup : Group (Heisenberg n) :=
  .ofLeftAxioms (fun a b c => by ext <;> simp <;> ring) (fun a => by ext <;> simp)
    fun a => by ext <;> simp

instance instFiniteOfNeZeroNat [NeZero n] : Finite (Heisenberg n) :=
  .of_surjective (fun a : ZMod n × ZMod n × ZMod n => ⟨a.1, a.2.1, a.2.2⟩) fun a => ⟨(a.x, a.y, a.z), rfl⟩

@[simps] def central : Multiplicative (ZMod n) →* Heisenberg n where
  toFun c := ⟨0, 0, c.toAdd⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

theorem conj_central (a : Heisenberg n) (c : Multiplicative (ZMod n)) :
    a * central c * a⁻¹ = central c :=
  mul_inv_eq_of_eq_mul <| by ext <;> simp [add_comm]

theorem exists_hom [NeZero n] {G : Type} [Group G] [TopologicalSpace G] {g r : ℕ} {a b : Fin g → G}
    {c : Fin r → G} (h : IsType a b c) (hg : g ≠ 0) (e : Fin r → Multiplicative (ZMod n)) :
    ∃ t : G →* Heisenberg n, IsLocallyConstant t ∧ ∀ j, t (c j) = central (e j) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  obtain ⟨t, ⟨ht, -, -, hc⟩, -⟩ := h.2 (Heisenberg n) (Fin.cons ⟨1, 0, 0⟩ 1)
    (Fin.cons ⟨0, -(List.ofFn e).prod.toAdd, 0⟩ 1) (central ∘ e) <| by
      rw [rel, ← List.map_ofFn (f := e), ← map_list_prod]
      ext <;> simp
  exact ⟨t, ht, congrFun hc⟩

end Heisenberg

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
