import «003_LocalGlobal»
import «006_ComputationAndImplementation»

/-! Round-one reader findings. -/
namespace Recovered.Controls
open LocalGlobal Computation

/-- T_ctx_R. With no operations the universal relation is a congruence.
The extra partial context fails on false. The identity and this context
are even closed under composition, but the latter was not generated. -/
theorem extra_context :
    let d := fun _ : Bool => false
    let run := fun (extra x : Bool) => if extra && !x then none else some x
    (∀ x y, d x = d y) ∧
    (∀ x, run false x = some x) ∧
    (∀ a b x, (run a x).bind (run b) = run (a || b) x) ∧
    ¬ (∀ a, (run a false).isSome = (run a true).isSome) := by decide

/-- T_new_overlap(3). The images share a spurious label while the original
sets still intersect at zero, making a strict drop to zero impossible. -/
theorem gap_without_collapse :
    let q := fun i : Fin 3 => decide (i ≠ 0)
    let A := fun b : Bool => fun i : Fin 3 => i = 0 ∨ i = (if b then 1 else 2)
    (∃ i, ∀ b, A b i) ∧ InterOfImage q A (fun _ => True) true ∧
      ¬ ImageOfInter q A (fun _ => True) true := by
  unfold InterOfImage ImageOfInter
  decide

theorem collapse_iff {I Y Z : Type} (q : Y → Z) (A : I → Y → Prop)
    (empty : ¬ ∃ y, ∀ i, A i y) :
    (∃ z, InterOfImage q A (fun _ => True) z) ↔
      ∃ z, InterOfImage q A (fun _ => True) z ∧ ¬ ImageOfInter q A (fun _ => True) z :=
  ⟨fun ⟨z,h⟩ => ⟨z,h,fun ⟨y,m,_⟩ => empty ⟨y,fun i => m i trivial⟩⟩,
   fun ⟨z,h,_⟩ => ⟨z,h⟩⟩

theorem wide_border :
    let p := [false,true]
    let u := p
    let v := [true,false]
    occ p (u ++ v) = 1 ∧ occ p u + occ p v + occ p (u ++ v) = 2 := by decide

end Recovered.Controls
