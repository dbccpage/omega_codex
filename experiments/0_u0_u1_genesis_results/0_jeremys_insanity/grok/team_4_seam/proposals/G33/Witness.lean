/-!
G33. On three points, a coboundary `e(x,y) = g(x) - g(y)` sums to zero
around the triangle. The loop value `e(0,0) = 1` is not that coboundary.
-/

set_option autoImplicit false

namespace GrokCosmos

def g33Coboundary (g : Fin 3 → Int) (x y : Fin 3) : Int :=
  g x - g y

def g33Triangle (e : Fin 3 → Fin 3 → Int) : Int :=
  e 0 1 + e 1 2 + e 2 0

theorem g33_coboundary_triangle_zero (g : Fin 3 → Int) :
    g33Triangle (g33Coboundary g) = 0 := by
  unfold g33Triangle g33Coboundary
  omega

/-- Sample values `g(0) = 0`, `g(1) = 2`, `g(2) = 5`. -/
def g33Sample (i : Fin 3) : Int :=
  if i.val = 0 then 0 else if i.val = 1 then 2 else 5

theorem g33_sample_triangle_zero :
    g33Coboundary g33Sample 0 1 = -2 ∧
    g33Coboundary g33Sample 1 2 = -3 ∧
    g33Coboundary g33Sample 2 0 = 5 ∧
    g33Triangle (g33Coboundary g33Sample) = 0 ∧
    g33Coboundary g33Sample 0 0 = 0 := by
  decide

theorem g33_loop_one_not_coboundary :
    ¬ ∃ g : Fin 3 → Int, g33Coboundary g 0 0 = 1 := by
  intro h
  rcases h with ⟨g, hg⟩
  unfold g33Coboundary at hg
  omega

end GrokCosmos
