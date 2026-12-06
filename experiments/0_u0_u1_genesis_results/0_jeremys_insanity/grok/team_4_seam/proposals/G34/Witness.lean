/-!
G34. A count on the cycle with vertices `{0,1,2}`, before and after the
face `012` is written. This file proves that count only.
It is not a homology theorem.
-/

set_option autoImplicit false

namespace GrokCosmos

def g34Vertices : List Nat := [0, 1, 2]

def g34Edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]

def g34OpenFaces : List (Nat × Nat × Nat) := []

def g34FilledFaces : List (Nat × Nat × Nat) := [(0, 1, 2)]

/-- Arithmetic count `edges - vertices + 1 - faces` of the written lists.
The numeral `1` is the one vertex list written here.
This is a count. It is not a homology theorem. -/
def g34Count (vertices edges faces : Nat) : Int :=
  (edges : Int) - (vertices : Int) + 1 - (faces : Int)

theorem g34_vertex_count : g34Vertices.length = 3 := rfl

theorem g34_edge_count : g34Edges.length = 3 := rfl

theorem g34_open_face_count : g34OpenFaces.length = 0 := rfl

theorem g34_filled_face_count : g34FilledFaces.length = 1 := rfl

theorem g34_open_count :
    g34Count g34Vertices.length g34Edges.length g34OpenFaces.length = 1 := by
  decide

theorem g34_filled_count :
    g34Count g34Vertices.length g34Edges.length g34FilledFaces.length = 0 := by
  decide

theorem g34_face_count_rises_by_one :
    g34FilledFaces.length = g34OpenFaces.length + 1 := rfl

/-- The change in `g34Count` when face `012` is written. A count, not a homology theorem. -/
theorem g34_count_drops_by_one :
    g34Count g34Vertices.length g34Edges.length g34OpenFaces.length -
      g34Count g34Vertices.length g34Edges.length g34FilledFaces.length = 1 := by
  decide

end GrokCosmos
