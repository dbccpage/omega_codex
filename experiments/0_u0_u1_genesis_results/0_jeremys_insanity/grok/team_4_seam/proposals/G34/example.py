"""G34. A count of vertices, edges, and faces on {0,1,2}.

The arithmetic `edges - vertices + 1 - faces` is a count.
The numeral 1 is the one vertex list written here.
This is not a homology theorem.
"""

vertices = (0, 1, 2)
edges = ((0, 1), (1, 2), (2, 0))
open_faces = ()
filled_faces = ((0, 1, 2),)


def cycle_count(vertex_list, edge_list, face_list):
    """A count: edges - vertices + 1 - faces. Not a homology theorem."""
    return len(edge_list) - len(vertex_list) + 1 - len(face_list)


assert len(vertices) == 3
assert len(edges) == 3
assert len(open_faces) == 0
assert len(filled_faces) == 1
assert filled_faces[0] == (0, 1, 2)
assert cycle_count(vertices, edges, open_faces) == 1
assert cycle_count(vertices, edges, filled_faces) == 0
assert len(filled_faces) == len(open_faces) + 1
assert cycle_count(vertices, edges, open_faces) - cycle_count(vertices, edges, filled_faces) == 1
assert "count" in cycle_count.__doc__
