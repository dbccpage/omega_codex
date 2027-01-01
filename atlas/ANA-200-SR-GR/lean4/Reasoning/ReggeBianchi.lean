/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 36e3d49bf73c14792c33530a4a7562c4b02a2706f562fe76bf677cf33ee3db1c (bytes as found)
   Imported on    : 2027-01-01
   Source         : fm/lean/Math/ProjectionObstruction/Curvature/ReggeBianchi.lean
   Module         : Reasoning.ReggeBianchi (namespace ProjectionObstruction.Curvature retained)
   Changes        : line endings as delivered by the GitHub text resource (LF); no declaration, proof or comment edited.
   AuthorityEffect: None. -/
/-!
  # Curvature.ReggeBianchi
  Simplicial face posets and discrete Regge-Bianchi identity (Theorem 4.8 of PO-001).
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Curvature

/-- The discrete curvature 2-cochain operator on a comparable triple (a, b, c):
    K(a, b, c)(x) = r_{b, a}(r_{c, b}(x)) - r_{c, a}(x) -/
def curvature (r_ba r_cb r_ca : Int -> Int) (x : Int) : Int :=
  r_ba (r_cb x) - r_ca x

/-- The operator coboundary delta_2(K) on a quadruple (0, 1, 2, 3):
    delta_2(K) = r_{1, 0}(K(1, 2, 3)) - K(0, 2, 3) + K(0, 1, 3) - K(0, 1, 2)(r_{3, 2}(x)) -/
def reggeOperatorCoboundary
    (r10 r21 r32 r31 r20 r30 : Int -> Int) (x : Int) : Int :=
  let k123 := curvature r21 r32 r31 x
  let k023 := curvature r20 r32 r30 x
  let k013 := curvature r10 r31 r30 x
  let k012 := curvature r10 r21 r20 (r32 x)
  r10 k123 - k023 + k013 - k012

/-- Theorem 4.8: The discrete Regge-Bianchi identity holds identically in any linear representation.
    All terms in delta_2(K) cancel pairwise with zero curvature hypothesis required. -/
theorem regge_bianchi_identity_unconditional
    (r10 r21 r32 r31 r20 r30 : Int -> Int)
    (h_linear : forall u v, r10 (u - v) = r10 u - r10 v)
    (x : Int) :
    reggeOperatorCoboundary r10 r21 r32 r31 r20 r30 x = 0 := by
  dsimp [reggeOperatorCoboundary, curvature]
  rw [h_linear]
  omega

/-- Corollary: On a flat Regge system (all K == 0), delta_2(K) is trivially zero -/
theorem regge_bianchi_flat_system
    (r10 r21 r32 r31 r20 r30 : Int -> Int)
    (h_linear : forall u v, r10 (u - v) = r10 u - r10 v)
    (x : Int)
    (_h123 : r21 (r32 x) = r31 x)
    (_h023 : r20 (r32 x) = r30 x)
    (_h013 : r10 (r31 x) = r30 x)
    (_h012 : r10 (r21 (r32 x)) = r20 (r32 x)) :
    reggeOperatorCoboundary r10 r21 r32 r31 r20 r30 x = 0 := by
  exact regge_bianchi_identity_unconditional r10 r21 r32 r31 r20 r30 h_linear x

end ProjectionObstruction.Curvature
