import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FrobeniusScalar
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PointTransport

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section S2b
variable {L : Type} [Field L]

def AutomorphismOnPoints {K : Type} [Field K] [Algebra K L] (s : ConstantPreservingAut₃ K L) (b : L) (hb : s.σ b = b) : Pt b →+ Pt b :=
  let Sf : Subfield L := (s.σ.toRingHom).eqLocusField (RingHom.id L)
  let b' : Sf := ⟨b, hb⟩
  let σS : L →ₐ[Sf] L := { s.σ.toRingHom with commutes' := fun c => c.2 }
  ((AddMonoidHom.mk' (pointCastCurveEq (legendre_baseChange_eq (L := L) b')) (pointCastCurveEq_add _)).comp
    (WeierstrassCurve.Affine.Point.map (W' := LegendreAffineCurve b') σS)).comp
    (AddMonoidHom.mk' (pointCastCurveEq (legendre_baseChange_eq (L := L) b').symm) (pointCastCurveEq_add _))

theorem co_automorphismOnPoints {K : Type} [Field K] [Algebra K L] (s : ConstantPreservingAut₃ K L) (b : L) (hb : s.σ b = b) {P : Pt b}
    {x y : L} (hP : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (AutomorphismOnPoints s b hb P) (s.σ x) (s.σ y) := by
  obtain ⟨h, rfl⟩ := hP
  exact ⟨_, rfl⟩

end S2b

section S2c
variable {κ K L : Type} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L]

theorem supersingular_parameter_pow_eq_self {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ) : a ^ l ^ (2 * f) = a := by
  rw [pow_mul]
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, hS.2.1]

theorem pow_smul_point_injective {l : ℕ} [CharP κ l] {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (hl : l.Prime) (f : ℕ)
    {P1 P2 : Pt (algebraMap κ K a)} (h : (((ε : ℤ) * l) ^ f) • P1 = (((ε : ℤ) * l) ^ f) • P2) : P1 = P2 := by
  have : Fact l.Prime := ⟨hl⟩
  have hch : CharP K l := charP_of_injective_algebraMap (algebraMap κ K).injective l
  have hfi : ∀ x y : K, x ^ (l ^ 2) ^ f = y ^ (l ^ 2) ^ f → x = y := by
    intro x y hxy
    rw [← pow_mul] at hxy
    have h0 : (x - y) ^ l ^ (2 * f) = 0 := by rw [sub_pow_char_pow, hxy, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hl.ne_zero) |>.1 h0)
  rcases PadicSections.G.LtL_TR_A.co_cases P1 with rfl | ⟨x1, y1, h1⟩ <;>
    rcases PadicSections.G.LtL_TR_A.co_cases P2 with rfl | ⟨x2, y2, h2⟩
  · rfl
  · have h2' := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f P2 x2 y2 h2
    rw [smul_zero] at h
    obtain ⟨hn, e⟩ := h2'
    exact absurd (h.trans e) (WeierstrassCurve.Affine.Point.some_ne_zero hn).symm
  · have h1' := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f P1 x1 y1 h1
    rw [smul_zero] at h
    obtain ⟨hn, e⟩ := h1'
    exact absurd (h.symm.trans e) (WeierstrassCurve.Affine.Point.some_ne_zero hn).symm
  · have h1' := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f P1 x1 y1 h1
    have h2' := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f P2 x2 y2 h2
    rw [h] at h1'
    obtain ⟨ex, ey⟩ := PadicSections.G.LtL_TR_A.co_eq h1' h2'
    rw [hfi _ _ ex, hfi _ _ ey] at h1
    exact PadicSections.G.LtL_TR_A.co_uniq h1 h2

theorem automorphismOnPoints_ct {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ) (s : ConstantPreservingAut₃ K L)
    (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f))) (hb : s.σ (algebraMap K L (algebraMap κ K a)) =
      algebraMap K L (algebraMap κ K a)) (P : Pt (algebraMap κ K a)) :
    AutomorphismOnPoints s _ hb (ct _ P) = ct _ ((((ε : ℤ) * l) ^ f) • P) := by
  rcases PadicSections.G.LtL_TR_A.co_cases P with rfl | ⟨x0, y0, hP⟩
  · rw [PadicSections.G.LtL_T0_A.constantPoint_zero₂, map_zero, smul_zero, PadicSections.G.LtL_T0_A.constantPoint_zero₂]
  · have h1 := co_automorphismOnPoints s _ hb (PadicSections.G.LtL_T0_A.coords_constantPoint (L := L) hP)
    rw [hs, hs] at h1
    have h2 := PadicSections.G.LtL_T0_A.coords_constantPoint (L := L) (PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate hS f P x0 y0 hP)
    rw [← pow_mul] at h2
    exact PadicSections.G.LtL_TR_A.co_uniq h1 h2

theorem automorphismOnPoints_eq_self_of_fixed (s : ConstantPreservingAut₃ K L) {b : L} (hb : s.σ b = b) (u : Pt b) (hu : HasCoordsIn₂ {z | s.σ z = z} u) :
    AutomorphismOnPoints s b hb u = u := by
  rcases PadicSections.G.LtL_TR_A.co_cases u with rfl | ⟨x, y, hxy⟩
  · exact map_zero _
  · have h1 := co_automorphismOnPoints s b hb hxy
    rw [(hu x y hxy).1, (hu x y hxy).2] at h1
    exact PadicSections.G.LtL_TR_A.co_uniq h1 hxy

theorem isPointPullback_push [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} [CharP κ l] (hl : l.Prime) {ε : ℤˣ} {a : κ}
    (hS : IsSupersingularParameter l ε a) (f : ℕ) (s : ConstantPreservingAut₃ K L) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)))
    (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ {z | s.σ z = z} u) (hNc : IsNonconstantPoint _ u) (P : Pt (algebraMap κ K a))
    (E : HDiv K L) (hE : IsPointPullback _ u P E) : IsPointPullback _ u ((((ε : ℤ) * l) ^ f) • P) (HDiv.push s E) := by
  have hb : s.σ (algebraMap K L (algebraMap κ K a)) = algebraMap K L (algebraMap κ K a) := by
    rw [hs, ← map_pow, supersingular_parameter_pow_eq_self hS f]
  intro Q'
  obtain ⟨Q, rfl⟩ : ∃ Q, HPlace.push s Q = Q' := ⟨_, HPlace.push_inv s Q'⟩
  rw [HDiv.push_apply, vp_push_eq_frobenius_smul hL hS f s hs u hu Q]
  have hiff : (((ε : ℤ) * l) ^ f) • vp _ u Q = (((ε : ℤ) * l) ^ f) • P ↔ vp _ u Q = P :=
    ⟨fun h => pow_smul_point_injective hS hl f h, fun h => by rw [h]⟩
  refine ⟨fun h => (hE Q).1 (fun h' => h (hiff.2 h')), fun h => ?_⟩
  have hQ := hiff.1 h
  intro x' y' t' hco' ht'
  have hw : u - ct _ P ≠ 0 := fun h0 => hNc ⟨P, (sub_eq_zero.1 h0).symm⟩
  rcases PadicSections.G.LtL_TR_A.co_cases (u - ct _ P) with h0 | ⟨x, y, hxy⟩
  · exact absurd h0 hw
  have hT := co_automorphismOnPoints s _ hb hxy
  rw [map_sub, automorphismOnPoints_eq_self_of_fixed s hb u hu, automorphismOnPoints_ct hS f s hs hb] at hT
  obtain ⟨rfl, rfl⟩ := PadicSections.G.LtL_TR_A.co_eq hco' hT
  have ht := IsUnif.of_push s Q ht'
  have hv := (hE Q).2 hQ x y _ hxy ht
  rw [← map_zpow₀]
  apply (HPlace.push_eq_iff s Q _ _).2
  rw [map_div₀, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, map_zpow₀, hv, map_zpow₀]

theorem push_pl_eq_pl_smul (hE3 : E3) [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} [CharP κ l] (hl : l.Prime)
    {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ) (s : ConstantPreservingAut₃ K L)
    (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)))
    (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ {z | s.σ z = z} u) (hNc : IsNonconstantPoint _ u) (P : Pt (algebraMap κ K a)) :
    Pic.push s (pl _ u P) = pl _ u ((((ε : ℤ) * l) ^ f) • P) := by
  have hOk : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap hS.1
  obtain ⟨hex, hPl, -⟩ := hE3 K L _ hL hOk u hNc
  obtain ⟨E, hE, -⟩ := hex P
  obtain ⟨E0, hE0, -⟩ := hex 0
  have h1 := isPointPullback_push hL hl hS f s hs u hu hNc P E hE
  have h0 := isPointPullback_push hL hl hS f s hs u hu hNc 0 E0 hE0
  rw [smul_zero] at h0
  rw [hPl P E E0 hE hE0, hPl _ _ _ h1 h0, ← map_sub]
  rfl

end S2c
end PadicSections.G.LocalCurveModels
