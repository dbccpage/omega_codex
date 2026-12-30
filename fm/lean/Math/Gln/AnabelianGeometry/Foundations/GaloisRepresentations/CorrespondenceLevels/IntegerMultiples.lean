import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L]

private theorem LtL_existsEquivariantCorrespondence_Im_tr {W1 W2 : WeierstrassCurve.Affine L} (h : W1 = W2) :
    ∃ e : W1.Point ≃+ W2.Point, ∀ x y (h1 : W1.Nonsingular x y), ∃ h2 : W2.Nonsingular x y,
      e (.some x y h1) = .some x y h2 := by
  subst h; exact ⟨AddEquiv.refl _, fun x y h1 => ⟨h1, rfl⟩⟩

private theorem Lg_map₂ (f : K →+* L) {a : K} {a' : L} (ha : f a = a') :
    (LegendreAffineCurve a).map f = LegendreAffineCurve a' := by
  subst ha; simp [LegendreAffineCurve, WeierstrassCurve.map]

theorem LtL_existsEquivariantCorrespondence_im_some (f : K →+* L) {a : K} {a' : L} (ha : f a = a') {x y : K} (h : (LegendreAffineCurve a).Nonsingular x y) :
    ∃ h' : (LegendreAffineCurve a').Nonsingular (f x) (f y), im a' (fun x x' => f x = x') (.some x y h) = .some (f x) (f y) h' := by
  have hn := ((LegendreAffineCurve a).map_nonsingular f.injective x y).mpr h
  rw [Lg_map₂ f ha] at hn
  refine ⟨hn, ?_⟩
  have hex : ∃ P' : Pt a', ∃ x0 y0 x1 y1, HasAffineCoordinates₂ (.some x y h : Pt a) x0 y0 ∧ f x0 = x1 ∧ f y0 = y1 ∧ HasAffineCoordinates₂ P' x1 y1 :=
    ⟨.some (f x) (f y) hn, x, y, f x, f y, ⟨h, rfl⟩, rfl, rfl, ⟨hn, rfl⟩⟩
  unfold im; rw [dif_pos hex]
  obtain ⟨x0, y0, x1, y1, ⟨h0, e0⟩, s1, s2, ⟨h1, e1⟩⟩ := hex.choose_spec
  rw [e1]
  simp only [Point.some.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  subst s1 s2; rfl

theorem LtL_existsEquivariantCorrespondence_im_zero (f : K →+* L) {a : K} (a' : L) : im a' (fun x x' => f x = x') (0 : Pt a) = 0 := by
  unfold im; rw [dif_neg]
  rintro ⟨P', x0, y0, x1, y1, ⟨h0, e0⟩, -⟩
  cases e0

end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L]

theorem LtL_existsEquivariantCorrespondence_im_add (f : K →+* L) {a : K} {a' : L} (ha : f a = a') (P Q : Pt a) :
    im a' (fun x x' => f x = x') (P + Q) = im a' (fun x x' => f x = x') P + im a' (fun x x' => f x = x') Q := by
  let _ : Algebra K L := f.toAlgebra
  have h1 : LegendreAffineCurve a = (LegendreAffineCurve a)⁄K := by
    simp [LegendreAffineCurve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h2 : (LegendreAffineCurve a)⁄L = LegendreAffineCurve a' := by
    subst ha
    simp [LegendreAffineCurve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      RingHom.algebraMap_toAlgebra]
  obtain ⟨e1, he1⟩ := LtL_existsEquivariantCorrespondence_Im_tr h1
  obtain ⟨e2, he2⟩ := LtL_existsEquivariantCorrespondence_Im_tr h2
  let φ : Pt a →+ Pt a' := e2.toAddMonoidHom.comp ((Point.map (W' := LegendreAffineCurve a) (Algebra.ofId K L)).comp e1.toAddMonoidHom)
  have key : ∀ P : Pt a, im a' (fun x x' => f x = x') P = φ P := by
    rintro (_ | ⟨x, y, h⟩)
    · exact (LtL_existsEquivariantCorrespondence_im_zero f a').trans (map_zero φ).symm
    · obtain ⟨h', e⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h
      rw [e]
      obtain ⟨k1, ek1⟩ := he1 x y h
      show _ = e2 (Point.map (Algebra.ofId K L) (e1 (.some x y h)))
      rw [ek1, Point.map_some]
      obtain ⟨k2, ek2⟩ := he2 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular (LegendreAffineCurve a) (Algebra.ofId K L).injective x y).mpr k1)
      rw [ek2]; rfl
  rw [key, key, key, map_add]

end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem ct_add₂ {L : Type} [Field L] [Algebra κ L] (c c' : Pt a) : ct a (c + c') = (ct a c + ct a c' : PtL a L) :=
  LtL_existsEquivariantCorrespondence_im_add (algebraMap κ L) rfl c c'

theorem ct_zero₂ {L : Type} [Field L] [Algebra κ L] : ct a (0 : Pt a) = (0 : PtL a L) :=
  LtL_existsEquivariantCorrespondence_im_zero (algebraMap κ L) _

theorem Uc_add_ct_iff (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n) (u : PtL a (M.Fb i)) (c : Pt a) (J : CoverHom E S) :
    IsInducedByPoint X E i (u + ct a c) J ↔ IsInducedByPoint X E i u J := by
  constructor
  · intro h c' p δ hN
    apply h (c' - c) p δ
    have : ct a c + ct a (c' - c) = (ct a c' : PtL a (M.Fb i)) := by rw [← ct_add₂]; congr 1; abel
    rwa [add_assoc, this]
  · intro h c' p δ hN
    apply h (c + c') p δ
    rwa [ct_add₂, ← add_assoc]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Uc_add₂ (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    {u v : PtL a (M.Fb i)} {J J' : CoverHom E S} (hJ : IsInducedByPoint X E i u J) (hJ' : IsInducedByPoint X E i v J') : IsInducedByPoint X E i (u + v) (J + J') := by
  obtain ⟨k₀, hk⟩ := hG3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, aB, ⟨Y⟩⟩ := (hk k ρ f R P).2 E
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  obtain ⟨-, ⟨J'', hJ'', -⟩, hp⟩ := hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u + v)
  obtain ⟨-, -, hpu⟩ := hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u
  obtain ⟨-, -, hpv⟩ := hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i v
  have hx := U.xt.1 i
  have : IsAlgClosed B := hx.2.2.2.2.1
  have hok : IsLegendreParameter a := E.ok.2.1.1
  have hyp457 : IsLegendreParameter (algebraMap κ B a) := by
    refine ⟨?_, (map_ne_zero _).mpr hok.2.1, ?_⟩
    · intro h2; apply hok.1; apply (algebraMap κ B).injective; rw [map_ofNat, map_zero]; exact h2
    · intro h1; apply hok.2.2; apply (algebraMap κ B).injective; simpa using h1
  have hup : U.up i (u + v) = U.up i u + U.up i v :=
    LtL_existsEquivariantCorrespondence_im_add (algebraMap (M.Fb i) (U.L i)) (hx.2.2.2.2.2.2.2.2 a) u v
  have hE := (hE2 B (U.L i) (algebraMap κ B a) hx.2.2.2.2.2.2.1 hyp457 (U.up i u)).2.1 (U.up i v)
  have heq : J'' = J + J' := by
    apply LinearMap.ext; intro z
    apply Y.be.1
    funext n
    rw [(hp J'' hJ'').2 z n, hup, hE, AddMonoidHom.add_apply, LinearMap.add_apply, map_add, Pi.add_apply,
      ← (hpu J hJ).2 z n, ← (hpv J' hJ').2 z n]
  exact heq ▸ hJ''

end D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem existsUnique_Uc (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    (u : PtL a (M.Fb i)) : ∃! J, IsInducedByPoint X E i u J := by
  obtain ⟨k₀, hk⟩ := hG3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, aB, ⟨Y⟩⟩ := (hk k ρ f R P).2 E
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  exact (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u).2.1

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem Uc_zero_zero (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n) :
    IsInducedByPoint X E i 0 0 := by
  obtain ⟨J0, h0, hu⟩ := existsUnique_Uc hG3 hY0 hU0 X E i 0
  have h2 := Uc_add₂ hG3 hY0 hU0 hE2 X E i h0 h0
  rw [add_zero] at h2
  have e : J0 + J0 = J0 := hu _ h2
  have e0 : J0 = 0 := by simpa using e
  exact e0 ▸ h0

theorem Uc_ct_zero (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    (c : Pt a) : IsInducedByPoint X E i (ct a c) 0 := by
  have := (Uc_add_ct_iff X E i 0 c 0).2 (Uc_zero_zero hG3 hY0 hU0 hE2 X E i)
  rwa [zero_add] at this

theorem Uc_unique (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    {u : PtL a (M.Fb i)} {J J' : CoverHom E S} (h : IsInducedByPoint X E i u J) (h' : IsInducedByPoint X E i u J') : J = J' :=
  (existsUnique_Uc hG3 hY0 hU0 X E i u).unique h h'

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem Uc_neg (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    {u : PtL a (M.Fb i)} {J : CoverHom E S} (hJ : IsInducedByPoint X E i u J) : IsInducedByPoint X E i (-u) (-J) := by
  obtain ⟨J1, h1, -⟩ := existsUnique_Uc hG3 hY0 hU0 X E i (-u)
  have h2 := Uc_add₂ hG3 hY0 hU0 hE2 X E i hJ h1
  rw [add_neg_cancel] at h2
  have e := Uc_unique hG3 hY0 hU0 X E i h2 (Uc_zero_zero hG3 hY0 hU0 hE2 X E i)
  have e1 : J1 = -J := eq_neg_of_add_eq_zero_right e
  exact e1 ▸ h1

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem Uc_zsmul (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    {u : PtL a (M.Fb i)} {J : CoverHom E S} (hJ : IsInducedByPoint X E i u J) (N : ℤ) : IsInducedByPoint X E i (N • u) (N • J) := by
  refine Int.induction_on N ?_ ?_ ?_
  · simpa using Uc_zero_zero hG3 hY0 hU0 hE2 X E i
  · intro n ih
    rw [add_smul, one_smul, add_smul, one_smul]
    exact Uc_add₂ hG3 hY0 hU0 hE2 X E i ih hJ
  · intro n ih
    rw [sub_smul, one_smul, sub_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg]
    exact Uc_add₂ hG3 hY0 hU0 hE2 X E i ih (Uc_neg hG3 hY0 hU0 hE2 X E i hJ)

end D
end PadicSections.G.LocalCurveModels
