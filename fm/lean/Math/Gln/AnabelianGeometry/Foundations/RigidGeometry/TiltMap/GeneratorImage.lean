import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.LegendreEquation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.CoverOverTilt
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
section U0V
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem placeValue_sub₂ (Q : HPlace K L) {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f - g) (c - d) := by
  have hn : Val Q (-g) (-d) := by
    have := LtL_E2_A.val_mul Q (LtL_E2_A.val_cst Q (-1 : K)) h'
    simpa using this
  simpa [sub_eq_add_neg] using LtL_E2_A.val_add Q h hn

theorem valueAtPlace_some (a : K) (ha : IsLegendreParameter a) (Q : HPlace K L) {X Y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular X Y)
    {x y : K} (hx : Val Q X x) (hy : Val Q Y y) : ∃ h', vp a (.some X Y h : PtL a L) Q = .some x y h' := by
  have e := LtL_E2_E.legendre_equation_of_nonsingular₂ h
  have v1 : Val Q (Y ^ 2) (y ^ 2) := by rw [pow_two, pow_two]; exact LtL_E2_A.val_mul Q hy hy
  have v2 : Val Q (X * (X - 1) * (X - algebraMap K L a)) (x * (x - 1) * (x - a)) := by
    have h1 : Val Q (X - 1) (x - 1) := by
      have := placeValue_sub₂ Q hx (LtL_E2_A.val_cst Q (1 : K)); simpa using this
    have h2 : Val Q (X - algebraMap K L a) (x - a) := placeValue_sub₂ Q hx (LtL_E2_A.val_cst Q a)
    exact LtL_E2_A.val_mul Q (LtL_E2_A.val_mul Q hx h1) h2
  rw [e] at v1
  have hc := LtL_E2_A.val_unique Q v1 v2
  have h' : (LegendreAffineCurve a).Nonsingular x y := legendre_nonsingular_of_equation₂ ha.1 ha.2.1 ha.2.2 hc
  exact ⟨h', LtL_E2_A.vp_some_of_val a Q h h' hx hy⟩
end U0V

section U0V2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem ok_algebraMap_and_norms_eq_one (Y : TiltedEllipticCover E B) : IsLegendreParameter (algebraMap κ B a) ∧ ‖(2 : B)‖ = 1 ∧ ‖algebraMap κ B a‖ = 1 ∧
    ‖algebraMap κ B a - 1‖ = 1 := by
  obtain ⟨c₀, hc₀j, hc₀r⟩ := E.ok.2.2.2.2.1
  obtain ⟨hn1, hn2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have e1 : ((2 : b.O) : Ω) = 2 := by norm_cast
  have h2 : ‖(2 : B)‖ = 1 := by
    have h := norm_residue_tilt_eq_one Y 2 (by rw [e1, map_ofNat]; exact h2n)
    rwa [map_ofNat b.r 2, map_ofNat] at h
  have ha : ‖algebraMap κ B a‖ = 1 := by rw [← hc₀r]; exact norm_residue_tilt_eq_one Y c₀ (by rw [hc₀j]; exact hn1)
  have ha1 : ‖algebraMap κ B a - 1‖ = 1 := by
    rw [← hc₀r]
    have h := norm_residue_tilt_eq_one Y (c₀ - 1) (by simpa [hc₀j] using hn2)
    simpa using h
  refine ⟨⟨?_, ?_, ?_⟩, h2, ha, ha1⟩
  · intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  · intro h; rw [h, norm_zero] at ha; exact zero_ne_one ha
  · intro h; rw [h, sub_self, norm_zero] at ha1; exact zero_ne_one ha1

def TiltDiscPoint (U : TiltedModelCover X Y) (x y : F) (j : Fin (r + 1)) (w : B) : Pt (algebraMap κ B a) :=
  if h : (LegendreAffineCurve (algebraMap κ B a)).Nonsingular (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * w ^ n)
      (∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * w ^ n) then .some _ _ h else 0

theorem exists_tilt_map_constantPoint_eq (U : TiltedModelCover X Y) (i : Fin M.n) (c' : Pt a) :
    ∃ c'' : Pt (algebraMap κ B a), U.up i (ct a c' : PtL a (M.Fb i)) = ct (algebraMap κ B a) c'' := by
  have hc : ∀ c, algebraMap (M.Fb i) (U.L i) (algebraMap κ (M.Fb i) c) = algebraMap B (U.L i) (algebraMap κ B c) :=
    (U.xt.1 i).2.2.2.2.2.2.2.2
  rcases c' with _ | ⟨cx, cy, hcc⟩
  · refine ⟨0, ?_⟩
    show U.up i (ct a (0 : Pt a)) = ct _ (0 : Pt (algebraMap κ B a))
    rw [ct_zero₂, ct_zero₂]
    unfold TiltedModelCover.up; exact LtL_existsEquivariantCorrespondence_im_zero _ _
  · obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hcc
    obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ B) rfl hcc
    obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap (M.Fb i) (U.L i)) (hc a) h1
    obtain ⟨h4, e4⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap B (U.L i)) rfl h2
    refine ⟨.some _ _ h2, ?_⟩
    unfold TiltedModelCover.up ct
    rw [e1, e3, e4]
    simp only [Point.some.injEq]
    exact ⟨hc cx, hc cy⟩

theorem pushforward_generator_eq_tiltDiscPoint_sub (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    {j : Fin (r + 1)} (hj : (X.w j).1 = i)
    (hreg : ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) {w : B} (hw : ‖w‖ < 1) :
    pu _ (U.up i u) ((Pi.single (X.w j).1 (df (U.Q j w) (U.Q j 0)) : ∀ i', Pic B (U.L i')) i) =
      TiltDiscPoint U x y j w - TiltDiscPoint U x y j 0 := by
  subst hj
  rw [Pi.single_eq_same]
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  have hFF : IsFunField B (U.L (X.w j).1) := (U.xt.1 (X.w j).1).2.2.2.2.2.2.1
  have hOk := (ok_algebraMap_and_norms_eq_one Y).1
  have hE := hE2 B (U.L (X.w j).1) (algebraMap κ B a) hFF hOk
  have hc : ∀ c, algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (algebraMap κ (M.Fb (X.w j).1) c) =
      algebraMap B (U.L (X.w j).1) (algebraMap κ B c) := (U.xt.1 (X.w j).1).2.2.2.2.2.2.2.2
  have hadd : U.up (X.w j).1 (u + ct a c') = U.up (X.w j).1 u + U.up (X.w j).1 (ct a c') := by
    unfold TiltedModelCover.up; exact LtL_existsEquivariantCorrespondence_im_add _ (hc a) _ _
  obtain ⟨c'', hc''⟩ := exists_tilt_map_constantPoint_eq U (X.w j).1 c'
  have hdf : df (U.Q j w) (U.Q j 0) ∈ P0 B (U.L (X.w j).1) := AddSubgroup.subset_closure ⟨_, _, rfl⟩
  have hkill : pu _ (U.up (X.w j).1 (ct a c')) (df (U.Q j w) (U.Q j 0)) = 0 := by
    rw [hc'']
    exact ((hE (ct _ c'')).2.2.1 (fun h => h ⟨c'', rfl⟩)) _ hdf
  have e1 : pu _ (U.up (X.w j).1 u) (df (U.Q j w) (U.Q j 0)) =
      pu _ (U.up (X.w j).1 (u + ct a c')) (df (U.Q j w) (U.Q j 0)) := by
    rw [hadd, (hE _).2.1, AddMonoidHom.add_apply, hkill, add_zero]
  rw [e1]
  obtain ⟨hn, hP⟩ := hco
  obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) (hc a) hn
  have hup : U.up (X.w j).1 (u + ct a c') = .some _ _ h2 := by unfold TiltedModelCover.up; rw [hP, e2]
  rw [hup]
  have hPu := (hE (.some _ _ h2)).1
  have hsplit : df (U.Q j w) (U.Q j 0) = QuotientAddGroup.mk (Finsupp.single (U.Q j w) 1) -
      QuotientAddGroup.mk (Finsupp.single (U.Q j 0) 1) := by unfold df; rw [QuotientAddGroup.mk_sub]
  rw [hsplit, map_sub, hPu, hPu]
  have hneg : ∀ a', a' ∈ M.V (X.w j).1 → (∀ n < (0 : ℤ), S.C.co (X.ex a') j n = 0) →
      ∀ n < (0 : ℤ), ‖S.C.co (X.ex a') j n‖ < 1 := fun a' _ h n hn => by rw [h n hn, norm_zero]; exact zero_lt_one
  have v : ∀ w' : B, ‖w'‖ < 1 → vp _ (.some _ _ h2) (U.Q j w') = TiltDiscPoint U x y j w' := fun w' hw' => by
    have vx := (U.pt j w' hw').2 x hx (hneg x hx fun n hn => (hreg n hn).1)
    have vy := (U.pt j w' hw').2 y hy (hneg y hy fun n hn => (hreg n hn).2)
    obtain ⟨h', e⟩ := valueAtPlace_some (algebraMap κ B a) hOk (U.Q j w') h2 vx vy
    rw [e]; unfold TiltDiscPoint; rw [dif_pos h']
  rw [v w hw, v 0 (by rw [norm_zero]; exact zero_lt_one)]
end U0V2
end PadicSections.G.LocalCurveModels
