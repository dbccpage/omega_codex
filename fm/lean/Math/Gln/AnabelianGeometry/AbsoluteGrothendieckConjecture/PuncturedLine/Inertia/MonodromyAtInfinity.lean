import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.BoundedFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open Polynomial Filter Topology Asymptotics AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem isHalfPlaneFunction_re : IsHalfPlaneFunction fun u : ℂ => u.re := ⟨fun T => (convex_halfSpace_re_gt T).isPreconnected, Complex.re_le_norm⟩
theorem in_hT : IsHalfPlaneFunction fun u : ℂ => u.im := ⟨fun T => (convex_halfSpace_im_gt T).isPreconnected, Complex.im_le_norm⟩
theorem isHalfPlaneFunction_neg_re : IsHalfPlaneFunction fun u : ℂ => -u.re :=
  ⟨fun T => by simpa only [lt_neg] using (convex_halfSpace_re_lt (-T)).isPreconnected,
    fun u => (neg_le_abs _).trans (Complex.abs_re_le_norm u)⟩
theorem isHalfPlaneFunction_neg_im : IsHalfPlaneFunction fun u : ℂ => -u.im :=
  ⟨fun T => by simpa only [lt_neg] using (convex_halfSpace_im_lt (-T)).isPreconnected,
    fun u => (neg_le_abs _).trans (Complex.abs_im_le_norm u)⟩

theorem in_inertiaAtInfty : LargeCircleInertiaAtInfinity := by
  intro L _ _ _ _ _ _ R ρ x c D g hc hx hρ hf hS ⟨T, sL, sT, sR, sB, _, hL, hT, hR, hB, h⟩
  have hA : AvoidsLargeCircles R x := avoidsLargeCircles_of_algebraic R x hS.int hS.red
  have hL' : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < -u.re} sL := by simpa only [lt_neg] using hL
  have hB' : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < -u.im} sB := by simpa only [lt_neg] using hB
  let s' : ℂ → (R →ₐ[ℂ] ℂ) := fun u => (sR u).comp (ρ g : R →ₐ[ℂ] R)
  have hs' : CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < u.re} s' :=
    ⟨fun u hu => by
      show sR u (ρ g x) = u
      rw [hS.fix, hR.1 u hu], fun f => hR.2 (ρ g f)⟩
  have e1 := in_iff hA isHalfPlaneFunction_neg_re in_hT hL' hT (fun T => ⟨⟨-T, T⟩, by simp⟩) fun u a b => (h u).1 (lt_neg.1 a) b
  have e2 := in_iff hA isHalfPlaneFunction_re in_hT hR hT (fun T => ⟨⟨T, T⟩, by simp⟩) fun u a b => ((h u).2.1 a b).symm
  have e3 := in_iff hA isHalfPlaneFunction_neg_re isHalfPlaneFunction_neg_im hL' hB' (fun T => ⟨⟨-T, -T⟩, by simp⟩)
    fun u a b => (h u).2.2.1 (lt_neg.1 a) (lt_neg.1 b)
  have e4 := in_iff hA isHalfPlaneFunction_re isHalfPlaneFunction_neg_im hs' hB' (fun T => ⟨⟨T, -T⟩, by simp⟩)
    fun u a b => AlgHom.ext fun f => ((h u).2.2.2 a (lt_neg.1 b) f).symm
  have e5 : ∀ z : L, z ∈ Bd (comap (fun u : ℂ => u.re) atTop) s' ↔ g z ∈ Bd (comap (fun u : ℂ => u.re) atTop) sR := by
    intro z
    constructor
    · rintro ⟨a, b, hb, hab, o⟩
      exact ⟨ρ g a, ρ g b, (map_ne_zero_iff _ (ρ g).injective).2 hb, by rw [hρ, hρ, ← map_mul, hab], o⟩
    · rintro ⟨a, b, hb, hab, o⟩
      obtain ⟨a, rfl⟩ := (ρ g).surjective a
      obtain ⟨b, rfl⟩ := (ρ g).surjective b
      rw [hρ, hρ, ← map_mul] at hab
      exact ⟨a, b, (map_ne_zero_iff _ (ρ g).injective).1 hb, g.injective hab, o⟩
  have hne : (comap (fun u : ℂ => u.re) atTop).NeBot :=
    (neBot_comap_atTop_inf_comap_atTop (l := fun u : ℂ => u.re) (l' := fun u : ℂ => u.re) fun T => ⟨⟨T, T⟩, by simp⟩).mono inf_le_left
  let V : ValuationSubring L :=
    { Bd (comap (fun u : ℂ => u.re) atTop) sR with mem_or_inv_mem' := in_val hA hf isHalfPlaneFunction_re hR }
  have hV : ∀ z : L, z ∈ V ↔ z ∈ Bd (comap (fun u : ℂ => u.re) atTop) sR := fun z => Iff.rfl
  have hxV : (x : L) ∉ V := coordinate_notMem_bounded hA isHalfPlaneFunction_re hR hne
  have hk : ∀ a : ℂ, algebraMap ℂ L a ∈ V := fun a =>
    ⟨algebraMap ℂ R a, 1, one_ne_zero, by simp, by
      simpa only [AlgHom.commutes, map_one] using isBigO_const_one ℂ (algebraMap ℂ ℂ a) _⟩
  refine ⟨Subtype.mk V ⟨hk, fun h0 => hxV (h0 ▸ ValuationSubring.mem_top _)⟩, ?_, fun z => ?_⟩
  · show 1 < V.valuation _
    rw [← not_le, V.valuation_le_one_iff]
    intro h1
    apply hxV
    rw [hx, Algebra.smul_def]
    exact mul_mem (hk c) h1
  · show z ∈ V ↔ g z ∈ V
    rw [hV, hV, ← e5, e4, ← e3, e1, e2]

end AbsoluteGrothendieck.PuncturedLineGroup.In
