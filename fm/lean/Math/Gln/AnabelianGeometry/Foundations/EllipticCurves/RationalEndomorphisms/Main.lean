import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.GenericPointExistence
noncomputable section
open Classical
namespace PadicSections.G.LtL_T0_E
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_B PadicSections.G.LtL_T0_C PadicSections.G.LtL_T0_D
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : K}

theorem aeval_map (e : L →ₐ[K] L) (x y : L) (r : MvPolynomial (Fin 2) K) :
    e (MvPolynomial.aeval ![x, y] r) = MvPolynomial.aeval ![e x, e y] r := by
  have := congrArg (fun φ => φ r) (MvPolynomial.comp_aeval (R := K) ![x, y] e)
  simp only [AlgHom.comp_apply] at this
  have hf : (fun i => e (![x, y] i)) = ![e x, e y] := by
    funext i; fin_cases i <;> rfl
  rw [this, hf]

theorem prod_w (hIz : PointMapFibreStatement) (hE2 : E2) [IsAlgClosed K] (ha : IsLegendreParameter a) (hL : IsFunField K L) {S : Subfield K}
    {u0 : PtL a L} {x y : L} (hu : HasAffineCoordinates₂ u0 x y) (hNc0 : IsNonconstantPoint a u0)
    (huniv : ∀ v : PtL a L, IsNonconstantPoint a v → ∃ e : L →ₐ[K] L, mp a e u0 = v) (hPl : IsPicardPullbackMap a u0 (pl a u0))
    (hPb : ∀ Q, IsPointPullback a u0 (vp a u0 Q) (Finsupp.single Q 1)) (hb : Function.Bijective (vp a u0))
    {w w' : PtL a L} (hw : HasCoordsIn₂ (RationalValueSubfield S ![x, y] : Set L) w) (hw' : HasCoordsIn₂ (RationalValueSubfield S ![x, y] : Set L) w')
    (δ δ' : AddMonoid.End (Pt a)) (hδ : ∀ P, GenericPointMap hb w P = δ P) (hδ' : ∀ P, GenericPointMap hb w' P = δ' P) :
    ∃ w'' : PtL a L, HasCoordsIn₂ (RationalValueSubfield S ![x, y] : Set L) w'' ∧ ∀ P, GenericPointMap hb w'' P = (δ * δ') P := by
  haveI := pt_infinite ha
  by_cases hN : IsNonconstantPoint a w'
  · obtain ⟨e', he'⟩ := huniv w' hN
    have hxy' : HasAffineCoordinates₂ w' (e' x) (e' y) := he' ▸ co_mp a e' hu
    refine ⟨mp a e' w, ?_, ?_⟩
    · intro X'' Y'' hc
      rcases co_cases w with h0 | ⟨X, Y, hXY⟩
      · rw [h0, mp_zero] at hc
        obtain ⟨h, hc⟩ := hc
        exact (Point.some_ne_zero h hc.symm).elim
      obtain ⟨e1, e2⟩ := co_eq hc (co_mp a e' hXY)
      subst e1 e2
      obtain ⟨hx', hy'⟩ := hw' _ _ hxy'
      have hT : ∀ i, ![e' x, e' y] i ∈ RationalValueSubfield S ![x, y] := by
        intro i; fin_cases i
        · exact hx'
        · exact hy'
      obtain ⟨hX, hY⟩ := hw X Y hXY
      obtain ⟨p, q, hp, hq, hq0, rfl⟩ := hX
      obtain ⟨p', q', hp', hq', hq0', rfl⟩ := hY
      refine ⟨?_, ?_⟩
      · rw [map_div₀, aeval_map, aeval_map]
        exact Subfield.div_mem _ (aeval_mem_tf _ _ hT hp) (aeval_mem_tf _ _ hT hq)
      · rw [map_div₀, aeval_map, aeval_map]
        exact Subfield.div_mem _ (aeval_mem_tf _ _ hT hp') (aeval_mem_tf _ _ hT hq')
    have hw'0 : w' ≠ 0 := by rintro rfl; exact hN ⟨0, constantPoint_zero₂ a⟩
    have hfin0 : {Q : HPlace K L | vp a w' Q = 0}.Finite := by
      by_contra hinf
      exact hw'0 ((hIz K L a hL ha w').1 hinf)
    obtain ⟨A, hA⟩ := exists_addMonoidHom_dw_eq_add hE2 hL ha hPl hPb hb (mp a e' w)
    refine agree _ (δ * δ') A _ hA (fun P Q => map_add _ P Q)
      ((hfin0.preimage (Equiv.ofBijective _ hb).symm.injective.injOn).subset ?_)
    intro P hP
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hP ⊢
    by_contra hne
    apply hP
    have hne_top : ((Equiv.ofBijective _ hb).symm P).1.comap e'.toRingHom ≠ ⊤ := by
      intro htop
      obtain ⟨x0, y0, hx0, -, -⟩ := exists_coords_valueAtPlace_of_ne_zero _ hxy' hne
      have hz : x - algebraMap K L x0 ≠ 0 := sub_ne_zero.2 (x_coord_ne_algebraMap ha hL hNc0 hu x0)
      have hinv : (x - algebraMap K L x0)⁻¹ ∈ ((Equiv.ofBijective _ hb).symm P).1.comap e'.toRingHom := by
        rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at hinv
      have hinv' : (e' (x - algebraMap K L x0))⁻¹ ∈ ((Equiv.ofBijective _ hb).symm P).1 := by
        rw [← map_inv₀]; exact hinv
      have hv1 : ((Equiv.ofBijective _ hb).symm P).1.valuation (e' (x - algebraMap K L x0)) < 1 := by
        rw [map_sub, AlgHom.commutes]; exact hx0
      have hv2 : ((Equiv.ofBijective _ hb).symm P).1.valuation ((e' (x - algebraMap K L x0))⁻¹) ≤ 1 :=
        (ValuationSubring.valuation_le_one_iff _ _).2 hinv'
      have hez : e' (x - algebraMap K L x0) ≠ 0 := by
        intro h0; apply hz; exact e'.toRingHom.injective (by simpa using h0)
      have h1 : ((Equiv.ofBijective _ hb).symm P).1.valuation (e' (x - algebraMap K L x0)) *
          ((Equiv.ofBijective _ hb).symm P).1.valuation ((e' (x - algebraMap K L x0))⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hez, map_one]
      have hlt := lt_of_le_of_lt (mul_le_mul_right hv2 _) (by rw [mul_one]; exact hv1)
      rw [h1] at hlt
      exact lt_irrefl _ hlt
    let Q' : HPlace K L := ⟨((Equiv.ofBijective _ hb).symm P).1.comap e'.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]; simpa using ((Equiv.ofBijective _ hb).symm P).2.1 c, hne_top⟩
    have h1 : vp a (mp a e' w) ((Equiv.ofBijective _ hb).symm P) = vp a w Q' :=
      ((hIz K L a hL ha w).2.2 L e').2 Q' _ rfl
    have h2 : vp a (mp a e' u0) ((Equiv.ofBijective _ hb).symm P) = vp a u0 Q' :=
      ((hIz K L a hL ha u0).2.2 L e').2 Q' _ rfl
    have h3 : δ' P = vp a u0 Q' := by rw [← hδ', ← h2, he']; rfl
    show GenericPointMap hb (mp a e' w) P = δ (δ' P)
    rw [h3, ← hδ, dw_vp_eq_vp, ← h1]; rfl
  · obtain ⟨P0, hP0⟩ : ∃ P0, ct a P0 = w' := not_not.1 hN
    have hc : ∀ P, δ' P = P0 := fun P => by rw [← hδ', ← hP0]; exact valueAtPlace_constantPoint _ _
    have hδ'0 : ∀ P, δ' P = 0 := by intro P; rw [hc, ← hc 0, map_zero]
    refine ⟨0, rational_point_zero _, fun P => ?_⟩
    rw [dw_zero_apply]
    show 0 = δ (δ' P)
    rw [hδ'0, map_zero]


theorem sk_w (hIz : PointMapFibreStatement) [IsAlgClosed K] (ha : IsLegendreParameter a) (hL : IsFunField K L) {u0 : PtL a L}
    (huniv : ∀ v : PtL a L, IsNonconstantPoint a v → ∃ e : L →ₐ[K] L, mp a e u0 = v) (hb : Function.Bijective (vp a u0))
    {w : PtL a L} (δ : AddMonoid.End (Pt a)) (hδ : ∀ P, GenericPointMap hb w P = δ P) (hne : δ ≠ 0) :
    Function.Surjective δ ∧ {P | δ P = 0}.Finite := by
  have hN : IsNonconstantPoint a w := by
    rintro ⟨P0, hP0⟩
    apply hne
    have hc : ∀ P, δ P = P0 := fun P => by rw [← hδ, ← hP0]; exact valueAtPlace_constantPoint _ _
    refine DFunLike.ext _ _ fun P => ?_
    rw [hc, ← hc 0, map_zero]; rfl
  have hw0 : w ≠ 0 := by rintro rfl; exact hN ⟨0, constantPoint_zero₂ a⟩
  obtain ⟨e', he'⟩ := huniv w hN
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := place_over e' ((Equiv.ofBijective _ hb).symm P)
    refine ⟨vp a u0 Q, ?_⟩
    rw [← hδ, dw_vp_eq_vp, ← he', ((hIz K L a hL ha u0).2.2 L e').2 _ Q hQ, vp_ofBijective_symm_apply]
  · have hfin0 : {Q : HPlace K L | vp a w Q = 0}.Finite := by
      by_contra hinf
      exact hw0 ((hIz K L a hL ha w).1 hinf)
    refine (hfin0.preimage (Equiv.ofBijective _ hb).symm.injective.injOn).subset ?_
    intro P hP
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hP ⊢
    rw [← hδ] at hP
    exact hP

theorem _root_.PadicSections.G.LocalCurveModels.T0_of (hKE : GenericPointStatement₄) (hIz : PointMapFibreStatement) (hE2 : E2) (hE3 : E3) : T0 := by
  intro K _ _ a S ha haS
  obtain ⟨L, iL, iA, u0, hGn⟩ := (hKE K a ha).1
  obtain ⟨hNc0, hb, hPb, huniv⟩ := (hKE K a ha).2 L u0 hGn
  obtain ⟨hL, x, y, hu, -⟩ := hGn
  have hPl : IsPicardPullbackMap a u0 (pl a u0) := (hE3 K L a hL ha u0 hNc0).2.1
  have hbT : algebraMap K L a ∈ RationalValueSubfield S ![x, y] := algebraMap_mem_tf _ haS
  have huniv' : ∀ v : PtL a L, IsNonconstantPoint a v → ∃ e : L →ₐ[K] L, mp a e u0 = v := fun v hv => huniv L v hv
  refine ⟨re_one S, fun δ δ' hδ hδ' => ?_⟩
  obtain ⟨w, hw, hwδ⟩ := exists_w hE2 ha hL hu hPl hPb hb δ hδ
  obtain ⟨w', hw', hwδ'⟩ := exists_w hE2 ha hL hu hPl hPb hb δ' hδ'
  refine ⟨?_, ?_, fun hne => sk_w hIz ha hL huniv' hb δ hwδ hne⟩
  · refine re_of ha hL hu hb (w := w - w') ?_ (δ - δ') fun P => ?_
    · rw [sub_eq_add_neg]; exact rational_point_add _ hbT hw (rational_point_neg _ hw')
    · obtain ⟨f, hf⟩ := exists_addMonoidHom_valueAtPlace hE2 a hL ha ((Equiv.ofBijective _ hb).symm P)
      show δ P - δ' P = vp a (w - w') ((Equiv.ofBijective _ hb).symm P)
      rw [← hf, map_sub, hf, hf, ← hwδ, ← hwδ']
      rfl
  · obtain ⟨w'', hw'', h''⟩ := prod_w hIz hE2 ha hL hu hNc0 huniv' hPl hPb hb hw hw' δ δ' hwδ hwδ'
    exact re_of ha hL hu hb hw'' (δ * δ') fun P => (h'' P).symm

end PadicSections.G.LtL_T0_E
