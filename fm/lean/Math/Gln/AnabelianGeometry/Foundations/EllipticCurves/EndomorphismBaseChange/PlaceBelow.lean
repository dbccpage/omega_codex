import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.PushPullRationality
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_C
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_B PadicSections.G.LtL_T0_C PadicSections.G.LtL_T0_D PadicSections.G.LtL_T1_A
  PadicSections.G.LtL_T1_B
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section A
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]

theorem aeval_map' (e : M →ₐ[K] L) (x y : M) (r : MvPolynomial (Fin 2) K) :
    e (MvPolynomial.aeval ![x, y] r) = MvPolynomial.aeval ![e x, e y] r := by
  have := congrArg (fun φ => φ r) (MvPolynomial.comp_aeval (R := K) ![x, y] e)
  simp only [AlgHom.comp_apply] at this
  have hf : (fun i => e (![x, y] i)) = ![e x, e y] := by
    funext i; fin_cases i <;> rfl
  rw [this, hf]

theorem comap_ne_top [IsAlgClosed K] (hL : IsFunField K L) (e : M →ₐ[K] L)
    {x : M} (hx : ∀ c, x ≠ algebraMap K M c) (Q : HPlace K L) :
    Q.1.comap e.toRingHom ≠ ⊤ := by
  intro htop
  have hmem : ∀ z : M, e z ∈ Q.1 := by
    intro z
    have : z ∈ Q.1.comap e.toRingHom := by rw [htop]; trivial
    exact this
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hL Q (hmem x)
  have hz : x - algebraMap K M c ≠ 0 := sub_ne_zero.2 (hx c)
  have hinv' : (e (x - algebraMap K M c))⁻¹ ∈ Q.1 := by rw [← map_inv₀]; exact hmem _
  have hv1 : Q.1.valuation (e (x - algebraMap K M c)) < 1 := by
    rw [map_sub, AlgHom.commutes]; exact hc
  have hv2 : Q.1.valuation ((e (x - algebraMap K M c))⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hinv'
  have hez : e (x - algebraMap K M c) ≠ 0 := by
    intro h0; apply hz; exact e.toRingHom.injective (by simpa using h0)
  have h1 : Q.1.valuation (e (x - algebraMap K M c)) * Q.1.valuation ((e (x - algebraMap K M c))⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hez, map_one]
  have hlt := lt_of_le_of_lt (mul_le_mul_right hv2 _) (by rw [mul_one]; exact hv1)
  rw [h1] at hlt
  exact lt_irrefl _ hlt

def below [IsAlgClosed K] (hL : IsFunField K L) (e : M →ₐ[K] L)
    {x : M} (hx : ∀ c, x ≠ algebraMap K M c) (Q : HPlace K L) : HPlace K M :=
  ⟨Q.1.comap e.toRingHom, fun c => by rw [ValuationSubring.mem_comap]; simpa using Q.2.1 c,
    comap_ne_top hL e hx Q⟩

theorem below_val [IsAlgClosed K] (hL : IsFunField K L) (e : M →ₐ[K] L)
    {x : M} (hx : ∀ c, x ≠ algebraMap K M c) (Q : HPlace K L) :
    (below hL e hx Q).1 = Q.1.comap e.toRingHom := rfl

end A

section P2
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

theorem aeval_mem_fieldRange_of_coeffs_mem (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {v : Fin 2 → L} (hv : ∀ i, v i ∈ Set.range (algebraMap F L)) {p : MvPolynomial (Fin 2) K}
    (hp : HasCoeffsIn₃ (algebraMap κ K).fieldRange p) : MvPolynomial.aeval v p ∈ (algebraMap F L).fieldRange := by
  rw [CompatibilityTheory.MvPolynomial.as_sum p, map_sum]
  refine Subfield.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  obtain ⟨c, hc'⟩ := RingHom.mem_fieldRange.1 (hp d)
  refine Subfield.mul_mem _ ?_ (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ ?_ _)
  · rw [← hc', ← hc]; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩
  · obtain ⟨z, hz⟩ := hv i; exact RingHom.mem_fieldRange.2 ⟨z, hz⟩

end P2

theorem pic_ext {K L G : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup G] {f g : Pic K L →+ G}
    (h : ∀ Q, f (QuotientAddGroup.mk (Finsupp.single Q 1)) = g (QuotientAddGroup.mk (Finsupp.single Q 1))) :
    f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  refine Finsupp.addHom_ext fun Q n => ?_
  simp only [AddMonoidHom.comp_apply]
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  exact h Q

theorem part2 (hKE : GenericPointStatement₄) (hIz : PointMapFibreStatement) (hE2 : E2) (hE3 : E3) {κ F K L : Type} [Field κ] [Field F] [Field K]
    [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] [IsAlgClosed K] (hL : IsFunField K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) {a : κ}
    (ha : IsLegendreParameter (algebraMap κ K a)) (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ (Set.range (algebraMap F L)) u)
    (δ : AddMonoid.End (Pt (algebraMap κ K a))) (hδ : IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ) :
    ∃ u', HasCoordsIn₂ (Set.range (algebraMap F L)) u' ∧ ∀ x ∈ P0 K L, pu _ u' x = δ (pu _ u x) := by
  by_cases hN : IsNonconstantPoint (algebraMap κ K a) u
  swap
  · refine ⟨u, hu, fun x hx => ?_⟩
    rw [(hE2 K L _ hL ha u).2.2.1 hN x hx, map_zero]
  obtain ⟨M, iM, iA, g0, hGn⟩ := (hKE K _ ha).1
  obtain ⟨hNc0, hb, hPb, huniv⟩ := (hKE K _ ha).2 M g0 hGn
  obtain ⟨hM, x, y, hu0, hadj⟩ := hGn
  obtain ⟨e, he⟩ := huniv L u hN
  have hPl0 : IsPicardPullbackMap _ g0 (pl _ g0) := (hE3 K M _ hM ha g0 hNc0).2.1
  have hδ' : IsRationalEndomorphism (algebraMap κ K a) ((algebraMap κ K).fieldRange : Set K) δ := by
    rw [RingHom.coe_fieldRange]; exact hδ
  obtain ⟨w, hw, hwδ⟩ := exists_w hE2 ha hM hu0 hPl0 hPb hb δ hδ'
  have hx := x_coord_ne_algebraMap ha hM hNc0 hu0
  refine ⟨mp _ e w, ?_, fun z _ => ?_⟩
  · intro X'' Y'' hc'
    rcases co_cases w with h0 | ⟨X, Y, hXY⟩
    · rw [h0, mp_zero] at hc'
      obtain ⟨h, hc'⟩ := hc'
      exact (Point.some_ne_zero h hc'.symm).elim
    obtain ⟨e1, e2⟩ := co_eq hc' (co_mp _ e hXY)
    subst e1 e2
    have hxy' : HasAffineCoordinates₂ u (e x) (e y) := he ▸ co_mp _ e hu0
    obtain ⟨hx', hy'⟩ := hu _ _ hxy'
    have hv : ∀ i, ![e x, e y] i ∈ Set.range (algebraMap F L) := by
      intro i; fin_cases i
      · exact hx'
      · exact hy'
    obtain ⟨hX, hY⟩ := hw X Y hXY
    obtain ⟨p, q, hp, hq, -, rfl⟩ := hX
    obtain ⟨p', q', hp', hq', -, rfl⟩ := hY
    have key : ∀ r, HasCoeffsIn₃ (algebraMap κ K).fieldRange r →
        e (MvPolynomial.aeval ![x, y] r) ∈ (algebraMap F L).fieldRange := fun r hr => by
      rw [aeval_map']; exact aeval_mem_fieldRange_of_coeffs_mem hc hv hr
    refine ⟨?_, ?_⟩
    · rw [map_div₀]; exact RingHom.mem_fieldRange.1 ((algebraMap F L).fieldRange.div_mem (key p hp) (key q hq))
    · rw [map_div₀]; exact RingHom.mem_fieldRange.1 ((algebraMap F L).fieldRange.div_mem (key p' hp') (key q' hq'))
  · have hext : pu _ (mp _ e w) = AddMonoidHom.comp δ (pu _ u) := by
      apply pic_ext
      intro Q
      show pu _ (mp _ e w) (QuotientAddGroup.mk (Finsupp.single Q 1)) =
        δ (pu _ u (QuotientAddGroup.mk (Finsupp.single Q 1)))
      rw [(hE2 K L _ hL ha _).1 Q, (hE2 K L _ hL ha u).1 Q]
      rw [((hIz K M _ hM ha w).2.2 L e).2 (below hL e hx Q) Q rfl, ← hwδ, ← dw_vp_eq_vp hb w (below hL e hx Q),
        ← ((hIz K M _ hM ha g0).2.2 L e).2 (below hL e hx Q) Q rfl, he]
    rw [hext]; rfl

end PadicSections.G.LtL_T1_C
