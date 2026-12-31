import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.DiscCentre
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.CoefficientSums
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2MC1
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem rd_eq_of_norm_sub_lt_one (U : TiltedModelCover X Y) {c c' : ℂ_[l]} (hc : IsAlgebraic ℚ_[l] c) (hc' : IsAlgebraic ℚ_[l] c')
    (h1 : ‖c‖ ≤ 1) (h1' : ‖c'‖ ≤ 1) (hd : ‖c - c'‖ < 1) : U.rd c = U.rd c' := by
  obtain ⟨w, rfl⟩ := (b.ok.2.2.2 c).2 hc
  obtain ⟨w', rfl⟩ := (b.ok.2.2.2 c').2 hc'
  have hw : w ∈ b.O := (b.ok.2.2.1 w).2 h1
  have hw' : w' ∈ b.O := (b.ok.2.2.1 w').2 h1'
  have e1 := U.xt.2.1 ⟨w, hw⟩
  have e2 := U.xt.2.1 ⟨w', hw'⟩
  simp only at e1 e2
  rw [e1, e2]
  congr 1
  rw [← sub_eq_zero, ← map_sub]
  set d : b.O := ⟨w, hw⟩ - ⟨w', hw'⟩
  have hdn : ¬ IsUnit d := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv1 : ‖b.j (v : Ω)‖ ≤ 1 := (b.ok.2.2.1 v).1 v.2
    have : (d : Ω) * v = 1 := by rw [← Subring.coe_mul, hv]; rfl
    have h2 : ‖b.j (d : Ω)‖ * ‖b.j (v : Ω)‖ = 1 := by rw [← norm_mul, ← map_mul, this, map_one, norm_one]
    have hdd : ‖b.j (d : Ω)‖ < 1 := by
      show ‖b.j (w - w')‖ < 1
      rw [map_sub]; exact hd
    nlinarith [norm_nonneg (b.j (d : Ω)), norm_nonneg (b.j (v : Ω))]
  have : IsLocalHom b.r := b.ok.1.2.2
  by_contra hne
  exact hdn ((isUnit_map_iff b.r d).1 (Ne.isUnit hne))

theorem isAlgebraic_of_mem_finite_extension {k' : FinitePadicSubfield l} {c : ℂ_[l]} (h : c ∈ k'.1) : IsAlgebraic ℚ_[l] c := by
  have := k'.2
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, h⟩ : k'.1))

theorem tilt_series_coeff_eq_rd (U : TiltedModelCover X Y) {x : F} {x' : S.K} (hx : ‖x' - X.ex x‖ ≤ ρ) (hk : ∀ j n, S.C.co x' j n ∈ k.1)
    (h1 : ‖x'‖ ≤ 1) (j : Fin (r + 1)) (n : ℤ) :
    U.C.co (TiltSeries U.C S.C x') j n = U.rd (S.C.co (X.ex x) j n) := by
  have hρ : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hx
  have hul : IsUltrametricDist ℂ_[l] := inferInstance
  have hc1 : ∀ j n, ‖S.C.co x' j n‖ ≤ 1 := fun j n => (S.C.nr x' 1 zero_le_one).1 h1 j n
  have hcd : ∀ j n, ‖S.C.co x' j n - S.C.co (X.ex x) j n‖ ≤ ρ := fun j n => by
    have := (S.C.nr (x' - X.ex x) ρ hρ0).1 hx j n
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  have hok : HasIntegralCoefficients S.C x' := fun j n => mem_integerSubring_iff.2 ⟨hk j n, hc1 j n⟩
  rw [coeff_tiltSeries U.C S.C hok j n, toIntegerSubring_of_mem (hok j n), U.xt.2.2.1]
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  have hb : ‖S.C.co (X.ex x) j n‖ ≤ 1 := by
    have : S.C.co (X.ex x) j n = S.C.co x' j n + -(S.C.co x' j n - S.C.co (X.ex x) j n) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc1 j n) (by rw [norm_neg]; exact (hcd j n).trans hρ.le))
  exact rd_eq_of_norm_sub_lt_one U (isAlgebraic_of_mem_finite_extension (hk j n)) (isAlgebraic_of_mem_finite_extension (hk' j n)) (hc1 j n) hb ((hcd j n).trans_lt hρ)

theorem mem_part_ring_of_integralOverChart_inv (i : Fin M.n) (a : F) (ha : a ∈ IntegralOverChart b M.t⁻¹) : a ∈ M.V i := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  refine mem_valuationSubring_of_isIntegral_closure (M.V i) _ ?_ a ha
  intro z hz
  rcases hz with rfl | ⟨c, hc, rfl⟩
  · have h1 := hG.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at h1
    have h2 : (M.V i).valuation M.t⁻¹ = 1 := by rw [map_inv₀, h1, inv_one]
    exact (ValuationSubring.valuation_le_one_iff _ _).1 h2.le
  · exact (hG.1 c).2 hc

theorem part_eq_of_pole_order_pos {i : Fin M.n} {x : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx : x ∈ IntegralOverChart b M.t)
    (jumpPattern_of_ne : ∀ i' ≠ i, M.red i' x = 0) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e) (j : Fin (r + 1))
    (hj : 0 < e j) : (X.w j).1 = i := by
  by_contra h
  have h0 := jumpPattern_of_ne _ h
  have hV := mem_part_ring_of_integralOverChart M (X.w j).1 x hx
  have hρ : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hx'
  obtain ⟨-, hval⟩ := (((X.xp.2.2 x).2.2.2 j).2)
  have hv0 : Val (X.w j).2 (M.red (X.w j).1 x) (b.r 0) := by
    rw [h0, map_zero]; show PadicSections.V.IsValueAtPlace _ _ _; unfold PadicSections.V.IsValueAtPlace; simp
  have hneg := ((hval hV 0).1 hv0).2 (-(2 * e j : ℤ)) (by omega)
  have h1 := (hSh.2.2.2.2.2 j).2 hj
  have hd : ‖S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ))‖ ≤ ρ := by
    have := (S.C.nr (x' - X.ex x) ρ hρ0).1 hx' j (-(2 * e j : ℤ))
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  have : S.C.co x' j (-(2 * e j : ℤ)) = (S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ))) +
      S.C.co (X.ex x) j (-(2 * e j : ℤ)) := by ring
  have h2 := IsUltrametricDist.norm_add_le_max (S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ)))
    (S.C.co (X.ex x) j (-(2 * e j : ℤ)))
  rw [← this, h1] at h2
  have := max_lt (hd.trans_lt hρ) hneg
  linarith

theorem mem_range_algebraMap_of_image_const {κ' F' K' L' : Type} [Field κ'] [Field F'] [Field K'] [Field L'] [Algebra κ' F'] [Algebra κ' K']
    [Algebra K' L'] [Algebra F' L'] (hE : PadicSections.V.IsConstantFieldExtension κ' F' K' L') {g : F'} {c : K'}
    (h : algebraMap F' L' g = algebraMap K' L' c) : g ∈ Set.range (algebraMap κ' F') := by
  by_contra hg
  have h1g : (1 : F') ≠ g := fun h1 => hg ⟨1, by rw [map_one, h1]⟩
  have hli : LinearIndepOn κ' id (({1, g} : Finset F') : Set F') := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    refine linearIndepOn_id_pair one_ne_zero fun a ha => hg ⟨a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact ha
  have hli' := hE.2 {1, g} hli
  have hp : LinearIndepOn K' (algebraMap F' L') (({1, g} : Finset F') : Set F') := hli'
  rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ h1g] at hp
  have := (hp c (-1) (by rw [h, map_one, Algebra.algebraMap_eq_smul_one]; simp)).2
  exact one_ne_zero (neg_eq_zero.1 this)

theorem legendre_curve_map {K' L' : Type} [Field K'] [Field L'] (f : K' →+* L') (a' : K') : (LegendreAffineCurve a').map f = LegendreAffineCurve (f a') := by
  simp [LegendreAffineCurve, WeierstrassCurve.map]

theorem coords_lifted_point (U : TiltedModelCover X Y) (i : Fin M.n) (u : PtL a (M.Fb i)) {x y : M.Fb i} (h : HasAffineCoordinates₂ u x y) :
    HasAffineCoordinates₂ (U.up i u) (algebraMap _ (U.L i) x) (algebraMap _ (U.L i) y) := by
  obtain ⟨hn, rfl⟩ := h
  have ha : algebraMap (M.Fb i) (U.L i) (algebraMap κ (M.Fb i) a) = algebraMap B (U.L i) (algebraMap κ B a) :=
    (U.xt.1 i).2.2.2.2.2.2.2.2 a
  obtain ⟨h', e⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap (M.Fb i) (U.L i)) ha hn
  exact ⟨h', e⟩

theorem isNonconstantPoint_lifted_point (U : TiltedModelCover X Y) (i : Fin M.n) (u : PtL a (M.Fb i)) {x y : M.Fb i} (h : HasAffineCoordinates₂ u x y) (hN : IsNonconstantPoint a u) :
    IsNonconstantPoint (algebraMap κ B a) (U.up i u) := by
  have hXt := U.xt.1 i
  have hE : PadicSections.V.IsConstantFieldExtension κ (M.Fb i) B (U.L i) := hXt.2.2.2.2.2.2.2.1
  rintro ⟨c, hc⟩
  obtain ⟨h', e'⟩ := coords_lifted_point U i u h
  rcases c with _ | ⟨c₁, c₂, hcn⟩
  · have h0 : ct (algebraMap κ B a) (0 : Pt (algebraMap κ B a)) = (0 : PtL (algebraMap κ B a) (U.L i)) :=
      LtL_E2_A.im_zero' _ _
    rw [← hc] at e'
    exact ne_zero_of_coords ⟨h', e'⟩ h0
  · obtain ⟨hcn', ec⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap B (U.L i)) rfl hcn
    have ec' : ct (algebraMap κ B a) (.some c₁ c₂ hcn) = (.some _ _ hcn' : PtL (algebraMap κ B a) (U.L i)) := ec
    rw [← hc, ec'] at e'
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at e'
    obtain ⟨⟨d₁, rfl⟩, ⟨d₂, rfl⟩⟩ : x ∈ Set.range (algebraMap κ (M.Fb i)) ∧ y ∈ Set.range (algebraMap κ (M.Fb i)) :=
      ⟨mem_range_algebraMap_of_image_const hE e'.1.symm, mem_range_algebraMap_of_image_const hE e'.2.symm⟩
    obtain ⟨hn, rfl⟩ := h
    have hd : (LegendreAffineCurve a).Nonsingular d₁ d₂ := by
      have := ((LegendreAffineCurve a).map_nonsingular (algebraMap κ (M.Fb i)).injective d₁ d₂).1
      rw [legendre_curve_map] at this
      exact this hn
    obtain ⟨hd', ed⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hd
    exact hN ⟨.some d₁ d₂ hd, ed⟩
end U2MC1
end PadicSections.G.LocalCurveModels
