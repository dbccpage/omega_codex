import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.RootMultiplicity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

open ValuationOrderLemmas (ord)
section U2MC9
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

section Dg
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem deg_single_place_eq_one (hF : IsFunField K L) (Q : HPlace K L) : HDiv.deg (Finsupp.single Q (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_all K L hF Q]; simp

theorem deg_eq_zero_of_class_mem_picZero (hF : IsFunField K L) (D : HDiv K L) (hD : (QuotientAddGroup.mk D : Pic K L) ∈ P0 K L) :
    HDiv.deg D = 0 := by
  let φ : Pic K L →+ ℤ := QuotientAddGroup.lift (Prin K L) (degHom K L)
    (fun D hD => (AddMonoidHom.mem_ker).2 (PadicSections.K.deg_principal_eq_zero K L hF D hD))
  have hP0 : P0 K L ≤ φ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨Q, Q', rfl⟩
    show φ (df Q Q') = 0
    unfold df
    rw [QuotientAddGroup.lift_mk]
    show HDiv.deg _ = 0
    have := map_sub (degHom K L) (Finsupp.single Q 1) (Finsupp.single Q' 1)
    change HDiv.deg _ = HDiv.deg _ - HDiv.deg _ at this
    rw [this, deg_single_place_eq_one hF, deg_single_place_eq_one hF, sub_self]
  have := hP0 hD
  rw [AddMonoidHom.mem_ker, QuotientAddGroup.lift_mk] at this
  exact this

theorem divisor_eq_zero_of_nonneg_of_deg_zero₂ (hF : IsFunField K L) (D : HDiv K L) (h0 : ∀ Q, 0 ≤ D Q) (hd : HDiv.deg D = 0) : D = 0 := by
  have hsum : HDiv.deg D = ∑ Q ∈ D.support, D Q := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun Q _ => ?_
    show D Q * (Q.deg : ℤ) = D Q
    rw [PadicSections.V.CPDeg1_all K L hF Q]; simp
  rw [hsum] at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun Q _ => h0 Q).1 hd
  ext Q
  by_cases hQ : Q ∈ D.support
  · exact hz Q hQ
  · simpa using hQ

theorem deg_sum_smul_single (hF : IsFunField K L) {ι : Type} (T : Finset ι) (c : ι → ℤ) (Q : ι → HPlace K L) :
    HDiv.deg (∑ q ∈ T, c q • Finsupp.single (Q q) (1 : ℤ)) = ∑ q ∈ T, c q := by
  have := map_sum (degHom K L) (fun q => c q • Finsupp.single (Q q) (1 : ℤ)) T
  change HDiv.deg _ = ∑ q ∈ T, HDiv.deg _ at this
  rw [this]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 := map_zsmul (degHom K L) (c q) (Finsupp.single (Q q) (1 : ℤ))
  change HDiv.deg _ = c q • HDiv.deg _ at h2
  rw [h2, deg_single_place_eq_one hF, smul_eq_mul, mul_one]
end Dg

theorem coeff_chordNumerator_pole_ne_zero (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) {i : Fin M.n} {j : Fin (r + 1)} (hp : (X.w j).1 = i)
    (u : PtL a (M.Fb i)) {x y : F} (hCo : HasAffineCoordinates₂ u (M.red i x) (M.red i y)) {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e)
    (he : 0 < e j) {x₀ y₀ x₁ y₁ : B} (hx01 : x₁ ≠ x₀) (hy01 : y₁ + y₀ ≠ 0) :
    U.C.co (ChordNumerator U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') x₀ y₀ x₁ y₁) j (-(3 * e j : ℤ)) ≠ 0 := by
  subst hp
  exact chordNumerator_leading_coeff_ne_zero U hY j hx hy hx' hy' hSh he (coords_lifted_point U _ u hCo) hx01 hy01

theorem pi_single_place_cast (U : TiltedModelCover X Y) {p i : Fin M.n} (hp : p = i) (Q Q' : HPlace B (U.L p)) :
    Pi.single (M := fun i' => Pic B (U.L i')) p (df Q Q') = Pi.single i (df (hp ▸ Q) (hp ▸ Q')) := by
  subst hp; rfl

theorem x_ne_and_y_add_ne_zero_of_near (U : TiltedModelCover X Y) {p₀ p₁ : Pt (algebraMap κ B a)} {x₀ y₀ x₁ y₁ : B} (h₀ : HasAffineCoordinates₂ p₀ x₀ y₀)
    (h₁ : HasAffineCoordinates₂ p₁ x₁ y₁) (hy0 : ‖y₀‖ = 1) (hy : ‖y₁ - y₀‖ < 1) (hne : p₁ ≠ p₀) : x₁ ≠ x₀ ∧ y₁ + y₀ ≠ 0 := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have h2 : ‖(2 : B)‖ = 1 := by
    have := norm_algebraMap_residue_eq_one₂ U (d := 2) E.ok.2.1.1.1
    rwa [map_ofNat] at this
  have h2y : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2, hy0, one_mul]
  have hs : ‖y₁ + y₀‖ = 1 := by
    have e : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2y]; exact hy.ne'), h2y]
    exact max_eq_left hy.le
  refine ⟨fun hx => ?_, fun h0 => by rw [h0, norm_zero] at hs; exact zero_ne_one hs⟩
  obtain ⟨hP0, rfl⟩ := h₀
  obtain ⟨hP1, rfl⟩ := h₁
  subst hx
  rcases LtL_E3_D.y_sq _ hP0 hP1 with h | h
  · subst h; exact hne rfl
  · rw [h] at hs
    have : -y₀ + y₀ = 0 := by ring
    rw [this, norm_zero] at hs
    exact zero_ne_one hs
end U2MC9
end PadicSections.G.LocalCurveModels
