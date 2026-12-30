import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.PolynomialPowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.IntegralTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.SplitOfDegree
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Polynomial IsLocalRing
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_3

variable {p : ℕ} [Fact p.Prime]

theorem constants (hAlg : Alg) {D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T}
    (a : AxOn D X ρ) (hlev : X.lev = ∅) {w : Place p} (hw : Tame w) (g : D.GK) (hg : w.IsFrob D.K g)
    {L : Type} [Field L] [IsAlgClosed L] (y : X.T →+* L) (hy : Function.Injective y) (α β : ZMod p → L)
    (hα : (X.H w).map y = ∏ l, (1 - C (α l) * Polynomial.X))
    (hβ : (ρ.poly g).map y = ∏ l, (1 - C (β l) * Polynomial.X))
    (hr : ∀ l, β l ≠ 0 ∧ (y.comp X.coefficientToHeckeAlgebra).IsIntegralElem (α l / β l)) (l : ZMod p) :
    α l ^ D.K1.toSubgroup.relIndex (w.D ⊓ D.K) = β l ^ D.K1.toSubgroup.relIndex (w.D ⊓ D.K) := by
  set d := D.K1.toSubgroup.relIndex (w.D ⊓ D.K) with hd
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  letI : Algebra X.T L := y.toAlgebra
  let L' := AlgebraicClosure (FractionRing (WeightAlgebra k D.d))
  let ι : WeightAlgebra k D.d →+* L' := (algebraMap (FractionRing (WeightAlgebra k D.d)) L').comp (algebraMap _ _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (WeightAlgebra k D.d)) L').injective.comp (IsFractionRing.injective _ _)
  obtain ⟨Φ, hΦ⟩ := exists_extend (R := L) hy (ι.comp a.ax)
  obtain ⟨hH0, hHd⟩ := X.H_deg w hw (by simp [hlev])
  have hαi : ∀ l, α l ∈ integralClosure X.T L := isIntegral_root hH0 (by rw [hcard]; exact hHd) α hα
  have hβi : ∀ l, β l ∈ integralClosure X.T L := isIntegral_root (ρ.coeff_zero g) (det_natDegree_le _ _) β hβ
  have hzi : ∀ l, α l / β l ∈ integralClosure X.T L := fun l => integralElem_tower _ _ (hr l).2
  let A : ZMod p → integralClosure X.T L := fun l => ⟨α l, hαi l⟩
  let B : ZMod p → integralClosure X.T L := fun l => ⟨β l, hβi l⟩
  let Z : ZMod p → integralClosure X.T L := fun l => ⟨α l / β l, hzi l⟩
  have hZ : Z l * B l = A l := Subtype.ext (div_mul_cancel₀ _ (hr l).1)
  let M : Matrix (ZMod p) (ZMod p) L' := (a.r ⟨g, a.hK g.2⟩).map ι
  have hmap : ∀ (Q : X.T[X]) (r : ZMod p → L) (hr : ∀ l, r l ∈ integralClosure X.T L),
      Q.map y = ∏ l, (1 - C (r l) * Polynomial.X) → Q.map a.ax = (a.r ⟨g, a.hK g.2⟩).charpolyRev →
      M.charpolyRev = ∏ l, (1 - C (Φ ⟨r l, hr l⟩) * Polynomial.X) := by
    intro Q r hr hQ hax
    have h1 : Q.map (algebraMap X.T (integralClosure X.T L)) = ∏ l, (1 - C ⟨r l, hr l⟩ * Polynomial.X) := by
      apply map_injective (integralClosure X.T L).val.toRingHom Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      exact hQ.trans (Finset.prod_congr rfl fun l _ => by simp)
    have h2 : ι.comp a.ax = Φ.comp (algebraMap X.T (integralClosure X.T L)) := RingHom.ext fun t => (hΦ t).symm
    have h3 : M.charpolyRev = Q.map (ι.comp a.ax) := by
      rw [← Polynomial.map_map, hax]; exact Amitsur.charpolyRev_map _ _
    rw [h3, h2, ← Polynomial.map_map, h1, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun l _ => by simp
  have hu : w.Unram D.K D.K1 := unram_K1 D w
  have hgd : (g : 𝔾 p) ^ d ∈ D.K1 := (hg.pow_mem_iff D.K1_le_K hu d).2 dvd_rfl
  let e : ZMod p → WeightAlgebra k D.d := fun j => MvPowerSeries.C (a.ψ j ((g : 𝔾 p) ^ d) : k.O) * (a.θ (D.ξ j ((g : 𝔾 p) ^ d)) : WeightAlgebra k D.d)
  have hM : M ^ d = Matrix.diagonal fun j => ι (e j) := by
    have h1 : M ^ d = (a.r (⟨g, a.hK g.2⟩ ^ d)).map ι := by
      rw [map_pow]; exact (map_pow ι.mapMatrix _ _).symm
    rw [h1]
    ext i j
    rw [Matrix.map_apply, a.hr, SubmonoidClass.coe_pow, D.act_K1 hgd, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact map_zero ι
  have hroot : ∀ r : ZMod p → L', M.charpolyRev = ∏ l, (1 - C (r l) * Polynomial.X) → ∃ j, r l ^ d = ι (e j) := by
    intro r h
    have := det_pow_sub M r h l d
    rw [hM, Matrix.scalar_apply, Matrix.diagonal_sub, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, sub_eq_zero.1 hj⟩
  obtain ⟨j, hj⟩ := hroot _ (hmap _ α hαi hα (a.F2 w hw g hg))
  obtain ⟨j', hj'⟩ := hroot _ (hmap _ β hβi hβ (a.rho g))
  let O := k.O
  let f : O →+* integralClosure X.T L := (algebraMap X.T (integralClosure X.T L)).comp X.coefficientToHeckeAlgebra
  have hΦf : Φ.comp f = ι.comp MvPowerSeries.C := RingHom.ext fun o => by
    simp only [f, RingHom.comp_apply, hΦ, a.axO]
  have hZf : f.IsIntegralElem (Z l) := by
    obtain ⟨q, hq, hev⟩ := (hr l).2
    refine ⟨q, hq, Subtype.val_injective ?_⟩
    change (integralClosure X.T L).val.toRingHom _ = _
    rw [hom_eval₂]
    exact hev
  let x : D.W := D.ξ j ((g : 𝔾 p) ^ d) * (D.ξ j' ((g : 𝔾 p) ^ d))⁻¹
  let c : Oˣ := a.ψ j ((g : 𝔾 p) ^ d) * (a.ψ j' ((g : 𝔾 p) ^ d))⁻¹
  have h1 : Φ (Z l) ^ d = ι (MvPowerSeries.C (c : O) * (a.θ x : WeightAlgebra k D.d)) := by
    have h2 : Φ (Z l) ^ d * ι (e j') = ι (e j) := by rw [← hj, ← hj', ← mul_pow, ← map_mul, hZ]
    have h3 : (MvPowerSeries.C (c : O) * (a.θ x : WeightAlgebra k D.d)) * e j' = e j := by
      simp only [e, c, x]
      rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, ← map_mul a.θ,
        inv_mul_cancel_right]
    refine mul_right_cancel₀ ((map_ne_zero_iff ι hι).2 ?_) (h2.trans (by rw [← map_mul, h3]))
    exact (((a.ψ j' ((g : 𝔾 p) ^ d)).isUnit.map (MvPowerSeries.C (σ := Fin D.d))).mul (a.θ _).isUnit).ne_zero
  have hx : x = 1 := by
    have : IsO p k.O := inferInstance
    refine (hAlg.2.2.2.2.2.2.2.1 p k.O D.d a.θ a.univ).1 x ?_
    have h4 : (ι.comp MvPowerSeries.C).IsIntegralElem (ι (MvPowerSeries.C (c : O) * (a.θ x : WeightAlgebra k D.d))) := by
      rw [← h1, ← map_pow, ← hΦf]
      refine integralElem_map f Φ ?_
      letI := f.toAlgebra
      exact IsIntegral.pow (R := O) hZf d
    obtain ⟨q, hq, hev⟩ := h4
    rw [← hom_eval₂, map_eq_zero_iff _ hι] at hev
    have h5 : IsIntegral O (MvPowerSeries.C (c : O) * (a.θ x : WeightAlgebra k D.d)) := ⟨q, hq, hev⟩
    have h6 := (isIntegral_algebraMap (R := O) (A := WeightAlgebra k D.d) (x := ((c⁻¹ : Oˣ) : O))).mul h5
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc, ← map_mul,
      Units.inv_mul, map_one, one_mul] at h6
    exact h6
  have hψ : a.ψ j ((g : 𝔾 p) ^ d) = a.ψ j' ((g : 𝔾 p) ^ d) :=
    a.psi_eq w _ D.K1 hw le_rfl (hg.pow D.K1_le_K hu) j j' (mul_inv_eq_one.1 hx)
  have h7 : Φ (Z l ^ d - 1) = 0 := by
    rw [map_sub, map_pow, h1, hx, map_one a.θ, map_one Φ]
    simp [c, hψ]
  have h8 : Z l ^ d - 1 = 0 :=
    eq_zero_of_integral f Φ (by rw [hΦf]; exact hι.comp MvPowerSeries.C_injective) (integralElem_pow_sub_one f hZf d) h7
  have h9 : (α l / β l) ^ d = 1 := congrArg Subtype.val (sub_eq_zero.1 h8)
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hr l).1)] at h9
  exact h9

end ArtinGaloisProofs.r15_3
