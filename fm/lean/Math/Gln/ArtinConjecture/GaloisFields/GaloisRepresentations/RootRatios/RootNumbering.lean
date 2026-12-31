import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.PolynomialPowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.IntegralTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.SplitOfDegree
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_3

variable {p : ℕ} [Fact p.Prime]

theorem charZero_of_injective {D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} (X : Fam D k m) {L : Type} [Field L] (y : X.T →+* L)
    (hy : Function.Injective y) : CharZero L := by
  refine charZero_of_injective_ringHom (f := (y.comp X.coefficientToHeckeAlgebra)) (hy.comp ?_)
  exact X.cover.2.2.2.2.comp (MvPowerSeries.C_injective (σ := Fin m) (R := k.O))

theorem ratios (hAlg : Alg) (h113 : SplitFrobeniusRootsExist) (𝓦 : FamilySystem p) (hL : 𝓦.Laws) (hC : 𝓦.Const) (i : 𝓦.I) (k : 𝓦.Kf)
    (w : Place p) (hw : Tame w) (g : (𝓦.D i).GK) (hg : w.IsFrob (𝓦.D i).K g) {L : Type} [Field L] [IsAlgClosed L]
    (y : (𝓦.Y i k).T →+* L) (hy : Function.Injective y) :
    ∃ α β : ZMod p → L, ((𝓦.Y i k).H w).map y = ∏ l, (1 - C (α l) * Polynomial.X) ∧
      ((𝓦.ρ i k).poly g).map y = ∏ l, (1 - C (β l) * Polynomial.X) ∧
      ∀ l, β l ≠ 0 ∧ (y.comp (𝓦.Y i k).coefficientToHeckeAlgebra).IsIntegralElem (α l / β l) := by
  have : CharZero L := charZero_of_injective _ y hy
  obtain ⟨i', h, -, hdvd⟩ := hL.deg i w hw _ (relIndex_pos (𝓦.D i).K1 (w.D ⊓ (𝓦.D i).F))
  have E := hL.ext h
  have hs : Spl (𝓦.D i') w := ⟨hw, split_of_deg E w hdvd⟩
  obtain ⟨φ', hφ'⟩ := w.exists_isFrob (𝓦.D i').K
  let g' : (𝓦.D i').GK := ⟨φ', hφ'.1⟩
  obtain ⟨α', β', R⟩ := h113 hAlg p (𝓦.D i') (𝓦.D i') _ _ _ _ (𝓦.ax i' k) (hL.lev i' k) (hL.r01 i' k) w hs g' hφ'
  have hle : (𝓦.D i').K ≤ (𝓦.D i).K := by rw [E.K]; exact inf_le_left
  obtain ⟨e, he⟩ := w.resDeg_dvd hle
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by
    have := w.resDeg_pos (𝓦.D i').K; rw [he, h0, mul_zero] at this; exact lt_irrefl _ this
  let P' := (𝓦.ax i' k).P
  let T' := (𝓦.Y i' k).T
  have : IsDomain T' := (𝓦.Y i' k).cover.1
  have : Module.Finite (WeightAlgebra (𝓦.cf k) (𝓦.m i')) T' := (𝓦.Y i' k).cover.2.2.2.1
  have : IsNoetherianRing T' := IsNoetherianRing.of_finite (WeightAlgebra (𝓦.cf k) (𝓦.m i')) T'
  letI : Algebra T' (Hat P') := (toHat P').toAlgebra
  have hinj : Function.Injective (algebraMap T' (Hat P')) := (hAlg.2.2.1 T' P').2.1 inferInstance
  obtain ⟨Ψ, hΨ⟩ := exists_extend hinj (y.comp (𝓦.bc h k).b)
  have hd : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨hH0, hHd⟩ := (𝓦.Y i' k).H_deg w hw (by simp [hL.lev i' k])
  have hαi : ∀ l, α' l ∈ integralClosure T' (Hat P') :=
    isIntegral_root hH0 (by rw [hd]; exact hHd) α' R.H
  have hβi : ∀ l, β' l ∈ integralClosure T' (Hat P') :=
    isIntegral_root ((𝓦.ρ i' k).coeff_zero g') (det_natDegree_le _ _) β' R.P
  let x : ZMod p → Hat P' := fun l => α' l * ↑((R.unit l).2.unit⁻¹)
  have hx : ∀ l, x l * β' l = α' l := fun l => by
    simp only [x, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hxO : ∀ l, ((toHat P').comp (𝓦.Y i' k).coefficientToHeckeAlgebra).IsIntegralElem (x l) := fun l =>
    hC i' k w g' α' β' l (x l) hs hφ' R (hx l)
  have hxi : ∀ l, x l ∈ integralClosure T' (Hat P') := fun l => integralElem_tower _ _ (hxO l)
  let a : ZMod p → L := fun l => Ψ ⟨α' l, hαi l⟩
  let b : ZMod p → L := fun l => Ψ ⟨β' l, hβi l⟩
  let c : ZMod p → L := fun l => Ψ ⟨x l, hxi l⟩
  have hab : ∀ l, c l * b l = a l := fun l => by
    simp only [a, b, c, ← map_mul]; exact congrArg Ψ (Subtype.ext (hx l))
  have hmap : ∀ (Q : T'[X]) (r : ZMod p → Hat P') (hr : ∀ l, r l ∈ integralClosure T' (Hat P')),
      Q.map (toHat P') = ∏ l, (1 - C (r l) * Polynomial.X) →
      Q.map (y.comp (𝓦.bc h k).b) = ∏ l, (1 - C (Ψ ⟨r l, hr l⟩) * Polynomial.X) := by
    intro Q r hr hQ
    have h1 : Q.map (algebraMap T' (integralClosure T' (Hat P'))) = ∏ l, (1 - C ⟨r l, hr l⟩ * Polynomial.X) := by
      apply map_injective (integralClosure T' (Hat P')).val.toRingHom Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      exact hQ.trans (Finset.prod_congr rfl fun l _ => by simp)
    have h2 : y.comp (𝓦.bc h k).b = Ψ.comp (algebraMap T' (integralClosure T' (Hat P'))) := RingHom.ext fun t => (hΨ t).symm
    rw [h2, ← Polynomial.map_map, h1, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun l _ => by simp
  have hcO : ∀ l, (y.comp (𝓦.Y i k).coefficientToHeckeAlgebra).IsIntegralElem (c l) := by
    intro l
    obtain ⟨q, hq, hev⟩ := hxO l
    refine ⟨q, hq, ?_⟩
    have hcomp : y.comp (𝓦.Y i k).coefficientToHeckeAlgebra = Ψ.comp ((algebraMap T' (integralClosure T' (Hat P'))).comp (𝓦.Y i' k).coefficientToHeckeAlgebra) := by
      refine RingHom.ext fun o => ?_
      have h1 : (𝓦.bc h k).b (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) T' (MvPowerSeries.C o)) =
          algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _ (𝓦.sm h k (MvPowerSeries.C o)) := (𝓦.bc h k).hb _
      have h2 : 𝓦.sm h k (MvPowerSeries.C o) = MvPowerSeries.C o := (𝓦.sm h k).commutes o
      rw [h2] at h1
      exact (congrArg y h1).symm.trans (hΨ _).symm
    rw [hcomp, ← hom_eval₂]
    have : q.eval₂ ((algebraMap T' (integralClosure T' (Hat P'))).comp (𝓦.Y i' k).coefficientToHeckeAlgebra) ⟨x l, hxi l⟩ = 0 := by
      apply Subtype.val_injective
      change (integralClosure T' (Hat P')).val.toRingHom _ = _
      rw [hom_eval₂]
      exact hev
    rw [this, map_zero]
  obtain ⟨hG0, hGd⟩ := (𝓦.Y i k).H_deg w hw (by simp [hL.lev i k])
  obtain ⟨β, hβ⟩ := exists_roots (((𝓦.ρ i k).poly g).map y)
    (by rw [coeff_map, Det.coeff_zero, map_one]) ((natDegree_map_le).trans (det_natDegree_le _ _))
  have hres : w.resDeg (𝓦.D i').K.toSubgroup = e * w.resDeg (𝓦.D i).K.toSubgroup := he.trans (mul_comm _ _)
  obtain ⟨α₀, hα₀, hαe⟩ := (𝓦.bc h k).pow w hw (by simp [hL.lev i k]) (by simp [hL.lev i' k]) e hres L y
  rw [Polynomial.map_map] at hαe
  let u : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq hd
  let α : ZMod p → L := fun l => α₀ (u l)
  have hα : ((𝓦.Y i k).H w).map y = ∏ l, (1 - C (α l) * Polynomial.X) :=
    hα₀.trans (u.prod_comp fun l => (1 - C (α₀ l) * Polynomial.X)).symm
  replace hαe := hαe.trans (u.prod_comp fun l => (1 - C (α₀ l ^ e) * Polynomial.X)).symm
  obtain ⟨σ, hσ⟩ := perm_of_prod_eq (α := fun l => α l ^ e) (β := a) (hαe.symm.trans (hmap _ α' hαi R.H))
  let g'' : (𝓦.D i).GK := ⟨φ', hle hφ'.1⟩
  have h3 : (𝓦.ρ i k).poly g'' = (𝓦.ρ i k).poly (g ^ e) := by
    have h4 := hg.of_le hφ' hle
    rw [he, Nat.mul_div_cancel_left _ (w.resDeg_pos _)] at h4
    have := (hL.r01 i k).rho.lev (g ^ e) ((g ^ e)⁻¹ * g'') (inertia_mem_levelKer (𝓦.D i) hw (by simpa [g''] using h4))
    rwa [mul_inv_cancel_left] at this
  have h5 : (((𝓦.ρ i' k).poly g').map (y.comp (𝓦.bc h k).b)) = ∏ l, (1 - C (β l ^ e) * Polynomial.X) := by
    rw [← Polynomial.map_map, hL.rho h k g' g'' rfl, h3]
    exact det_roots_pow _ g y β hβ he0
  obtain ⟨τ, hτ⟩ := perm_of_prod_eq (α := b) (β := fun l => β l ^ e) ((hmap _ β' hβi R.P).symm.trans h5)
  refine ⟨α, fun l => β (τ (σ l)), hα, ?_, fun l => ⟨det_roots_ne_zero _ g y β hβ _, ?_⟩⟩
  · rw [hβ]; exact ((σ.trans τ).prod_comp fun l => (1 - C (β l) * Polynomial.X)).symm
  · refine integralElem_of_pow _ he0 ?_
    have h6 : (α l / β (τ (σ l))) ^ e = c (σ l) := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (det_roots_ne_zero _ g y β hβ _)), hσ l, ← hab]
      exact congrArg _ (hτ _)
    rw [h6]
    exact hcO _

end ArtinGaloisProofs.r15_3
