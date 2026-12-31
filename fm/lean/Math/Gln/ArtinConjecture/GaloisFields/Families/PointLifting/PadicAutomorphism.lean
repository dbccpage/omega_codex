import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.LyingOver
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

section sig
variable {p : ℕ} [Fact p.Prime]

theorem sigma_ex (O : Subring (PadicAlgCl p)) (j : O →+* PadicAlgCl p) (a : ℤ_[p] →+* O)
    (ha : ∀ x, (a x : PadicAlgCl p) = algebraMap ℚ_[p] _ x) (hja : ∀ x, j (a x) = algebraMap ℚ_[p] _ x)
    (h2 : ∀ o : O, o ≠ 0 → ∃ (o' : O) (m : ℕ), o * o' = (p : O) ^ m) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ o : O, σ (j o) = o := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hjp : j (p : O) = (p : PadicAlgCl p) := map_natCast j p
  let K' := Localization.Away (p : O)
  let τ : K' →+* PadicAlgCl p := IsLocalization.Away.lift (p : O) (g := j) (by rw [hjp]; exact hp0.isUnit)
  let ι : K' →+* PadicAlgCl p := IsLocalization.Away.lift (p : O) (g := O.subtype) (by
    rw [map_natCast]; exact hp0.isUnit)
  have hτ : ∀ o : O, τ (algebraMap O K' o) = j o := fun o => IsLocalization.Away.lift_eq _ _ o
  have hι : ∀ o : O, ι (algebraMap O K' o) = o := fun o => IsLocalization.Away.lift_eq _ _ o
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    by_contra hne
    obtain ⟨o', m, e⟩ := h2 o hne
    have := congrArg j e
    rw [map_mul, ho, zero_mul, map_pow, hjp] at this
    exact pow_ne_zero m hp0 this.symm
  have hτi : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨o, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (p : O)) z
    have e := IsLocalization.mk'_spec K' o s
    have e2 := congrArg τ e
    rw [map_mul, hz, zero_mul, hτ] at e2
    have ho : o = 0 := hj (by rw [← e2, map_zero])
    subst ho
    exact IsLocalization.mk'_zero s
  let g0 : ℤ_[p] →+* K' := (algebraMap O K').comp a
  have hu : ∀ x : nonZeroDivisors ℤ_[p], IsUnit (g0 x) := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
    have e := PadicInt.unitCoeff_spec hx0
    show IsUnit (g0 x)
    rw [e, map_mul, map_pow, map_natCast]
    refine (Units.isUnit _ |>.map g0).mul ?_
    refine IsUnit.pow _ ?_
    have := IsLocalization.Away.algebraMap_isUnit (S := K') (p : O)
    rwa [map_natCast] at this
  let g : ℚ_[p] →+* K' := IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (S := ℚ_[p]) hu
  have hg : ∀ x : ℤ_[p], g (algebraMap ℤ_[p] ℚ_[p] x) = g0 x := fun x => IsLocalization.lift_eq hu x
  have hτg : τ.comp g = algebraMap ℚ_[p] (PadicAlgCl p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, hg, g0, hτ, hja]
    rfl
  have hιg : ι.comp g = algebraMap ℚ_[p] (PadicAlgCl p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, hg, g0, hι, ha]
    rfl
  have hint : τ.IsIntegral := by
    intro x
    have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
    refine ⟨(minpoly ℚ_[p] x).map g, (minpoly.monic hx).map _, ?_⟩
    rw [Polynomial.eval₂_map, hτg]
    exact minpoly.aeval ℚ_[p] x
  obtain ⟨y, hy⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_lift τ hτi hint ι
  have hyq : ∀ q : ℚ_[p], y (algebraMap ℚ_[p] _ q) = algebraMap ℚ_[p] _ q := by
    intro q
    have e1 : algebraMap ℚ_[p] (PadicAlgCl p) q = τ (g q) := (RingHom.congr_fun hτg q).symm
    have e2 : ι (g q) = algebraMap ℚ_[p] (PadicAlgCl p) q := RingHom.congr_fun hιg q
    exact (congrArg y e1).trans ((RingHom.congr_fun hy (g q)).trans e2)
  let yA : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p := { y with commutes' := hyq }
  refine ⟨AlgEquiv.ofBijective yA (Algebra.IsAlgebraic.algHom_bijective yA), fun o => ?_⟩
  show y (j o) = o
  rw [← hτ, ← RingHom.comp_apply y τ, hy, hι]

end sig
end ArtinGaloisProofs.AnchorLifting
