import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.FrobeniusSubgroups
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly IsLocalRing

variable {B : Base} {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep)
include hk

theorem norm_le_one (x : k.O) : ‖(x : DworkFamily.St.Ql B.p)‖ ≤ 1 := by
  have hm : (x : DworkFamily.St.Ql B.p) ∈ ArtinGalois.Fam.Oof B c.Ep := by rw [← hk]; exact x.2
  exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.mp hm.2

theorem norm_unit (u : k.Oˣ) : ‖((u : k.O) : DworkFamily.St.Ql B.p)‖ = 1 := by
  have h1 := norm_le_one k hk (u : k.O)
  have h2 := norm_le_one k hk ((u⁻¹ : k.Oˣ) : k.O)
  have h3 : ((u : k.O) : DworkFamily.St.Ql B.p) * ((u⁻¹ : k.Oˣ) : k.O) = 1 := by
    have := congrArg Subtype.val (Units.mul_inv u)
    rw [Subring.coe_mul] at this; exact this
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : k.O) : DworkFamily.St.Ql B.p), norm_nonneg (((u⁻¹ : k.Oˣ) : k.O) : DworkFamily.St.Ql B.p)]

theorem exists_small (n : ℕ) : ∃ ε > (0 : ℝ), ∀ x : k.O, ‖(x : DworkFamily.St.Ql B.p)‖ < ε → x ∈ maximalIdeal k.O ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible k.O
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hpos : 0 < ‖(ϖ : DworkFamily.St.Ql B.p)‖ := norm_pos_iff.2 (fun h => hϖ0 (Subtype.ext h))
  have hlt : ‖(ϖ : DworkFamily.St.Ql B.p)‖ < 1 := by
    refine lt_of_le_of_ne (norm_le_one k hk ϖ) fun h1 => hϖ.not_isUnit ?_
    have hm : (ϖ : DworkFamily.St.Ql B.p) ∈ ArtinGalois.Fam.Oof B c.Ep := by rw [← hk]; exact ϖ.2
    have hm' : (ϖ : DworkFamily.St.Ql B.p)⁻¹ ∈ ArtinGalois.Fam.Oof B c.Ep := by
      refine ⟨c.Ep.inv_mem hm.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.mpr ?_⟩
      rw [norm_inv, h1, inv_one]
    have e : (k.O : Set (DworkFamily.St.Ql B.p)) = (ArtinGalois.Fam.Oof B c.Ep : Set (DworkFamily.St.Ql B.p)) := congrArg _ hk
    have hmem : (ϖ : DworkFamily.St.Ql B.p)⁻¹ ∈ k.O := by rw [← SetLike.mem_coe, e]; exact hm'
    have h2 : ϖ * ⟨_, hmem⟩ = 1 := Subtype.ext (by
      simp only [Subring.coe_mul, Subring.coe_one]
      exact mul_inv_cancel₀ (fun h => hϖ0 (Subtype.ext h)))
    exact ⟨⟨ϖ, ⟨_, hmem⟩, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  refine ⟨‖(ϖ : DworkFamily.St.Ql B.p)‖ ^ n, pow_pos hpos n, fun x hx => ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  by_cases hx0 : x = 0
  · rw [hx0]; exact dvd_zero _
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  have hn : ‖((u * ϖ ^ m : k.O) : DworkFamily.St.Ql B.p)‖ = ‖(ϖ : DworkFamily.St.Ql B.p)‖ ^ m := by
    rw [Subring.coe_mul, norm_mul, norm_unit k hk u, one_mul, Subring.coe_pow, norm_pow]
  rw [hn] at hx
  have hmn : n < m := (pow_lt_pow_iff_right_of_lt_one₀ hpos hlt).1 hx
  exact Dvd.dvd.mul_left (pow_dvd_pow ϖ hmn.le) _

end ArtinGaloisProofs.rk_ax
