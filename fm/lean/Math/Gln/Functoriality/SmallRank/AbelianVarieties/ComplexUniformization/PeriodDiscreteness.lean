import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.TraceForm
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open TraceFormLinearAlgebra
variable {c : UnitaryAlgebraSetting}
theorem emb_add (x : FiniteAdelicUnitGroupData c) (y y' : c.B) : emb c x (y + y') = emb c x y + emb c x y' := by
  simp only [emb, TensorProduct.tmul_add, mul_add, map_add]
def adelicInvMulAddHom (x : FiniteAdelicUnitGroupData c) : c.B →+ c.D.V := AddMonoidHom.mk' (emb c x) (emb_add x)
theorem emb_rat (x : FiniteAdelicUnitGroupData c) (n : ℕ) [CharZero c.B] (y : c.B) : emb c x ((n : ℚ) • y) = n • emb c x y := by
  rw [Nat.cast_smul_eq_nsmul ℚ n y]
  exact map_nsmul (adelicInvMulAddHom x) n y
theorem emb_tors (x : FiniteAdelicUnitGroupData c) [CharZero c.B] (y : c.B) : ∃ n : ℕ, 0 < n ∧ emb c x ((n : ℚ) • y) ∈ c.D.Λ := by
  obtain ⟨n, hn, h⟩ := c.D.tors (emb c x y)
  exact ⟨n, hn, by rwa [emb_rat]⟩
theorem emb_gam {x : FiniteAdelicUnitGroupData c} {γ : c.Bˣ} {δ₀ : c.D.G} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x * (c.b.eG δ₀).1) (y : c.B) :
    emb c x (γ * y) = δ₀ • emb c x y := by
  apply c.b.eV.injective
  rw [c.b.groupEquiv_smul]
  simp only [emb, AddEquiv.apply_symm_apply]
  have h1 : (1 : Ad c.k) ⊗ₜ[c.k] ((γ : c.B) * y) = (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * (1 ⊗ₜ[c.k] y) := by
    change _ = ((1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B)) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have h2 : x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ = (c.b.eG δ₀).1 * x⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  rw [h1, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h2]
theorem fr_gam {ξ : c.k} {β : c.B} {γ : c.B} {r : ℚ}
    (h : β = algebraMap c.k c.B r * (star γ * β * γ)) (y y' : c.B) :
    fr ξ β y y' = r * fr ξ β (γ * y) (γ * y') := by
  rw [fr, fr, ← rationalTrace_ratCast_mul]
  congr 1
  set ar := algebraMap c.k c.B (r : c.k) with har
  have e1 : star y * β * y' = ar * (star (γ * y) * β * (γ * y')) := by
    conv_lhs => rw [h]
    rw [← mul_assoc (star y), ← Algebra.commutes, star_mul]
    simp only [mul_assoc]
    rfl
  rw [e1]
  generalize star (γ * y) * β * (γ * y') = Z
  rw [← mul_assoc, ← mul_assoc, har, ← map_mul, ← map_mul, mul_comm]
theorem one_holds₂ : One := by
  intro c i β x q γ r hL hE
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  obtain ⟨hr, hb, δ, hδ, hg⟩ := hE
  obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
  have hK := hδ₀.1
  have hemb := emb_gam (c := c) (x := x) (γ := γ) (δ₀ := δ₀) hg
  have hfr := fr_gam (ξ := c.b.ξ) hb
  have hβ : (β : c.B) ≠ 0 := β.ne_zero
  have h1 : 1 ≤ r⁻¹ := one_core c.b.ξ_ne hβ (fun y => emb c x y ∈ c.D.Λ) (emb_tors x) hL.ne
    (fun y y' => hL.int y y') (γ : c.B) (inv_pos.2 hr) (fun y hy => by rw [hemb]; exact (hK _).2 hy)
    (fun y y' => by rw [hfr y y', inv_mul_cancel_left₀ hr.ne'])
  have h2 : 1 ≤ r := one_core c.b.ξ_ne hβ (fun y => emb c x y ∈ c.D.Λ) (emb_tors x) hL.ne
    (fun y y' => hL.int y y') ((γ⁻¹ : c.Bˣ) : c.B) hr
    (fun y hy => by
      have := hemb (((γ⁻¹ : c.Bˣ) : c.B) * y)
      rw [Units.mul_inv_cancel_left] at this
      rw [this] at hy
      exact (hK _).1 hy)
    (fun y y' => by
      rw [hfr, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left])
  have h3 : r ≤ 1 := (one_le_inv₀ hr).1 h1
  exact le_antisymm h3 h2
theorem periodDiscreteness_holds : Disc := by
  intro c i τ q R hL
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  have := c.dat.central
  refine disc_core c.dat.dim (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch c.dat.definite c.b.ξ_ne
    τ.β.ne_zero τ.defn (fun y => emb c τ.x y ∈ c.D.Λ) (emb_tors τ.x) hL.ne (fun y y' => hL.int y y') _ ?_ ?_ R ?_
  · rintro γ ⟨⟨-, hb, -⟩, -⟩
    simpa using hb.symm
  · rintro γ ⟨⟨-, -, δ, hδ, hg⟩, -⟩ y hy
    obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
    rw [emb_gam hg]
    exact (hδ₀.1 _).2 hy
  · rintro γ ⟨-, h⟩ a b
    exact h a b
theorem spanPsi_holds : SpanPsi := by
  intro c
  have := c.dat.central
  exact UniformisationSurjectivity.span_top c.dat.dim (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch.1
end UnitaryShimuraModels.PeriodMap₃
