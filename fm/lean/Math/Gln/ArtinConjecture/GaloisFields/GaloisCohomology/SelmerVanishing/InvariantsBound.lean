import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.CommutantTorsion
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.ComplexConjugation
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointInvariantsBound

theorem main {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E} {r₀ r₁ : Rep p (OE S.E)}
    (h : Pts S x₀ x₁ r₀ r₁) (m : ℕ) (x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ S.E m))
    (hx : ∀ g ∈ Gal S.F, am S.E S.δ r₀ m g x = x) : (p : IntegersModPrimePow₃ S.E m) ^ S.ν • x = 0 := by
  classical
  set mkm := Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ m}) with hmkm
  have hp2 : p ≠ 2 := by have := S.mod.p7; omega
  have pm0 : (p : IntegersModPrimePow₃ S.E m) ^ m = 0 := by
    rw [← map_natCast mkm, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := two_unit (R := IntegersModPrimePow₃ S.E m) p m (Fact.out) hp2 pm0
  have hx' : ∀ g ∈ Gal S.F, adM S.δ (push mkm r₀) g x = x := fun g hg => hx g hg
  have hc1 : ∀ g ∈ Gal (kF S.δ S.F), (push mkm r₀ g).val * x = x * (push mkm r₀ g).val := by
    intro g hg
    have e := hx' g (mem_gal_and_apply_eq_of_mem_gal_kF hg).1
    rw [adM_of_apply_eq _ (mem_gal_and_apply_eq_of_mem_gal_kF hg).2] at e
    calc (push mkm r₀ g).val * x
        = (push mkm r₀ g).val * x * ((push mkm r₀ g)⁻¹.val * (push mkm r₀ g).val) := by
          rw [Units.inv_mul, Matrix.mul_one]
      _ = x * (push mkm r₀ g).val := by rw [← Matrix.mul_assoc, e]
  have hc2 := comm_span mkm (TT S.δ S.F r₀) x (by
    rintro t ⟨g, hg, rfl⟩
    have e : (1 - (r₀ g).val).map mkm = 1 - (push mkm r₀ g).val := by
      rw [Matrix.map_sub _ (map_sub mkm), Matrix.map_one _ (map_zero _) (map_one _)]; rfl
    rw [e, sub_mul, mul_sub, one_mul, mul_one, hc1 g hg])
  obtain ⟨c, hcF, hcδ, -⟩ := ArtinGaloisProofs.QuadraticCharacterAdjoint.exists_c S.mod.ok
  have e := hx' c hcF
  rw [adM_of_apply_ne _ hcδ] at e
  refine core (p : IntegersModPrimePow₃ S.E m) u S.ν m hu pm0 x _ _ (Units.mul_inv _) e fun Y => ?_
  let Yt : Matrix (Fin p) (Fin p) (OE S.E) := fun i k => (Ideal.Quotient.mk_surjective (Y i k)).choose
  have hYt : ∀ i k, mkm (Yt i k) = Y i k := fun i k => (Ideal.Quotient.mk_surjective (Y i k)).choose_spec
  obtain ⟨t, ht, hd⟩ := span0 S h Yt
  let Zt : Matrix (Fin p) (Fin p) (OE S.E) := fun i k => (Ideal.mem_span_singleton'.1 (hd i k)).choose
  have hZt : ∀ i k, Zt i k * (p : OE S.E) ^ (2 * S.ν + 1) = 2 * (p : OE S.E) ^ S.ν * Yt i k - t i k :=
    fun i k => (Ideal.mem_span_singleton'.1 (hd i k)).choose_spec
  refine ⟨t.map mkm, Zt.map mkm, ?_, hc2 t ht⟩
  ext i k
  have e := congrArg mkm (hZt i k)
  simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat, hYt] at e
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  rw [mul_comm ((p : IntegersModPrimePow₃ S.E m) ^ (2 * S.ν + 1)), e]; ring

end ArtinGaloisProofs.AdjointInvariantsBound

theorem ArtinGalois.Sel.adjointH0UniformlyBounded_holds : ArtinGalois.Sel.AdjointH0UniformlyBounded := by
  unfold ArtinGalois.Sel.AdjointH0UniformlyBounded
  intro p _ S x₀ x₁ r₀ r₁ h
  exact ⟨S.ν, fun m x hx => ArtinGaloisProofs.AdjointInvariantsBound.main S h m x hx⟩
