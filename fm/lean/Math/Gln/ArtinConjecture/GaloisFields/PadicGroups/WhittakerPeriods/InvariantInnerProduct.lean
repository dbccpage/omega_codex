import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.FunctionalExistence
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerVectorSizeBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup

variable {x : LocalCorrespondence.LF} {n : ℕ}

def maximalCompactAction (L : Lam x n) : RamanujanSelberg.KO x.v n →* Module.End ℂ L.V where
  toFun k := L.ρ k.1
  map_one' := L.one
  map_mul' k l := L.mul _ (mem_centreCompact_of_mem_integralGL k.2) _ (mem_centreCompact_of_mem_integralGL l.2)

theorem finite_range_maximalCompactAction (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hL : L.Has e ϖ ψ₀ β) :
    (Set.range (maximalCompactAction L)).Finite := by
  have he1 : 1 ≤ e := by omega
  let qm : RamanujanSelberg.KO x.v n → x.G n ⧸ Kg h e he1 := fun u => QuotientGroup.mk u.1
  have hfac : ∀ u w : RamanujanSelberg.KO x.v n, qm u = qm w → maximalCompactAction L u = maximalCompactAction L w := by
    intro u w huw
    have hk : (u⁻¹ * w : RamanujanSelberg.KO x.v n).1 ∈ Kg h e he1 := QuotientGroup.eq.1 huw
    obtain ⟨X, hX⟩ := hk
    have hA : maximalCompactAction L (u⁻¹ * w) = 1 := LinearMap.ext fun v => rho_deep L h he hL hX v
    rw [show w = u * (u⁻¹ * w) by group, map_mul, hA, mul_one]
  have hfinq : (Set.range qm).Finite := by
    haveI := QuotientGroup.discreteTopology (N := Kg (n := n) h e he1) (isOpen_levelSubgroup (n := n) e)
    have hc := (isCompact_integralGL₄ (x := x) (n := n)).image (f := (QuotientGroup.mk : x.G n → x.G n ⧸ Kg h e he1))
      continuous_quotient_mk'
    refine hc.finite_of_discrete.subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, u.2, rfl⟩
  refine (hfinq.image fun q => maximalCompactAction L (Function.invFun qm q)).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨qm u, ⟨u, rfl⟩, hfac _ _ (Function.invFun_eq ⟨u, rfl⟩)⟩

theorem exists_P2 (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hL : L.Has e ϖ ψ₀ β)
    (ψ : AddChar x.K Circle) (t : x.G n) {a : L.V} (ha : a ≠ 0)
    (hev : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → L.ρ (cj t u) a = psH ψ u • a) :
    ∃ P : Module.Dual ℂ L.V, P a = 1 ∧ (∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → ∀ v, P (L.ρ (cj t u) v) = psH ψ u * P v) ∧
      ∀ k : x.G n, k ∈ RamanujanSelberg.KO x.v n → ‖P (L.ρ k a)‖ ≤ 1 := by
  haveI : Fintype (Set.range (maximalCompactAction L)) := (finite_range_maximalCompactAction L h he hL).fintype
  let R := Set.range (maximalCompactAction L)
  let b := Module.finBasis ℂ L.V
  let ι := R × Fin (Module.finrank ℂ L.V)
  let E : L.V →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun v => WithLp.toLp 2 (fun p : ι => b.repr (p.1.1 v) p.2)
      map_add' := fun v w => by ext p; simp
      map_smul' := fun c v => by ext p; simp }
  have hinv : ∀ (k : RamanujanSelberg.KO x.v n) (v w : L.V), inner ℂ (E (maximalCompactAction L k v)) (E (maximalCompactAction L k w)) = inner ℂ (E v) (E w) := by
    intro k v w
    simp only [PiLp.inner_apply]
    let s : R ≃ R :=
      { toFun := fun r => ⟨r.1 * maximalCompactAction L k, by
          obtain ⟨l, hl⟩ := r.2; exact ⟨l * k, by rw [map_mul, hl]⟩⟩
        invFun := fun r => ⟨r.1 * maximalCompactAction L k⁻¹, by
          obtain ⟨l, hl⟩ := r.2; exact ⟨l * k⁻¹, by rw [map_mul, hl]⟩⟩
        left_inv := fun r => Subtype.ext (by
          show r.1 * maximalCompactAction L k * maximalCompactAction L k⁻¹ = r.1
          rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])
        right_inv := fun r => Subtype.ext (by
          show r.1 * maximalCompactAction L k⁻¹ * maximalCompactAction L k = r.1
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]) }
    exact Fintype.sum_equiv (s.prodCongr (Equiv.refl _)) _ _ fun p => rfl
  have hEa : E a ≠ 0 := by
    intro h0
    refine ha (b.repr.injective ?_)
    ext i
    have h1 := congrArg (fun z : EuclideanSpace ℂ ι => z (⟨maximalCompactAction L 1, 1, rfl⟩, i)) h0
    simpa [E] using h1
  have hne : inner ℂ (E a) (E a) ≠ (0 : ℂ) := fun h0 => hEa (inner_self_eq_zero.1 h0)
  let P : Module.Dual ℂ L.V := (inner ℂ (E a) (E a))⁻¹ • ((innerₛₗ ℂ (E a)).comp E)
  have hP : ∀ v, P v = (inner ℂ (E a) (E a))⁻¹ * inner ℂ (E a) (E v) := fun v => rfl
  refine ⟨P, by rw [hP, inv_mul_cancel₀ hne], fun u hu v => ?_, fun k hk => ?_⟩
  · have hui : u⁻¹ ∈ U0 t := inv_mem hu
    have h1 : maximalCompactAction L (⟨cj t u, hu⟩ : RamanujanSelberg.KO x.v n)⁻¹ a = psH ψ u⁻¹ • a := by
      rw [← hev u⁻¹ hui, map_inv (cj t)]; rfl
    have hc : conj (psH ψ u⁻¹) = psH ψ u := by
      have h2 : psH ψ u * psH ψ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [eq_inv_of_mul_eq_one_right h2]
      show conj ((ψ (superdiagSum₂ u.1.val) : ℂ))⁻¹ = _
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
      rfl
    have key := hinv (⟨cj t u, hu⟩ : RamanujanSelberg.KO x.v n)⁻¹ a (maximalCompactAction L ⟨cj t u, hu⟩ v)
    rw [h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_smul,
      inner_smul_left, hc] at key
    rw [hP, hP, show L.ρ (cj t u) v = maximalCompactAction L ⟨cj t u, hu⟩ v from rfl, ← key]
    ring
  · have h2 : ‖E (L.ρ k a)‖ = ‖E a‖ := by
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ (E a)]
      rw [show L.ρ k a = maximalCompactAction L ⟨k, hk⟩ a from rfl, hinv]
    rw [hP, norm_mul, norm_inv, inner_self_eq_norm_sq_to_K, norm_pow]
    have h3 : (0 : ℝ) < ‖E a‖ := norm_pos_iff.2 hEa
    have h4 : ‖inner ℂ (E a) (E (L.ρ k a))‖ ≤ ‖E a‖ * ‖E a‖ := (norm_inner_le_norm _ _).trans_eq (by rw [h2])
    rw [RCLike.norm_ofReal, abs_of_pos h3, inv_mul_le_iff₀ (by positivity), mul_one, sq]
    exact h4

end ArtinGaloisProofs.WhittakerVectorSizeBound
