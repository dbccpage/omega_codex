import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.IntegralCocycleClasses
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

def rr (e : ℕ) (ρ : Fin m → ZMod (p ^ e)) : Fin m → ℚ_[p] := fun l => ((ρ l).val : ℚ_[p]) / (p : ℚ_[p]) ^ e

theorem exists_decomp_of_norm_pow_smul_sub_le_one (e : ℕ) (u f : Fin m → ℚ_[p]) (hf : ∀ l, ‖((p : ℚ_[p]) ^ e • u - f) l‖ ≤ 1) :
    ∃ ρ : Fin m → ZMod (p ^ e), ∃ t : Fin m → ℤ_[p], u = ((p : ℚ_[p]) ^ e)⁻¹ • f + rr e ρ + iq t := by
  let z : Fin m → ℤ_[p] := fun l => ⟨((p : ℚ_[p]) ^ e • u - f) l, hf l⟩
  let ρ : Fin m → ZMod (p ^ e) := fun l => PadicInt.toZModPow e (z l)
  have hker : ∀ l, z l - ((ρ l).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ e} := fun l => by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  choose t ht using fun l => Ideal.mem_span_singleton'.1 (hker l)
  refine ⟨ρ, t, funext fun l => ?_⟩
  have h1 : ((z l : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ e * u l - f l := rfl
  have h2 : ((z l : ℤ_[p]) : ℚ_[p]) = ((ρ l).val : ℚ_[p]) + (t l : ℚ_[p]) * (p : ℚ_[p]) ^ e := by
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (ht l)
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at this
    linear_combination -this
  have hp : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rr, iq]
  field_simp
  linear_combination h1.symm.trans h2

theorem decomp (hI : ArtinGalois.TateEulerIntegralRep.IntRep p H R) (hfd : FiniteDimensional ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))) :
    ∃ n, n ≤ finrank ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) ∧ ∃ cs : Fin n → Γ p → Fin m → ℤ_[p],
      (∀ i, cs i ∈ ContinuousIntegralCocycles H R) ∧ ∃ e : ℕ, ∀ c ∈ ContinuousIntegralCocycles H R, ∀ k : ℕ, ∃ a : Fin n → ℤ_[p], ∃ c' ∈ ContinuousIntegralCocycles H R,
        ∃ ρ : Fin m → ZMod (p ^ e), ∃ t : Fin m → ℤ_[p], ∀ g ∈ H,
          iq (c g) = ∑ i, (a i : ℚ_[p]) • iq (cs i g) + (p : ℚ_[p]) ^ k • iq (c' g) +
            (ArtinGalois.TateEulerLimit.integralMatrixRep p R g (rr e ρ) - rr e ρ) + (ArtinGalois.TateEulerLimit.integralMatrixRep p R g (iq t) - iq t) := by
  let W : Set (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) := {x | ∃ c, ∃ hc : c ∈ ContinuousIntegralCocycles H R, x = cls c hc}
  have h0 : (0 : ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) ∈ W := by
    refine ⟨0, zero_mem_continuousIntegralCocycles, ?_⟩
    have : (⟨fun g => iq ((0 : Γ p → Fin m → ℤ_[p]) g), coe_mem_cocycles_of_mem_continuousIntegralCocycles zero_mem_continuousIntegralCocycles⟩ : ArtinGalois.TateEulerLimit.Z1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) = 0 :=
      Subtype.ext (funext fun g => padicIntVecCoe_zero)
    rw [cls, this, Submodule.Quotient.mk_zero]
  have hadd : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact ⟨c + c', add_mem_continuousIntegralCocycles hc hc', (cls_add hc hc').symm⟩
  have hsm : ∀ a : ℤ_[p], ∀ x ∈ W, (a : ℚ_[p]) • x ∈ W := by
    rintro a _ ⟨c, hc, rfl⟩
    exact ⟨a • c, smul_mem_continuousIntegralCocycles a hc, (cls_smul a hc).symm⟩
  obtain ⟨n, hn, w, hwW, hspan⟩ := subGen W h0 hadd hsm
  choose cs hcs hw using hwW
  obtain ⟨e, he⟩ := exists_invariant_near_of_integral_coboundary (p := p) (H := H) (R := R)
  have iter : ∀ x ∈ W, ∀ k : ℕ, ∃ a : Fin n → ℤ_[p], ∃ y ∈ W,
      x = ∑ i, (a i : ℚ_[p]) • w i + (p : ℚ_[p]) ^ k • y := by
    intro x hx k
    induction k with
    | zero => exact ⟨0, x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨a, y, hy, hxy⟩ := ih
      obtain ⟨b, y', hy', hyy⟩ := hspan y hy
      refine ⟨fun i => a i + (p : ℤ_[p]) ^ k * b i, y', hy', ?_⟩
      rw [hxy, hyy, smul_add, Finset.smul_sum]
      simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, add_smul,
        Finset.sum_add_distrib, smul_smul, pow_succ]
      abel
  refine ⟨n, hn, cs, hcs, e, fun c hc k => ?_⟩
  obtain ⟨a, y, ⟨c', hc', rfl⟩, hxy⟩ := iter _ ⟨c, hc, rfl⟩ k
  let b : Γ p → Fin m → ℤ_[p] := c - ∑ i, a i • cs i - (p : ℤ_[p]) ^ k • c'
  have hb : b ∈ ContinuousIntegralCocycles H R := sub_mem_continuousIntegralCocycles (sub_mem_continuousIntegralCocycles hc (sum_smul_mem_continuousIntegralCocycles a hcs)) (smul_mem_continuousIntegralCocycles _ hc')
  have hb0 : cls b hb = 0 := by
    have e1 : (⟨fun g => iq (b g), coe_mem_cocycles_of_mem_continuousIntegralCocycles hb⟩ : ArtinGalois.TateEulerLimit.Z1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) =
        ⟨fun g => iq (c g), coe_mem_cocycles_of_mem_continuousIntegralCocycles hc⟩ - ∑ i, (a i : ℚ_[p]) • ⟨fun g => iq (cs i g), coe_mem_cocycles_of_mem_continuousIntegralCocycles (hcs i)⟩ -
          ((p : ℚ_[p]) ^ k) • ⟨fun g => iq (c' g), coe_mem_cocycles_of_mem_continuousIntegralCocycles hc'⟩ := by
      apply Subtype.ext; funext g
      simp only [b, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, padicIntVecCoe_sub, padicIntVecCoe_sum, padicIntVecCoe_smul, PadicInt.coe_pow, PadicInt.coe_natCast]
    have e2 : cls b hb = cls c hc - ∑ i, (a i : ℚ_[p]) • w i - ((p : ℚ_[p]) ^ k) • cls c' hc' := by
      have e3 : cls b hb = (Submodule.mkQ _) (⟨fun g => iq (b g), coe_mem_cocycles_of_mem_continuousIntegralCocycles hb⟩ :
          ArtinGalois.TateEulerLimit.Z1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) := rfl
      rw [e3, e1]
      simp only [map_sub, map_sum, map_smul, hw]
      rfl
    rw [e2, hxy]; abel
  obtain ⟨u, hu⟩ := cls_eq_zero hb hb0
  obtain ⟨f, hfix, hfi⟩ := he u fun g hg l => by rw [← hu g hg]; exact PadicInt.norm_le_one _
  obtain ⟨ρ, t, hut⟩ := exists_decomp_of_norm_pow_smul_sub_le_one e u f hfi
  refine ⟨a, c', hc', ρ, t, fun g hg => ?_⟩
  have hcb : c g = b g + ∑ i, a i • cs i g + (p : ℤ_[p]) ^ k • c' g := by
    simp only [b, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]; abel
  have hfix' : ArtinGalois.TateEulerLimit.integralMatrixRep p R g (((p : ℚ_[p]) ^ e)⁻¹ • f) = ((p : ℚ_[p]) ^ e)⁻¹ • f := by
    rw [map_smul, hfix g hg]
  rw [hcb, padicIntVectorCoe_add, padicIntVectorCoe_add, hu g hg, padicIntVecCoe_sum, padicIntVecCoe_smul, hut]
  simp only [padicIntVecCoe_smul, PadicInt.coe_pow, PadicInt.coe_natCast, map_add, hfix']
  abel

end
end ArtinGaloisProofs.TorsionH1UpperBound
