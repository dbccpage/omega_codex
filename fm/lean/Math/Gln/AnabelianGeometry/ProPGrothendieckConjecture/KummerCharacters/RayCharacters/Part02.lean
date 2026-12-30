import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem exists_Ry_prime_pow_of_Fd (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K]
    (n : ℕ) (hn : n = p ^ 1) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod n)) (d : Ideal (𝓞 K) → Multiplicative (ZMod n))
    (ho : IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω))) (hd : Fd p ψ d) : ∃ M, IsTrivialOnRay (p ^ M) d := by
  subst hn
  obtain ⟨M, hM⟩ := holdsRC p K Ω 1 ψ d ho hd
  refine ⟨M + 1, fun ν h0 h => ?_⟩
  rw [Nat.cast_pow] at h
  refine hM ν (idealCoprime_span_of_dvd_sub_one h0 ((dvd_pow_self _ M.succ_ne_zero).trans h)) fun w _ hw => .inr ?_
  refine Ideal.mem_of_dvd _ ((pow_dvd_pow _ M.le_succ).trans h) (Ideal.pow_mem_pow ?_ M)
  rwa [Ideal.mem_comap, map_natCast]

theorem HA_of_HR : FiniteIdealsTestRayCharacters → TotallyComplexRayCharacters := by
  intro hR p hp K Ω _ _ _ _ _ _
  obtain ⟨T, -, hT⟩ := hR p K
  rw [← Set.finite_coe_iff]
  choose d hd using fun ψ : {ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod p) | IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧
    ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → q.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker} => ((holdsFE K Ω).2 _ p ψ.1).2 ψ.2.2
  refine Finite.of_injective (fun ψ (I : T) => om (d ψ) I) fun ψ φ e => ?_
  have h1 : Fd p (ψ.1 / φ.1) fun q => d ψ q / d φ q := fun g q q1 q2 q3 => by
    rw [MonoidHom.div_apply, ← hd ψ g q q1 q2 q3, ← hd φ g q q1 q2 q3]
  have h2 : IsOpen ((ψ.1 / φ.1).ker : Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono (H₁ := ψ.1.ker ⊓ φ.1.ker) (fun g hg => by
      rw [MonoidHom.mem_ker, MonoidHom.div_apply, hg.1, hg.2, div_one]) (ψ.2.1.inter φ.2.1)
  have h3 := hT _ _ (fun a => toAdd.injective (by simp)) (exists_Ry_prime_pow_of_Fd p K Ω p (pow_one p).symm _ _ h2 h1) fun I hI => by
    have := om_mul_fun (fun q => d ψ q / d φ q) (d φ) I
    simp only [div_mul_cancel] at this
    rw [show om (d ψ) I = om (d φ) I from congrFun e ⟨I, hI⟩] at this
    exact left_eq_mul.1 (this.trans (mul_comm _ _))
  have h4 := frobenius_generation_holds K Ω _ p hp.out.ne_zero h2 fun g q q1 q2 q3 => by
    have hv : (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    rw [MonoidHom.mem_ker, ← h1 g q q1 q2 q3]
    exact (om_of_isMaximal _ hv).symm.trans (h3 _ ((idealCoprime_iff_notMem_of_isMaximal hv).2 (by rwa [Ideal.mem_comap, map_natCast])))
  refine Subtype.ext (MonoidHom.ext fun g => div_eq_one.1 ?_)
  exact (h4.ge (Subgroup.mem_top g) :)
end ProPGrothendieck.KummerCharacters₂.E
