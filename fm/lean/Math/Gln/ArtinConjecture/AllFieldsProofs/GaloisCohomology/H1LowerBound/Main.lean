import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1LowerBound.Count
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerIntegralRep ArtinGaloisProofs.TorsionH1LowerBound
open scoped Classical

theorem ArtinGalois.TateEulerIntegralRep.h1CardLowerBoundAllPrimes_holds : ArtinGalois.TateEulerIntegralRep.H1CardLowerBoundAllPrimes := by
  unfold ArtinGalois.TateEulerIntegralRep.H1CardLowerBoundAllPrimes
  intro q _
  unfold H1CardLowerBound
  intro hF H m R hI n v hv
  choose c0 hc0 using fun i => Submodule.Quotient.mk_surjective _ (v i)
  have hHc : IsCompact (H : Set (Γ q)) := (Subgroup.isClosed_of_isOpen H hI.isOpen).isCompact
  have hcont0 : ∀ i l, ContinuousOn (fun g => (c0 i).1 g l) H := fun i l => (c0 i).2.2 (LinearMap.proj l)
  choose B hB using fun i l => hHc.exists_bound_of_continuousOn (hcont0 i l)
  obtain ⟨B0, hB0d⟩ : ∃ B0 : ℝ, B0 = ∑ i, ∑ l, |B i l| := ⟨_, rfl⟩
  have hB0 : ∀ i l, ∀ g ∈ H, ‖(c0 i).1 g l‖ ≤ B0 := fun i l g hg => by
    rw [hB0d]
    refine (hB i l g hg).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun l => |B i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ l, |B i l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B0 (show (1 : ℝ) < q by exact_mod_cast (Fact.out : q.Prime).one_lt)
  let c : Fin n → Γ q → Fin m → ℚ_[q] := fun i => ((q : ℚ_[q]) ^ N) • (c0 i).1
  have hcZ : ∀ i, c i ∈ ArtinGalois.TateEulerLimit.Z1F H (ArtinGalois.TateEulerLimit.integralMatrixRep q R) := fun i => Submodule.smul_mem _ _ (c0 i).2
  have hc : ∀ i, ∀ a ∈ H, ∀ b ∈ H, c i (a * b) = c i a + ArtinGalois.TateEulerLimit.integralMatrixRep q R a (c i b) := fun i => (hcZ i).1
  have hcont : ∀ i l, ContinuousOn (fun g => c i g l) H := fun i l => (hcZ i).2 (LinearMap.proj l)
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1 := by
    intro i g hg l
    simp only [c, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p]
    calc (q : ℝ)⁻¹ ^ N * ‖(c0 i).1 g l‖ ≤ (q : ℝ)⁻¹ ^ N * (q : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left ((hB0 i l g hg).trans hN.le) (by positivity)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq.ne')]
  have hind : ∀ a : Fin n → ℚ_[q], (∑ i, a i • c i) ∈ ArtinGalois.TateEulerLimit.B1F H (ArtinGalois.TateEulerLimit.integralMatrixRep q R) → a = 0 := by
    intro a ha
    have h0 : (∑ i, (a i * (q : ℚ_[q]) ^ N) • v i) = 0 := by
      have e : (∑ i, (a i * (q : ℚ_[q]) ^ N) • v i) =
          Submodule.Quotient.mk (∑ i, (a i * (q : ℚ_[q]) ^ N) • c0 i) := by
        rw [← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hc0]
      rw [e, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
      convert ha using 1
      simp only [Submodule.coe_sum, Submodule.coe_smul, c, mul_smul]
    have h1 := Fintype.linearIndependent_iff.1 hv _ h0
    funext i
    exact (mul_eq_zero.1 (h1 i)).resolve_right (pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero))
  obtain ⟨e, he⟩ := exists_far hT hind
  exact ⟨q ^ (e * n), fun k => count hF hI hc hT hcont e he k⟩
