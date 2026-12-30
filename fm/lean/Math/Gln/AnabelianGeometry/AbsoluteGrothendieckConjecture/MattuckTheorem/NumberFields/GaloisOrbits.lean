import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.NumberFields.BoundedDegreeCompactness

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Polynomial Filter Topology AbsoluteGrothendieck.CurvePicardCorrespondences

theorem natDegree_minpoly_le_index_mul_card {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Normal F K]
    (H : Subgroup (K ≃ₐ[F] K)) [H.FiniteIndex] (x : K) (T : Finset K) (hT : ∀ h ∈ H, h x ∈ T) :
    (minpoly F x).natDegree ≤ H.index * T.card := by
  classical
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  letI : Fintype ((K ≃ₐ[F] K) ⧸ H) := Fintype.ofFinite _
  rw [← card_rootSet_eq_natDegree (minpoly.irreducible hx).separable (Normal.splits inferInstance x),
    ← Set.toFinset_card]
  refine (Finset.card_le_card (t := (Finset.univ ×ˢ T).image
    fun p : ((K ≃ₐ[F] K) ⧸ H) × K => p.1.out p.2) fun y hy => ?_).trans (Finset.card_image_le.trans ?_)
  · obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' hx.isAlgebraic
      (aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.1 hy))
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H σ
    refine Finset.mem_image.2 ⟨(QuotientGroup.mk σ, (h : K ≃ₐ[F] K)⁻¹ x),
      Finset.mem_product.2 ⟨Finset.mem_univ _, hT _ (H.inv_mem h.2)⟩, ?_⟩
    show (QuotientGroup.mk σ : (K ≃ₐ[F] K) ⧸ H).out ((h : K ≃ₐ[F] K)⁻¹ x) = σ x
    rw [hh, ← AlgEquiv.mul_apply, mul_inv_cancel_right]
  · rw [Finset.card_product, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]

theorem finiteIndex_of_isOpen_galois_subgroup {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] (H : Subgroup (K ≃ₐ[F] K))
    (h : IsOpen (H : Set (K ≃ₐ[F] K))) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen h
  Subgroup.finiteIndex_of_finite_quotient

theorem finite_orbit_of_model {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] (Γ : Subgroup (K ≃ₐ[F] K))
    (X : Cv K) (ρ : Γ →* RingAut X.F) (h : Model F Γ X ρ) (f : X.F) : (Set.range fun γ : Γ => ρ γ f).Finite := by
  let S : Subgroup Γ := (MulAction.stabilizer (RingAut X.F) f).comap ρ
  have := Γ.quotient_finite_of_isOpen' S h.1 (h.2.2 f)
  refine (Set.finite_range fun c : Γ ⧸ S => ρ c.out f).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S γ
  refine ⟨QuotientGroup.mk γ, ?_⟩
  have e : ρ s f = f := s.2
  show ρ (QuotientGroup.mk γ : Γ ⧸ S).out f = ρ γ f
  rw [hs, map_mul, RingAut.mul_apply, e]

variable {q : ℕ} [Fact q.Prime]

theorem norm_algebraMap_padicAlgCl_padicComplex (x : PadicAlgCl q) : ‖algebraMap (PadicAlgCl q) ℂ_[q] x‖ = ‖x‖ := PadicComplex.norm_extends q x

theorem norm_prime_padicComplex_eq_one_of_ne {l : ℕ} (hl : l.Prime) (h : l ≠ q) : ‖(l : ℂ_[q])‖ = 1 := by
  rw [← map_natCast (algebraMap (PadicAlgCl q) ℂ_[q]), norm_algebraMap_padicAlgCl_padicComplex, ← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)),
    norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out hl).2 h.symm

theorem exists_tendsto_padicComplex_of_natDegree_minpoly_le (N : ℕ) (𝓤 : Ultrafilter ℕ) (x : ℕ → PadicAlgCl q)
    (h1 : ∀ n : ℕ, ‖algebraMap (PadicAlgCl q) ℂ_[q] (x n)‖ ≤ 1)
    (hN : ∀ n : ℕ, (minpoly ℚ_[q] (x n)).natDegree ≤ N) :
    ∃ α : ℂ_[q], Tendsto (fun n : ℕ => algebraMap (PadicAlgCl q) ℂ_[q] (x n)) 𝓤 (𝓝 α) := by
  obtain ⟨α, h⟩ := exists_tendsto_ultrafilter_of_natDegree_minpoly_le N 𝓤 x (fun n => (norm_algebraMap_padicAlgCl_padicComplex (x n)).symm.trans_le (h1 n)) hN
  exact ⟨_, ((AddMonoidHomClass.isometry_of_norm (algebraMap (PadicAlgCl q) ℂ_[q]) norm_algebraMap_padicAlgCl_padicComplex).continuous.tendsto
    α).comp h⟩

theorem norm_padicAlgCl_algEquiv (h : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) (x : PadicAlgCl q) : ‖h x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv h x).symm

end AbsoluteGrothendieck.CurvePlaceCharts
