import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.ComparisonStatement
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Coefficients
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DiscDivisorDegreeZero
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section L
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)
theorem co_mono (ν : Fin (r + 1) → ℤ) : L.co (L.of fun j => Pi.single (ν j) 1) = fun j => Pi.single (ν j) 1 := by
  refine laurent_coeff_of_tendsto L _ ⟨‖(1 : S)‖, fun j i => ?_⟩ fun j => ?_
  · rw [Pi.single_apply]; split_ifs <;> first | exact le_rfl | simp
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atBot]
    exact ⟨ν j - 1, fun i hi => by rw [Pi.single_apply, if_neg (by omega)]⟩
theorem mono_mul (ν : Fin (r + 1) → ℤ) :
    L.of (fun j => Pi.single (ν j) 1) * L.of (fun j => Pi.single (-ν j) 1) = 1 := by
  apply eq_of_laurent_coeff_eq L
  funext j n
  have h := L.mu (L.of fun j => Pi.single (ν j) 1) (L.of fun j => Pi.single (-ν j) 1) j n
  rw [co_mono L ν, co_mono L (fun j => -ν j)] at h
  have h2 : HasSum (fun i => (Pi.single (ν j) (1 : S) : ℤ → S) i * (Pi.single (-ν j) (1 : S) : ℤ → S) (n - i))
      ((Pi.single (-ν j) (1 : S) : ℤ → S) (n - ν j)) := by
    have := hasSum_single (f := fun i => (Pi.single (ν j) (1 : S) : ℤ → S) i * (Pi.single (-ν j) (1 : S) : ℤ → S) (n - i)) (ν j)
      (fun i hi => by simp [Pi.single_apply, hi])
    simpa using this
  rw [h.unique h2, laurent_coeff_one₂ L j n, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩
theorem pt_u1 (hu : IsUltrametricDist K) (j : Fin (r + 1)) {z : S} (hz : ‖z‖ < 1) : U1 (L.pt j z) := by
  unfold U1 Lr.pt
  rw [sub_sub_cancel_left, norm_neg]
  have hco : L.co (L.of (Pi.single j (Pi.single (-1) z))) = Pi.single j (Pi.single (-1) z) := by
    refine laurent_coeff_of_tendsto L _ ⟨‖z‖, fun j' i => ?_⟩ fun j' => ?_
    · by_cases h1 : j' = j
      · subst h1; simp only [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> first | exact le_rfl | simp
      · simp [Pi.single_apply, h1]
    · refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atBot]
      refine ⟨-2, fun i hi => ?_⟩
      by_cases h1 : j' = j
      · subst h1; simp [Pi.single_apply, show i ≠ -1 by omega]
      · simp [Pi.single_apply, h1]
  have hle : ‖L.of (Pi.single j (Pi.single (-1) z))‖ ≤ ‖z‖ := by
    rw [L.nr _ _ (norm_nonneg z), hco]
    intro j' i
    by_cases h1 : j' = j
    · subst h1; simp only [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> first | exact le_rfl | simp
    · simp [Pi.single_apply, h1]
  exact lt_of_le_of_lt hle hz
end L
theorem cl_one {K : Type} [NormedCommRing K] (C : Ce K) : C.cl 1 = 0 :=
  DivisorAndOneUnitProducts.cl_A C isUnit_one (by unfold U1; simp) C.A.one_mem
theorem cl_prod {K ι : Type} [NormedCommRing K] (C : Ce K) (s : Finset ι) (f : ι → K) (hf : ∀ i, U1 (f i)) :
    U1 (∏ i ∈ s, f i) ∧ C.cl (∏ i ∈ s, f i) = ∑ i ∈ s, C.cl (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact ⟨by unfold U1; simp, cl_one C⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨DivisorAndOneUnitProducts.u1_mul C (hf a) ih.1, ?_⟩
    rw [DivisorAndOneUnitProducts.cl_mul C (DivisorAndOneUnitProducts.u1_unit C (hf a)) (DivisorAndOneUnitProducts.u1_unit C ih.1), ih.2]
section X
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r' : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
theorem bd_eq (X' : ModelInDiscsAtInfinity M' τ' C) {u : K} {ν : Fin (r' + 1) → ℤ} {Δ : HDiv Ω F'} (h : IsOnDiscUnitDivisor X' u ν Δ) :
    ∃ (N : ℕ) (z : Fin (r' + 1) → Fin N → Ω), (∀ j i, ‖b.j (z j i)‖ < 1) ∧ u * ∏ j, ∏ i, C.pt j (b.j (z j i)) = mo C ν ∧
      Δ = ∑ j, Finsupp.single (X'.Q j 0) (ν j) - ∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) := by
  obtain ⟨h0, N, z, hz, hp, hv⟩ := h
  refine ⟨N, z, hz, hp, ?_⟩
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  ext Q
  simp only [Finsupp.coe_sub, Finsupp.coe_finsetSum, Pi.sub_apply, Finset.sum_apply, Finsupp.single_apply]
  by_cases hQ : IsPlaceInDisc X' Q
  · obtain ⟨j', z', hz', rfl⟩ := hQ
    rw [hv j' z' hz']
    have k0 : ∀ j, (X'.Q j 0 = X'.Q j' z' ↔ j = j' ∧ 0 = z') := fun j =>
      ⟨fun e => discPlace_injective X' h00 hz' e, by rintro ⟨rfl, rfl⟩; rfl⟩
    have kz : ∀ j i, (X'.Q j (z j i) = X'.Q j' z' ↔ j = j' ∧ z j i = z') := fun j i =>
      ⟨fun e => discPlace_injective X' (hz j i) hz' e, by rintro ⟨rfl, e⟩; rw [e]⟩
    simp only [k0, kz]
    rw [Finset.sum_eq_single j' (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single j' (fun j _ hj => by simp [hj]) (by simp)]
    simp only [true_and]
    congr 1
    · by_cases e : z' = 0 <;> simp [e, eq_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases e : z' = 0 <;> simp [e, eq_comm]
  · rw [h0 Q hQ]
    have hne : ∀ j (w : Ω), ‖b.j w‖ < 1 → ¬ X'.Q j w = Q := fun j w hw e => hQ ⟨j, w, hw, e.symm⟩
    simp [hne _ _ h00, hne _ _ (hz _ _)]
end X
end PadicSections.G.LocalCurveModels.Q.DiscDivisorDegreeZero
