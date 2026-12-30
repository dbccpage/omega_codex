import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Idempotent
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.ValuesAtPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem GrdNineCIdem'_of (hInt' : IntegralOverInversePolynomialRing) (hSh : IntegralMulInvPowIntegral) : ExistsIndicatorReductionAtInfinity := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD I hno
  have hW := hD.2.1
  have hz0 : z ≠ 0 := fun h => hS.2.2.2.2.2.1 (h ▸ isAlgebraic_zero)
  have hzinvS : z⁻¹ ∈ integralGaussSubring O z z⁻¹ := ⟨self_mem_adjoinIntegralClosure z⁻¹, fun W hW' => gauss_parameter_inv_mem hW'⟩
  have hfg : ∀ i, res i ⟨z, gauss_parameter_mem (hW i)⟩ * res i ⟨z⁻¹, gauss_parameter_inv_mem (hW i)⟩ = 1 := by
    intro i
    rw [← map_mul]
    have e : (⟨z, gauss_parameter_mem (hW i)⟩ * ⟨z⁻¹, gauss_parameter_inv_mem (hW i)⟩ : Wv i) = 1 :=
      Subtype.ext (mul_inv_cancel₀ hz0)
    rw [e, map_one]
  have htr : ∀ i, Transcendental (IsLocalRing.ResidueField O)
      (res i ⟨z⁻¹, gauss_parameter_inv_mem (hW i)⟩) := by
    intro i h
    apply GrdNineCIdC_trans O (hW i) (res i) (hD.2.2.2 i).2.1 (hD.2.2.2 i).2.2.1
    have e : res i ⟨z, gauss_parameter_mem (hW i)⟩ = (res i ⟨z⁻¹, gauss_parameter_inv_mem (hW i)⟩)⁻¹ :=
      eq_inv_of_mul_eq_one_left (hfg i)
    rw [e]
    exact h.inv
  let φ : ∀ i, integralGaussSubring O z z⁻¹ →+* Fb i := fun i => grdNineCPhi O z z⁻¹ (hW i) (res i)
  have hplace : ∀ i (n : Ideal (integralGaussSubring O z z⁻¹)), n.IsMaximal → RingHom.ker (φ i) ≤ n →
      ∃ x : HPlace (IsLocalRing.ResidueField O) (Fb i), ∀ b : integralGaussSubring O z z⁻¹, ∃ c : O,
        b - ⟨_, GrdNineCIdD_cS O z z⁻¹ c⟩ ∈ n ∧
        x.1.valuation (res i ⟨b, integralGaussSubring_le (hW i) b.2⟩ - algebraMap _ (Fb i) (IsLocalRing.residue O c)) < 1 :=
    fun i n hn hk => GrdNineCIdD_place hS.1 O z z⁻¹ (hW i) (hD.2.2.2 i).2.2.2 (res i)
      (hD.2.2.2 i).2.2.1 hzinvS (htr i)
      (fun b hb => hInt' k₁ L p O z hS b hb) n hn hk
  let J₁ : Ideal (integralGaussSubring O z z⁻¹) := (Finset.univ.filter (· ∈ I)).inf (fun i => RingHom.ker (φ i))
  let J₂ : Ideal (integralGaussSubring O z z⁻¹) := (Finset.univ.filter (· ∉ I)).inf (fun i => RingHom.ker (φ i))
  have htop : J₁ ⊔ J₂ = ⊤ := by
    by_contra h
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨i, hi, hki⟩ := (Ideal.IsPrime.inf_le' hn.isPrime).1 (le_sup_left.trans hle)
    obtain ⟨j, hj, hkj⟩ := (Ideal.IsPrime.inf_le' hn.isPrime).1 (le_sup_right.trans hle)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨x, hx⟩ := hplace i n hn hki
    obtain ⟨y, hy⟩ := hplace j n hn hkj
    have key : ∀ b : integralGaussSubring O z z⁻¹, ∃ c : O,
        GrdAt O Wv Fb res i x b c ∧ GrdAt O Wv Fb res j y b c := by
      intro b
      obtain ⟨c, hcn, hcx⟩ := hx b
      obtain ⟨c', hcn', hcy⟩ := hy b
      have hres := GrdNineCIdE_one O z z⁻¹ n hn b c c' hcn hcn'
      exact ⟨c, ⟨integralGaussSubring_le (hW i) b.2, hcx⟩, ⟨integralGaussSubring_le (hW j) b.2, by rw [hres]; exact hcy⟩⟩
    apply hno ⟨i, x⟩ ⟨j, y⟩ hi hj
    by_cases hzn : (⟨z⁻¹, hzinvS⟩ : integralGaussSubring O z z⁻¹) ∈ n
    · have hsmall : ∀ (k : ι) (w : HPlace (IsLocalRing.ResidueField O) (Fb k)),
          (∀ b : integralGaussSubring O z z⁻¹, ∃ c : O, b - ⟨_, GrdNineCIdD_cS O z z⁻¹ c⟩ ∈ n ∧
            w.1.valuation (res k ⟨b, integralGaussSubring_le (hW k) b.2⟩ -
              algebraMap _ (Fb k) (IsLocalRing.residue O c)) < 1) →
          w.1.valuation (res k ⟨z⁻¹, gauss_parameter_inv_mem (hW k)⟩) < 1 := by
        intro k w hw
        obtain ⟨c₀, hc₀n, hc₀v⟩ := hw ⟨z⁻¹, hzinvS⟩
        have e0 : (⟨z⁻¹, hzinvS⟩ : integralGaussSubring O z z⁻¹) - ⟨_, GrdNineCIdD_cS O z z⁻¹ 0⟩ = ⟨z⁻¹, hzinvS⟩ := by
          apply Subtype.ext
          show z⁻¹ - algebraMap k₁ L ((0 : O) : k₁) = z⁻¹
          simp
        have hr := GrdNineCIdE_one O z z⁻¹ n hn ⟨z⁻¹, hzinvS⟩ c₀ 0 hc₀n (by rw [e0]; exact hzn)
        rw [hr, map_zero, map_zero, sub_zero] at hc₀v
        exact hc₀v
      have nofin : ∀ (k : ι) (w : HPlace (IsLocalRing.ResidueField O) (Fb k)),
          w.1.valuation (res k ⟨z⁻¹, gauss_parameter_inv_mem (hW k)⟩) < 1 →
          ¬ GrdFin O z Wv Fb res ⟨k, w⟩ := by
        rintro k w hsm ⟨c, hzW, hv⟩
        have h1 : w.1.valuation (res k ⟨z, hzW⟩) ≤ 1 := by
          have e1 : res k ⟨z, hzW⟩ = (res k ⟨z, hzW⟩ - algebraMap _ (Fb k) (IsLocalRing.residue O c)) +
              algebraMap _ (Fb k) (IsLocalRing.residue O c) := by ring
          rw [e1]
          exact (w.1.valuation.map_add _ _).trans (max_le hv.le ((w.1.valuation_le_one_iff _).2 (w.2.1 _)))
        have e2 := hfg k
        have h3 : w.1.valuation (res k ⟨z, hzW⟩ * res k ⟨z⁻¹, gauss_parameter_inv_mem (hW k)⟩) < 1 := by
          rw [map_mul]; exact (mul_le_of_le_one_left' h1).trans_lt hsm
        rw [e2, map_one] at h3
        exact lt_irrefl _ h3
      exact Or.inr ⟨nofin i x (hsmall i x hx), nofin j y (hsmall j y hy), fun b hb => key ⟨b, hb⟩⟩
    · obtain ⟨c₀, hc₀n, hc₀x⟩ := hx ⟨z⁻¹, hzinvS⟩
      obtain ⟨c₀', hc₀n', hc₀y⟩ := hy ⟨z⁻¹, hzinvS⟩
      have hres0 := GrdNineCIdE_one O z z⁻¹ n hn ⟨z⁻¹, hzinvS⟩ c₀ c₀' hc₀n hc₀n'
      have hne : IsLocalRing.residue O c₀ ≠ 0 := by
        intro h0
        apply hzn
        have hcn : (⟨_, GrdNineCIdD_cS O z z⁻¹ c₀⟩ : integralGaussSubring O z z⁻¹) ∈ n := by
          apply hki
          rw [RingHom.mem_ker]
          exact ((hD.2.2.2 i).2.2.1 c₀.1 c₀.2 _).trans (by simp [h0])
        have e3 := n.add_mem hc₀n hcn
        simpa using e3
      obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (IsLocalRing.residue O c₀)⁻¹
      have hc₀y' : y.1.valuation (res j ⟨z⁻¹, integralGaussSubring_le (hW j) hzinvS⟩ -
          algebraMap _ (Fb j) (IsLocalRing.residue O c₀)) < 1 := by rw [hres0]; exact hc₀y
      have hval : ∀ b ∈ gaussIntegralClosure O z, ∃ c : O, GrdAt O Wv Fb res i x b c ∧ GrdAt O Wv Fb res j y b c := by
        intro b hb
        obtain ⟨N, hN⟩ := hSh k₁ L z hz0 b hb.1
        have hbS : b * z⁻¹ ^ N ∈ integralGaussSubring O z z⁻¹ :=
          ⟨hN, fun W hW' => W.mul_mem _ _ (hb.2 W hW') (W.pow_mem (gauss_parameter_inv_mem hW') N)⟩
        obtain ⟨d, ⟨hdW, hdx⟩, ⟨hdW', hdy⟩⟩ := key ⟨_, hbS⟩
        have hsplit : ∀ k, res k ⟨b, hb.2 _ (hW k)⟩ =
            res k ⟨b * z⁻¹ ^ N, integralGaussSubring_le (hW k) hbS⟩ * res k ⟨z, gauss_parameter_mem (hW k)⟩ ^ N := by
          intro k
          rw [← map_pow, ← map_mul]
          congr 1
          apply Subtype.ext
          show b = b * z⁻¹ ^ N * z ^ N
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
        have hcres : IsLocalRing.residue O (d * u ^ N) =
            IsLocalRing.residue O d * (IsLocalRing.residue O c₀)⁻¹ ^ N := by
          rw [map_mul, map_pow, hu]
        refine ⟨d * u ^ N, ⟨hb.2 _ (hW i), ?_⟩, ⟨hb.2 _ (hW j), ?_⟩⟩
        · rw [hsplit i, hcres]
          exact (GrdNineCIdF_loc x _ _ _ _ _ hne (hfg i) hc₀x hdx N).1
        · rw [hsplit j, hcres]
          exact (GrdNineCIdF_loc y _ _ _ _ _ hne (hfg j) hc₀y' hdy N).1
      have hfin : ∀ (k : ι) (w : HPlace (IsLocalRing.ResidueField O) (Fb k)),
          w.1.valuation (res k ⟨z⁻¹, integralGaussSubring_le (hW k) hzinvS⟩ -
            algebraMap _ (Fb k) (IsLocalRing.residue O c₀)) < 1 → GrdFin O z Wv Fb res ⟨k, w⟩ := by
        intro k w hw
        refine ⟨u, gauss_parameter_mem (hW k), ?_⟩
        rw [hu]
        exact (GrdNineCIdF_loc w _ _ _ _ _ hne (hfg k) hw hw 0).2
      exact Or.inl ⟨hfin i x hc₀x, hfin j y hc₀y', hval⟩
  have h1 : (1 : integralGaussSubring O z z⁻¹) ∈ J₁ ⊔ J₂ := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.1 h1
  refine ⟨y₂, y₂.2, fun i h => ?_⟩
  have hφ : res i ⟨y₂, h⟩ = φ i y₂ := rfl
  rw [hφ]
  split_ifs with hi
  · have h0 : φ i y₁ = 0 := RingHom.mem_ker.1
      (Finset.inf_le (f := fun i => RingHom.ker (φ i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) hy₁)
    have e := congrArg (φ i) hsum
    rwa [map_add, map_one, h0, zero_add] at e
  · exact RingHom.mem_ker.1
      (Finset.inf_le (f := fun i => RingHom.ker (φ i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) hy₂)

end G
end PadicSections
