import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.PowersTendToOne
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section clus
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bd.neg_sub {M N : Matrix ι ι K} {c : ℝ} (h : Bd (M - N) c) : Bd (N - M) c := fun i j => by
  rw [← _root_.neg_sub, Matrix.neg_apply, norm_neg]; exact h i j

theorem lim_quad {B₁ B₂ X : Matrix ι ι K} {F : ℕ → Matrix ι ι K} {C : ℝ} (hC : 0 ≤ C) (hB₁ : Bd B₁ C)
    (hB₂ : Bd B₂ C) (hX : Bd X C) (hF : ∀ m, Bd (F m) C) (hcl : ∀ ε > 0, ∀ M, ∃ m ≥ M, Bd (F m - X) ε)
    (hlim : ∀ ε > 0, ∃ M, ∀ m ≥ M, Bd (B₁ * F m * B₂ * F m - 1) ε) : B₁ * X * B₂ * X = 1 := by
  rw [← sub_eq_zero]
  refine Bd.zero_of fun ε hε => ?_
  obtain ⟨M, hM⟩ := hlim ε hε
  set δ := ε / (C ^ 3 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hCδ : C * (δ * (C * C)) ≤ ε ∧ C * (C * (C * δ)) ≤ ε := by
    have h1 : C ^ 3 * δ ≤ ε := by
      have hpos : 0 < C ^ 3 + 1 := by positivity
      calc C ^ 3 * δ = ε * (C ^ 3 / (C ^ 3 + 1)) := by simp only [δ]; field_simp
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).2 (by linarith)) hε.le
        _ = ε := mul_one ε
    constructor <;> nlinarith [h1]
  obtain ⟨m, hm, hFm⟩ := hcl δ hδ M
  have e : B₁ * X * B₂ * X - 1 = B₁ * (X - F m) * B₂ * X + B₁ * F m * B₂ * (X - F m) +
      (B₁ * F m * B₂ * F m - 1) := by noncomm_ring
  rw [e]
  have hXF : Bd (X - F m) δ := hFm.neg_sub
  have t1 : Bd (B₁ * (X - F m) * B₂ * X) (C * δ * C * C) :=
    ((hB₁.mul hXF hC hδ.le).mul hB₂ (by positivity) hC).mul hX (by positivity) hC
  have t2 : Bd (B₁ * F m * B₂ * (X - F m)) (C * C * C * δ) :=
    ((hB₁.mul (hF m) hC hC).mul hB₂ (by positivity) hC).mul hXF (by positivity) hδ.le
  refine ((t1.add t2).add (hM m hm)).mono (max_le (max_le ?_ ?_) le_rfl)
  · nlinarith [hCδ.1]
  · nlinarith [hCδ.2]

theorem exists_clusterPoint_of_continuousAt_one {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (Γ₀ : Subgroup Γ) (S : Set Γ) (hS : IsClosed S) (hS0 : S ⊆ Γ₀) (R : Γ → Matrix ι ι K)
    (hR : ∀ a ∈ Γ₀, ∀ b ∈ Γ₀, R (a * b) = R a * R b)
    (hc : ∀ ε > 0, ∃ U ∈ 𝓝 (1 : Γ), ∀ g ∈ U, g ∈ Γ₀ → Bd (R g - 1) ε) (a : ℕ → Γ) (ha : ∀ m, a m ∈ S) :
    ∃ v ∈ S, ∀ ε > 0, ∀ M : ℕ, ∃ m ≥ M, Bd (R (a m) - R v) ε := by
  obtain ⟨v, hv, hcp⟩ := hS.isCompact (f := Filter.map a Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall ha)))
  refine ⟨v, hv, fun ε hε M => ?_⟩
  obtain ⟨C, hC0, hC⟩ := Bd.exists (R v)
  obtain ⟨U, hU, hUb⟩ := hc (ε / (C + 1)) (div_pos hε (by linarith))
  have hU' : (fun x => v⁻¹ * x) ⁻¹' U ∈ 𝓝 v := by
    refine (continuous_const_mul v⁻¹).continuousAt.preimage_mem_nhds ?_
    simpa using hU
  have hcp' : MapClusterPt v Filter.atTop a := hcp
  obtain ⟨m, hm, hmU⟩ := Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcp' _ hU') M
  refine ⟨m, hm, ?_⟩
  have hg : v⁻¹ * a m ∈ Γ₀ := Γ₀.mul_mem (Γ₀.inv_mem (hS0 hv)) (hS0 (ha m))
  have e : R (a m) - R v = R v * (R (v⁻¹ * a m) - 1) := by
    rw [Matrix.mul_sub, ← hR _ (hS0 hv) _ hg, mul_inv_cancel_left, Matrix.mul_one]
  rw [e]
  refine (hC.mul (hUb _ hmU hg) hC0 (by positivity)).mono ?_
  rw [mul_div_assoc']
  rw [div_le_iff₀ (by linarith)]
  nlinarith
end clus
end ArtinGaloisProofs.SchurConjugationElimination
