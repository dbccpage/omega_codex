import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology IsLocalRing
namespace ArtinAllFieldsProofs.EmbeddingSeparation
open ArtinSoluble ArtinSoluble.L Iwasawa Integ Chars

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ι : Λ →+* ℂ_[p]}

theorem lin_lc [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (hι : IsPoint ι) (E : Edge p G)
    {J : Type} [Fintype J] {y : J → E.𝔸 Λ} (hy : ∀ j, (y j).IsOver) {b : J → ℂ_[p]} (hb : ∀ j, ‖b j‖ ≤ 1)
    {δ : Chars G ℂ_[p]} (h : ∃ᶠ χ in E.along δ, ∑ j, b j * E.val ι (y j) χ = 0) (n : ℤ) :
    ∑ j, b j * ev ι (E.lc (y j) n) δ = 0 := by
  obtain ⟨M, hM⟩ := hι.bdd
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let e : MvPolynomial J (Iwasawa Λ G) →+* ℂ_[p] := MvPolynomial.eval₂Hom (hι.evHom δ) b
  have he : ∀ s, ‖e s‖ ≤ M := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C a => simpa [e] using norm_ev_le hM a δ
    | add f g hf hg => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
    | mul_X f j hf =>
      rw [map_mul]
      refine (norm_mul_le _ _).trans ?_
      simpa [e] using mul_le_mul hf (hb j) (norm_nonneg _) M0
  let a : ℤ → MvPolynomial J (Iwasawa Λ G) := fun n => ∑ j, MvPolynomial.C (E.lc (y j) n) * MvPolynomial.X j
  have ea : ∀ n, e (a n) = ∑ j, b j * ev ι (E.lc (y j) n) δ := fun n => by
    simp only [a, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, mul_comm]
  have hs : ∀ᶠ χ in E.along δ, HasSum (fun n => E.top.t χ ^ n • e (a n)) (∑ j, b j * E.val ι (y j) χ) := by
    filter_upwards [Filter.eventually_all.2 fun j => E.hasSum_lc hι (hy j) δ] with χ hχ
    simp only [ea, Finset.smul_sum]
    refine hasSum_sum fun j _ => ?_
    simpa [smul_eq_mul, mul_left_comm] using (hχ j).mul_left (b j)
  have ht : Tendsto (fun χ => ‖E.top.t χ‖) (E.along δ) (𝓝[<] 1) := by
    rw [← E.top_along]
    exact tendsto_nhdsWithin_iff.2 ⟨(E.top.tendsto_norm_t ℂ_[p]).mono_left (E.top.along_le δ), .of_forall E.top.norm_t_lt⟩
  have key := norm_coeff_le_sum e he a ht hs
  obtain ⟨χ, h0, h1⟩ := (h.and_eventually key).exists
  rw [← ea]
  exact norm_le_zero_iff.1 (by simpa [h0] using h1 n)

theorem lin_integral (hι : IsPoint ι) {J : Type} [Fintype J] (a : J → Iwasawa Λ G) (b : J → ℂ_[p]) (χ₀ : Chars G ℂ_[p])
    (h : ∀ ξ, IsOfFinOrder ξ → ∑ j, b j * ev ι (a j) (χ₀ * ξ) = 0) (ψ : LocallyConstant G ℤ) :
    ∑ j, b j * ι ((a j).integral ψ) = 0 := by
  obtain ⟨M, hM⟩ := hι.bdd
  let m : C(G, ℂ_[p]) →L[ℂ_[p]] C(G, ℂ_[p]) := ⟨LinearMap.mulLeft ℂ_[p] (toFn χ₀), continuous_const_mul _⟩
  let μ : C(G, ℂ_[p]) →L[ℂ_[p]] ℂ_[p] := ∑ j, b j • (integCLM hM (a j)).comp m
  have hμ : μ = 0 := clm_eq_zero (p := p) fun ξ k => by
    rw [← h ξ k]
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  obtain ⟨f, hf⟩ := ((Group.isUnit χ₀).map (toFn (C := ℂ_[p]) (G := G))).dvd (a := (ψ.map (Int.cast : ℤ → ℂ_[p]) : C(G, ℂ_[p])))
  have hmf : m f = (ψ.map (Int.cast : ℤ → ℂ_[p]) : C(G, ℂ_[p])) := hf.symm
  have := DFunLike.congr_fun hμ f
  simp only [μ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul, zero_apply] at this
  rw [hmf] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← integ_integral (C := ℂ_[p]) hM (a j) ψ]
  rfl

end ArtinAllFieldsProofs.EmbeddingSeparation
