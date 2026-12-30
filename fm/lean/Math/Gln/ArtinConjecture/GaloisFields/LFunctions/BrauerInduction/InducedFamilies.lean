import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.TraceMultiplicity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InductionFinitePlaces
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.brauerCore
open LocalCorrespondence (lf WD)
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.E ArtinGaloisProofs.FunctionalFamilySums

section
variable {F : Type} [Field F] [NumberField F]

theorem mult_eq_sum_of_decomposition (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) {ι : Type} [Fintype ι] {S : Fam F} {θ : ι → Fam F}
    (h : IsSumUpToMonodromy S θ) (v : RamanujanSelberg.Pl F) (μ : (lf v).W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) :
    mult (S.fin v) μ = ∑ i, mult ((θ i).fin v) μ := by
  obtain ⟨C, -, hC⟩ := (hB (lf v)).1 μ (ArtinGaloisProofs.TensorDualHomDimension.open_deg μ hμ)
  have hm : ∀ {n : ℕ} (V : WD (lf v) n), mult V μ = ArtinGalois.EL.hom V C := fun V => (hB (lf v)).2.1 _ V C μ hC
  have key := hom_sum_eq hW (fun _ : Unit => S.fin v) (fun i => (θ i).fin v) C (by simpa using h.1 v)
  simp only [Finset.univ_unique, Finset.sum_singleton] at key
  rw [hm, key]
  exact Finset.sum_congr rfl fun i _ => (hm _).symm

theorem decomposition_of_add {φ ψ η : Fam F} (h : Add φ ψ η) : IsSumUpToMonodromy η (fun b : Bool => cond b φ ψ) :=
  ⟨fun v => tr_sum (h.1 v) fun _ => rfl, fun w hw => by rw [h.2.1 w hw, Fintype.sum_bool]; rfl,
    fun w hw => by rw [h.2.2 w hw, Fintype.sum_bool]; rfl⟩

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem fam_sum (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hO : Ops) (B : Fam F) : ∀ (N : ℕ) (θ : Fin N → Fam F),
    ∃ S : Fam F, IsSumUpToMonodromy S (fun o : Option (Fin N) => o.elim B θ) ∧
      (HasAutomorphicDeterminant r B → (∀ j, HasAutomorphicDeterminant r (θ j)) → HasAutomorphicDeterminant r S)
  | 0, θ => ⟨B, ⟨fun v => by simp only [Fintype.sum_option, Option.elim, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero], fun w hw => by simp only [Fintype.sum_option, Option.elim, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero], fun w hw => by simp only [Fintype.sum_option, Option.elim, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]⟩, fun h _ => h⟩
  | N + 1, θ => by
    obtain ⟨S₀, hS₀, hD₀⟩ := fam_sum hL hO B N (fun j => θ (Fin.castSucc j))
    obtain ⟨S, hS⟩ := ((hO.1 a ε r hL F F).1 S₀ (θ (Fin.last N))).2.2.1
    have hd := decomposition_of_add hS
    refine ⟨S, ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩, fun hB hj => ?_⟩
    · rw [hd.1 v, Fintype.sum_bool]
      simp only [cond_true, cond_false, hS₀.1 v, Fintype.sum_option, Option.elim, Fin.sum_univ_castSucc]
      abel
    · rw [hd.2.1 w hw, Fintype.sum_bool]
      simp only [cond_true, cond_false, hS₀.2.1 w hw, Fintype.sum_option, Option.elim, Fin.sum_univ_castSucc]
      abel
    · rw [hd.2.2 w hw, Fintype.sum_bool]
      simp only [cond_true, cond_false, hS₀.2.2 w hw, Fintype.sum_option, Option.elim, Fin.sum_univ_castSucc]
      abel
    · exact ((hO.2.1 a ε r hL F F).2.2.2.1 _ _ _ hS).1 (hD₀ hB fun j => hj _) (hj _)

theorem exists_family_decomposition_option (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hO : Ops) (B : Fam F) {ι : Type} [Fintype ι] (θ : ι → Fam F) :
    ∃ S : Fam F, IsSumUpToMonodromy S (fun o : Option ι => o.elim B θ) ∧ (HasAutomorphicDeterminant r B → (∀ j, HasAutomorphicDeterminant r (θ j)) → HasAutomorphicDeterminant r S) := by
  let e := Fintype.equivFin ι
  obtain ⟨S, hS, hD⟩ := fam_sum hL hO B (Fintype.card ι) (fun j => θ (e.symm j))
  refine ⟨S, ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩, fun hB hj => hD hB fun j => hj _⟩
  · rw [hS.1 v]; simp only [Fintype.sum_option, Option.elim]
    rw [e.symm.sum_comp (fun i => ((θ i).fin v).tr)]
  · rw [hS.2.1 w hw]; simp only [Fintype.sum_option, Option.elim]
    rw [e.symm.sum_comp (fun i => (θ i).re w hw)]
  · rw [hS.2.2 w hw]; simp only [Fintype.sum_option, Option.elim]
    rw [e.symm.sum_comp (fun i => (θ i).co w hw)]

theorem rank_eq_sum_of_decomposition {ι : Type} [Fintype ι] {S : Fam F} {θ : ι → Fam F} (h : IsSumUpToMonodromy S θ) (v : RamanujanSelberg.Pl F) :
    S.n = ∑ i, (θ i).n := by
  have := congrFun (h.1 v) 1
  simp only [LocalCorrespondence.WD.tr, map_one, Matrix.trace_one, Fintype.card_fin, Finset.sum_apply] at this
  exact_mod_cast this

theorem one_le_q (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h0

theorem poly_of_decomposition {ι : Type} [Fintype ι] {S : Fam F} {θ : ι → Fam F} (h : IsSumUpToMonodromy S θ) (hp : ∀ i, Poly (θ i)) :
    Poly S := by
  choose B hB using hp
  refine ⟨∑ i, |B i|, ?_⟩
  filter_upwards [eventually_all.2 hB] with v hv w
  have e1 : (S.fin v).tr w = ∑ i, ((θ i).fin v).tr w := by rw [h.1 v, Finset.sum_apply]
  rw [e1]
  have hq := one_le_q v
  calc ‖∑ i, ((θ i).fin v).tr w‖ ≤ ∑ i, ‖((θ i).fin v).tr w‖ := norm_sum_le _ _
    _ ≤ ∑ i, ((θ i).n : ℝ) * (RamanujanSelberg.q v : ℝ) ^ (B i * |(LocalCorrespondence.LF.deg w : ℝ)|) := Finset.sum_le_sum fun i _ => hv i w
    _ ≤ ∑ i, ((θ i).n : ℝ) * (RamanujanSelberg.q v : ℝ) ^ ((∑ j, |B j|) * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j))
            (Finset.mem_univ i))) (abs_nonneg _))) (Nat.cast_nonneg _)
    _ = (S.n : ℝ) * (RamanujanSelberg.q v : ℝ) ^ ((∑ j, |B j|) * |(LocalCorrespondence.LF.deg w : ℝ)|) := by
        rw [← Finset.sum_mul, rank_eq_sum_of_decomposition h v]; push_cast; rfl

theorem functional_of_decomposition (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hO : Ops) {ι : Type} [Fintype ι] {S : Fam F}
    {θ : ι → Fam F} (hp : Poly S) (h : IsSumUpToMonodromy S θ) (hθ : ∀ i, Functional ε r (θ i) ∧ Poly (θ i)) :
    Functional ε r S := by
  rintro η ⟨χ, c, hn, hc, ht⟩
  choose μ hμ using fun p : ι × Unit => exists_tensor_family₂ hL hO (θ p.1) c
  exact functional_equation_of_dc hL hO (poly_tensor_family hL hO ht hp (poly_form hL hM hO hc)) (dc_tensor_of_dc ht h (isSumUpToMonodromy_self c) hμ) fun p =>
    ⟨poly_tensor_family hL hO (hμ p) (hθ p.1).2 (poly_form hL hM hO hc), (hθ p.1).1 _ ⟨χ, c, hn, hc, hμ p⟩⟩
end

theorem near_ind (hIT : ArtinGalois.InducedFamilyCharacter.IndTr) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {φ₁ φ₂ : Fam K} {θ₁ θ₂ : Fam F} (hN : Near φ₁ φ₂) (h1 : Ind φ₁ θ₁) (h2 : Ind φ₂ θ₂) :
    Near θ₁ θ₂ := by
  have hfin := (Filter.eventually_cofinite.1 hN).image (fun u : RamanujanSelberg.Pl K => u.under (𝓞 F))
  refine Filter.eventually_cofinite.2 (hfin.subset ?_)
  intro v hv
  by_contra hc
  apply hv
  funext g
  obtain ⟨T₁, e₁, h₁⟩ := (hIT F K v).2 φ₁ θ₁ g h1
  obtain ⟨T₂, e₂, h₂⟩ := (hIT F K v).2 φ₂ θ₂ g h2
  rw [e₁, e₂]
  refine finsum_mem_congr rfl fun σ hσ => ?_
  obtain ⟨u, e, hu, -, hd, hiff⟩ := (hIT F K v).1 σ hσ.1
  obtain ⟨g', hg'⟩ := (hiff g).1 hσ.2
  rw [h₁ σ u e g' hσ.1 hd hg', h₂ σ u e g' hσ.1 hd hg']
  by_contra hne
  exact hc ⟨u, fun h' => hne (congrFun h' g'), hu⟩

end ArtinGaloisProofs.brauerCore
