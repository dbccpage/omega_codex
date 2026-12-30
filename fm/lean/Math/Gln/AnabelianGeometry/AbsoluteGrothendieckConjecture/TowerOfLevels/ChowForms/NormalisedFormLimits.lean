import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.Defs
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eventually_eq_of_eventually_mem_finite {α : Type} (s : Set α) (hs : s.Finite) (f : ℕ → α) (h : ∀ᶠ t in NonprincipalUltrafilter, f t ∈ s) :
    ∃ a, ∀ᶠ t in NonprincipalUltrafilter, f t = a := by
  obtain ⟨a, -, ha⟩ := Ultrafilter.eq_pure_of_finite_mem (f := (hyperfilter ℕ).map f) hs h
  refine ⟨a, ?_⟩
  have h1 : ({a} : Set α) ∈ (hyperfilter ℕ).map f := by rw [ha]; simp
  exact h1

theorem finite_bidegree_monomials (n δ : ℕ) : {d : (Fin n ⊕ Fin n) →₀ ℕ |
    Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d = (δ, δ)}.Finite := by
  have h : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
      (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
      (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2 = Finsupp.degree d := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Prod.fst_add, Prod.snd_add]; omega
    | single v k => rcases v with j | j <;> simp [Finsupp.weight_single]
  refine (Finsupp.finite_of_degree_le (δ + δ)).subset fun d hd => ?_
  have h1 := h d
  have h2 : Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d = (δ, δ) := hd
  rw [h2] at h1
  exact h1.ge

theorem norm_algebraMap_padicAlgCl₃ (a : PadicAlgCl p) : ‖algebraMap (PadicAlgCl p) ℂ_[p] a‖ = ‖a‖ := PadicComplex.norm_extends p a

theorem exists_ultralimit_normalised_form (hI : In p) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (hK : FiniteDimensional ℚ_[p] K)
    (n R : ℕ) (δt : ℕ → ℕ) (Cht : ℕ → BigradedPolynomial p n) (h1 : ∀ t, δt t < R) (h2 : ∀ t, IsBihomogeneous₂ p (δt t) (Cht t))
    (h3 : ∀ t, ∃ m, (Cht t).coeff m = 1) (h4 : ∀ t m, ‖(Cht t).coeff m‖ ≤ 1)
    (h5 : ∀ t m, ∃ a ∈ K, (Cht t).coeff m = algebraMap (PadicAlgCl p) ℂ_[p] a) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p n), (∀ᶠ t in NonprincipalUltrafilter, δt t = δ) ∧ Ch ≠ 0 ∧ HasAlgebraicCoefficients p Ch ∧
      ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m)) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_eventually_eq_of_eventually_mem_finite (Set.Iio R) (Set.finite_Iio R) δt (Eventually.of_forall h1)
  choose a haK ha using h5
  choose mt hmt using h3
  have hc : Continuous (algebraMap (PadicAlgCl p) ℂ_[p]) :=
    (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicAlgCl₃).continuous
  have hl : ∀ m, ∃ a0 ∈ K, Tendsto (fun t => a t m) NonprincipalUltrafilter (𝓝 a0) := fun m =>
    hI.cpt (hyperfilter ℕ) K (fun t => a t m) 1 hK (Eventually.of_forall fun t =>
      ⟨haK t m, by rw [← norm_algebraMap_padicAlgCl₃, ← ha]; exact h4 t m⟩)
  choose a0 _ ha0 using hl
  have hl2 : ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (algebraMap (PadicAlgCl p) ℂ_[p] (a0 m))) := fun m => by
    simp only [ha]
    exact (hc.tendsto _).comp (ha0 m)
  have hS := finite_bidegree_monomials n δ
  have hz : ∀ m, m ∉ hS.toFinset → algebraMap (PadicAlgCl p) ℂ_[p] (a0 m) = 0 := fun m hm => by
    refine tendsto_nhds_unique (hl2 m) (tendsto_const_nhds.congr' (hδ.mono fun t ht => ?_))
    by_contra hne
    have h6 := h2 t (Ne.symm hne)
    rw [ht] at h6
    exact hm (hS.mem_toFinset.2 h6)
  have hco : ∀ m, (∑ d ∈ hS.toFinset, MvPolynomial.monomial d (algebraMap (PadicAlgCl p) ℂ_[p] (a0 d)) : BigradedPolynomial p n).coeff m =
      algebraMap (PadicAlgCl p) ℂ_[p] (a0 m) := fun m => by
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hz m h).symm
  obtain ⟨m0, hm0⟩ := exists_eventually_eq_of_eventually_mem_finite _ hS mt (hδ.mono fun t ht => by
    have h6 := h2 t (d := mt t) (by (first | (unfold MvPolynomial.coeff at *; (rw [hmt])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [hmt])) | ((first | rewrite [hmt] | (unfold MvPolynomial.coeff; rewrite [hmt]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [hmt]) | (have hh_ := hmt; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @hmt; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [hmt] | simp only [hmt] | skip); (try with_reducible rfl))); exact one_ne_zero)
    rw [ht] at h6
    exact h6)
  refine ⟨δ, _, hδ, fun h0 => ?_, fun m => ⟨a0 m, hco m⟩, fun m => by rw [hco]; exact hl2 m⟩
  have h7 : algebraMap (PadicAlgCl p) ℂ_[p] (a0 m0) = 1 :=
    tendsto_nhds_unique (hl2 m0) (tendsto_const_nhds.congr' (hm0.mono fun t ht => by rw [← ht]; exact (hmt t).symm))
  rw [← hco, h0] at h7
  simp at h7

end
end AbsoluteGrothendieck.LevelTower.Yy
