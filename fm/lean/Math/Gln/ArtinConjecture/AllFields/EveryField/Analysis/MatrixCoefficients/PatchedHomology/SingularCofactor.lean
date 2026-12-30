import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DominantCoefficients
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open CritCl (norm_embedding₂)
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {s : Bool} {𝒱 : Weight N} {m : Emb p K → ℤ} {a : SquareMatrix₁₂ N K}

theorem singular₀ {ι : Type} (ha : EntriesNormLe₁₄ 1 a) (hg : Good (cof a)) (R : IsRig s 𝒱 m cof) (hm : ∀ σ ∈ cmType K !s, m σ ≤ tl 𝒱) (f : ι → Crit K s 𝒱) (ω : ι → AffinoidPoint K N)
    (hw : ∀ i, (ω i).w = 0) : ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), ∀ i,
      ψ i x = f i (put (ω i) fun σ => cof (mats x.val σ) * (ω i).y σ) / algHom m x.det := by
  obtain ⟨U, hU, b, an⟩ := ((ev_ball _ (tendsto_cof a)).and (eventually_all.2 (ev_mat (mats a)))).exists_mem_of_smallSets
  choose B hB using an
  have o (σ) : ‖mats (cof a) σ 0 0‖ = 1 := (norm_embedding₂ _ _).trans hg.eq
  have I (i X) (h : X ∈ U) := (exists_inAffinoid (ω i)).imp fun _ k => InAffinoid.mul_near k hg (b X h)
  have := core_crit ha hU R (fun σ => tl 𝒱) hm f ω (fun σ X y => cof X * y) (fun _ _ _ _ => rfl) (fun _ => 0) (fun _ _ => rfl) (fun i X u => ⟨I i X u, I i X u, by simp⟩)
    (∏ σ ∈ cmType K !s, (B σ).det ^ tl 𝒱) (fun X => by simp only [map_prod, map_pow, ← det_map, hB, dets])
  simp only [zero_mul, sub_zero] at this
  refine this fun i u k => ?_
  obtain ⟨r, h⟩ := exists_inAffinoid (ω i)
  obtain ⟨y, hy⟩ : ∃ y : Emb p K → SquareMatrix₁₂ N (Lim U (Pol N K)), ∀ σ X, (y σ).map (ev X) = (ω i).y σ := ⟨_, fun σ X => map_cst X ((ω i).y σ)⟩
  have e (σ X) : (cof (B σ) * y σ).map (ev X) = cof (X.1 σ) * (ω i).y σ := by rw [Matrix.map_mul, map_cof, hB, hy]
  have u1 (σ) : IsUnit (cof (B σ) 0 0) := Lim.isUnit (mats (cof a) σ 0 0) fun X => by
    rw [← Matrix.map_apply (f := ev X), map_cof, hB, div_sub_one (norm_ne_zero_iff.1 (o σ ▸ one_ne_zero)), norm_div, o, div_one]
    exact (b X X.2 σ 0 0).trans del_le
  have u2 (σ) : IsUnit ((cof (B σ) * y σ) 0 0) := Lim.isUnit ((mats (cof a) σ * (ω i).y σ) 0 0) fun X => by
    rw [← Matrix.map_apply (f := ev X), e]; exact h.ratio hg (b X X.2) σ
  exact ⟨∏ σ, co 𝒱 (u σ) (k σ) (cof (B σ) * y σ), (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)).trans
    (Finset.prod_dvd_prod_of_dvd _ _ fun σ _ => ⟨_, co_cof _ _ _ (u1 σ) (u2 σ)⟩), fun X => by simp only [gen_co, hw, CritCl.pw0, one_mul, map_prod, map_co _ _ _ _ (u2 _), e]⟩

theorem cof_mem_mon {x : GL (Fin N) K} (h : x ∈ plus N K false) : dg N 0 x.det * idOrInverseTranspose false x ∈ An.mon K N := CofactorAnalyticity.Good.mon (by rw [val_cof]; exact good_cof h)

theorem under_cof (hp : 2 < p) (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) (neg : ∀ σ ∈ cmType K !s, m σ ≤ (∑ i with i ≠ 0, 𝒱.hw i : ℕ)) :
    ∃ h c : ℕ, ∀ (d : GL (Fin N) K →₀ NormalClosureIntegers K) (e : ℕ), ↑d.support ⊆ plus N K false →
      (∀ g ∈ doms N K s h, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
      ∀ (f : Crit K s 𝒱) (ω : AffinoidPoint K N), ω.w = 0 → ‖d.sum fun x a => algebraMap _ ℂ_[p] a * f (ω.mul (dg N 0 x.det * idOrInverseTranspose false x))‖ ≤ (p : ℝ)⁻¹ ^ e := by
  let ι := Crit K s 𝒱 × {ω : AffinoidPoint K N // ω.w = 0}
  obtain ⟨ψ, ⟨h, c, u⟩, H⟩ := glue (s := s) (ι := ι) (T := CofactorAnalyticity.IntegralNearTriangularSet N K false) isClopen_pl_and_orientedIwahoriSet.1 (fun _ h => h.1)
    (fun x v => x.val ∈ CofactorAnalyticity.IntegralNearTriangularSet N K false → ∀ i, v i = i.1 (put i.2.1 fun σ => cof (mats x.val σ) * i.2.1.y σ) / algHom m x.det) (fun _ h k => absurd k h) fun a ha =>
    (singular₀ (ι := ι) ha.1 (good_cof ha) (isRig_cof big) neg Prod.fst (·.2.1) (·.2.2)).imp fun ψ h => ⟨h.1, h.2.mono fun _ e _ _ => e⟩
  obtain ⟨k, hk⟩ := (((CritCl.tend (p := p)).const_mul c).eventually_le_const (u := 1) (by simp)).exists
  refine ⟨h, k, fun d e sup sm f ω z => ?_⟩
  have L (g : GL (Fin N) K → ℂ_[p]) : Finsupp.linearCombination ℂ_[p] g (d.sum fun x a => .single x (algebraMap _ ℂ_[p] a * algHom m x.det)) =
      d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x := by simp only [map_finsuppSum, Finsupp.linearCombination_single, smul_eq_mul]
  refine (congrArg norm ?_).trans_le ((u (f, ⟨ω, z⟩) _ _ (by positivity) fun g m => (congrArg norm (L g)).trans_le (sm g m)).trans ?_)
  · rw [L]
    refine Finsupp.sum_congr fun x t => ?_
    simp only [← update_mul₂ _ (cof_mem_mon (sup t)), val_cof, mats_cof, H x (sup t), mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _)]
  · rw [pow_add, mul_left_comm]; exact mul_le_of_le_one_right (by positivity) hk

end ArtinAllFields.EF.An.CofactorAnalyticity
