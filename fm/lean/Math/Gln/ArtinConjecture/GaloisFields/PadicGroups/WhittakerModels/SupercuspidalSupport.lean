import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.DiagonalRatioBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalWhittakerSupport
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem uniT_dG {u : x.G m} (hu : UniT u) : UniT (dG u) := by
  intro i j hij
  rw [blockEmbedding_val₃]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [one_apply, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (Fin.castSucc_lt_last i).not_ge
    | cast j => simp [hu i j (by simpa using hij), one_apply]

theorem fin_exp {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1) {σ : LocalCorrespondence.Irr x (m + 1)}
    {Λ : σ.V →ₗ[ℂ] ℂ} (h : Law ψ σ Λ) (hs : σ.SC) (a : σ.V) :
    {μ : Fin m → ℤ | Λ (σ.π (dG (tμ m x.v μ)) a) ≠ 0}.Finite := by
  choose A hA using upper hψ h a
  choose B hB hB' using lower hc hψ h hs a
  have hq : 1 < (qv x.v : ℝ) := one_lt_residueCard₇ _
  set L : Fin m → ℝ := fun i => max |Real.log (A i)| |Real.log (B i)| with hL
  set l := Real.log (qv x.v : ℝ) with hl
  have l0 : 0 < l := Real.log_pos hq
  set M : ℝ := (∑ i, L i) / l with hM
  refine (Set.Finite.pi' fun _ : Fin m => Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset fun μ hμ j => ?_
  let d : Fin (m + 1) → x.K := Fin.snoc (fun i => (tμ m x.v μ).val i i) 1
  have hD : (dG (tμ m x.v μ)).val = diagonal d := by
    rw [blockEmbedding_val₃]
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [d, diagonal_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', Fin.castSucc_inj, tμ, diagonalGL_val]
  let e : Fin (m + 1) → ℤ := Fin.snoc μ 0
  have hn : ∀ i, ‖d i‖ = (qv x.v : ℝ) ^ (-e i) := fun i => by
    induction i using Fin.lastCases with
    | last => simp [d, e]
    | cast i => simpa [d, e, tμ, diagonalGL_val] using norm_unif_zpow (v := x.v) (μ i)
  have hdiff : ∀ i : Fin m, |(e i.succ : ℝ) - e i.castSucc| * l ≤ L i := fun i => by
    have h1 := hA i _ _ hD hμ
    have h2 := hB' i _ _ hD hμ
    rw [norm_div, hn, hn, ← zpow_sub₀ (by positivity)] at h1 h2
    have p : 0 < (qv x.v : ℝ) ^ (-e i.castSucc - -e i.succ) := zpow_pos (by positivity) _
    have u1 := Real.log_le_log p h1
    have u2 := Real.log_le_log (hB i) h2
    rw [Real.log_zpow, ← hl] at u1 u2
    push_cast at u1 u2
    rw [← abs_of_pos l0, ← abs_mul, hL, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (Real.log (B i)), le_max_right |Real.log (A i)| |Real.log (B i)|, abs_of_pos l0]
    · nlinarith [le_abs_self (Real.log (A i)), le_max_left |Real.log (A i)| |Real.log (B i)|, abs_of_pos l0]
  have hsum : ∀ i : Fin (m + 1), |(e i : ℝ)| * l ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => i.val ≤ k.val), L k := by
    intro i
    induction i using Fin.reverseInduction with
    | last => simpa [e] using Finset.sum_nonneg fun k _ => le_trans (abs_nonneg (Real.log (A k))) (le_max_left _ |Real.log (B k)|)
    | cast i ih =>
      have hs' : Finset.univ.filter (fun k : Fin m => i.castSucc.val ≤ k.val) =
          insert i (Finset.univ.filter fun k : Fin m => i.succ.val ≤ k.val) := by
        ext k; simp [Fin.ext_iff]; omega
      rw [hs', Finset.sum_insert (by simp)]
      have := abs_sub_abs_le_abs_sub (e i.castSucc : ℝ) (e i.succ)
      rw [abs_sub_comm] at this
      nlinarith [hdiff i]
  have hj : |(μ j : ℝ)| ≤ M := by
    rw [hM, le_div_iff₀ l0]
    refine le_trans (by simpa [e] using hsum j.castSucc) (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  have := hj.trans (Int.le_ceil M)
  rw [← Int.cast_abs, Int.cast_le] at this
  exact abs_le.1 this

theorem supp (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hψ : ψ ≠ 1) (m : ℕ)
    (σ : LocalCorrespondence.Irr x (m + 1)) (hs : σ.SC) (W : x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh ψ) :
    ∃ C : Set (x.G m), IsCompact C ∧ ∀ h : x.G m, LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) ≠ 0 →
      ∃ u c : x.G m, (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ c ∈ C ∧ h = u * c := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have hlc : IsLocallyConstant fun k : x.G m => σ.π (dG k) a := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    have t : Tendsto (fun y : x.G m => dG (g⁻¹ * y)) (𝓝 g) (𝓝 1) := by
      have := (continuous_blockEmbedding₃.comp (continuous_const_mul g⁻¹)).tendsto g
      simpa [Function.comp_def] using this
    filter_upwards [t ((σ.smooth a).mem_nhds (by simp))] with y hy
    have hy' : σ.π (dG (g⁻¹ * y)) a = a := hy
    calc σ.π (dG y) a = σ.π (dG g) (σ.π (dG (g⁻¹ * y)) a) := by
          rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]
      _ = σ.π (dG g) a := by rw [hy']
  have hfin : ((fun k : x.G m => σ.π (dG k) a) '' (IntegralGLSubgroup x.v (Fin m) : Set (x.G m))).Finite := by
    have := isCompact_iff_compactSpace.1 (integralGLSubgroup_compact (v := x.v) (ι := Fin m))
    rw [Set.image_eq_range]
    exact (hlc.comp_continuous continuous_subtype_val).range_finite
  have hS := hfin.biUnion fun b _ => fin_exp hc hψ hΛ hs b
  refine ⟨⋃ μ ∈ hS.toFinset, (fun k => tμ m x.v μ * k) '' (IntegralGLSubgroup x.v (Fin m) : Set (x.G m)),
    hS.toFinset.finite_toSet.isCompact_biUnion fun μ _ => integralGLSubgroup_compact.image (continuous_const_mul _),
    fun h hne => ?_⟩
  rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val] at hne
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL h
  refine ⟨u, tμ m x.v μ * k, ⟨fun i j (l : j < i) => by rw [hu i j l.le, one_apply_ne l.ne'],
    fun i => by rw [hu i i le_rfl, one_apply_eq]⟩, Set.mem_biUnion (x := μ) ?_ ⟨k, hk, rfl⟩, mul_assoc _ _ _⟩
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  refine Set.mem_biUnion (x := σ.π (dG k) a) ⟨k, hk, rfl⟩ fun h0 => hne ?_
  have hu' := uniT_dG hu
  show Λ (σ.π (dG (u * tμ m x.v μ * k)) a) = 0
  rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    hΛ _ (fun i j (l : j < i) => by rw [hu' i j l.le, one_apply_ne l.ne']) (fun i => by rw [hu' i i le_rfl, one_apply_eq]),
    h0, mul_zero]

end ArtinGaloisProofs.SupercuspidalWhittakerSupport

theorem ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds : ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport := by
  unfold ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport
  exact ArtinGaloisProofs.SupercuspidalWhittakerSupport.supp
