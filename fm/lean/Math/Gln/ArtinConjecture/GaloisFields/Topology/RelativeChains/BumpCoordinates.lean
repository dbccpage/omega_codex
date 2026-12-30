import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.BumpContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem Lin_single (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) (i₀ : Fin d) (l : ℝ) :
    Lin X σ (Pi.single i₀ l) = l • (σ i₀).1 := by
  rw [Lin, Finset.sum_eq_single i₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

theorem good_nbhd (X : Setup K N) {x₁ : X.H} (hx₁ : x₁ ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {c'' c' : ℝ}
    (hc : c'' < c') (hgood : ∀ v : Fin N → K, v ≠ 0 → Setup.InLat q.out v → c' ≤ X.scaleFreeLength (x₁, q) v)
    (h1 : 1 < X.m (x₁, q)) (h2 : X.m (x₁, q) < Real.exp 1) :
    ∀ᶠ y in 𝓝 x₁, ¬ X.Short c'' (y, q) ∧ 1 < X.m (y, q) ∧ X.m (y, q) < Real.exp 1 := by
  obtain ⟨F, hF⟩ := ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_finite X hx₁ q c''
  have hv : ∀ v ∈ F, ∀ᶠ y in 𝓝 x₁, v ≠ 0 → Setup.InLat q.out v → c'' < X.scaleFreeLength (y, q) v := by
    intro v _
    by_cases h : v ≠ 0 ∧ Setup.InLat q.out v
    · have hca : ContinuousAt (fun y => X.scaleFreeLength (y, q) v) x₁ :=
        ((ArtinGaloisProofs.ShortLatticeVectorLengths.contDiffOn_scaleFreeLength X q v).continuousOn.continuousAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx₁))
      exact (hca.eventually (lt_mem_nhds (lt_of_lt_of_le hc (hgood v h.1 h.2)))).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
  have hmc : Continuous fun y : X.H => X.m (y, q) := by
    show Continuous fun y : X.H => X.detProduct₂ y * Setup.adet q.out
    exact (ArtinGaloisProofs.z6quo.continuous_dete₂ X).mul continuous_const
  have hm1 : ∀ᶠ y in 𝓝 x₁, 1 < X.m (y, q) := hmc.continuousAt.eventually (lt_mem_nhds h1)
  have hm2 : ∀ᶠ y in 𝓝 x₁, X.m (y, q) < Real.exp 1 := hmc.continuousAt.eventually (gt_mem_nhds h2)
  filter_upwards [hF, (Filter.eventually_all_finset F).2 hv, hm1, hm2] with y hy hy2 hy3 hy4
  refine ⟨?_, hy3, hy4⟩
  rintro ⟨v, hv0, hl, hn⟩
  exact absurd hn (not_lt.2 (hy2 v (hy.2 v hl hn) hv0 hl).le)

variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}
  {σ : Fin (Fintype.card X.ι) → X.Z}

theorem good_coords (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) (hσ : σ ∈ T) {c'' c' : ℝ}
    (hc : c'' < c') (i₀ : Fin (Fintype.card X.ι)) (hns : ¬ X.Short c' (σ i₀)) :
    ∃ (t₀ : Fin (Fintype.card X.ι) → ℝ) (ρ : ℝ), 0 < ρ ∧ (∀ t ∈ ball t₀ ρ, ∀ i, 0 < t i) ∧
      ∀ t ∈ ball t₀ ρ, ¬ X.Short c'' (Lin X σ t, X.tag σ) ∧ 1 < X.m (Lin X σ t, X.tag σ) ∧
        X.m (Lin X σ t, X.tag σ) < Real.exp 1 := by
  set q := X.tag σ
  set x₀ := (σ i₀).1
  have hx₀ : x₀ ∈ X.cone := (hT.fine σ hσ).1 i₀
  have hq : σ i₀ = (x₀, q) := Prod.ext rfl (snd_eq hT hpos hσ i₀)
  have hm₀ : 0 < X.m (x₀, q) := mul_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx₀) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)
  have hΦ : 0 < X.Φ.card := by
    have : 0 < Fintype.card X.Φ := Fintype.card_pos_iff.2 ⟨(o ⟨0, hpos⟩).1⟩
    simpa using this
  set k : ℕ := N * X.Φ.card
  have hk : 0 < k := Nat.mul_pos X.pos hΦ
  set l : ℝ := (Real.exp (1 / 2) / X.m (x₀, q)) ^ ((1 : ℝ) / k)
  have hb : 0 < Real.exp (1 / 2) / X.m (x₀, q) := div_pos (Real.exp_pos _) hm₀
  have hl : 0 < l := Real.rpow_pos_of_pos hb _
  have hlk : l ^ k = Real.exp (1 / 2) / X.m (x₀, q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel (by exact_mod_cast hk.ne'), Real.rpow_one]
  have hx₁ : l • x₀ ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hl hx₀
  have hm₁ : X.m (l • x₀, q) = Real.exp (1 / 2) := by
    show X.detProduct₂ (l • x₀) * Setup.adet q.out = _
    rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc]
    show l ^ k * X.m (x₀, q) = _
    rw [hlk, div_mul_cancel₀ _ hm₀.ne']
  have hgood : ∀ v : Fin N → K, v ≠ 0 → Setup.InLat q.out v → c' ≤ X.scaleFreeLength (l • x₀, q) v := by
    intro v hv0 hv
    rw [ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hx₀ q hl v]
    by_contra hlt
    exact hns (hq ▸ ⟨v, hv0, hv, not_le.1 hlt⟩)
  have hall := good_nbhd X hx₁ q hc hgood
    (by rw [hm₁]; linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)])
    (by rw [hm₁]; exact Real.exp_lt_exp.2 (by norm_num))
  set t₁ : Fin (Fintype.card X.ι) → ℝ := Pi.single i₀ l
  have hL : Lin X σ t₁ = l • x₀ := Lin_single X σ i₀ l
  have hev : ∀ᶠ t in 𝓝 t₁, ¬ X.Short c'' (Lin X σ t, q) ∧ 1 < X.m (Lin X σ t, q) ∧
      X.m (Lin X σ t, q) < Real.exp 1 := by
    have := (Lin_cont X σ).tendsto t₁
    rw [hL] at this
    exact this.eventually hall
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have ht₁ : ∀ i, 0 ≤ t₁ i := by
    intro i
    by_cases h : i = i₀
    · rw [h]; simp [t₁, hl.le]
    · simp [t₁, Pi.single_eq_of_ne h]
  have hi : ∀ t ∈ ball (fun i => t₁ i + r / 2) (r / 4), ∀ i, |t i - (t₁ i + r / 2)| < r / 4 := by
    intro t ht i
    have := dist_le_pi_dist t (fun i => t₁ i + r / 2) i
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt this (mem_ball.1 ht)
  refine ⟨fun i => t₁ i + r / 2, r / 4, by positivity, fun t ht i => ?_, fun t ht => hball t ?_⟩
  · have := abs_lt.1 (hi t ht i)
    linarith [ht₁ i]
  · rw [mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq]
    have := abs_lt.1 (hi t ht i)
    rw [abs_lt]
    constructor <;> linarith

end ArtinGaloisProofs.v6_bump
