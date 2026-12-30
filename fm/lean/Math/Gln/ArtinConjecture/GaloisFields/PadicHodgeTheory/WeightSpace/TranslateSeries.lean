import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.FiniteOrderCountable
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.PadicLogIdentityTheorem
open scoped Matrix
namespace ArtinGaloisProofs.TranslateSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {f : ℕ}
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]

theorem mem_coset_mul (hT : @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _) (L : ArtinSoluble.P.Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ)
    {θ χ : Chars p σ} (hθ : IsOfFinOrder θ) (hχ : χ ∈ L.coset J χ₀) : θ * χ ∈ L.coset J χ₀ := by
  intro τ hτ w s hs
  obtain ⟨b, hb⟩ := wt_eq hT L w s
  rw [← hχ τ hτ w s hs, hb, hb]
  simp only [plog_coord_mul_of_isOfFinOrder hθ]

theorem ev_mul (a : MvPowerSeries σ C) (θ χ : Chars p σ) :
    ev a (θ * χ) = sumAt a (fun i => algebraMap (Qp p) C (ArtinSoluble.P.coord θ i + (1 + ArtinSoluble.P.coord θ i) * ArtinSoluble.P.coord χ i)) := by
  simp only [ev, Disc.coord_mul]

theorem radius (θ : Chars p σ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ r', r ≤ r' ∧ r' < 1 ∧ ‖fun i => ArtinSoluble.P.coord θ i‖ ≤ r' ∧ ∀ (i : σ) (x : Qp p), ‖x‖ ≤ r →
      ‖ArtinSoluble.P.coord θ i + (1 + ArtinSoluble.P.coord θ i) * x‖ ≤ r' := by
  refine ⟨max r ‖fun i => ArtinSoluble.P.coord θ i‖, le_max_left _ _,
    max_lt h1 ((pi_norm_lt_iff one_pos).2 fun i => Disc.coord_lt θ i), le_max_right _ _, fun i x hx => ?_⟩
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((norm_le_pi_norm (fun i => ArtinSoluble.P.coord θ i) i).trans (le_max_right _ _)) ?_)
  rw [norm_mul, norm_one_add (Disc.coord_lt θ i), one_mul]
  exact hx.trans (le_max_left _ _)

theorem holOn_mul (hT : @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _) (L : ArtinSoluble.P.Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ)
    {θ : Chars p σ} (hθ : IsOfFinOrder θ) {y : Chars p σ → C} (hy : HolOn (L.coset J χ₀) y) :
    HolOn (L.coset J χ₀) fun χ => y (θ * χ) := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  intro r h0 h1
  obtain ⟨r', hrr, h1', hc, hmap⟩ := radius θ h0 h1
  have h0' := h0.trans_le hrr
  obtain ⟨a, ha, hya⟩ := hy r' h0' h1'
  have hw : ‖fun i => algebraMap (Qp p) C (ArtinSoluble.P.coord θ i)‖ ≤ r' :=
    (pi_norm_le_iff_of_nonneg h0'.le).2 fun i => by
      rw [norm_algebraMap']; exact (norm_le_pi_norm (fun i => ArtinSoluble.P.coord θ i) i).trans hc
  obtain ⟨b, hb, hbz, -⟩ := LubinTateResidues.exists_subst ha h0'
    (g := Matrix.diagonal fun i => algebraMap (Qp p) C (1 + ArtinSoluble.P.coord θ i)) (fun i j => by
      rw [Matrix.diagonal_apply]
      split
      · rw [norm_algebraMap', norm_one_add (Disc.coord_lt θ i)]
      · simp) hw
  refine ⟨b, LubinTateResidues.conv_mono hb h0.le hrr, fun χ hχ hr => ?_⟩
  change y (θ * χ) = _
  rw [hya _ (mem_coset_mul hT L J χ₀ hθ hχ) (fun i => by rw [Disc.coord_mul]; exact hmap i _ (hr i)), ev_mul]
  change _ = sumAt b fun i => algebraMap (Qp p) C (ArtinSoluble.P.coord χ i)
  rw [← hbz _ ((pi_norm_le_iff_of_nonneg h0'.le).2 fun i => by rw [norm_algebraMap']; exact (hr i).trans hrr)]
  congr 1
  funext i
  simp only [Pi.add_apply, Matrix.mulVec_diagonal, map_add, map_mul]
  ring

theorem continuousAt_sumAt [IsUltrametricDist C] {a : MvPowerSeries σ C} {r : ℝ} (ha : ConvOn r a) (h0 : 0 < r) :
    ContinuousOn (fun z : σ → C => sumAt a z) {z | ‖z‖ ≤ r} := by
  classical
  obtain ⟨M, M0, hM⟩ := LubinTateResidues.conv_lip ha h0
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨M, M0⟩) fun z hz w hw => by
    simp only [dist_eq_norm]; exact hM z w hz hw).continuousOn

theorem compact_field (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (r : ℝ) :
    IsCompact {x : Qp p | x ∈ E ∧ ‖x‖ ≤ r} := by
  have : ProperSpace E.toSubalgebra.toSubmodule :=
    have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := ‹FiniteDimensional ℚ_[p] E›
    FiniteDimensional.proper ℚ_[p] _
  convert (isCompact_closedBall (0 : E.toSubalgebra.toSubmodule) r).image continuous_subtype_val using 1
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨⟨x, hx⟩, by simpa using hr, rfl⟩
  · rintro ⟨⟨x, hx⟩, hr, rfl⟩
    exact ⟨hx, by simpa using hr⟩

set_option maxHeartbeats 800000 in
theorem p92 (hI : @IdentityTheoremCosetConjugates p _) (hT : @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _) : ArtinSoluble.P.P9_2 p := by
  intro f hf C _ _ _ σ _ L J hJ χ₀ y hy hθ
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  obtain ⟨E, hEf, hEs, hE₀⟩ := exists_field L χ₀
  choose b hb using fun w s => wt_eq hT L w s
  obtain ⟨r, hr0, hr1, hr₀⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖ArtinSoluble.P.coord χ₀ i‖ ≤ r :=
    ⟨max (1 / 2) ‖fun i => ArtinSoluble.P.coord χ₀ i‖, lt_max_of_lt_left one_half_pos,
      max_lt one_half_lt_one ((pi_norm_lt_iff one_pos).2 fun i => Disc.coord_lt χ₀ i),
      fun i => (norm_le_pi_norm (fun i => ArtinSoluble.P.coord χ₀ i) i).trans (le_max_right _ _)⟩
  let P : Set (σ → Qp p) := Set.univ.pi fun _ => {x | x ∈ E ∧ ‖x‖ ≤ r}
  have hP : IsCompact P := isCompact_univ_pi fun _ => compact_field E r
  let K : Set (σ → Qp p) := {t | t ∈ P ∧ ∀ τ ∈ J, ∀ w s, Over f s τ →
    ∑ i, padicLogarithm (1 + t i) * b w s i = ∑ i, padicLogarithm (1 + ArtinSoluble.P.coord χ₀ i) * b w s i}
  have hK : IsCompact K := by
    refine hP.of_isClosed_subset ?_ fun t ht => ht.1
    have : K = P ∩ ⋂ (τ) (_ : τ ∈ J) (w) (s) (_ : Over f s τ),
        P ∩ (fun t => ∑ i, padicLogarithm (1 + t i) * b w s i) ⁻¹' {∑ i, padicLogarithm (1 + ArtinSoluble.P.coord χ₀ i) * b w s i} := by
      ext t
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.1, fun τ a w s c => ⟨h.1, h.2 τ a w s c⟩⟩, fun h => ⟨h.1, fun τ a w s c => (h.2 τ a w s c).2⟩⟩
    rw [this]
    refine hP.isClosed.inter (isClosed_iInter fun τ => isClosed_iInter fun _ => isClosed_iInter fun w =>
      isClosed_iInter fun s => isClosed_iInter fun _ => ?_)
    refine (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (fun t ht => ?_) continuousOn_const).preimage_isClosed_of_isClosed
      hP.isClosed isClosed_singleton
    exact ((continuousAt_padicLogarithm (norm_one_add ((ht i trivial).2.trans_lt hr1))).comp
      (f := fun t : σ → Qp p => 1 + t i) ((continuousAt_const (y := (1 : Qp p))).add (continuous_apply i).continuousAt)).continuousWithinAt
  have hchar (t : K) : ∃ χ : Chars p σ, ArtinSoluble.P.coord χ = t.1 :=
    (Disc.unique_char t.1 fun i => ((t.2.1 i trivial).2).trans_lt hr1).exists
  choose X hX using hchar
  have hXc (t : K) : X t ∈ L.coset J χ₀ := fun τ hτ w s hs => by rw [hb, hb, hX]; exact t.2.2 τ hτ w s hs
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨ArtinSoluble.P.coord χ₀, fun i _ => ⟨hE₀ i, hr₀ i⟩, fun _ _ _ _ _ => rfl⟩⟩
  have : Countable {θ : Chars p σ | IsOfFinOrder θ} := countable_fin.to_subtype
  let Z (θ : {θ : Chars p σ | IsOfFinOrder θ}) : Set K := {t | y (θ.1 * X t) = 0}
  have hc (θ) : IsClosed (Z θ) := by
    obtain ⟨r', hrr, h1', -, hmap⟩ := radius θ.1 hr0 hr1
    obtain ⟨a, ha, hya⟩ := hy r' (hr0.trans_le hrr) h1'
    let φ (t : K) : σ → C := fun i =>
      algebraMap (Qp p) C (ArtinSoluble.P.coord θ.1 i + (1 + ArtinSoluble.P.coord θ.1 i) * t.1 i)
    have e : Z θ = (fun t => sumAt a (φ t)) ⁻¹' {0} := Set.ext fun t => by
      change y (θ.1 * X t) = 0 ↔ sumAt a (φ t) = 0
      rw [hya _ (mem_coset_mul hT L J χ₀ θ.2 (hXc t))
        (fun i => by rw [Disc.coord_mul, hX]; exact hmap i _ (t.2.1 i trivial).2), ev_mul, hX]
    rw [e]
    have hφ : Continuous φ := continuous_pi fun i =>
      (continuous_algebraMap (Qp p) C).comp (continuous_const.add
        (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)))
    refine isClosed_singleton.preimage ((continuousAt_sumAt ha (hr0.trans_le hrr)).comp_continuous hφ fun t => ?_)
    exact (pi_norm_le_iff_of_nonneg (hr0.trans_le hrr).le).2 fun i => by
      rw [norm_algebraMap']; exact hmap i _ (t.2.1 i trivial).2
  have hU : ⋃ θ, Z θ = Set.univ := Set.eq_univ_of_forall fun t => by
    obtain ⟨θ, h1, h2⟩ := hθ _ (hXc t)
    exact Set.mem_iUnion.2 ⟨⟨θ, h1⟩, h2⟩
  obtain ⟨⟨θ, hθf⟩, t₁, ht₁⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t₁ ht₁
  have hzero := hI f C σ L J χ₀ (fun χ => y (θ * χ)) hf hJ (holOn_mul hT L J χ₀ hθf hy) E hEf hEs (X t₁) (hXc t₁)
    (fun i => by rw [hX]; exact (t₁.2.1 i trivial).1) ⟨min ε r, lt_min hε hr0, fun χ hχ hχE hd => by
      rw [hX] at hd
      have ht : ArtinSoluble.P.coord χ ∈ K := ⟨fun i _ => ⟨hχE i, ?_⟩, fun τ hτ w s hs => by rw [← hb, ← hb]; exact hχ τ hτ w s hs⟩
      · have h2 : X ⟨_, ht⟩ = χ := (Disc.unique_char _ (Disc.coord_lt χ)).unique (hX ⟨_, ht⟩) rfl
        have := interior_subset (hball (show (⟨_, ht⟩ : K) ∈ Metric.ball t₁ ε from (dist_pi_lt_iff hε).2 fun i => by
          rw [dist_eq_norm]; exact (hd i).trans_le (min_le_left _ _)))
        change y (θ * X ⟨_, ht⟩) = 0 at this
        rwa [h2] at this
      · rw [← sub_add_cancel (ArtinSoluble.P.coord χ i) (t₁.1 i)]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((hd i).le.trans (min_le_right _ _)) (t₁.2.1 i trivial).2)⟩
  intro χ hχ
  simpa using hzero (θ⁻¹ * χ) (mem_coset_mul hT L J χ₀ hθf.inv hχ)

end
end ArtinGaloisProofs.TranslateSeries

theorem ArtinGalois.PadicLogIdentityTheorem.translateSeries_holds : ArtinGalois.PadicLogIdentityTheorem.CosetIdentityOfConjIdentity := by
  unfold ArtinGalois.PadicLogIdentityTheorem.CosetIdentityOfConjIdentity
  exact fun h q _ => ArtinGaloisProofs.TranslateSeries.p92 (h q).1 (h q).2.2
