import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FiniteGeneration
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement

set_option autoImplicit false

open PadicHodge Filter Topology

noncomputable section
namespace ArtinAllFieldsProofs.CocycleUniformLimit

variable {p : ℕ} [Fact p.Prime]

theorem norm_add_le {a b : Qp p} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_le {a b : Qp p} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le ha ((norm_neg b).trans_le hb)

theorem char_norm_le {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {μ : Γ p → (Qp p)ˣ} (hμ : ArtinSoluble.P.IsChar H μ)
    {g : Γ p} (hg : g ∈ H) : ‖(μ g : Qp p)‖ ≤ 1 := by
  have : CompactSpace H := ArtinSoluble.P.PadicPeriodWeights.compactSpace o
  have hH : IsCompact (H : Set (Γ p)) := isCompact_iff_compactSpace.2 this
  obtain ⟨C, hC⟩ := (hH.image_of_continuousOn hμ.2).isBounded.exists_norm_le
  by_contra hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
  have e : (μ (g ^ n) : Qp p) = (μ g : Qp p) ^ n := by
    clear hn
    induction n with
    | zero => simp [ArtinSoluble.P.DeRhamPeriods₂.char_one hμ]
    | succ k ih => rw [pow_succ, hμ.1 _ (pow_mem hg k) _ hg, Units.val_mul, ih, pow_succ]
  have := hC _ ⟨g ^ n, pow_mem hg n, rfl⟩
  simp only [e, norm_pow] at this
  exact absurd this (not_le.2 hn)

def modRing (H : Subgroup (Γ p)) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (η : ℕ → Γ p → (Qp p)ˣ) :
    Subring (ℕ → Qp p) where
  carrier := {a | (∀ n, a n ∈ K ∧ ‖a n‖ ≤ 1) ∧
    ∀ (n m : ℕ) (ε : ℝ), (∀ g ∈ H, ‖(η n g : Qp p) - η m g‖ ≤ ε) → ‖a n - a m‖ ≤ ε}
  zero_mem' := ⟨fun _ => ⟨K.zero_mem, by simp⟩, fun n m ε h => by
    simpa using (norm_nonneg _).trans (h 1 H.one_mem)⟩
  one_mem' := ⟨fun _ => ⟨K.one_mem, by simp⟩, fun n m ε h => by
    simpa using (norm_nonneg _).trans (h 1 H.one_mem)⟩
  add_mem' := fun {a b} ha hb => ⟨fun n => ⟨K.add_mem (ha.1 n).1 (hb.1 n).1, norm_add_le (ha.1 n).2 (hb.1 n).2⟩,
    fun n m ε h => by
      simp only [Pi.add_apply]
      rw [add_sub_add_comm]
      exact norm_add_le (ha.2 n m ε h) (hb.2 n m ε h)⟩
  neg_mem' := fun {a} ha => ⟨fun n => ⟨K.neg_mem (ha.1 n).1, (norm_neg _).trans_le (ha.1 n).2⟩,
    fun n m ε h => by
      simp only [Pi.neg_apply]
      rw [neg_sub_neg, norm_sub_rev]
      exact ha.2 n m ε h⟩
  mul_mem' := fun {a b} ha hb => ⟨fun n => ⟨K.mul_mem (ha.1 n).1 (hb.1 n).1, by
      rw [Pi.mul_apply, norm_mul]; exact mul_le_one₀ (ha.1 n).2 (norm_nonneg _) (hb.1 n).2⟩,
    fun n m ε h => by
      have ε0 : 0 ≤ ε := (norm_nonneg _).trans (h 1 H.one_mem)
      rw [show (a * b) n - (a * b) m = (a n - a m) * b n + a m * (b n - b m) by simp only [Pi.mul_apply]; ring]
      refine norm_add_le ?_ ?_
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hb.1 n).2).trans (ha.2 n m ε h)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha.1 m).2).trans (hb.2 n m ε h)⟩

theorem ball_compact (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    IsCompact {x : Qp p | x ∈ K ∧ ‖x‖ ≤ 1} := by
  have := FiniteDimensional.proper ℚ_[p] K
  have e : {x : Qp p | x ∈ K ∧ ‖x‖ ≤ 1} = ((↑) : K → Qp p) '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨⟨x, hx⟩, mem_closedBall_zero_iff.2 hn, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, mem_closedBall_zero_iff.1 hy⟩
  rw [e]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

theorem modRing_compact (H : Subgroup (Γ p)) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (η : ℕ → Γ p → (Qp p)ˣ) : CompactSpace (modRing H K η) := by
  refine isCompact_iff_compactSpace.1 ?_
  have e : (modRing H K η : Set (ℕ → Qp p)) = (Set.pi Set.univ fun _ => {x : Qp p | x ∈ K ∧ ‖x‖ ≤ 1}) ∩
      {a | ∀ (n m : ℕ) (ε : ℝ), (∀ g ∈ H, ‖(η n g : Qp p) - η m g‖ ≤ ε) → ‖a n - a m‖ ≤ ε} :=
    Set.ext fun a => ⟨fun h => ⟨fun n _ => h.1 n, h.2⟩, fun h => ⟨fun n => h.1 n trivial, h.2⟩⟩
  rw [e]
  refine (isCompact_univ_pi fun _ => ball_compact K).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun ε => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply n).sub (continuous_apply m)).norm continuous_const

theorem exists_gens {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] {η : ℕ → Γ p → (Qp p)ˣ} {η' : Γ p → (Qp p)ˣ} (ch : ∀ n, ArtinSoluble.P.IsChar H (η n))
    (ch' : ArtinSoluble.P.IsChar H η') (val : ∀ n, ∀ g ∈ H, (η n g : Qp p) ∈ K)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H, ‖(η n g : Qp p) - η' g‖ < ε)
    {c : ℕ → Γ p → Qp p} (z : ∀ n, c n ∈ ArtinSoluble.P.Z1 H (ArtinSoluble.P.ofChar (η n))) :
    ∃ G : Finset (Γ p), (∀ g ∈ G, g ∈ H) ∧ ∀ g ∈ H, ∃ a : Γ p → ℕ → Qp p, (∀ i ∈ G, a i ∈ modRing H K η) ∧
      ∀ n, c n g = ∑ i ∈ G, a i n * c n i := by
  classical
  have := modRing_compact H K η
  have : ContinuousSMul (modRing H K η) (ℕ → Qp p) :=
    ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  have near : ∀ {μ : Γ p → (Qp p)ˣ}, ArtinSoluble.P.IsChar H μ → ∀ᶠ g in 𝓝 (1 : Γ p), ‖(μ g : Qp p) - 1‖ < 1 := by
    intro μ hμ
    have h1 := (hμ.2.continuousAt (o.mem_nhds H.one_mem)).tendsto
    rw [ArtinSoluble.P.DeRhamPeriods₂.char_one hμ, Units.val_one] at h1
    exact (tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually (eventually_lt_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim 1 one_pos)
  have nr : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ t, ‖(η t g : Qp p) - 1‖ < 1 := by
    filter_upwards [o.mem_nhds H.one_mem, near ch', (Finset.range N).eventually_all.2 fun t _ => near (ch t)]
      with g hg h1 h2 t
    rcases lt_or_ge t N with ht | ht
    · exact h2 t (Finset.mem_range.2 ht)
    · rw [← sub_add_sub_cancel (η t g : Qp p) (η' g : Qp p) 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hN t ht g hg) h1)
  have fg := ArtinSoluble.P.TatePairingIwasawaCycle.fg_span (A := modRing H K η) (μ := η) (c := fun g t => c t g) o ch
    (fun g hg => ⟨⟨fun t => (η t g : Qp p),
      fun n => ⟨val n g hg, char_norm_le o (ch n) hg⟩, fun n m ε h => h g hg⟩, fun t => rfl⟩) nr z
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 fg
  have hS' : ∀ s ∈ S, ∃ g, g ∈ H ∧ (fun t => c t g) = s := fun s hs => hS hs
  choose! pre hpre hpre' using hS'
  refine ⟨S.image pre, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
    exact hpre s hs
  · have hmem : (fun t => c t g) ∈ Submodule.span (modRing H K η) (S : Set (ℕ → Qp p)) :=
      hspan ▸ Submodule.subset_span ⟨g, hg, rfl⟩
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨fun i => (f (fun t => c t i) : ℕ → Qp p), fun i _ => (f _).2, fun n => ?_⟩
    have inj : Set.InjOn pre S := fun x hx y hy h => by rw [← hpre' x hx, ← hpre' y hy, h]
    rw [Finset.sum_image inj]
    have e := congrFun hf n
    rw [Finset.sum_apply] at e
    refine e.symm.trans (Finset.sum_congr rfl fun s hs => ?_)
    have es : (fun t => c t (pre s)) = s := hpre' s hs
    show (f s : ℕ → Qp p) n * s n = (f (fun t => c t (pre s)) : ℕ → Qp p) n * c n (pre s)
    rw [es, show c n (pre s) = s n from congrFun es n]

theorem exists_limit {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] {η : ℕ → Γ p → (Qp p)ˣ} {η' : Γ p → (Qp p)ˣ} (ch : ∀ n, ArtinSoluble.P.IsChar H (η n))
    (ch' : ArtinSoluble.P.IsChar H η') (val : ∀ n, ∀ g ∈ H, (η n g : Qp p) ∈ K)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H, ‖(η n g : Qp p) - η' g‖ < ε)
    {c : ℕ → Γ p → Qp p} (z : ∀ n, c n ∈ ArtinSoluble.P.Z1 H (ArtinSoluble.P.ofChar (η n)))
    (hc : ∀ n, ∀ g ∈ H, c n g ∈ K) (le : ∀ n, ∀ g ∈ H, ‖c n g‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ cinf : Γ p → Qp p, cinf ∈ ArtinSoluble.P.Z1 H (ArtinSoluble.P.ofChar η') ∧
      (∀ g ∈ H, cinf g ∈ K) ∧ (∀ g ∈ H, ‖cinf g‖ ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H, ‖c (φ n) g - cinf g‖ < ε := by
  classical
  obtain ⟨G, hG, hgen⟩ := exists_gens o K ch ch' val lim z
  have cB := ball_compact (p := p) K
  obtain ⟨L, -, φ, hφ, hL⟩ := (isCompact_univ_pi fun _ : G => cB).tendsto_subseq (x := fun n (i : G) => c n i)
    fun n i _ => ⟨hc n i (hG i i.2), le n i (hG i i.2)⟩
  have key : ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → ∀ g ∈ H, ‖c (φ n) g - c (φ m) g‖ ≤ δ := by
    intro δ hδ
    have h1 := (hφ.tendsto_atTop.eventually (lim δ hδ)).and (Metric.tendsto_nhds.1 hL δ hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨N, fun n hn m hm g hg => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn
    obtain ⟨hm1, hm2⟩ := hN m hm
    rw [dist_pi_lt_iff hδ] at hn2 hm2
    have hη : ∀ x ∈ H, ‖(η (φ n) x : Qp p) - η (φ m) x‖ ≤ δ := fun x hx => by
      rw [show (η (φ n) x : Qp p) - η (φ m) x = ((η (φ n) x : Qp p) - η' x) - ((η (φ m) x : Qp p) - η' x) by ring]
      exact norm_sub_le (hn1 x hx).le (hm1 x hx).le
    have hci : ∀ i : G, ‖c (φ n) i - c (φ m) i‖ ≤ δ := fun i => by
      rw [show c (φ n) i - c (φ m) i = (c (φ n) i - L i) - (c (φ m) i - L i) by ring]
      have a := (hn2 i).le
      have b := (hm2 i).le
      rw [dist_eq_norm] at a b
      exact norm_sub_le a b
    obtain ⟨a, ha, e⟩ := hgen g hg
    rw [e, e, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun i hi => ?_
    rw [show a i (φ n) * c (φ n) i - a i (φ m) * c (φ m) i =
      (a i (φ n) - a i (φ m)) * c (φ n) i + a i (φ m) * (c (φ n) i - c (φ m) i) by ring]
    refine norm_add_le ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (le _ i (hG i hi))).trans ((ha i hi).2 _ _ δ hη)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((ha i hi).1 _).2).trans (hci ⟨i, hi⟩)
  have conv : ∀ g, ∃ l : Qp p, g ∈ H → (l ∈ K ∧ ‖l‖ ≤ 1) ∧ Tendsto (fun n => c (φ n) g) atTop (𝓝 l) := by
    intro g
    by_cases hg : g ∈ H
    · have cs : CauchySeq fun n => c (φ n) g := by
        refine Metric.cauchySeq_iff.2 fun ε hε => ?_
        obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
        exact ⟨N, fun n hn m hm => by rw [dist_eq_norm]; exact (hN n hn m hm g hg).trans_lt (half_lt_self hε)⟩
      obtain ⟨l, hl, tl⟩ := cauchySeq_tendsto_of_isComplete cB.isComplete
        (fun n => ⟨hc (φ n) g hg, le (φ n) g hg⟩) cs
      exact ⟨l, fun _ => ⟨hl, tl⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose cinf hcinf using conv
  have unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ H, ‖c (φ n) g - cinf g‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
    refine eventually_atTop.2 ⟨N, fun n hn g hg => ?_⟩
    have := le_of_tendsto ((tendsto_const_nhds.sub (hcinf g hg).2).norm)
      (eventually_atTop.2 ⟨N, fun m hm => hN n hn m hm g hg⟩)
    exact this.trans_lt (half_lt_self hε)
  refine ⟨φ, hφ, cinf, ArtinSoluble.P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.2 ⟨fun a ha b hb => ?_, ?_⟩, fun g hg => (hcinf g hg).1.1,
    fun g hg => (hcinf g hg).1.2, unif⟩
  · have te : Tendsto (fun n => (η (φ n) a : Qp p)) atTop (𝓝 (η' a : Qp p)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hφ.tendsto_atTop.eventually (lim ε hε)] with n h
      rw [dist_eq_norm]; exact h a ha
    exact tendsto_nhds_unique (hcinf (a * b) (mul_mem ha hb)).2
      (((hcinf a ha).2.add (te.mul (hcinf b hb).2)).congr fun n =>
        ((ArtinSoluble.P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (z (φ n))).1 a ha b hb).symm)
  · have tu : TendstoUniformlyOn (fun n => c (φ n)) cinf atTop (H : Set (Γ p)) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [unif ε hε] with n h g hg
      rw [dist_eq_norm, norm_sub_rev]; exact h g hg
    exact tu.continuousOn (Filter.Eventually.frequently (Eventually.of_forall fun n => (ArtinSoluble.P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (z (φ n))).2))

theorem char_conj {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} (hμ : ArtinSoluble.P.IsChar H μ) (s : Γ p)
    (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) : ArtinSoluble.P.IsChar H fun g => μ (s⁻¹ * g * s) :=
  ⟨fun a ha b hb => by
      rw [← hμ.1 _ (hs a ha) _ (hs b hb)]
      group,
    hμ.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn hs⟩

theorem char_of_rep {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} (h : IsRepL H (dgL fun _ : Fin 1 => μ)) :
    ArtinSoluble.P.IsChar H μ :=
  ⟨fun a ha b hb => Units.ext (by
      have e : (dgL (fun _ : Fin 1 => μ) (a * b)).val = (dgL (fun _ : Fin 1 => μ) a).val * (dgL (fun _ : Fin 1 => μ) b).val := by
        rw [h.2.1 a ha b hb, Units.val_mul]
      simpa [dgL, Matrix.mul_apply] using congrFun (congrFun e 0) 0),
    by simpa [dgL] using continuousOn_pi.1 (continuousOn_pi.1 h.2.2 0) 0⟩

end ArtinAllFieldsProofs.CocycleUniformLimit
