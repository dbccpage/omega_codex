import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PolesStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.TranslationAnnihilators

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open MeasureTheory Filter Topology

theorem thetaForm : ThetaForm := by
  intro r L B _ μ _ _ dg ρ W s φ χ ℓ H hφ hW h z
  have e : ∀ y, (∑ k ∈ s, φ k y) • ρ y (H (z + fun i => dg y i * ℓ i)) =
      ∑ k ∈ s, φ k y • ρ y (H (z + fun i => k i * ℓ i)) := fun y => by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : φ k y = 0
    · simp [h0]
    · rw [hφ k y h0]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (h k _ (hW _)).1, ← translationActionAlgHom_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h k _ (hW _)).2]
  simp [translationActionAlgHom, tr, stp]

lemma remove {P : Type} (o : P → ℕ → WithTop ℤ) (c : ℕ → P) (h1 : ∀ x j, o x j < 0 → x = c j)
    (h2 : ∀ j, o (c j) j < 0) (h3 : ∀ i j, i < j → o (c i) j = 0) (h4 : ∀ i j, o (c i) j ≠ ⊤)
    (k : ℕ) : ∀ M : Multiset P, (∀ j < k, (M.map (o · j)).sum = ∑ i ∈ Finset.range k, o (c i) j) →
      ∃ S, M = S + (Multiset.range k).map c := by
  induction k with
  | zero => exact fun M _ => ⟨M, by simp⟩
  | succ k ih =>
    intro M h
    have hk := h k (by omega)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => h3 i k (by simpa using hi),
      zero_add] at hk
    have : c k ∈ M := by
      by_contra hc
      have : 0 ≤ (M.map (o · k)).sum := Multiset.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        exact not_lt.mp fun h => hc (h1 y k h ▸ hy)
      exact absurd (h2 k) (not_lt.mpr (hk ▸ this))
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem this
    obtain ⟨S, hS⟩ := ih M' fun j hj => by
      have := h j (by omega)
      rw [Multiset.map_cons, Multiset.sum_cons, Finset.sum_range_succ, add_comm] at this
      exact WithTop.add_right_cancel (h4 k j) this
    exact ⟨S, by rw [hS, Multiset.range_succ, Multiset.map_cons, Multiset.add_cons]⟩

theorem lemma55poles : PartialLFunctionPoleRemoval := by
  intro P I _ π L ch Z f b₀ n k hb hL hp hch hZ1 hZ hf A ⟨c, hc⟩
  have mZ : MeromorphicOn Z Set.univ := by simpa [hch] using hL (ch 0)
  have oZ : ∀ (a : ℝ) (s : ℂ), meromorphicOrderAt (L (ch a)) s = meromorphicOrderAt Z (s - a) :=
    fun a s => by
      rw [hch, sub_eq_add_neg, ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]; rfl
  have o0 : ∀ (g : ℂ → ℂ) (s : ℂ), AnalyticAt ℂ g s ∧ g s ≠ 0 → meromorphicOrderAt g s = 0 :=
    fun g s h => by rw [h.1.meromorphicOrderAt_eq, h.1.analyticOrderAt_eq_zero.mpr h.2]; rfl
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have mR : ∀ s : ℂ, 1 + b₀ < s.re →
      MeromorphicAt (fun s => f s * ∏ j ∈ Finset.range k, L (ch (A j)) s) s := fun s hs =>
    (hf s hs).1.meromorphicAt.mul (MeromorphicAt.fun_prod fun j _ => hL _ s trivial)
  have mL : ∀ s : ℂ, MeromorphicAt (fun s => ∏ i, L (π i) s) s := fun s =>
    MeromorphicAt.fun_prod fun j _ => hL _ s trivial
  have eq : ∀ s : ℂ, 1 + b₀ < s.re → (fun s => ∏ i, L (π i) s) =ᶠ[𝓝[≠] s]
      fun s => f s * ∏ j ∈ Finset.range k, L (ch (A j)) s := by
    intro s hs
    have m : MeromorphicOn (fun s => ∏ i, L (π i) s - f s * ∏ j ∈ Finset.range k, L (ch (A j)) s)
        {s : ℂ | 1 + b₀ < s.re} := fun s hs => (mL s).sub (mR s hs)
    by_contra h
    refine m.meromorphicOrderAt_ne_top_of_isPreconnected (y := (max c (1 + b₀) + 1 : ℝ))
      (convex_halfSpace_re_gt _).isPreconnected hs
      (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_right c (1 + b₀)])
      (fun h' => h ((meromorphicOrderAt_eq_top_iff.mp h').mono fun z hz => sub_eq_zero.mp hz)) ?_
    refine meromorphicOrderAt_eq_top_iff.mpr (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show c < ((max c (1 + b₀) + 1 : ℝ) : ℂ).re by
        rw [Complex.ofReal_re]; linarith [le_max_left c (1 + b₀)])] with z hz
    rw [hc z hz]; simp [hch]
  obtain ⟨S, hS⟩ := remove (fun x j => meromorphicOrderAt (L x) (1 + A j)) (fun j => ch (A j))
    (fun x j => hp x _) (fun j => by simpa [oZ] using hZ1) (fun i j hij => by
      have : (i : ℝ) < j := by exact_mod_cast hij
      rw [oZ]; refine o0 _ _ (hZ _ ?_)
      simp only [A, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; nlinarith)
    (fun i j => by
      rw [oZ]
      exact mZ.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (x := 1) trivial
        trivial hZ1.ne_top) k (Finset.univ.val.map π) fun j _ => by
      have hs : 1 + b₀ < (1 + A j : ℂ).re := by
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        simp only [A, Complex.add_re, Complex.one_re, Complex.ofReal_re]; nlinarith
      have := meromorphicOrderAt_congr (eq _ hs)
      rw [meromorphicOrderAt_fun_prod fun i _ => hL _ _ trivial, fun_meromorphicOrderAt_mul
        (hf _ hs).1.meromorphicAt (MeromorphicAt.fun_prod fun j _ => hL _ _ trivial),
        o0 _ _ (hf _ hs), zero_add, meromorphicOrderAt_fun_prod fun i _ => hL _ _ trivial] at this
      rw [← this, Multiset.map_map]; rfl
  refine ⟨S, hS, fun C _ inv x hx => ?_⟩
  have := congrArg (fun M => (M.map inv).sum) hS
  simp only [Multiset.map_map, Multiset.map_add, Multiset.sum_add] at this
  exact add_right_cancel (hx.trans this)

theorem lemma55link : NormPowersUnlinkedToSegments := by
  intro b n hb j
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  refine ⟨fun c x l hc hl hx => ?_, fun i hi => ?_⟩
  · have : (l : ℝ) ≤ n := by exact_mod_cast hl
    rw [abs_lt] at hc; rw [abs_le] at hx
    exact lt_abs.mpr (.inl (by nlinarith))
  · rcases lt_or_gt_of_ne hi with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact lt_abs.mpr (.inr (by nlinarith))
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact lt_abs.mpr (.inl (by nlinarith))

end CellEstimates.MirabolicSeriesAndConstantTerms
