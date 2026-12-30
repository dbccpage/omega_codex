import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace OrderedIntervalTurns

variable {I : Type}

theorem exists_r [Finite I] (h : ℝ) (f : I → ℝ) (Q : I → Prop) (hf : ∀ k, Q k → h < f k) :
    ∃ r, h < r ∧ ∀ k, Q k → r < f k := by
  have H : ∀ᶠ r in nhdsWithin h (Set.Ioi h), ∀ k, Q k → r < f k := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : Q k
    · exact ((eventually_lt_nhds (hf k hk)).filter_mono nhdsWithin_le_nhds).mono fun r hr _ => hr
    · exact Filter.Eventually.of_forall fun r h' => absurd h' hk
  obtain ⟨r, h1, h2⟩ := (H.and (eventually_mem_nhdsWithin (s := Set.Ioi h) (a := h))).exists
  exact ⟨r, h2, h1⟩

theorem nrm (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem turn_cls (tp : ModuliFrameLemmas.TurnTransport) [Finite I] {A : Set I} {b : PlaneConfiguration I} {γ γ' : Path b b}
    (h : Turn A γ) (h' : Turn A γ') : cls γ' = cls γ := by
  have hh := h
  obtain ⟨z, r, h1, h2, -⟩ := hh
  have e := tp I A b b (Path.refl b) (ContinuousMap.const _ z) γ γ' (fun s i hi k hk => by
    simp only [Path.refl_apply, ContinuousMap.const_apply]; exact (h1 i hi).trans (h2 k hk)) h h'
  rw [e, cls_refl]; simp

theorem dist_midpoint_separation (f : I → ℝ) (A : Set I) (i0 i1 : I) (hin : ∀ i ∈ A, f i0 ≤ f i ∧ f i ≤ f i1)
    (hout : ∀ k, k ∉ A → f k < f i0 ∨ f i1 < f k) :
    (∀ i ∈ A, |f i - (f i0 + f i1) / 2| ≤ (f i1 - f i0) / 2) ∧
    ∀ k, k ∉ A → (f i1 - f i0) / 2 < |f k - (f i0 + f i1) / 2| := by
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · obtain ⟨a, b⟩ := hin i hi
    rw [abs_le]; constructor <;> linarith
  · rcases hout k hk with h | h
    · rw [lt_abs]; right; linarith
    · rw [lt_abs]; left; linarith

theorem exists_turn_of_interval [Finite I] (tc : T.ClusterTurnsExistAndConjugate) (o : I ↪ ℝ) (A : Set I) (hA : Itv o A) :
    ∃ γ : Path (rc o) (rc o), Turn A γ := by
  suffices H : ∃ (z : ℂ) (r : ℝ), (∀ i ∈ A, ‖(rc o).1 i - z‖ < r) ∧
      (∀ i ∉ A, r < ‖(rc o).1 i - z‖) by
    obtain ⟨z, r, h1, h2⟩ := H
    obtain ⟨γ, hγ⟩ := (tc I A).1 (rc o) z r h1 h2
    exact ⟨γ, z, r, h1, h2, hγ⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, -1, by simp, fun i _ => ?_⟩
    have := norm_nonneg ((rc o).1 i - 0); linarith
  obtain ⟨i0, hi0, h0⟩ := Set.exists_min_image A o A.toFinite hne
  obtain ⟨i1, hi1, h1⟩ := Set.exists_max_image A o A.toFinite hne
  have hs := dist_midpoint_separation o A i0 i1 (fun i hi => ⟨h0 i hi, h1 i hi⟩) (fun k hk => by
    by_contra hc
    push Not at hc
    exact hk (hA i0 hi0 i1 hi1 k hc.1 hc.2))
  obtain ⟨r, hr, hr'⟩ := exists_r _ (fun k => |o k - (o i0 + o i1) / 2|) (· ∉ A) hs.2
  refine ⟨(((o i0 + o i1) / 2 : ℝ) : ℂ), r, fun i hi => ?_, fun k hk => ?_⟩
  · show ‖((o i : ℝ) : ℂ) - _‖ < r
    rw [nrm]; exact (hs.1 i hi).trans_lt hr
  · show r < ‖((o k : ℝ) : ℂ) - _‖
    rw [nrm]; exact hr' k hk

theorem interval_of_turn (o : I ↪ ℝ) (A : Set I) (γ : Path (rc o) (rc o)) (h : Turn A γ) : Itv o A := by
  obtain ⟨z, r, h1, h2, -⟩ := h
  intro i hi k hk j hij hjk
  by_contra hj
  have hc := (convex_ball z r).linear_preimage Complex.ofRealCLM.toLinearMap
  have mem : ∀ x : ℝ, x ∈ Complex.ofRealCLM.toLinearMap ⁻¹' Metric.ball z r ↔ ‖(x : ℂ) - z‖ < r :=
    fun x => by simp [Metric.mem_ball, dist_eq_norm]
  have := (convex_iff_ordConnected.1 hc).out ((mem _).2 (h1 i hi)) ((mem _).2 (h1 k hk))
    ⟨hij, hjk⟩
  exact absurd ((mem _).1 this) (not_lt.2 (h2 j hj).le)

open Classical in
def gd (o : I ↪ ℝ) (p : G (M I)) (A : Set I) : G (M I) :=
  if h : ∃ γ : Path (rc o) (rc o), Turn A γ then p * profinitePathMap mk (cls h.choose) * p⁻¹ else 1

theorem frameTwist_eq_conj_turn (tp : ModuliFrameLemmas.TurnTransport) [Finite I] (o : I ↪ ℝ) (p : G (M I)) {A : Set I}
    {γ : Path (rc o) (rc o)} (hγ : Turn A γ) : gd o p A = p * profinitePathMap mk (cls γ) * p⁻¹ := by
  have h : ∃ γ : Path (rc o) (rc o), Turn A γ := ⟨γ, hγ⟩
  rw [gd, dif_pos h, turn_cls tp hγ h.choose_spec]

theorem frame_frameTwist (tp : ModuliFrameLemmas.TurnTransport) [Finite I] (o : I ↪ ℝ) {a : M I} {p : G (M I)}
    (hp : p ∈ P (mk (rc o)) a) : Frm o a (gd o p) :=
  ⟨p, hp, fun _ _ hγ => frameTwist_eq_conj_turn tp o p hγ⟩

theorem turn_sub (tc : T.ClusterTurnsExistAndConjugate) (tp : ModuliFrameLemmas.TurnTransport) [Finite I] {A : Set I} (hA : A.Subsingleton)
    {b : PlaneConfiguration I} {γ : Path b b} (h : Turn A γ) : cls γ = 1 := by
  rcases hA.eq_empty_or_singleton with rfl | ⟨i0, rfl⟩
  · obtain ⟨z, r, -, -, h3⟩ := h
    rw [cls_congr γ (Path.refl b) fun s => Subtype.ext (funext fun i => (h3 s).2 i (by simp)),
      cls_refl]
  · obtain ⟨r, hr, hr'⟩ := exists_r 0 (fun k => ‖b.1 k - b.1 i0‖) (· ∉ ({i0} : Set I))
      (fun k hk => norm_pos_iff.2 (sub_ne_zero.2 fun e => hk (b.2 e)))
    obtain ⟨γ0, h0⟩ := (tc I {i0}).1 b (b.1 i0) r
      (fun i hi => by rw [Set.mem_singleton_iff.1 hi, sub_self, norm_zero]; exact hr) hr'
    have hγ0 : Turn {i0} γ0 := ⟨b.1 i0, r,
      (fun i hi => by rw [Set.mem_singleton_iff.1 hi, sub_self, norm_zero]; exact hr), hr', h0⟩
    rw [turn_cls tp hγ0 h]
    rw [cls_congr γ0 (Path.refl b) fun s => Subtype.ext (funext fun i => ?_), cls_refl]
    by_cases hi : i ∈ ({i0} : Set I)
    · rw [(h0 s).1 i hi, Set.mem_singleton_iff.1 hi]; simp
    · exact (h0 s).2 i hi

theorem turn_univ {b : PlaneConfiguration I} {γ : Path b b} (h : Turn Set.univ γ) :
    profinitePathMap mk (cls γ) = 1 := by
  obtain ⟨z, r, -, -, h3⟩ := h
  rw [gmap_cls_eq_cls_map, cls_congr _ (Path.refl (mk b)) fun s => ?_, cls_refl]
  show mk (γ s) = mk b
  refine (Quotient.sound ?_).symm
  refine ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)),
    z - Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * z, Complex.exp_ne_zero _, fun i => ?_⟩
  rw [(h3 s).1 i (Set.mem_univ i)]; ring

end OrderedIntervalTurns
end PadicSections.GrothendieckTeichmullerTheory
