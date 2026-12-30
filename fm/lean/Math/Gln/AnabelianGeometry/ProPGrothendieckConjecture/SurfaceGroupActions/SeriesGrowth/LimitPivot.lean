import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open Filter Module
theorem exists_unitriangular_pivot_vectors {C J : Type} [NormedField C] [Fintype J] (a : ℕ) : ∀ W : Submodule C (J → C), a ≤ finrank C W →
    ∃ (σ : Fin a → J) (w : Fin a → J → C), (∀ s, w s ∈ W) ∧ (∀ s j, ‖w s j‖ ≤ 1) ∧ (∀ s, w s (σ s) = 1) ∧ ∀ s t, t < s → w s (σ t) = 0 := by
  induction a with
  | zero => exact fun W _ => ⟨Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  | succ a ih =>
    intro W hW
    have hne : W ≠ ⊥ := by
      rintro rfl
      simp at hW
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv0
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨j0, Finset.mem_univ _⟩
    have hpos : 0 < ‖v j‖ := (norm_pos_iff.2 hj0).trans_le (hj j0 (Finset.mem_univ _))
    let f : W →ₗ[C] C := (LinearMap.proj j).comp W.subtype
    have h1 := f.finrank_range_add_finrank_ker
    have h2 : finrank C (LinearMap.range f) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range f)
    have h3 := Submodule.finrank_map_subtype_eq W (LinearMap.ker f)
    obtain ⟨σ, w, hw, hn, hd, hz⟩ := ih ((LinearMap.ker f).map W.subtype) (by omega)
    refine ⟨Fin.cons j σ, Fin.cons ((v j)⁻¹ • v) w, fun s => ?_, fun s => ?_, fun s => ?_, fun s t => ?_⟩
    · refine Fin.cases (W.smul_mem _ hv) (fun s => ?_) s
      obtain ⟨x, -, hx⟩ := hw s
      simpa [← hx] using x.2
    · refine Fin.cases (fun i => ?_) (fun s => hn s) s
      simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hj i (Finset.mem_univ _)
    · refine Fin.cases ?_ (fun s => hd s) s
      simpa using inv_mul_cancel₀ (norm_pos_iff.1 hpos)
    · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun s => ?_) s
      refine Fin.cases (fun _ => ?_) (fun t h => hz s t (Fin.succ_lt_succ_iff.1 h)) t
      obtain ⟨x, hx0, hx⟩ := hw s
      simp only [Fin.cons_succ, Fin.cons_zero, ← hx]
      exact hx0
theorem linearIndependent_of_unitriangular₂ {D J : Type} [Field D] {a : ℕ} (σ : Fin a → J) (w : Fin a → J → D) (hd : ∀ s, w s (σ s) = 1)
    (hz : ∀ s t, t < s → w s (σ t) = 0) : LinearIndependent D w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have h := congrFun hg (σ t)
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h
    · simpa [hd] using h
    · intro s _ hs
      rcases lt_or_gt_of_ne hs with h | h
      · simp [ih s h]
      · simp [hz s t h]
    · simp
theorem le_finrank_limit_of_eventually_le {I C D J : Type} [NormedField C] [NormedField D] [Fintype J] {𝒰 : Ultrafilter I} {l : (I → C) → D} (H : IsStandardPartMap 𝒰 l)
    (Φ : I → Submodule C (J → C)) (a : ℕ) (ha : ∀ᶠ i in 𝒰, a ≤ finrank C (Φ i)) : a ≤ finrank D (ls 𝒰 l Φ) := by
  classical
  obtain ⟨σ, hσ⟩ := Ultrafilter.eventually_exists_iff.1 (ha.mono fun i hi => exists_unitriangular_pivot_vectors a (Φ i) hi)
  have hc : ∀ i, ∃ w : Fin a → J → C, (∀ s, w s ∈ Φ i) ∧ (∀ s j, ‖w s j‖ ≤ 1) ∧
      ((∃ w : Fin a → J → C, (∀ s, w s ∈ Φ i) ∧ (∀ s j, ‖w s j‖ ≤ 1) ∧ (∀ s, w s (σ s) = 1) ∧ ∀ s t, t < s → w s (σ t) = 0) →
        (∀ s, w s (σ s) = 1) ∧ ∀ s t, t < s → w s (σ t) = 0) := by
    intro i
    by_cases h : ∃ w : Fin a → J → C, (∀ s, w s ∈ Φ i) ∧ (∀ s j, ‖w s j‖ ≤ 1) ∧ (∀ s, w s (σ s) = 1) ∧ ∀ s t, t < s → w s (σ t) = 0
    · obtain ⟨w, h1, h2, h3⟩ := h
      exact ⟨w, h1, h2, fun _ => h3⟩
    · exact ⟨0, fun s => zero_mem _, fun s j => by simp, fun h' => absurd h' h⟩
  choose w h1 h2 h3 using hc
  have h4 := hσ.mono h3
  have hf : ∀ s j, Fn 𝒰 fun i => w i s j := fun s j => ⟨1, Eventually.of_forall fun i => h2 i s j⟩
  have hi : LinearIndependent D fun s j => l fun i => w i s j := by
    refine linearIndependent_of_unitriangular₂ σ _ (fun s => ?_) fun s t h => ?_
    · exact (H.congr (b := 1) (hf _ _) (h4.mono fun i hi => hi.1 s)).trans H.one
    · exact (H.congr (b := 0) (hf _ _) (h4.mono fun i hi => hi.2 s t h)).trans H.zero
  have hm : ∀ s, (fun j => l fun i => w i s j) ∈ ls 𝒰 l Φ := fun s =>
    Submodule.subset_span ⟨fun i => w i s, fun i => h1 i s, fun j => ⟨hf s j, rfl⟩⟩
  have hi' : LinearIndependent D fun s => (⟨_, hm s⟩ : ls 𝒰 l Φ) := LinearIndependent.of_comp (ls 𝒰 l Φ).subtype hi
  simpa using hi'.fintype_card_le_finrank
theorem map_sy_eq_sy_map {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) :
    φ (sy u v) = sy (fun j => φ (u j)) fun j => φ (v j) := by
  simp [sy, map_sum]
theorem limitOfSubspaces_holds : LimitOfSubspaces := by
  intro p h I C D _ _ _ _ _ 𝒰 l Φ H hA hD m ζ hζ h1
  refine ⟨fun v hv => ?_, ?_⟩
  · induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, hw⟩ := hw
      let u : Ix h → fnR C 𝒰 := fun j => ⟨fun _ => algebraMap Ab C (ζ j), fn_const 𝒰 _⟩ - 1
      let v' : Ix h → fnR C 𝒰 := fun j => ⟨fun i => v i j, (hw j).1⟩
      have h0 : sy u v' = 0 := by
        ext i
        have := map_sy_eq_sy_map (fnEv 𝒰 i) u v'
        exact this.trans ((hD i m ζ hζ h1).1 _ (hv i))
      have := map_sy_eq_sy_map H.hom u v'
      rw [h0, map_zero] at this
      rw [this]
      congr 1
      · ext j
        simp only [u, map_sub, map_one, IsStandardPartMap.hom_apply, hA]
      · ext j
        exact (hw j).2.symm
    | zero => simp [sy]
    | add x y _ _ hx hy =>
      rw [← add_zero (0 : D)]
      nth_rewrite 1 [← hx]
      rw [← hy]
      simp only [sy, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    | smul a x _ hx =>
      rw [← mul_zero a, ← hx]
      simp only [sy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  · have he : ∀ᶠ i in 𝒰, ∃ a : Fin (2 * h + 1), (a : ℕ) ≤ finrank C (Φ i ζ) ∧ 2 * h - a ≤ finrank C (Φ i ζ⁻¹) := by
      refine Eventually.of_forall fun i => ?_
      have := (hD i m ζ hζ h1).2
      exact ⟨⟨min (2 * h) (finrank C (Φ i ζ)), by omega⟩, by simp, by simp only; omega⟩
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 he
    have h2 := le_finrank_limit_of_eventually_le H (Φ · ζ) _ (ha.mono fun i hi => hi.1)
    have h3 := le_finrank_limit_of_eventually_le H (Φ · ζ⁻¹) _ (ha.mono fun i hi => hi.2)
    simp only
    omega
end ProPGrothendieck.SeriesGrowthTranscendence
