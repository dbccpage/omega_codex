import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set Filter Topology

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem discretePathClass_refl₂ (x : X) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)
theorem inv_mem_discretePathClasses₂ {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) : g⁻¹ ∈ DiscretePathClasses y x := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨p.symm, ?_⟩
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl₂]
theorem mul_mem_discretePathClasses₂ {x y z : X} {g h : PathGroupoidUniversalGroup X} (hh : h ∈ DiscretePathClasses y z) (hg : g ∈ DiscretePathClasses x y) : h * g ∈ DiscretePathClasses x z := by
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := hh
  exact ⟨_, ucls_path_trans p q⟩
theorem discretePathMap_mem_discretePathClasses (f : C(X, Y)) {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) :
    umap f g ∈ DiscretePathClasses (f x) (f y) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p.map f.continuous, by rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]⟩
theorem hat_of_mem_paths {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) : Hat.of g ∈ P x y := by
  obtain ⟨p, rfl⟩ := h
  exact cls_mem p
theorem gmap_hat_of_eq_umap (f : C(X, Y)) (g : PathGroupoidUniversalGroup X) : profinitePathMap f (Hat.of g) = Hat.of (umap f g) :=
  Hat.lift_of _ _
end

theorem lx_ofReal_lt_iff (x y : ℝ) : lx (x : ℂ) < lx (y : ℂ) ↔ x < y := by
  simp [lx, Prod.Lex.toLex_lt_toLex]

theorem isRank_of_strictMono {I : Type} {m : ℕ} (e : Fin m ≃ I) (o : I ↪ ℝ) (h : StrictMono (o ∘ e)) :
    IsRk (rc o) e.symm := fun i j => by
  rw [← h.lt_iff_lt]
  simpa [rc] using (lx_ofReal_lt_iff (o i) (o j)).symm

theorem exists_turn_br_eq_om (braidSixthLemma : BrT) (hT : ClusterTurnsExistAndConjugate) (hRk : BraidGroupFact1) {I : Type} {n : ℕ} (e0 : I ≃ Fin (n + 1))
    (e : Fin (n + 1) ≃ I) (o : I ↪ ℝ) (h : StrictMono (o ∘ e)) (b c : ℕ) (hc : c ≤ n + 1) :
    ∃ γ : Path (rc o) (rc o), Turn (e '' {k | b ≤ k.1 ∧ k.1 < c}) γ ∧
      br e0 (discretePathClass γ) = om n b (c - b - 1) := by
  have : Finite I := Finite.of_equiv _ e
  have hm : ∀ i, i ∈ e '' {k | b ≤ k.1 ∧ k.1 < c} ↔ b ≤ (e.symm i).1 ∧ (e.symm i).1 < c := by
    intro i; rw [Equiv.image_eq_preimage_symm]; rfl
  by_cases hb : b < c
  · let l := o (e ⟨b, by omega⟩)
    let r := o (e ⟨c - 1, by omega⟩)
    have hn : ∀ i, ‖(rc o).1 i - (((l + r) / 2 : ℝ) : ℂ)‖ = |o i - (l + r) / 2| := fun i => by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; rfl
    have h1 : ∀ i, i ∈ e '' {k | b ≤ k.1 ∧ k.1 < c} ↔ |o i - (l + r) / 2| ≤ (r - l) / 2 := by
      intro i
      have a1 := h.le_iff_le (a := ⟨b, by omega⟩) (b := e.symm i)
      have a2 := h.le_iff_le (b := ⟨c - 1, by omega⟩) (a := e.symm i)
      simp only [Function.comp, Equiv.apply_symm_apply, Fin.le_def] at a1 a2
      rw [hm, abs_le]
      constructor
      · rintro ⟨p, q⟩
        have := a1.2 p
        have := a2.2 (by omega)
        constructor <;> linarith
      · rintro ⟨p, q⟩
        have := a1.1 (by linarith)
        have := a2.1 (by linarith)
        omega
    have h2 : ∀ᶠ ρ in 𝓝[>] ((r - l) / 2), (r - l) / 2 < ρ ∧
        ∀ i, i ∉ e '' {k | b ≤ k.1 ∧ k.1 < c} → ρ < |o i - (l + r) / 2| := by
      refine Eventually.and self_mem_nhdsWithin (eventually_all.2 fun i => ?_)
      by_cases hi : i ∈ e '' {k | b ≤ k.1 ∧ k.1 < c}
      · exact Eventually.of_forall fun _ a => (a hi).elim
      · exact Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 (mt (h1 i).2 hi)))
          : ∀ᶠ ρ in 𝓝[>] ((r - l) / 2), ρ ∈ Iio _) fun _ a _ => a
    obtain ⟨ρ, p, q⟩ := h2.exists
    have p' : ∀ i ∈ e '' {k | b ≤ k.1 ∧ k.1 < c},
      ‖(rc o).1 i - (((l + r) / 2 : ℝ) : ℂ)‖ < ρ := fun i hi => hn i ▸ ((h1 i).1 hi).trans_lt p
    have q' : ∀ i ∉ e '' {k | b ≤ k.1 ∧ k.1 < c},
      ρ < ‖(rc o).1 i - (((l + r) / 2 : ℝ) : ℂ)‖ := fun i hi => hn i ▸ q i hi
    obtain ⟨γ, hγ⟩ := (hT I _).1 (rc o) _ ρ p' q'
    have ht : Turn (e '' {k | b ≤ k.1 ∧ k.1 < c}) γ := ⟨_, ρ, p', q', hγ⟩
    refine ⟨γ, ht, braidSixthLemma I n b _ e0 _ γ (by omega) (fun i => Complex.ofReal_im _) ?_⟩
    rw [← (hRk I _ e0 _).2 _ (isRank_of_strictMono e o h)]
    convert ht using 1
    ext i
    rw [hm, mem_ofPred_eq]; omega
  · refine ⟨Path.refl _, ⟨0, -1, fun i hi => ?_, fun i _ => neg_one_lt_zero.trans_le (norm_nonneg _),
      fun s => ⟨fun i hi => ?_, fun _ _ => rfl⟩⟩, ?_⟩
    · rw [hm] at hi; omega
    · rw [hm] at hi; omega
    · rw [discretePathClass_refl₂, map_one, show c - b - 1 = 0 by omega]; rfl

theorem interval_eq_image_range {I : Type} {n : ℕ} (e : Fin (n + 1) ≃ I) (o : I ↪ ℝ) (h : StrictMono (o ∘ e))
    (A : Set I) (hA : Itv o A) : ∃ b c, c ≤ n + 1 ∧ A = e '' {k | b ≤ k.1 ∧ k.1 < c} := by
  rcases (e ⁻¹' A).eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, 0, by omega, ?_⟩
    rw [← e.image_preimage A, h0]; simp
  · obtain ⟨l, hl, hl'⟩ := Set.exists_min_image _ id (Set.toFinite _) h0
    obtain ⟨r, hr, hr'⟩ := Set.exists_max_image _ id (Set.toFinite _) h0
    refine ⟨l, r + 1, r.2, ?_⟩
    rw [← e.image_preimage A]
    congr 1
    ext k
    exact ⟨fun hk => ⟨hl' k hk, Nat.lt_succ_of_le (hr' k hk)⟩, fun hk =>
      hA _ hl _ hr _ (h.monotone (show l ≤ k from hk.1))
        (h.monotone (show k ≤ r from Nat.le_of_lt_succ hk.2))⟩

section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] [Group R] [TopologicalSpace R] [IsProfiniteGroup R]
  {ι : Type}

theorem fr_hat_of_freeGroup_of (x : ι → Q) (i : ι) : fr x (Hat.of (FreeGroup.of i)) = x i := by
  rw [fr, Hat.lift_of, FreeGroup.lift_apply_of]

theorem hat_freeGroup_hom_ext (f g : Hat (FreeGroup ι) →* R) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (Hat.of (FreeGroup.of i)) = g (Hat.of (FreeGroup.of i))) (w) : f w = g w := by
  have : f.comp Hat.of = g.comp Hat.of := FreeGroup.ext_hom _ _ h
  exact congrFun (Hat.ext hf hg fun x => DFunLike.congr_fun this x) w

theorem fr_mem_of_isClosed (x : ι → Q) (H : Subgroup Q) (hH : IsClosed (H : Set Q)) (h : ∀ i, x i ∈ H) (w) :
    fr x w ∈ H := by
  refine Hat.dense.induction_on w (hH.preimage (fr x).continuous) fun v => ?_
  rw [fr, Hat.lift_of]
  exact FreeGroup.range_lift_le (s := H) (range_subset_iff.2 h) ⟨v, rfl⟩

theorem free_and_cl_range_eq_image {J : Type} (ε : ι ≃ J) (c : ι → Q) (H : Subgroup Q) (hH : IsClosed (H : Set Q))
    (hc : ∀ i, c i ∈ H) (φ : Q →ₜ* Hat (FreeGroup J)) (hφ : InjOn φ H)
    (hφc : ∀ i, φ (c i) = Hat.of (FreeGroup.of (ε i))) (ψ : Q →* R) (hψ : Continuous ψ)
    (hi : InjOn ψ H) (x : ι → R) (hx : ∀ i, x i = ψ (c i)) :
    Free x ∧ (cl (range x) : Set R) = ψ '' H := by
  let κ : Hat (FreeGroup J) →ₜ* Hat (FreeGroup ι) := fr fun j => Hat.of (FreeGroup.of (ε.symm j))
  have m := fr_mem_of_isClosed c H hH hc
  have e1 : ∀ w, fr x w = ψ (fr c w) :=
    hat_freeGroup_hom_ext (fr x).toMonoidHom (ψ.comp (fr c).toMonoidHom) (fr x).continuous
      (hψ.comp (fr c).continuous) fun i => by
        change fr x _ = ψ (fr c _)
        rw [fr_hat_of_freeGroup_of, fr_hat_of_freeGroup_of, hx]
  have e2 : ∀ w, κ (φ (fr c w)) = w :=
    hat_freeGroup_hom_ext (κ.comp (φ.comp (fr c))).toMonoidHom (MonoidHom.id _)
      (κ.comp (φ.comp (fr c))).continuous continuous_id fun i => by
        change κ (φ (fr c _)) = _
        rw [fr_hat_of_freeGroup_of, hφc, fr_hat_of_freeGroup_of, ε.symm_apply_apply]; rfl
  have e3 : ∀ w, φ (fr c (κ w)) = w :=
    hat_freeGroup_hom_ext (φ.comp ((fr c).comp κ)).toMonoidHom (MonoidHom.id _)
      (φ.comp ((fr c).comp κ)).continuous continuous_id fun i => by
        change φ (fr c (κ _)) = _
        rw [fr_hat_of_freeGroup_of, fr_hat_of_freeGroup_of, hφc, ε.apply_symm_apply]; rfl
  refine ⟨fun v w h => ?_, Subset.antisymm ?_ ?_⟩
  · rw [e1, e1] at h
    rw [← e2 v, hi (m v) (m w) h, e2]
  · refine Subgroup.topologicalClosure_minimal _ (t := H.map ψ) ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hc i, (hx i).symm⟩
    · exact (hH.isCompact.image hψ).isClosed
  · rintro _ ⟨g, hg, rfl⟩
    rw [← hφ (m _) hg (e3 _), ← e1]
    exact fr_mem_of_isClosed x _ (Subgroup.isClosed_topologicalClosure _)
      (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (mem_range_self i))) _
end

end PadicSections.GrothendieckTeichmullerTheory.T
