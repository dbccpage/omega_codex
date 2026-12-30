import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleModuleClasses.Main

namespace AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
noncomputable section
variable {k : Type} [Field k] {E : k → k} {V : Type} [AddCommGroup V] [Module k V] {Θ : V → V}

theorem isSubquotientOf_mono {y : SimpleObjectsUpToShift E} {U' U U1' U1 : Submodule k V} (h1 : U1' ≤ U') (h2 : U ≤ U1) (h : IsSubquotientOf E Θ y U' U) :
    IsSubquotientOf E Θ y U1' U1 := by
  obtain ⟨S, A, π, hy, hAU, hAs, hAt, hπ, hπ0⟩ := h
  exact ⟨S, A, π, hy, hAU.trans h2, hAs, hAt, hπ, fun a ha ha' => hπ0 a ha (h1 ha')⟩

theorem isSubquotientOf_or_of_stable {y : SimpleObjectsUpToShift E} {U'' U' U : Submodule k V} (hs : IsStableSubmodule₈ Θ U') (h : IsSubquotientOf E Θ y U'' U) :
    IsSubquotientOf E Θ y U'' U' ∨ IsSubquotientOf E Θ y U' U := by
  obtain ⟨S, A, π, hy, hAU, hAs, hAt, hπ, hπ0⟩ := h
  rcases S.simple ((A ⊓ U').map π) (by
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    exact ⟨Θ a, ⟨hAs a ha, hs a ha'⟩, hπ a ha⟩) with h0 | h0
  · right
    refine ⟨S, A, π, hy, hAU, hAs, hAt, hπ, fun a ha ha' => ?_⟩
    have : π a ∈ (A ⊓ U').map π := ⟨a, ⟨ha, ha'⟩, rfl⟩
    rwa [h0] at this
  · left
    exact ⟨S, A ⊓ U', π, hy, inf_le_right, fun a ha => ⟨hAs a ha.1, hs a ha.2⟩, h0, fun a ha => hπ a ha.1,
      fun a ha ha' => hπ0 a ha.1 ha'⟩

theorem not_isSubquotientOf_of_le {y : SimpleObjectsUpToShift E} {U' U : Submodule k V} (hle : U ≤ U') : ¬ IsSubquotientOf E Θ y U' U := by
  rintro ⟨S, A, π, -, hAU, -, hAt, -, hπ0⟩
  have : (Pi.single ⟨0, S.pos⟩ 1 : Fin S.t → k) ∈ A.map π := by rw [hAt]; trivial
  obtain ⟨a, ha, h⟩ := this
  rw [hπ0 a ha (hle (hAU ha))] at h
  simpa using congrFun h ⟨0, S.pos⟩

theorem exists_rank_le_of_isSubquotientOf {y : SimpleObjectsUpToShift E} {U' U : Submodule k V} {N : ℕ} (hb : Bdd U' U N) (h : IsSubquotientOf E Θ y U' U) :
    ∃ S : Sm E, S.cl = y ∧ S.t ≤ N := by
  obtain ⟨S, A, π, hy, hAU, -, hAt, -, hπ0⟩ := h
  have : ∀ i : Fin S.t, ∃ a ∈ A, π a = Pi.single i 1 := fun i => by
    have : (Pi.single i 1 : Fin S.t → k) ∈ A.map π := by rw [hAt]; trivial
    exact this
  choose v hv hv' using this
  refine ⟨S, hy, hb _ v (fun i => hAU (hv i)) fun a ha => ?_⟩
  have h1 := hπ0 _ (A.sum_mem fun i _ => A.smul_mem _ (hv i)) ha
  rw [map_sum] at h1
  funext i
  have h2 := congrFun h1 i
  simpa [hv', Finset.sum_apply, Pi.single_apply] using h2

theorem bdd_of_bdd_succ_of_lt {U' U'' U : Submodule k V} {N : ℕ} (h0 : U' ≤ U'') (h1 : ¬ U'' ≤ U') (h2 : U'' ≤ U)
    (hb : Bdd U' U (N + 1)) : Bdd U'' U N := by
  obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.mp h1
  intro t v hv hi
  have := hb (t + 1) (Fin.cons w v) (fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [h2 hw, hv i])
    fun a ha => by
      rw [Fin.sum_univ_succ] at ha
      simp only [Fin.cons_zero, Fin.cons_succ] at ha
      have h3 : (fun i => a (Fin.succ i)) = 0 := hi _ (by
        simpa using U''.sub_mem (h0 ha) (U''.smul_mem (a 0) hw))
      have h4 : ∀ i, a (Fin.succ i) = 0 := congrFun h3
      simp only [h4, zero_smul, Finset.sum_const_zero, add_zero] at ha
      have h5 : a 0 = 0 := by
        by_contra h6
        exact hw' ((U'.smul_mem_iff h6).mp ha)
      funext i
      refine Fin.cases ?_ (fun i => ?_) i; exacts [h5, h4 i]
  omega

theorem le_of_bdd_zero {U' U : Submodule k V} (hb : Bdd U' U 0) : U ≤ U' := by
  intro w hw
  by_contra hw'
  have := hb 1 (fun _ => w) (fun _ => hw) fun a ha => by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_contra h6
    exact hw' ((U'.smul_mem_iff h6).mp (by simpa using ha))
  omega

theorem bdd_of_le_of_bdd {U' U U1 : Submodule k V} {N : ℕ} (h : U1 ≤ U) (hb : Bdd U' U N) : Bdd U' U1 N :=
  fun t v hv hi => hb t v (fun i => h (hv i)) hi

theorem exists_basis_modulo_of_bdd {U' U : Submodule k V} {N : ℕ} (hb : Bdd U' U N) :
    ∃ (t : ℕ) (v : Fin t → V), (∀ i, v i ∈ U) ∧ (∀ a : Fin t → k, ∑ i, a i • v i ∈ U' → a = 0) ∧
      (∀ w ∈ U, ∃ a : Fin t → k, w - ∑ i, a i • v i ∈ U') ∧ Bdd U' U t := by
  classical
  let P : ℕ → Prop := fun t => ∃ v : Fin t → V, (∀ i, v i ∈ U) ∧ ∀ a : Fin t → k, ∑ i, a i • v i ∈ U' → a = 0
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun a _ => Subsingleton.elim _ _⟩
  obtain ⟨v, hv, hi⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  have hmax : Bdd U' U (Nat.findGreatest P N) := fun t v hv hi =>
    Nat.le_findGreatest (hb t v hv hi) ⟨v, hv, hi⟩
  refine ⟨_, v, hv, hi, fun w hw => ?_, hmax⟩
  by_contra hne
  push Not at hne
  have := hmax _ (Fin.cons w v) (fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [hw, hv i])
    fun a ha => by
      rw [Fin.sum_univ_succ] at ha
      simp only [Fin.cons_zero, Fin.cons_succ] at ha
      have h5 : a 0 = 0 := by
        by_contra h6
        refine hne (fun i => -((a 0)⁻¹ * a i.succ)) ?_
        convert U'.smul_mem (a 0)⁻¹ ha using 1
        simp [smul_add, smul_smul, h6, Finset.smul_sum]
      rw [h5, zero_smul, zero_add] at ha
      have h4 := congrFun (hi _ ha)
      funext i
      refine Fin.cases ?_ (fun i => ?_) i; exacts [h5, h4 i]
  omega

theorem exists_minimal_stable_step {U' : Submodule k V} : ∀ (N : ℕ) (U : Submodule k V), IsStableSubmodule₈ Θ U → U' ≤ U → ¬ U ≤ U' → Bdd U' U N →
    ∃ U'', IsStableSubmodule₈ Θ U'' ∧ U' ≤ U'' ∧ ¬ U'' ≤ U' ∧ U'' ≤ U ∧
      ∀ W, IsStableSubmodule₈ Θ W → U' ≤ W → W ≤ U'' → W ≤ U' ∨ U'' ≤ W := by
  intro N
  induction N with
  | zero => intro U _ _ h hb; exact absurd (le_of_bdd_zero hb) h
  | succ N ih =>
    intro U hs h0 h hb
    by_cases hm : ∀ W, IsStableSubmodule₈ Θ W → U' ≤ W → W ≤ U → W ≤ U' ∨ U ≤ W
    · exact ⟨U, hs, h0, h, le_rfl, hm⟩
    · push Not at hm
      obtain ⟨W, h1, h2, h3, h4, h5⟩ := hm
      have hbW : Bdd U' W N := by
        obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.mp h5
        intro t v hv hi
        have := hb (t + 1) (Fin.cons w v) (fun i => by
          refine Fin.cases ?_ (fun i => ?_) i; exacts [hw, h3 (hv i)]) fun a ha => by
            rw [Fin.sum_univ_succ] at ha
            simp only [Fin.cons_zero, Fin.cons_succ] at ha
            have h5 : a 0 = 0 := by
              by_contra h6
              refine hw' ((W.smul_mem_iff h6).mp ?_)
              simpa using W.sub_mem (h2 ha) (W.sum_mem (t := Finset.univ) fun i _ => W.smul_mem (a i.succ) (hv i))
            rw [h5, zero_smul, zero_add] at ha
            have h4 := congrFun (hi _ ha)
            funext i
            refine Fin.cases ?_ (fun i => ?_) i; exacts [h5, h4 i]
        omega
      obtain ⟨U'', a1, a2, a3, a4, a5⟩ := ih W h1 h2 h4 hbW
      exact ⟨U'', a1, a2, a3, a4.trans h3, a5⟩

end
end AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
