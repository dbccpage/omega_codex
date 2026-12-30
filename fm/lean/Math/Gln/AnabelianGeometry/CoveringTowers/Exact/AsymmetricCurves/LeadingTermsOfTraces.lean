import Gln.AnabelianGeometry.CoveringTowers.First.ScalarLevel

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open PowerSeries First.ScalarLevel Symplectic

variable {F G : Type*} [Field F] [Group G] {l : Type*} [Fintype l] [DecidableEq l]

namespace Leading

section Stable

variable {s : Set (Matrix (l ⊕ l) (l ⊕ l) F)} {A B : Matrix (l ⊕ l) (l ⊕ l) F}

variable (s) in
def IsStable : Prop := ∀ v a, ∀ A ∈ s, transvection v a * A * transvection v (-a) ∈ s

def transvectionUnit (v : l ⊕ l → F) (a : F) : (Matrix (l ⊕ l) (l ⊕ l) F)ˣ :=
  .mkOfMulEqOne (transvection v a) (transvection v (-a)) (by rw [transvection_mul]; simp [transvection])

theorem IsStable.adjoin_eq_top_of_isStable (hs : IsStable s) (h2 : (2 : F) ≠ 0) (hA : A ∈ s)
    (hA' : A ∉ (⊥ : Subalgebra F _)) : Algebra.adjoin F s = ⊤ :=
  (subalgebra_eq_bot_or_top h2 _ fun v a => Algebra.adjoin_le (S := (Algebra.adjoin F s).comap
    (MulSemiringAction.toAlgHom F _ (ConjAct.toConjAct (transvectionUnit v a))))
      fun B hB => Algebra.subset_adjoin (hs v a B hB)).resolve_left fun h => hA' (h.le (Algebra.subset_adjoin hA))

theorem exists_not_commute (hs : Algebra.adjoin F s = ⊤) (hA : A ∉ (⊥ : Subalgebra F _)) :
    ∃ B ∈ s, ¬Commute A B := by
  contrapose! hA
  exact Algebra.IsCentral.out <| Subalgebra.mem_center_iff.2 fun _ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hs.ge trivial) hA).symm

theorem exists_trace_mul_ne_zero (hs : Algebra.adjoin F s = ⊤) (one : 1 ∈ s)
    (mul : ∀ {A B}, A ∈ s → B ∈ s → A * B ∈ s) (hA : A ≠ 0) : ∃ B ∈ s, (A * B).trace ≠ 0 := by
  contrapose! hA
  refine Matrix.ext_iff_trace_mul_right.2 fun B => ?_
  rw [zero_mul, Matrix.trace_zero]
  exact (Algebra.adjoin_toSubmodule_le F (t := LinearMap.ker (Matrix.traceLinearMap _ F F ∘ₗ .mulLeft F A))).2
    (fun B hB => hA B (Submonoid.closure_le (S := ⟨⟨s, mul⟩, one⟩).2 le_rfl hB)) (hs.ge (Algebra.mem_top (x := B)))

theorem eq_one_of_graded {P : F → Set (Matrix (l ⊕ l) (l ⊕ l) F)} (h2 : (2 : F) ≠ 0) (one : 1 ∈ P 1)
    (mul : ∀ {j k A B}, A ∈ P j → B ∈ P k → A * B ∈ P (j * k)) (stable : ∀ j, IsStable (P j))
    (trace : ∀ {j A}, A ∈ P j → A.trace ≠ 0 → j = 1) {j k : F} (hA : A ∈ P j) (hA' : A ∉ (⊥ : Subalgebra F _))
    (hB : B ∈ P k) (hB' : B ≠ 0) : k = 1 := by
  have top := (stable j).adjoin_eq_top_of_isStable h2 hA hA'
  obtain ⟨N, hN, hN'⟩ : ∃ N ∈ P 1, N ∉ (⊥ : Subalgebra F _) := by
    obtain ⟨Z, ⟨i, hZ⟩, hAZ⟩ := exists_trace_mul_ne_zero (s := {Z | ∃ i, Z ∈ P i}) (A := A)
      (top_unique (top.ge.trans (Algebra.adjoin_mono fun _ h => ⟨j, h⟩))) ⟨1, one⟩
      (fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩) fun h => hA' (h ▸ zero_mem _)
    obtain ⟨Y, hY, hAY⟩ := exists_not_commute top hA'
    have hi := trace (mul hA hZ) hAZ
    contrapose! hAY
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hAY _ (hi ▸ mul hA hZ))
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 (hAY _ ((mul_comm i j).trans hi ▸ mul hZ hY))
    have hc0 : c ≠ 0 := by rintro rfl; simp [← hc] at hAZ
    have : c • Y = d • A := by rw [Algebra.smul_def, hc, mul_assoc, ← hd, Algebra.smul_def, Algebra.commutes]
    exact (Commute.smul_right_iff₀ hc0).1 (this ▸ (Commute.refl A).smul_right d)
  obtain ⟨Z, hZ, h⟩ := exists_trace_mul_ne_zero ((stable 1).adjoin_eq_top_of_isStable h2 hN hN') one
    (fun h h' => by simpa using mul h h') hB'
  simpa using trace (mul hB hZ) h

end Stable

variable {σ : G →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧} {N : Subgroup G} {Y : Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧}

theorem conj_mem_adjoin [hN : N.Normal] {a : F⟦X⟧} (hY : a • Y ∈ Algebra.adjoin F (σ '' N)) (e : G) :
    a • (σ e * Y * σ e⁻¹) ∈ Algebra.adjoin F (σ '' N) := by
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact Algebra.adjoin_le (S := (Algebra.adjoin F (σ '' N)).comap
    (MulSemiringAction.toAlgHom F _ (ConjAct.toConjAct (σ.toHomUnits e)))) (Set.forall_mem_image.2 fun g hg =>
      Algebra.subset_adjoin ⟨_, hN.conj_mem g hg e, by rw [map_mul, map_mul]; rfl⟩) hY

theorem trace_mem_span (hY : Y ∈ Algebra.adjoin F (σ '' N)) :
    Y.trace ∈ Submodule.span F ((fun c => (σ c).trace) '' N) := by
  refine (Algebra.adjoin_toSubmodule_le F
    (t := (Submodule.span F ((fun c => (σ c).trace) '' N)).comap (Matrix.traceLinearMap _ F _))).2 (fun B hB => ?_) hY
  obtain ⟨g, hg, rfl⟩ := (N.toSubmonoid.map σ).closure_eq.le hB
  exact Submodule.subset_span ⟨g, hg, rfl⟩

variable (σ N) in
def leadingTermsPart (μ j : F) : Set (Matrix (l ⊕ l) (l ⊕ l) F) :=
  {A | ∃ d Y, μ ^ d = j ∧ reduce Y = A ∧ (X ^ d : F⟦X⟧) • Y ∈ Algebra.adjoin F (σ '' N)}

theorem mul_mem_leadingTermsPart {μ j k : F} {A B} : A ∈ leadingTermsPart σ N μ j → B ∈ leadingTermsPart σ N μ k → A * B ∈ leadingTermsPart σ N μ (j * k) := by
  rintro ⟨d, Y, rfl, rfl, hY⟩ ⟨d', Z, rfl, rfl, hZ⟩
  exact ⟨d + d', Y * Z, pow_add .., map_mul .., by rw [pow_add, ← smul_mul_smul_comm]; exact mul_mem hY hZ⟩

theorem isStable_leadingTermsPart [N.Normal] (hfull : ∀ v a, ∃ (e : G) (c : F), reduce (σ e) = c • transvection v a) (μ j : F) :
    IsStable (leadingTermsPart σ N μ j) := by
  rintro v a _ ⟨d, Y, hd, rfl, hY⟩
  obtain ⟨e, c, he⟩ := hfull v a
  have : transvection v (-a) = c • reduce (σ e⁻¹) := (transvectionUnit v a).inv_eq_of_mul_eq_one_right <| by
    rw [transvectionUnit, Units.val_mkOfMulEqOne, mul_smul_comm, ← smul_mul_assoc, ← he, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, map_one]
  exact ⟨d, _, hd, by simp [this, he], conj_mem_adjoin hY e⟩

theorem exists_ne_zero_mem_leadingTermsPart_mul [N.Normal] {D : Subgroup G} {μ j : F} {A B} (hA : A ∈ leadingTermsPart σ N μ j)
    (hB : B ∈ leadingTerms σ D 1) (h : ¬Commute A (reduce B)) : ∃ Z ∈ leadingTermsPart σ N μ (j * μ), Z ≠ 0 := by
  obtain ⟨d, Y, rfl, rfl, hY⟩ := hA
  obtain ⟨e, -, c, he⟩ := hB
  refine ⟨_, ⟨d + 1, (B * Y - Y * B) * σ e⁻¹, pow_succ .., rfl, ?_⟩, ?_⟩
  · have : (X ^ 1 : F⟦X⟧) • (B * Y - Y * B) = σ e * Y - Y * σ e := by simp [he, mul_add, add_mul, smul_sub]
    rw [pow_add, mul_smul, ← smul_mul_assoc, this, sub_mul, mul_assoc Y, ← map_mul, mul_inv_cancel, map_one, mul_one,
      smul_sub]
    exact sub_mem (conj_mem_adjoin hY e) hY
  · rw [Ne, map_mul, (((Group.isUnit _).map σ).map reduce).mul_left_eq_zero, map_sub, map_mul, map_mul, sub_eq_zero]
    exact Ne.symm h

end Leading

variable {σ : G →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧} {D : Subgroup G}

open Leading in
theorem exists_leading_trace (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : G) (c : F), reduce (σ e) = c • transvection v a) (hD : D.Normal)
    (h₁ : D ≤ level σ 1) (h₂ : ¬D ≤ level σ 2) {μ : F} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    ∃ (d : ℕ) (u : F⟦X⟧), μ ^ d ≠ 1 ∧ constantCoeff u ≠ 0 ∧
      X ^ d * u ∈ Submodule.span F ((fun c => (σ c).trace) '' (⁅D, D⁆ : Subgroup G)) := by
  obtain ⟨A, hA, hA'⟩ : ∃ A ∈ leadingTermsPart σ ⁅D, D⁆ μ (μ ^ 2), A ∉ (⊥ : Subalgebra F _) := by
    by_contra! H
    refine not_commutator_le hl hfull hD one_ne_zero h₁ h₂ (Subgroup.commutator_le.2 fun g hg h hh => ?_)
    obtain ⟨⟨_, _, hB⟩, _, _, hB'⟩ := And.intro (h₁ hg) (h₁ hh)
    have e := First.Congruence.map_commutator hB hB'
    rw [pow_one] at e
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 <| H _ ⟨2, _, rfl, rfl, sub_eq_of_eq_add' e ▸
      sub_mem (Algebra.subset_adjoin (Set.mem_image_of_mem σ (Subgroup.commutator_mem_commutator hg hh))) (one_mem _)⟩
    exact mem_level_succ (c := 1) (by rwa [one_smul]) (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := exists_not_commute (adjoin_leadingTerms hl hfull hD h₁ h₂) hA'
  obtain ⟨Z, hZ, hZ'⟩ := exists_ne_zero_mem_leadingTermsPart_mul hA hB hAB
  by_contra! H
  have key {k B} : B ∈ leadingTermsPart σ ⁅D, D⁆ μ k → B ≠ 0 → k = 1 := by
    refine eq_one_of_graded (P := leadingTermsPart σ ⁅D, D⁆ μ) (fun h => hl (by simp [← two_mul, h])) ⟨0, 1, by simp⟩
      mul_mem_leadingTermsPart (isStable_leadingTermsPart hfull μ) ?_ hA hA'
    rintro _ _ ⟨d, Y, rfl, rfl, hY⟩ h
    exact by_contra fun hd => H d Y.trace hd ((AddMonoidHom.map_trace _ Y).trans_ne h) (by simpa using trace_mem_span hY)
  exact h1 ((mul_eq_left₀ (pow_ne_zero 2 h0)).1 ((key hZ hZ').trans (key hA fun h => hA' (h ▸ zero_mem _)).symm))

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
