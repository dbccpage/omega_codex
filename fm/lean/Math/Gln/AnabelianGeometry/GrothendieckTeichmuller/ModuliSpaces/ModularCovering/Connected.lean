import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ι : Type} [Countable ι]

private lemma baire_exists_forall_det_ne_zero_of_surjective (f : ι → E →L[ℝ] V) (hf : ∀ n, Function.Surjective (f n)) (a c : ι → V) (ha : ∀ n, a n ≠ 0) :
    ∃ C, ∀ n, a n 0 * (f n C 1 - c n 1) - a n 1 * (f n C 0 - c n 0) ≠ 0 := by
  let l : ι → V →L[ℝ] ℝ := fun n => a n 0 • ContinuousLinearMap.proj 1 - a n 1 • ContinuousLinearMap.proj 0
  have hl : ∀ n v, l n v = a n 0 * v 1 - a n 1 * v 0 := fun n v => by simp [l]
  have hs : ∀ n, Function.Surjective (l n) := by
    intro n y
    by_cases h0 : a n 0 = 0
    · have h1 : a n 1 ≠ 0 := fun h1 => ha n (by ext k; fin_cases k <;> simp [h0, h1])
      exact ⟨![-y / a n 1, 0], by rw [hl]; simp; field_simp⟩
    · exact ⟨![0, y / a n 0], by rw [hl]; simp; field_simp⟩
  have hd : Dense (⋂ n, ((l n).comp (f n)) ⁻¹' {l n (c n)}ᶜ) :=
    dense_iInter_of_isOpen (fun n => isOpen_compl_singleton.preimage (ContinuousLinearMap.continuous _))
      fun n => (dense_compl_singleton _).preimage
        (ContinuousLinearMap.isOpenMap _ ((hs n).comp (hf n)))
  obtain ⟨C, hC⟩ := hd.nonempty
  refine ⟨C, fun n h => Set.mem_iInter.1 hC n ?_⟩
  show l n (f n C) = l n (c n)
  rw [hl, hl]; linarith

private lemma isPathConnected_setOf_forall_ne (f : ι → E →L[ℝ] V) (hf : ∀ n, Function.Surjective (f n)) (c : ι → V) :
    IsPathConnected {A | ∀ n, f n A ≠ c n} := by
  have seg : ∀ A C, (∀ n, f n A ≠ c n) →
      (∀ n, (f n A - c n) 0 * (f n C 1 - c n 1) - (f n A - c n) 1 * (f n C 0 - c n 0) ≠ 0) →
      JoinedIn {A | ∀ n, f n A ≠ c n} A C := by
    intro A C hA hC
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨s, t, -, -, hst, rfl⟩ n h
    obtain rfl : s = 1 - t := by linarith
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    have ht : t = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (hC n)
      simp only [Pi.sub_apply]
      linear_combination (f n A 0 - c n 0) * h1 - (f n A 1 - c n 1) * h0
    subst ht
    exact hA n (by simpa using h)
  obtain ⟨A, hA⟩ := baire_exists_forall_det_ne_zero_of_surjective f hf (fun _ => 1) c (fun _ => one_ne_zero)
  have hA' : ∀ n, f n A ≠ c n := fun n h => hA n (by simp [h])
  refine ⟨A, hA', fun B hB => ?_⟩
  obtain ⟨C, hC⟩ := baire_exists_forall_det_ne_zero_of_surjective (ι := ι ⊕ ι) (Sum.elim f f) (by rintro (n | n) <;> exact hf n)
    (Sum.elim (fun n => f n A - c n) fun n => f n B - c n) (Sum.elim c c)
    (by rintro (n | n); exacts [sub_ne_zero.2 (hA' n), sub_ne_zero.2 (hB n)])
  exact (seg A C hA' fun n => hC (.inl n)).trans (seg B C hB fun n => hC (.inr n)).symm
end

private lemma not_lat_iff (n : ℤ) (v : V) : ¬ Lat n v ↔ ∀ m : Fin 2 → ℤ, v ≠ fun k => ((n * m k : ℤ) : ℝ) := by
  simp only [Lat, Classical.skolem, not_exists, ne_eq, funext_iff]

private lemma isPathConnected_admissible (K : Type) [Finite K] : IsPathConnected {A : K → V | IsAdmissibleTuple A} := by
  have := Fintype.ofFinite K
  let pr : K → (K → V) →L[ℝ] V := fun i => ContinuousLinearMap.proj i
  have h := isPathConnected_setOf_forall_ne (E := K → V)
    (ι := (K ⊕ {p : K × K // p.1 ≠ p.2} ⊕ {p : K × K // p.1 ≠ p.2}) × (Fin 2 → ℤ))
    (fun n => Sum.elim pr (Sum.elim (fun p => pr p.1.1 - pr p.1.2) fun p => pr p.1.1 + pr p.1.2) n.1)
    (by
      rintro ⟨i | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩, m⟩ v
      · exact ⟨Pi.single i v, by simp [pr]⟩
      · exact ⟨Pi.single i v, by simp [pr, Pi.single_eq_of_ne (Ne.symm h)]⟩
      · exact ⟨Pi.single i v, by simp [pr, Pi.single_eq_of_ne (Ne.symm h)]⟩)
    (fun n k => ((Sum.elim (fun _ => 1) (fun _ => 2) n.1 * n.2 k : ℤ) : ℝ))
  refine Eq.mpr (congrArg IsPathConnected (Set.ext fun A => ?_)) h
  show IsAdmissibleTuple A ↔ ∀ n, _
  simp only [IsAdmissibleTuple, not_lat_iff]
  constructor
  · rintro ⟨h1, h2⟩ ⟨i | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩, m⟩
    exacts [h1 i m, (h2 i j h).1 m, (h2 i j h).2 m]
  · intro H
    exact ⟨fun i m => H (.inl i, m), fun i j h =>
      ⟨fun m => H (.inr (.inl ⟨(i, j), h⟩), m), fun m => H (.inr (.inr ⟨(i, j), h⟩), m)⟩⟩

theorem rc_conn (K : Type) [Finite K] : PathConnectedSpace (X K) := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_admissible K)
  exact Function.Surjective.pathConnectedSpace
    (f := fun x : ℍ × {A : K → V | IsAdmissibleTuple A} => (⟨(x.1, x.2.1), x.2.2⟩ : X K))
    (fun x => ⟨(x.1.1, ⟨x.1.2, x.2⟩), rfl⟩) (by fun_prop)
end PadicSections.GrothendieckTeichmullerTheory.R
