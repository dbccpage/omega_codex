import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.SameSide

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.FanOrdering
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rec_val {a b : ℕ} (h : a = b) (y : Fin a) : (@Eq.rec ℕ a (fun x _ => Fin x) y b h).val = y.val := by
  subst h
  rfl

theorem fc_apply_eq_succAbove {n : ℕ} (e : n = n - 1 + 1) (s : Fin n → E) (k : Fin (n - 1 + 1)) (a : Fin (n - 1)) :
    ArtinGalois.OpenConeFanExistence.fc e s k a = s (Fin.cast e.symm (k.succAbove a)) := by
  unfold ArtinGalois.OpenConeFanExistence.fc
  congr 1
  ext
  rw [rec_val, Fin.coe_cast]

theorem fc_eq_iff_eq_off_index {n : ℕ} (e : n = n - 1 + 1) (s s' : Fin n → E) (k : Fin (n - 1 + 1)) :
    ArtinGalois.OpenConeFanExistence.fc e s' k = ArtinGalois.OpenConeFanExistence.fc e s k ↔ ∀ i : Fin n, i ≠ Fin.cast e.symm k → s' i = s i := by
  constructor
  · intro h i hi
    have hi' : Fin.cast e i ≠ k := fun h' => hi (by rw [← h']; simp)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi'
    have := congrFun h a
    rw [fc_apply_eq_succAbove, fc_apply_eq_succAbove, ha] at this
    simpa using this
  · intro h
    funext a
    rw [fc_apply_eq_succAbove, fc_apply_eq_succAbove]
    apply h
    intro h'
    exact Fin.succAbove_ne k a (Fin.cast_injective _ h')

theorem index_eq_of_fc_psum_eq {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω) {n : ℕ}
    (e : n = n - 1 + 1) {A A'' : Finset E} (hA : A ∈ 𝒜) (hA'' : A'' ∈ 𝒜) {u u'' : Fin n → E}
    (h : Enum A u) (h'' : Enum A'' u'') {k k'' : Fin (n - 1 + 1)}
    (he : ArtinGalois.OpenConeFanExistence.fc e (psum u'') k'' = ArtinGalois.OpenConeFanExistence.fc e (psum u) k) : k'' = k := by
  have hfun : k''.succAbove = k.succAbove := by
    funext a
    have h1 := congrFun he a
    rw [fc_apply_eq_succAbove, fc_apply_eq_succAbove] at h1
    have h2 := (carrier hF hΩ hA'' hA h'' h h1).2
    exact Fin.ext (by simpa using h2)
  exact Fin.succAbove_left_inj.1 hfun

theorem psum_pt {n : ℕ} {u w : Fin n → E} (j : Fin n) (hj : psum u j = psum w j)
    (hprev : ∀ i : Fin n, i.val + 1 = j.val → psum u i = psum w i) : u j = w j := by
  by_cases h0 : j.val = 0
  · rw [← psum_zero u h0, ← psum_zero w h0, hj]
  · have hi : j.val - 1 < n := by omega
    have e1 := psum_succ u (i := j) (j := ⟨j.val - 1, hi⟩) (by show j.val = j.val - 1 + 1; omega)
    have e2 := psum_succ w (i := j) (j := ⟨j.val - 1, hi⟩) (by show j.val = j.val - 1 + 1; omega)
    rw [e1, e2, hprev ⟨j.val - 1, hi⟩ (by show j.val - 1 + 1 = j.val; omega)] at hj
    exact add_left_cancel hj

theorem psum_step {n : ℕ} {u w : Fin n → E} (j : Fin n) (hu : u j = w j)
    (hprev : ∀ i : Fin n, i.val + 1 = j.val → psum u i = psum w i) : psum u j = psum w j := by
  by_cases h0 : j.val = 0
  · rw [psum_zero u h0, psum_zero w h0, hu]
  · have hi : j.val - 1 < n := by omega
    rw [psum_succ u (i := j) (j := ⟨j.val - 1, hi⟩) (by show j.val = j.val - 1 + 1; omega),
      psum_succ w (i := j) (j := ⟨j.val - 1, hi⟩) (by show j.val = j.val - 1 + 1; omega),
      hprev ⟨j.val - 1, hi⟩ (by show j.val - 1 + 1 = j.val; omega), hu]

theorem Fs_last {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (l : Fin n) (hl : l.val + 1 = n) :
    InitialFace u l = A := by
  rw [← h.image_eq, InitialFace]
  congr 1
  ext j
  simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]
  have := j.isLt
  omega

theorem facet_inner {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω) {n : ℕ}
    (b0 : Module.Basis (Fin n) ℝ E) {A : Finset E} (hA : A ∈ 𝒜) {u : Fin n → E} (h : Enum A u)
    {p q : Fin n} (hq : q.val = p.val + 1) :
    (∀ i, i ≠ p → psum (u ∘ Equiv.swap p q) i = psum u i) ∧
    b0.det (psum (u ∘ Equiv.swap p q)) * b0.det (psum u) < 0 ∧
    ∀ A'' ∈ 𝒜, ∀ u'' : Fin n → E, Enum A'' u'' → (∀ i, i ≠ p → psum u'' i = psum u i) →
      psum u'' = psum u ∨ psum u'' = psum (u ∘ Equiv.swap p q) := by
  have hpq : p ≠ q := fun e => by rw [e] at hq; omega
  have hn : 0 < n := by have := q.isLt; omega
  refine ⟨fun i hi => psum_swap u hq hi, ?_, ?_⟩
  · rw [det_psum, det_psum, det_swap b0 u hpq]
    have := det_ne b0 (h.li (hF.li A hA)) hn
    nlinarith [mul_self_pos.2 this]
  · intro A'' hA'' u'' h'' hpre
    have hlt : n - 1 < n := by omega
    have hl : (⟨n - 1, hlt⟩ : Fin n) ≠ p := fun e => by
      have := congrArg Fin.val e
      simp only at this
      have := q.isLt
      omega
    have hAA : A'' = A := by
      have hc := (carrier hF hΩ hA'' hA h'' h (hpre _ hl)).1
      rwa [Fs_last h'' _ (by show n - 1 + 1 = n; omega), Fs_last h _ (by show n - 1 + 1 = n; omega)] at hc
    subst hAA
    have hoff : ∀ i, i ≠ p → i ≠ q → u'' i = u i := by
      intro i hip hiq
      refine psum_pt i (hpre i hip) fun i' hi' => hpre i' fun e => hiq ?_
      subst e
      exact Fin.ext (by omega)
    obtain ⟨j, hj⟩ := h.surj (u'' p) (h''.mem p)
    have hjpq : j = p ∨ j = q := by
      by_contra hc
      push Not at hc
      have := hoff j hc.1 hc.2
      rw [← this] at hj
      exact hc.1 (h''.inj hj)
    rcases hjpq with rfl | rfl
    · left
      funext i
      by_cases hip : i = j
      · subst hip
        exact psum_step i hj.symm fun i' hi' => hpre i' fun e => by subst e; omega
      · exact hpre i hip
    · right
      funext i
      by_cases hip : i = p
      · subst hip
        refine psum_step i ?_ fun i' hi' => ?_
        · simp [Equiv.swap_apply_left, hj]
        · have hne : i' ≠ i := fun e => by subst e; omega
          rw [hpre i' hne, psum_swap u hq hne]
      · rw [hpre i hip, psum_swap u hq hip]

end ArtinGaloisProofs.FanOrdering
