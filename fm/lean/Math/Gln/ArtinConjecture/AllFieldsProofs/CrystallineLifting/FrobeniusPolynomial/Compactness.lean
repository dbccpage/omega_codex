import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
namespace ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
variable {p : ℕ} [Fact p.Prime] {E : PField p} {X : Dom E}

abbrev Sv (t : X.Pt → PadicAlgCl p) (F : Finset X.Pt) : Set X := {r | ∀ x ∈ F, x.f r = t x}

theorem small (x : X.Pt) {ε : ℝ} (pos : 0 < ε) :
    ∃ j : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal X ^ j, ‖x.f a‖ < ε := by
  let I : Ideal X := ⟨⟨⟨{a | ‖x.f a‖ < ε}, fun u v => by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u.out v.out)⟩, by simpa⟩,
    fun c a m => by simpa using (mul_le_of_le_one_left (norm_nonneg (x.f a)) (x.le c)).trans_lt m⟩
  obtain ⟨j, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := IsLocalRing.maximalIdeal X) (J := I)
    (fun a m => (exists_pow_lt_of_lt_one pos (x.lt a m)).imp fun j h => show ‖_‖ < ε by simpa)
    (IsNoetherian.noetherian _)
  exact ⟨j, fun a ha => le ha⟩

theorem glue (t : X.Pt → PadicAlgCl p) (h : ∀ F : Finset X.Pt, ∃ r : X, ∀ x ∈ F, x.f r = t x) :
    ∃ r : X, ∀ x : X.Pt, x.f r = t x := by
  classical
  let m : Ideal X := IsLocalRing.maximalIdeal X
  have fin : ∀ j, Finite (X ⧸ m ^ j) := fun j => by
    have : Finite (X ⧸ m) := inferInstanceAs (Finite (IsLocalRing.ResidueField X))
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian m) j
  let q : ∀ j, Finset X.Pt → Set (X ⧸ m ^ j) := fun j F => Ideal.Quotient.mk (m ^ j) '' Sv t F
  have mono : ∀ j {F F' : Finset X.Pt}, F ⊆ F' → q j F' ⊆ q j F :=
    fun j F F' e => Set.image_mono fun r hr x hx => hr x (e hx)
  have ex : ∀ j, ∃ F, ∀ F', F ⊆ F' → q j F' = q j F := fun j => by
    have ne : {n | ∃ F, (q j F).ncard = n}.Nonempty := ⟨_, ∅, rfl⟩
    obtain ⟨F, hF⟩ := Nat.sInf_mem ne
    exact ⟨F, fun F' e => Set.eq_of_subset_of_ncard_le (mono j e)
      (hF.le.trans (Nat.sInf_le ⟨F', rfl⟩)) (Set.toFinite _)⟩
  choose F hF using ex
  let G : ℕ → Finset X.Pt := fun j => (Finset.range (j + 1)).biUnion F
  have le : ∀ j, F j ⊆ G j := fun j => Finset.subset_biUnion_of_mem F (Finset.mem_range.2 (by omega))
  have stab : ∀ j F', G j ⊆ F' → q j F' = q j (G j) := fun j F' e => by
    rw [hF j F' ((le j).trans e), hF j _ (le j)]
  have step : ∀ j, ∀ r ∈ Sv t (G j), ∃ r' ∈ Sv t (G (j + 1)), r' - r ∈ m ^ j := fun j r hr => by
    have e : G j ⊆ G (j + 1) := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
    obtain ⟨r', hr', e'⟩ := (stab j _ e).ge ⟨r, hr, rfl⟩
    exact ⟨r', hr', Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.1 e'⟩
  choose g hg hg' using step
  obtain ⟨r₀, h₀⟩ := h (G 0)
  let s : ∀ j, {r : X // r ∈ Sv t (G j)} := fun j => Nat.rec ⟨r₀, h₀⟩ (fun j r => ⟨g j r.1 r.2, hg j r.1 r.2⟩) j
  have cauchy : ∀ {i j}, i ≤ j → (s i).1 ≡ (s j).1 [SMOD m ^ i • (⊤ : Submodule X X)] := fun {i j} le => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction j, le using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have := Ideal.pow_le_pow_right hj (hg' j (s j).1 (s j).2)
      change (s i).1 - g j (s j).1 (s j).2 ∈ _
      simpa using sub_mem ih this
  obtain ⟨r, hr⟩ := IsPrecomplete.prec (I := m) inferInstance cauchy
  refine ⟨r, fun x => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_))⟩
  obtain ⟨j, hj⟩ := small x pos
  obtain ⟨r', hr', e⟩ := (stab j (insert x (G j)) (Finset.subset_insert _ _)).ge ⟨(s j).1, (s j).2, rfl⟩
  have h1 := hr j
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have h2 := add_mem (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.1 e) h1
  have h3 := hj _ (Ideal.neg_mem_iff _ |>.2 h2)
  rw [sub_add_sub_cancel, neg_sub, map_sub, hr' x (Finset.mem_insert_self _ _)] at h3
  exact h3.le

end ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
