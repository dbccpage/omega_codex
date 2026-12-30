import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles.DiagonalEmbedding

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus AA WeilFormsOfDivisor ad_codim1 ad_quot_top)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable (k) in
def adeleDiagonal : F →ₗ[k] AA k F where
  toFun f := ⟨fun _ => f, by
    show {V : Place k F | f ∉ V.1}.Finite
    exact (ord_finite f).subset fun V hV => by
      rw [Function.mem_support]
      have := (mem_iff_ord V f).not.mp hV
      omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def adelesOfDivisor (D : Dv k F) : Submodule k (AA k F) where
  carrier := {α | ∀ V : Place k F, α.1 V = 0 ∨ -D V ≤ ord V (α.1 V)}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := fun ha hb V => ord_add_ge V (ha V) (hb V)
  smul_mem' := fun c α ha V => by
    by_cases hc : c = 0
    · left; simp [hc]
    · rcases ha V with h | h
      · left; simp [h]
      · right
        show -D V ≤ ord V (c • α.1 V)
        rw [ord_smul V hc]; exact h
theorem mem_adelesOfDivisor_iff (D : Dv k F) (α : AA k F) :
    α ∈ adelesOfDivisor D ↔ ∀ V : Place k F, α.1 V = 0 ∨ -D V ≤ ord V (α.1 V) := Iff.rfl
def adelesOfDivisorSupField (D : Dv k F) : Submodule k (AA k F) := adelesOfDivisor D ⊔ LinearMap.range (adeleDiagonal k)
theorem adelesOfDivisor_mono {D E : Dv k F} (h : D ≤ E) : adelesOfDivisor D ≤ adelesOfDivisor E := fun α ha V =>
  ((mem_adelesOfDivisor_iff D α).mp ha V).imp_right fun h' => le_trans (by have := h V; omega) h'
theorem adelesOfDivisorSupField_mono {D E : Dv k F} (h : D ≤ E) : adelesOfDivisorSupField D ≤ adelesOfDivisorSupField E := sup_le_sup_right (adelesOfDivisor_mono h) _
theorem adeleDiagonal_mem (f : F) (E : Dv k F) : adeleDiagonal k f ∈ adelesOfDivisor E ↔ f ∈ LL E := by
  rw [mem_adelesOfDivisor_iff]
  show (∀ V : Place k F, f = 0 ∨ -E V ≤ ord V f) ↔ f = 0 ∨ ∀ V : Place k F, -E V ≤ ord V f
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr fun V => (h V).resolve_left hf
  · rintro (h | h) V
    · exact Or.inl h
    · exact Or.inr (h V)
theorem divisor_le_add_single_one (D : Dv k F) (P : Place k F) : D ≤ D + Finsupp.single P 1 := by
  classical
  intro V
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega
theorem exists_sub_smul_mem_adelesOfDivisor (D : Dv k F) (P : Place k F) {α γ : AA k F} (hα : α ∈ adelesOfDivisor (D + Finsupp.single P 1))
    (hγ : γ ∈ adelesOfDivisor (D + Finsupp.single P 1)) (h0 : γ.1 P ≠ 0) (hP : ord P (γ.1 P) = -D P - 1) :
    ∃ c : k, α - c • γ ∈ adelesOfDivisor D := by
  classical
  rw [mem_adelesOfDivisor_iff] at hα hγ
  have hαP : α.1 P = 0 ∨ -D P - 1 ≤ ord P (α.1 P) := by
    have := hα P
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    rcases this with h | h
    · exact Or.inl h
    · right; omega
  obtain ⟨c, hc⟩ := ord_value P h0 hP hαP
  refine ⟨c, (mem_adelesOfDivisor_iff D _).mpr fun V => ?_⟩
  show α.1 V - c • γ.1 V = 0 ∨ -D V ≤ ord V (α.1 V - c • γ.1 V)
  by_cases hV : V = P
  · subst hV
    rcases hc with h | h
    · exact Or.inl h
    · right; omega
  · have e : (D + Finsupp.single P 1 : Dv k F) V = D V := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hV, add_zero]
    have h1 := hα V
    have h2 := hγ V
    rw [e] at h1 h2
    rw [sub_eq_add_neg]
    apply ord_add_ge V h1
    rcases h2 with h | h
    · left; simp [h]
    · by_cases hc0 : c = 0
      · left; simp [hc0]
      · right; rw [ord_neg, ord_smul V hc0]; exact h
theorem adelesOfDivisorSupField_add_single_eq_self (D : Dv k F) (P : Place k F)
    (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1) :
    adelesOfDivisorSupField (D + Finsupp.single P 1) = adelesOfDivisorSupField D := by
  classical
  have hle := divisor_le_add_single_one D P
  have hlt : RiemannRochSubmodule₅ D < RiemannRochSubmodule₅ (D + Finsupp.single P 1) := by
    refine lt_of_le_of_ne (riemannRochSpace_mono₁₂ hle) fun he => ?_
    have : dm k (LL D) = dm k (LL (D + Finsupp.single P 1)) := by rw [riemannRochDim_eq_finrank, riemannRochDim_eq_finrank, he]
    omega
  obtain ⟨f, hf', hf⟩ := SetLike.exists_of_lt hlt
  have hfL : f ∈ LL (D + Finsupp.single P 1) := (mem_riemannRochSpace _ f).mp hf'
  rw [mem_riemannRochSpace] at hf
  push Not at hf
  obtain ⟨hf0, V0, hV0⟩ := hf
  have hf'' : ∀ V : Place k F, -(D + Finsupp.single P 1 : Dv k F) V ≤ ord V f := hfL.resolve_left hf0
  have hV0P : V0 = P := by
    by_contra hne
    have := hf'' V0
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero] at this
    omega
  rw [hV0P] at hV0
  have hfP : ord P f = -D P - 1 := by
    have := hf'' P
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  refine le_antisymm ?_ (adelesOfDivisorSupField_mono hle)
  intro α hα
  obtain ⟨a, ha, z, ⟨g, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
  obtain ⟨c, hc⟩ := exists_sub_smul_mem_adelesOfDivisor D P ha ((adeleDiagonal_mem f _).mpr hfL) hf0 hfP
  have e : a + adeleDiagonal k g = (a - c • adeleDiagonal k f) + adeleDiagonal k (c • f + g) := by
    rw [map_add, map_smul]; abel
  rw [e]
  exact Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)
theorem adelesOfDivisorSupField_add_single_eq_sup_span (D : Dv k F) (P : Place k F) (h : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D)) :
    ∃ β : AA k F, adelesOfDivisorSupField (D + Finsupp.single P 1) = adelesOfDivisorSupField D ⊔ k ∙ β ∧ β ∉ adelesOfDivisorSupField D := by
  classical
  have hle := divisor_le_add_single_one D P
  have hLS : RiemannRochSubmodule₅ (D + Finsupp.single P 1) = RiemannRochSubmodule₅ D := by
    have := finiteDimensional_riemannRochSpace₂ (D + Finsupp.single P 1)
    exact (Submodule.eq_of_le_of_finrank_eq (riemannRochSpace_mono₁₂ hle) (by rw [← riemannRochDim_eq_finrank, ← riemannRochDim_eq_finrank, h])).symm
  obtain ⟨g, hg0, hg⟩ := exists_ord_eq P (-D P - 1)
  let β : AA k F := ⟨(Pi.single P g : Place k F → F), by
    show {V : Place k F | (Pi.single P g : Place k F → F) V ∉ V.1}.Finite
    exact (Set.finite_singleton P).subset fun V hV => by
      by_contra hne
      apply hV
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem _⟩
  have hβP : β.1 P = g := by
    show (Pi.single P g : Place k F → F) P = g; exact Pi.single_eq_same _ _
  have hβV : ∀ V, V ≠ P → β.1 V = 0 := fun V hV => by
    show (Pi.single P g : Place k F → F) V = 0; exact Pi.single_eq_of_ne hV _
  have hβA : β ∈ adelesOfDivisor (D + Finsupp.single P 1) := by
    refine (mem_adelesOfDivisor_iff _ _).mpr fun V => ?_
    by_cases hV : V = P
    · subst hV
      right
      rw [hβP, hg, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · exact Or.inl (hβV V hV)
  have hβn : β ∉ adelesOfDivisor D := by
    intro hm
    rcases (mem_adelesOfDivisor_iff D β).mp hm P with h1 | h1
    · exact hg0 (hβP ▸ h1)
    · rw [hβP, hg] at h1; omega
  have hβW : β ∉ adelesOfDivisorSupField D := by
    intro hm
    obtain ⟨a, ha, z, ⟨f, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
    have hf : adeleDiagonal k f ∈ adelesOfDivisor (D + Finsupp.single P 1) := by
      have : adeleDiagonal k f = β - a := by rw [← he]; abel
      rw [this]
      exact sub_mem hβA (adelesOfDivisor_mono hle ha)
    have hfS : f ∈ RiemannRochSubmodule₅ D := hLS ▸ Submodule.subset_span ((adeleDiagonal_mem f _).mp hf)
    have hfD : adeleDiagonal k f ∈ adelesOfDivisor D := (adeleDiagonal_mem f D).mpr ((mem_riemannRochSpace D f).mp hfS)
    exact hβn (he ▸ add_mem ha hfD)
  refine ⟨β, le_antisymm ?_ ?_, hβW⟩
  · intro α hα
    obtain ⟨a, ha, z, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_adelesOfDivisor D P ha hβA (by rw [hβP]; exact hg0) (by rw [hβP]; exact hg)
    have e : a + adeleDiagonal k f = ((a - c • β) + adeleDiagonal k f) + c • β := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem_sup hc (LinearMap.mem_range_self _ _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self β)))
  · exact sup_le (adelesOfDivisorSupField_mono hle) ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_left hβA))
theorem finrank_adele_quotient_add_single (D : Dv k F) (P : Place k F)
    (hf : FiniteDimensional k (AA k F ⧸ adelesOfDivisorSupField (D + Finsupp.single P 1))) :
    FiniteDimensional k (AA k F ⧸ adelesOfDivisorSupField D) ∧ (Module.finrank k (AA k F ⧸ adelesOfDivisorSupField D) : ℤ) =
      Module.finrank k (AA k F ⧸ adelesOfDivisorSupField (D + Finsupp.single P 1)) + 1 -
        ((dm k (LL (D + Finsupp.single P 1)) : ℤ) - dm k (LL D)) := by
  have h1 := riemannRochDim_add_single_le D P
  have h2 := riemannRochDim_mono (divisor_le_add_single_one D P)
  rcases Nat.lt_or_ge (dm k (LL (D + Finsupp.single P 1))) (dm k (LL D) + 1) with hlt | hge
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) := by omega
    obtain ⟨β, hW, hβ⟩ := adelesOfDivisorSupField_add_single_eq_sup_span D P he
    obtain ⟨h3, h4⟩ := ad_codim1 _ _ β hW hβ hf
    refine ⟨h3, ?_⟩
    rw [h4, he]; push_cast; ring
  · have he : dm k (LL (D + Finsupp.single P 1)) = dm k (LL D) + 1 := by omega
    have hW := adelesOfDivisorSupField_add_single_eq_self D P he
    rw [hW] at hf ⊢
    refine ⟨hf, ?_⟩
    rw [he]; push_cast; ring
theorem adelesOfDivisorSupField_codim_and_eq_of_le (n : ℕ) : ∀ D E : Dv k F, D ≤ E → deg E - deg D = n →
    (FiniteDimensional k (AA k F ⧸ adelesOfDivisorSupField E) → FiniteDimensional k (AA k F ⧸ adelesOfDivisorSupField D) ∧
      (Module.finrank k (AA k F ⧸ adelesOfDivisorSupField D) : ℤ) = Module.finrank k (AA k F ⧸ adelesOfDivisorSupField E) + (deg E - deg D) -
        ((dm k (LL E) : ℤ) - dm k (LL D))) ∧
    ((dm k (LL E) : ℤ) - dm k (LL D) = deg E - deg D → adelesOfDivisorSupField E = adelesOfDivisorSupField D) := by
  induction n with
  | zero =>
    intro D E hDE hd
    have : D = E := eq_of_le_of_deg hDE (by omega)
    subst this
    exact ⟨fun h => ⟨h, by ring⟩, fun _ => rfl⟩
  | succ n ih =>
    intro D E hDE hd
    have hne : D ≠ E := by rintro rfl; omega
    obtain ⟨P, hP⟩ : ∃ P, D P < E P := by
      by_contra hc
      push Not at hc
      exact hne (le_antisymm hDE fun V => hc V)
    classical
    have hD'E : D + Finsupp.single P 1 ≤ E := by
      intro V
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hDE V; omega
    have hdeg : deg (D + Finsupp.single P 1) = deg D + 1 := by rw [deg_add, deg_single]
    obtain ⟨ih1, ih2⟩ := ih _ _ hD'E (by omega)
    have hs1 := riemannRochDim_add_single_le D P
    have hs2 := riemannRochDim_mono (divisor_le_add_single_one D P)
    have hdiff := riemannRochDim_sub_le_deg_sub hD'E
    refine ⟨fun hf => ?_, fun hl => ?_⟩
    · obtain ⟨hf1, hr1⟩ := ih1 hf
      obtain ⟨hf2, hr2⟩ := finrank_adele_quotient_add_single D P hf1
      refine ⟨hf2, ?_⟩
      omega
    · have hWa := adelesOfDivisorSupField_add_single_eq_self D P (by omega)
      rw [← hWa]
      exact ih2 (by omega)
theorem exists_adelesOfDivisorSupField_eq_top {γ : ℤ} (hγ : IsRiemannGenus k F γ) :
    ∃ D0 : Dv k F, deg D0 + 1 - γ = dm k (LL D0) ∧ adelesOfDivisorSupField D0 = ⊤ := by
  obtain ⟨hR, D0, hD0⟩ := hγ
  refine ⟨D0, hD0, eq_top_iff.mpr fun α _ => ?_⟩
  have hfin : (Function.support fun V : Place k F => max 0 (-ord V (α.1 V))).Finite := by
    refine (show {V : Place k F | α.1 V ∉ V.1}.Finite from α.2).subset fun V hV => ?_
    intro hm
    rw [mem_iff_ord] at hm
    rw [Function.mem_support] at hV
    exact hV (max_eq_left (by omega))
  let N : Dv k F := Finsupp.ofSupportFinite _ hfin
  have hE : D0 ≤ D0 ⊔ N := le_sup_left
  have hα : α ∈ adelesOfDivisor (D0 ⊔ N) := (mem_adelesOfDivisor_iff _ _).mpr fun V => by
    by_cases h0 : α.1 V = 0
    · exact Or.inl h0
    right
    have h1 : N V ≤ (D0 ⊔ N) V := (le_sup_right : N ≤ D0 ⊔ N) V
    have h2 : N V = max 0 (-ord V (α.1 V)) := rfl
    omega
  have hRE := hR (D0 ⊔ N)
  have hd := riemannRochDim_sub_le_deg_sub hE
  have hWE := (adelesOfDivisorSupField_codim_and_eq_of_le (deg (D0 ⊔ N) - deg D0).toNat D0 (D0 ⊔ N) hE
    (by have := deg_mono hE; omega)).2 (by omega)
  rw [← hWE]
  exact Submodule.mem_sup_left hα
theorem finrank_adele_quotient_eq {γ : ℤ} (hγ : IsRiemannGenus k F γ) (D : Dv k F) : FiniteDimensional k (AA k F ⧸ adelesOfDivisorSupField D) ∧
    (Module.finrank k (AA k F ⧸ adelesOfDivisorSupField D) : ℤ) = dm k (LL D) - deg D + γ - 1 := by
  obtain ⟨D0, hD0, htop⟩ := exists_adelesOfDivisorSupField_eq_top hγ
  have hE0 : D0 ≤ D ⊔ D0 := le_sup_right
  have hDE : D ≤ D ⊔ D0 := le_sup_left
  have hWE : adelesOfDivisorSupField (D ⊔ D0) = ⊤ := eq_top_iff.mpr (by rw [← htop]; exact adelesOfDivisorSupField_mono hE0)
  have hq := ad_quot_top (adelesOfDivisorSupField (D ⊔ D0)) hWE
  obtain ⟨hf, hr⟩ := (adelesOfDivisorSupField_codim_and_eq_of_le (deg (D ⊔ D0) - deg D).toNat D (D ⊔ D0) hDE
    (by have := deg_mono hDE; omega)).1 hq.1
  refine ⟨hf, ?_⟩
  have hR := hγ.1 (D ⊔ D0)
  have hd := riemannRochDim_sub_le_deg_sub hE0
  rw [hr, hq.2]
  push_cast
  omega
theorem finrank_weilDifferentials_eq {γ : ℤ} (hγ : IsRiemannGenus k F γ) (D : Dv k F) : FiniteDimensional k (WeilFormsOfDivisor D) ∧
    (Module.finrank k (WeilFormsOfDivisor D) : ℤ) = dm k (LL D) - deg D + γ - 1 := by
  have hO : WeilFormsOfDivisor D = (adelesOfDivisorSupField D).dualAnnihilator := by
    ext ω
    rw [adelesOfDivisorSupField, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
      Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun α hα => h1 α hα, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact h2 _ f fun _ => rfl
    · rintro ⟨h1, h2⟩
      refine ⟨fun α hα => h1 α hα, fun α f hf => h2 α ⟨f, ?_⟩⟩
      exact Subtype.ext (funext fun V => (hf V).symm)
  obtain ⟨hf, hr⟩ := finrank_adele_quotient_eq hγ D
  have := hf
  rw [hO]
  let e := Submodule.dualQuotEquivDualAnnihilator (adelesOfDivisorSupField D)
  refine ⟨LinearEquiv.finiteDimensional e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, hr]

end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
