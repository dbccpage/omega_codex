import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Characters

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
open GaussianFoundations.SlidingFunctions Systems Set Matrix Module MonoidAlgebra
variable {G K : Type} [Group G] [Field K] {x y : G → K} {a : K[(⊤ : Subgroup G)]}

theorem mem_classes_top : x ∈ classes K ⊤ ↔ ∀ g σ, x (g * σ) = x (σ * g) := ⟨fun h g => h.2 g trivial, fun h => ⟨by simp, fun g _ => h g⟩⟩

theorem shift_mem (m : y ∈ translates ⊤ x) (a : K[(⊤ : Subgroup G)]) : shift a y ∈ translates ⊤ x :=
  translates_le_of_mem m (mem_translates.2 ⟨a, rfl⟩)

theorem along_mem (ι : K →+* ℂ) (m : y ∈ translates ⊤ x) : along ι y ∈ translates ⊤ (along ι x) :=
  (translates_along ι x).ge (Submodule.subset_span ⟨y, m, rfl⟩)

theorem finite_along (ι : K →+* ℂ) : FiniteDimensional ℂ (translates ⊤ (along ι x)) ↔ FiniteDimensional K (translates ⊤ x) := by
  rw [FiniteDimensional, ← rank_lt_aleph0_iff, translates_along, rank_along, Submodule.span_eq, rank_lt_aleph0_iff]

section
variable (c : x ∈ classes K ⊤)
include c

theorem left_mem (m : y ∈ translates ⊤ x) (g) : (fun σ => y (g * σ)) ∈ translates ⊤ x :=
  (translates_le (V := (translates ⊤ x).comap (LinearMap.funLeft K K (g * ·)))).2 (fun h _ => Submodule.mem_comap.2 <| by
    convert translate_mem x (Subgroup.mem_top (h * g)) using 1; ext; simp [mul_assoc, c.2 g trivial]) m

theorem shift_eq_smul {z : K} (e : shift a x = z • x) (m : y ∈ translates ⊤ x) : shift a y = z • y :=
  (LinearMap.mem_eqLocus (f := shift a) (g := z • LinearMap.id)).1 <| (translates_le).2 (fun g _ => LinearMap.mem_eqLocus.2 <| funext fun σ => by
    simpa [shift_apply, mul_assoc, c.2 g trivial] using congrFun e (g * σ)) m

theorem shift_eq_zero (e : shift a x = 0) (m : y ∈ translates ⊤ x) : shift a y = 0 := by simpa using shift_eq_smul c (z := 0) (by simpa) m

theorem exists_rep [FiniteDimensional K (translates ⊤ x)] :
    ∃ (d : ℕ) (ρ : (⊤ : Subgroup G) →* Matrix (Fin d) (Fin d) K), char ρ ∈ translates ⊤ x ∧ ∀ a, alg ρ a = 0 ↔ shift a x = 0 := by
  let V := translates ⊤ x
  let R : K[(⊤ : Subgroup G)] →ₐ[K] End K V := .ofLinearMap
    ⟨⟨fun a => (shift a).restrict fun _ m => shift_mem m a, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ (by ext; simp) fun _ _ => by ext; simp
  let b := finBasis K V
  obtain ⟨ρ, e : alg ρ = _⟩ := (lift K _ (⊤ : Subgroup G)).surjective ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp R)
  refine ⟨_, ρ, ?_, fun a => ⟨fun z => ?_, fun z => by simpa [e] using LinearMap.ext fun v : V => Subtype.ext (shift_eq_zero c z v.2)⟩⟩
  · have key (v : V) (φ : Dual K V) : (fun g => φ (R (.single ⟨g, trivial⟩ 1) v)) ∈ V :=
      (Submodule.span_le (p := V.comap (.pi fun g : G => Dual.eval K V (R (.single ⟨g, trivial⟩ 1) v)))).2
        (range_subset_iff.2 fun σ => Submodule.mem_comap.2 <| by convert left_mem c v.2 σ using 1; ext; simp [R])
        ((Submodule.span_eq_top_of_ne_zero (s := range fun σ : G => LinearMap.proj σ ∘ₗ V.subtype) fun w n => by
          contrapose! n; ext σ; exact n _ ⟨σ, rfl⟩).ge trivial)
    rw [char_eq (f := ∑ i, fun g => b.coord i (R (.single ⟨g, trivial⟩ 1) (b i))) (by simp) fun g => ?_]
    · exact sum_mem fun i _ => key _ _
    · rw [← one_smul K (ρ g), ← alg_single, e]; simp [trace, LinearMap.toMatrixAlgEquiv_apply]
  · have : R a = 0 := by simpa [e] using z
    exact congr(($this ⟨x, self_mem_translates⟩).1)

end

theorem exists_isChar (ι : K →+* ℂ) (h : IsChar ⊤ (along ι x)) : ∃ n : ℕ, n ≠ 0 ∧ IsChar ⊤ (n • x) := by
  induction hP : parts ⊤ (along ι x) using Finset.strongInduction generalizing x with | H P ih
  subst hP
  obtain rfl | x0 := eq_or_ne x 0
  · exact ⟨1, one_ne_zero, by simpa using .zero⟩
  have := (finite_along ι).1 (Characters.finrank_translates h le_rfl (by simp)).1
  obtain ⟨d, ρ, t, z⟩ := exists_rep (x := x) (mem_classes_top.2 fun g σ => ι.injective (h.mem_classes.2 g trivial σ))
  have w : IsChar ⊤ (along ι (char ρ)) := (isChar_char ρ).map ι
  have sub {u} (m : u ∈ pieces ⊤ (along ι (char ρ))) : u ∈ pieces ⊤ (along ι x) :=
    (Characters.mem_pieces_iff h le_rfl).2 ⟨isIrr_of_mem m, translates_le_of_mem (along_mem ι t) (w.mem_translates m)⟩
  obtain ⟨u, m, least⟩ := (parts ⊤ (along ι (char ρ))).exists_min_image (fun u => (mult ⊤ (along ι x) u / mult ⊤ (along ι (char ρ)) u : ℚ)) <|
    (w.exists_mem fun e => by
      obtain rfl : d = 0 := by simpa [char_one] using e
      exact x0 (by simpa using (z 1).1 (Subsingleton.elim ..))).imp fun _ => mem_parts.2
  have pos := mult_pos.2 (mem_parts.1 m)
  set n := mult ⊤ (along ι (char ρ)) u
  set k := mult ⊤ (along ι x) u
  open scoped Classical in
  obtain ⟨s, e⟩ : ∃ s, n • pieces ⊤ (along ι x) = k • pieces ⊤ (along ι (char ρ)) + s := Multiset.le_iff_exists_add.1 <| Multiset.le_iff_count.2 fun v => by
    by_cases l : v ∈ pieces ⊤ (along ι (char ρ)); swap; · simp [l]
    have := (div_le_div_iff₀ (mod_cast pos) (mod_cast mult_pos.2 l)).1 (least v (mem_parts.2 l))
    norm_cast at this; simpa only [Multiset.count_nsmul, mult, mul_comm n] using this
  have mem {v} (l : v ∈ s) : v ∈ pieces ⊤ (along ι x) := Multiset.mem_of_mem_nsmul (e ▸ Multiset.mem_add.2 (.inr l))
  have sum : along ι (n • x - k • char ρ) = s.sum := by
    have := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_nsmul, h.sum_pieces, w.sum_pieces] at this
    rw [map_sub, map_nsmul, map_nsmul, this, add_sub_cancel_left]
  have irr (v) (l : v ∈ s) := isIrr_of_mem (mem l)
  obtain ⟨j, j0, c⟩ := ih _ (x := n • x - k • char ρ) (by
    refine Finset.ssubset_def.2 ⟨fun v l => ?_, fun l => ?_⟩
    · rw [sum, mem_parts, Characters.pieces_sum irr] at l; exact mem_parts.2 (mem l)
    replace l := l (mem_parts.2 (sub (mem_parts.1 m)))
    rw [sum, mem_parts, Characters.pieces_sum irr] at l
    open scoped Classical in
    have : n * k = k * n + s.count u := by simpa using! congrArg (Multiset.count u) e
    simp [mul_comm, l] at this) (sum ▸ .multiset_sum fun v l => (irr v l).isChar) rfl
  refine ⟨j * n, mul_ne_zero j0 pos.ne', ?_⟩
  convert c.add (((isChar_char ρ).nsmul k).nsmul j) using 1
  rw [← smul_add, sub_add_cancel, mul_smul]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
