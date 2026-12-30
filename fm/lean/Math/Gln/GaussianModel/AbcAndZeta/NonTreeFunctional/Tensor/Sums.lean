import Gln.ForMathlib.Entropy.MethodOfTypes
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.AsymptoticRestriction

open Finset Real Discrete
open scoped Pointwise

namespace Tensor

open Classes Partitions

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V W Ω : Type} [Fintype Ω]
  {κ : Partitions V Ω}

theorem scalar_rel {γ δ : K} {x} (small : abv K γ ≤ abv K δ * exp x) :
    ((scalar γ : Classes K V), x) ≼ {(scalar δ, 0)} :=
  .of_forall_imagesInHull (fun _ => .scalar_of_abv_le small) rfl

section Words

variable {ι : Type} [Fintype ι] [Finite V] {μ : ι → Ω → K}

omit [ValuedDomainWithHeight K] in
theorem classOf_pow_ite_letterCount {k} (v : Fin k → ι) :
    classOf ((pi fun _ => κ).prod ⊥) (fun z : _ × Rearrangement v => ∏ l, μ (v l) (z.1 l)) =
      classOf (pi fun _ : Fin k => κ.prod ⊥) fun s =>
        if letterCount (Prod.snd ∘ s) = letterCount v then ∏ l, μ (s l).2 (s l).1 else 0 := by
  choose σ hσ using fun w : Rearrangement v => exists_perm_of_letterCount_eq w.2
  let f : (Fin k → Ω) × Rearrangement v → Fin k → Ω × ι := fun (x, w) l => (x (σ w l), w.1 l)
  have related (r : Ω → Ω → Prop) (x x' : Fin k → Ω) (w w' : Rearrangement v) :
      (∀ l, r (x (σ w l)) (x' (σ w' l)) ∧ w.1 l = w'.1 l) ↔ (∀ l, r (x l) (x' l)) ∧ w = w' := by
    have words : (∀ l, w.1 l = w'.1 l) ↔ w = w' := funext_iff.symm.trans Subtype.val_inj
    rw [forall_and, words, and_congr_left_iff]
    rintro rfl
    exact (σ w).forall_congr_right (q := fun l => r (x l) (x' l))
  refine classOf_eq_of_injective (f := f) (fun (x, w) (x', w') eq => ?injective)
    (fun s ne => ?support) (fun (x, w) => ?coeff) fun p (x, w) (x', w') _ _ => related (κ p) ..
  case injective => simpa [f, funext_iff, related Eq] using eq
  case support =>
    let w : Rearrangement v := ⟨Prod.snd ∘ s, (ite_ne_right_iff.1 ne).1⟩
    exact ⟨(Prod.fst ∘ s ∘ (σ w).symm, w), by simp [f, w]⟩
  case coeff =>
    calc ∏ l, μ (v l) (x l) = ∏ l, μ (w.1 l) (x (σ w l)) := by
          simpa only [hσ w] using! (Equiv.prod_comp (σ w) fun l => μ (v l) (x l)).symm
      _ = _ := (if_pos w.2).symm

theorem classOf_sum_rel [Nonempty V] (x : ℝ) :
    (classOf κ (∑ i, μ i), x) ≼ Set.range fun i => (classOf κ (μ i) + greenbergerHorneZeilinger ι, x) := by
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  have forget (s) : (∑ i, μ i) s = ∑ z with z.1 = s, ν z := by
    simp [ν, sum_filter, Fintype.sum_prod_type_right]
  have direct : IsSimulatedBy κ (∑ i, μ i) (κ.prod ⊥) ν :=
    .of_sum_fiber ν Prod.fst id forget (by simp [sum_filter]) fun _ _ _ _ _ => And.left
  set B := Set.range fun i => (classOf κ (μ i) + greenbergerHorneZeilinger ι, x)
  suffices rel : (classOf (κ.prod ⊥) ν, x) ≼ B from rel_mono rel direct le_rfl
  refine IsApproximated.of_polynomial le_rfl (Set.toFinite _) (Fintype.card ι) 0 fun k c => ?_
  let part (n) (s : Fin k → Ω × ι) := if letterCount (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
  let types := univ.image (letterCount : (Fin k → ι) → _)
  have sum_eq : (fun s => ∏ l, ν (s l)) = ∑ n ∈ types, (1 : K) • part n :=
    funext fun s => by simp [part, types]
  have few : #types ≤ exp (Fintype.card ι * log (k + 1) + 0) := by
    rw [add_zero, exp_nat_mul, exp_log k.cast_add_one_pos]
    exact_mod_cast card_image_le_of_comp_perm letterCount_comp_perm
  let b (ω : Fin k → ι) (l) := classOf κ (μ (ω l))
  have below (ω) := calc classOf (pi fun _ => κ.prod ⊥) (part (letterCount ω))
    _ = ∑ l, b ω l + greenbergerHorneZeilinger (Rearrangement ω) := by
        rw [← classOf_pow_ite_letterCount, ← classOf_pi, ghz_eq_classOf, ← classOf_prod]
        exact congrArg _ (funext fun _ => (mul_one _).symm)
    _ ≤ ∑ l, b ω l + greenbergerHorneZeilinger (Fin k → ι) := by
        gcongr
        simpa using! push_ghz_le_of_card_le id (Fintype.card_subtype_le _)
    _ = ∑ l, (b ω l + greenbergerHorneZeilinger ι) := by simp [sum_add_distrib, nsmul_greenbergerHorneZeilinger]
  have product (ω) : (∑ l, (b ω l + greenbergerHorneZeilinger ι), k • x) ∈ k • B :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨ω l, rfl⟩, by simp [b, ← prod_mk_sum]⟩
  have dominated : ∀ n ∈ types, ∃ a, (a, k • x) ∈ k • B ∧
      classOf (pi fun _ => κ.prod ⊥) (part n) ≤ a :=
    forall_mem_image.2 fun ω _ => ⟨∑ l, (b ω l + greenbergerHorneZeilinger ι), product ω, below ω⟩
  rw [Prod.smul_mk, ← classOf_pow]
  exact .of_eq_sum sum_eq (fun _ _ => by simpa using by bound) dominated few

end Words

variable {μ : Ω → K}

theorem ghz_unit_rel_scalar_one : ((greenbergerHorneZeilinger Ω : Classes K Unit), 0) ≼ {0} := by
  let d := Fintype.card Ω
  refine IsApproximated.of_polynomial le_rfl (by simp) 1 (log (d + 1)) fun k c => ?_
  have short := calc Fintype.card (Fin k → Ω) = d ^ k := by simp [d]
    _ ≤ 2 ^ (d * k) := by grw [pow_mul, ← Nat.lt_two_pow_self.le]
    _ < 2 ^ ((k + 1) * (d + 1)) := Nat.pow_lt_pow_right one_lt_two (by grind)
  simpa [nsmul_greenbergerHorneZeilinger, log_mul, Nat.cast_add_one_ne_zero] using
    ImagesInHull.ghz_unit_of_card_lt_two_pow short

theorem single_rel_scalar_one {ρ : ℝ} (small : ∀ s, abv K (μ s) ≤ exp ρ) (v : V) :
    (classOf (single Ω v) μ, ρ) ≼ {0} := by
  classical
  let term (s) := classOf (⊥ : Partitions Unit Ω) (Pi.single s (μ s))
  have entry (s) : (term s, ρ) ≼ {0} := rel_mono
    (scalar_rel (δ := 1) (by simpa using small s)) (IsSimulatedBy.single ..) le_rfl
  have labelled (s) : (term s + greenbergerHorneZeilinger Ω, ρ) ≼ {0} := by
    simpa using! (impliedBounds ⊥).add_mem (entry s) (ghz_unit_rel_scalar_one (Ω := Ω))
  have vector : (classOf (⊥ : Partitions Unit Ω) μ, ρ) ≼ {0} := by
    rw [← univ_sum_single μ]
    exact (classOf_sum_rel ρ).trans (Set.forall_mem_range.2 labelled)
  exact rel_push (ρ := fun _ => v) vector (by simp)

variable [κ.HasFiniteSupport]

theorem classOf_mul_rel_classOf {m : Ω → K} (integral : ∀ s, m s ∈ integers K) (v : V)
    (known : κ v ≤ .ker m) (x : ℝ) : (classOf κ (m * μ), x) ≼ {(classOf κ μ, x)} := by
  classical
  let b := classOf (single (Set.range m) v) (Subtype.val : Set.range m → K)
  have picked : classOf κ (m * μ) ≤ classOf κ μ + b :=
    IsSimulatedBy.graph (Set.rangeFactorization m) v (fun _ _ same => Subtype.ext (known same))
      (fun _ _ same => push_apply.1 same () rfl) (fun _ => mul_comm ..) fun _ _ _ same _ => same
  have vector : (b, 0) ≼ {0} := single_rel_scalar_one (by simpa using! integral) v
  have product : (classOf κ μ + b, x) ≼ {(classOf κ μ, x)} := by
    simpa [add_comm] using vector.add_right (classOf κ μ, x)
  exact rel_mono product picked le_rfl

theorem Classes.exists_push_const_rel_scalar_one (a : Classes K V) :
    ∃ ρ, ∀ {W} (w : W), (push (fun _ => w) a, ρ) ≼ {0} := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨b, bound⟩ := Finite.exists_le fun s => abv K (T.weight s)
  refine ⟨log b, fun {W} w => ?_⟩
  have told : IsSimulatedBy (T.partitions.push fun _ => w) T.weight (single T.Ω w) T.weight :=
    .of_equiv (.refl _) (by simp) (by simp +contextual)
  have vector : (classOf (single T.Ω w) T.weight, log b) ≼ {0} :=
    single_rel_scalar_one (fun s => (bound s).trans (le_exp_log b)) w
  exact rel_mono vector told le_rfl

theorem Classes.push_const_rel_scalar_one {K : Type} [NormedDomain K] (a : Classes K V) (w : W) :
    (push (fun _ => w) a, 0) ≼ {0} :=
  a.exists_push_const_rel_scalar_one.elim fun _
    rel => by simpa [Prod.map] using! (rel w).scale le_rfl

end Tensor
