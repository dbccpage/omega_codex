import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem padicAlgCl_pow_mod_of_pow_eq_one (ζ : PadicAlgCl p) (N : ℕ) (hζ : ζ ^ N = 1) (m : ℕ) : ζ ^ (m % N) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hζ, one_pow, one_mul]

theorem isClosed_closure_padicInt_union_rootOfUnity (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1) :
    IsClosed ((Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ}) :
      Subring (PadicAlgCl p)) : Set (PadicAlgCl p)) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  set ι : ℤ_[p] → PadicAlgCl p := fun x => ((x : ℚ_[p]) : PadicAlgCl p) with hι
  have ιadd : ∀ x y, ι (x + y) = ι x + ι y := fun x y => by simp [hι]
  have ιmul : ∀ x y, ι (x * y) = ι x * ι y := fun x y => by simp [hι]
  have ιneg : ∀ x, ι (-x) = - ι x := fun x => by simp [hι]
  have ι0 : ι 0 = 0 := by simp [hι]
  have ι1 : ι 1 = 1 := by simp [hι]
  have cι : Continuous ι :=
    (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  set f : (Fin N → ℤ_[p]) → PadicAlgCl p := fun a => ∑ i, ι (a i) * ζ ^ (i : ℕ) with hf
  have hcont : Continuous f :=
    continuous_finsetSum _ (fun i _ => (cι.comp (continuous_apply i)).mul continuous_const)
  have hsingle : ∀ (j : Fin N) (x : ℤ_[p]), f (Pi.single j x) = ι x * ζ ^ (j : ℕ) := by
    intro j x
    rw [hf]
    dsimp only
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi, ι0]) (by simp)]
    simp
  have hzero : f 0 = 0 := by simp [hf, ι0]
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b => by
    simp [hf, ιadd, add_mul, Finset.sum_add_distrib]
  have hneg : ∀ a, f (-a) = - f a := fun a => by
    simp [hf, ιneg, neg_mul, Finset.sum_neg_distrib]
  have hsc : ∀ c a, f (fun i => c * a i) = ι c * f a := fun c a => by
    simp only [hf, ιmul, Finset.mul_sum, mul_assoc]
  have hz : ∀ a, ∃ b, f b = ζ * f a := by
    intro a
    refine ⟨fun i => a (i - 1), ?_⟩
    rw [hf]
    dsimp only
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin N))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [Fin.val_add, padicAlgCl_pow_mod_of_pow_eq_one ζ N hζ, pow_add, Fin.val_one', padicAlgCl_pow_mod_of_pow_eq_one ζ N hζ]
    ring
  have hzn : ∀ n a, ∃ b, f b = ζ ^ n * f a := by
    intro n
    induction n with
    | zero => intro a; exact ⟨a, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := ih a
      obtain ⟨c, hc⟩ := hz b
      exact ⟨c, by rw [hc, hb, pow_succ]; ring⟩
  have hsum : ∀ (s : Finset (Fin N)) (g : Fin N → PadicAlgCl p), (∀ i, g i ∈ Set.range f) →
      (∑ i ∈ s, g i) ∈ Set.range f := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [hzero]⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨a, ha⟩ := hg i
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + b, by rw [hadd, ha, hb]⟩
  let T : Subring (PadicAlgCl p) :=
    { carrier := Set.range f
      zero_mem' := ⟨0, hzero⟩
      one_mem' := ⟨Pi.single 0 1, by rw [hsingle]; simp [ι1]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, hadd a b⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, hneg a⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        have : f a * f b = ∑ i, ι (a i) * (ζ ^ (i : ℕ) * f b) := by
          rw [hf, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [this]
        refine hsum _ _ fun i => ?_
        obtain ⟨c, hc⟩ := hzn (i : ℕ) b
        exact ⟨fun j => a i * c j, by rw [hsc, hc]⟩ }
  have heq : ((Subring.closure (ι '' Set.univ ∪ {ζ}) : Subring (PadicAlgCl p)) : Set (PadicAlgCl p)) =
      Set.range f := by
    apply Set.Subset.antisymm
    · have : Subring.closure (ι '' Set.univ ∪ {ζ}) ≤ T := by
        rw [Subring.closure_le]
        rintro x (⟨y, -, rfl⟩ | hx)
        · exact ⟨Pi.single 0 y, by rw [hsingle]; simp⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          refine ⟨Pi.single ⟨1 % N, Nat.mod_lt _ hN⟩ 1, ?_⟩
          rw [hsingle, ι1, one_mul]
          exact padicAlgCl_pow_mod_of_pow_eq_one x N hζ 1 |>.trans (pow_one x)
      exact this
    · rintro _ ⟨a, rfl⟩
      refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a i, Set.mem_univ _, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)
  rw [heq]
  exact (isCompact_range hcont).isClosed

end Hzk
end G
end PadicSections
