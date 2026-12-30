import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density.Magnus

variable {p : ℕ} [Fact p.Prime] {A : Type}

section group
variable [Group A] {f f' : Character p A → PadicAlgCl p}

open Classical in
theorem sum_character [Fintype A] (χ : Character p A) :
    ∑ x, (χ x).val = if χ = 1 then (Nat.card A : PadicAlgCl p) else 0 := by
  split_ifs with h
  · simp [h]
  · exact sum_hom_units_eq_zero ((Units.coeHom _).comp χ) (by simpa [DFunLike.ext_iff] using h)

open Classical in
theorem exists_normElement (U : Subgroup A) [U.Normal] [Finite (A ⧸ U)] :
    ∃ ν : A →₀ ℤ_[p], ∀ t : Character p A, U ≤ t.ker →
      Finsupp.linearCombination ℤ_[p] (fun y => (t y).val) ν =
        if t = 1 then (U.index : PadicAlgCl p) else 0 := by
  have := Fintype.ofFinite (A ⧸ U)
  refine ⟨∑ q : A ⧸ U, .single q.out 1, fun t ht => ?_⟩
  have e (q : A ⧸ U) : t q.out = QuotientGroup.lift U t ht q :=
    congrArg (QuotientGroup.lift U t ht) q.out_eq
  simp only [map_sum, Finsupp.linearCombination_single, one_smul, e, sum_character]
  exact if_congr (by simp [DFunLike.ext_iff, QuotientGroup.forall_mk]) rfl rfl

variable (p A) in
def groupRing : Submodule ℤ_[p] (Character p A → PadicAlgCl p) :=
  .span ℤ_[p] (Set.range fun x χ => (χ x).val)

theorem apply_mem_groupRing (x : A) : (fun χ => (χ x).val) ∈ groupRing p A :=
  Submodule.subset_span ⟨x, rfl⟩

theorem one_mem_groupRing : 1 ∈ groupRing p A := Submodule.subset_span ⟨1, funext fun _ => by simp⟩

theorem mul_mem_groupRing (hf : f ∈ groupRing p A) (hf' : f' ∈ groupRing p A) :
    f * f' ∈ groupRing p A := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul hf hf'))
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  exact ⟨x * y, funext fun _ => by simp⟩

instance instCompactSpaceSubtypeForallCharacterPadicAlgClMemSubmodulePadicIntGroupRingOfFinite [Finite A] : CompactSpace (groupRing p A) :=
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) := continuousSMul_of_algebraMap _ _
    ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)
  isCompact_iff_compactSpace.1 (Submodule.isCompact_of_fg (Submodule.fg_span (Set.finite_range _)))

theorem exists_sum_eq {C : Type} [Group C] [Fintype C] (φ : C →* Character p A)
    (hf : f ∈ groupRing p A) : ∃ z : ℤ_[p], z • (Nat.card C : PadicAlgCl p) = ∑ c, f (φ c) := by
  rw [← Submodule.mem_span_singleton]
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    change ∑ c, (φ.flip x c).val ∈ _
    rw [sum_character]
    split_ifs <;> simp
  | zero => simp
  | add _ _ _ _ h h' => simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_mem h h'
  | smul z _ _ h => simpa only [Pi.smul_apply, Finset.smul_sum] using Submodule.smul_mem _ z h

theorem exists_apply_one_eq (C : Subgroup (Character p A)) [Finite C] (hf : f ∈ groupRing p A)
    (h : ∀ χ ∈ C, χ ≠ 1 → f χ = 0) : ∃ z : ℤ_[p], z • (Nat.card C : PadicAlgCl p) = f 1 :=
  have := Fintype.ofFinite C
  (exists_sum_eq C.subtype hf).imp fun _ hz =>
    hz.trans (Fintype.sum_eq_single 1 fun χ ne => h χ χ.2 (by simpa using ne))

def denominators (f : Character p A → PadicAlgCl p) : Subgroup A where
  carrier := {x | (fun χ => ((χ x).val - 1) * f χ) ∈ groupRing p A}
  one_mem' := by simp [← Pi.zero_def]
  mul_mem' {x y} hx hy := by
    refine Set.mem_of_eq_of_mem (s := (groupRing p A : Set (Character p A → PadicAlgCl p)))
      (funext fun χ => ?_)
      ((groupRing p A).add_mem hx (mul_mem_groupRing (apply_mem_groupRing x) hy))
    simp only [map_mul, Units.val_mul, Pi.add_apply, Pi.mul_apply]
    ring
  inv_mem' {x} hx := by
    refine Set.mem_of_eq_of_mem (s := (groupRing p A : Set (Character p A → PadicAlgCl p)))
      (funext fun χ => ?_) (neg_mem (mul_mem_groupRing (apply_mem_groupRing x⁻¹) hx))
    simp [sub_mul, mul_sub]

theorem mem_denominators {x : A} :
    x ∈ denominators f ↔ (fun χ => ((χ x).val - 1) * f χ) ∈ groupRing p A := Iff.rfl

end group

theorem exists_eq_of_denominators [CommGroup A] [Finite A] {u : Character p A → PadicAlgCl p}
    (hu : ∀ x, x ∈ denominators u) : ∃ f ∈ groupRing p A, ∀ χ ≠ 1, f χ = u χ := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (Character p A)
  choose z hz using fun x : A => exists_sum_eq (.id _) (mem_denominators.1 (hu x⁻¹))
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hz
  refine ⟨∑ x, z x • fun χ => (χ x).val,
    sum_mem fun x _ => Submodule.smul_mem _ _ (apply_mem_groupRing x), fun ψ ne =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := A)).ne') ?_⟩
  calc _ = ∑ x, ∑ χ, (((χ⁻¹ * ψ) x).val - (ψ x).val) * u χ := by
        rw [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.smul_apply, mul_smul_comm, ← smul_mul_assoc, hz, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [MonoidHom.id_apply, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
        ring
    _ = _ := by
        classical
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, Finset.sum_sub_distrib, sum_character]
        simp [ne, inv_mul_eq_one]

end MainClauses.AnabelianReciprocity.ProP.Density.Magnus
