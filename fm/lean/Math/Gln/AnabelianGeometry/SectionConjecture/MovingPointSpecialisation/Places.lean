import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
open scoped IntermediateField Classical
open Polynomial

section calculus
variable {L L' L'' M : Type} [Field L] [Field L'] [Field L''] [Field M] {R : Red L L'} {x x' : L} {y y' : L'}

theorem uniq (h : R.Sends x y) (h' : R.Sends x y') : y = y' := h.2.symm.trans h'.2
theorem ex (h : x ∈ R.W) : ∃ y, R.Sends x y := ⟨_, h, rfl⟩
theorem zero : R.Sends 0 0 := ⟨R.W.zero_mem, R.r.map_zero⟩
theorem one : R.Sends 1 1 := ⟨R.W.one_mem, R.r.map_one⟩
theorem add (h : R.Sends x y) (h' : R.Sends x' y') : R.Sends (x + x') (y + y') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'
  exact ⟨add_mem a b, R.r.map_add ⟨x, a⟩ ⟨x', b⟩⟩
theorem sub (h : R.Sends x y) (h' : R.Sends x' y') : R.Sends (x - x') (y - y') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'
  exact ⟨sub_mem a b, R.r.map_sub ⟨x, a⟩ ⟨x', b⟩⟩
theorem mul (h : R.Sends x y) (h' : R.Sends x' y') : R.Sends (x * x') (y * y') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'
  exact ⟨mul_mem a b, R.r.map_mul ⟨x, a⟩ ⟨x', b⟩⟩
theorem sum {ι : Type} (s : Finset ι) {f : ι → L} {g : ι → L'} (h : ∀ i ∈ s, R.Sends (f i) (g i)) :
    R.Sends (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem zero_iff : R.Sends x 0 ↔ x ∈ R.W.nonunits :=
  ⟨fun ⟨a, h⟩ => (R.ker ⟨x, a⟩).1 h, fun h => ⟨R.W.nonunits_subset h, (R.ker ⟨x, _⟩).2 h⟩⟩
theorem ne_zero (h : R.Sends x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl; exact hy (uniq h zero)
theorem inv (h : R.Sends x y) (hy : y ≠ 0) : R.Sends x⁻¹ y⁻¹ := by
  have h1 : x⁻¹ ∈ R.W := by
    by_contra hn
    exact hy (uniq h (zero_iff.2 ((R.W.mem_nonunits_iff_or).2 (Or.inr hn))))
  obtain ⟨z, hz⟩ := ex h1
  have h2 := mul h hz
  rw [mul_inv_cancel₀ (ne_zero h hy)] at h2
  rwa [← eq_inv_of_mul_eq_one_right (uniq h2 one)]
theorem div (h : R.Sends x y) (h' : R.Sends x' y') (hy : y' ≠ 0) : R.Sends (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul h (inv h' hy)

theorem nonunits_comap (W : ValuationSubring L) (i : M →+* L) (a : M) : a ∈ (W.comap i).nonunits ↔ i a ∈ W.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

def pull (R : Red L L') (i : M →+* L) (j : L' →+* L'') : Red M L'' where
  W := R.W.comap i
  r := j.comp (R.r.comp ((i.comp (R.W.comap i).subtype).codRestrict R.W fun a => a.2))
  ker a := by
    rw [nonunits_comap, RingHom.comp_apply, map_eq_zero, RingHom.comp_apply, R.ker]; rfl

theorem pull_sends {i : M →+* L} {j : L' →+* L''} {a : M} {b : L''} :
    (pull R i j).Sends a b ↔ ∃ y, R.Sends (i a) y ∧ j y = b :=
  ⟨fun ⟨h, e⟩ => ⟨_, ⟨h, rfl⟩, e⟩, by rintro ⟨_, ⟨h, rfl⟩, e⟩; exact ⟨h, e⟩⟩

theorem over_of {ρ : Red M L''} {i : M →+* L} {j : L'' →+* L'} (h : ∀ a b, ρ.Sends a b → R.Sends (i a) (j b)) : R.Over ρ i j := by
  refine ⟨?_, h⟩
  ext a
  refine ⟨fun ha => ?_, fun ha => (h _ _ ⟨ha, rfl⟩).1⟩
  by_contra hn
  have h1 := h _ _ (zero_iff.2 ((ρ.W.inv_mem_nonunits_iff).2 (Or.inr hn)))
  rw [map_zero, zero_iff, map_inv₀, ValuationSubring.inv_mem_nonunits_iff] at h1
  rcases h1 with h1 | h1
  · rw [map_eq_zero] at h1; exact hn (h1 ▸ ρ.W.zero_mem)
  · exact h1 ha

theorem W_eq {R' : Red L L'} (h : ∀ a b, R.Sends a b → R'.Sends a b) : R'.W = R.W :=
  (over_of (R := R') (ρ := R) (i := RingHom.id _) (j := RingHom.id _) h).1

theorem factor (hR : Function.Surjective R.r) (Z : Red L L'') (hW : Z.W = R.W) :
    ∃ u : L' →+* L'', ∀ a b, R.Sends a b → Z.Sends a (u b) := by
  obtain ⟨W, r, hk⟩ := Z
  obtain rfl : W = R.W := hW
  refine ⟨R.r.liftOfSurjective hR ⟨r, fun a ha => (hk a).2 ((R.ker a).1 ha)⟩, ?_⟩
  rintro a _ ⟨h, rfl⟩
  exact ⟨h, (R.r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hR) ⟨r, fun a ha => (hk a).2 ((R.ker a).1 ha)⟩ ⟨a, h⟩).symm⟩

theorem hom_of_top (h : R.W = ⊤) : ∃ u : L →+* L', ∀ a, R.Sends a (u a) :=
  ⟨R.r.comp ((RingHom.id L).codRestrict R.W fun _ => h ▸ trivial), fun _ => ⟨h ▸ trivial, rfl⟩⟩

theorem mem_of_isIntegral {B : Type} [CommRing B] [Algebra B L] (W : ValuationSubring L) (h : ∀ b, algebraMap B L b ∈ W)
    (hx : IsIntegral B x) : x ∈ W := by
  let : Algebra B W := ((algebraMap B L).codRestrict W h).toAlgebra
  have : IsScalarTower B W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W) (K := L) hx.tower_top
  exact z.2

theorem ev {k : Type} [Field k] [Algebra k L] (w : Place k L) (h : ∀ x ∈ w.1, ∃ a : k, x - algebraMap k L a ∈ w.1.nonunits) :
    ∃ E : Red L k, E.W = w.1 ∧ ∀ x a, E.Sends x a ↔ x - algebraMap k L a ∈ w.1.nonunits := by
  let c : k →+* w.1 := (algebraMap k L).codRestrict w.1 w.2.mem
  let φ : k →+* IsLocalRing.ResidueField w.1 := (IsLocalRing.residue w.1).comp c
  have key (x : w.1) (a : k) : IsLocalRing.residue w.1 x = φ a ↔ x.1 - algebraMap k L a ∈ w.1.nonunits := by
    rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]; rfl
  have hφ : Function.Bijective φ := ⟨φ.injective, fun q => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
    obtain ⟨a, ha⟩ := h x x.2
    exact ⟨a, ((key x a).2 ha).symm⟩⟩
  have key' (x : w.1) (a : k) : (RingEquiv.ofBijective φ hφ).symm (IsLocalRing.residue w.1 x) = a ↔ x.1 - algebraMap k L a ∈ w.1.nonunits := by
    rw [RingEquiv.symm_apply_eq, ← key]; rfl
  refine ⟨⟨w.1, (RingEquiv.ofBijective φ hφ).symm.toRingHom.comp (IsLocalRing.residue w.1), fun x => ?_⟩, rfl, fun x a => ⟨?_, fun hx => ?_⟩⟩
  · simpa using key' x 0
  · rintro ⟨hx, e⟩; exact (key' ⟨x, hx⟩ a).1 e
  · have : x ∈ w.1 := by simpa using add_mem (w.1.nonunits_subset hx) (w.2.mem a)
    exact ⟨this, (key' ⟨x, this⟩ a).2 hx⟩

theorem isAlgClosed_of_onto [IsAlgClosed L] (hR : Function.Surjective R.r) : IsAlgClosed L' := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_natDegree_eq_and_monic (f := R.r) (p := p) (by
    rw [lifts_iff_coeff_lifts]; exact fun n => hR _) hp
  have h0 : q.degree ≠ 0 := by
    intro h
    have := hi.natDegree_pos
    rw [← hd, natDegree_eq_of_degree_eq_some (n := 0) h] at this
    exact lt_irrefl _ this
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective L (R := R.W) Subtype.val_injective q h0
  have hm : a ∈ R.W := mem_of_isIntegral (B := R.W) R.W (fun b => b.2) ⟨q, hq, ha⟩
  refine ⟨R.r ⟨a, hm⟩, ?_⟩
  have h1 : q.eval ⟨a, hm⟩ = 0 := by
    apply Subtype.val_injective
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := L) (⟨a, hm⟩ : R.W) q
    exact this.symm.trans ha
  rw [eval_map, eval₂_at_apply, h1, map_zero]
end calculus

end SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
