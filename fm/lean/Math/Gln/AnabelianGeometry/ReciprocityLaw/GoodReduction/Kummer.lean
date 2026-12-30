import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerDivisors
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerInertia
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerLimit

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open ProPGrothendieck.FW

namespace Kummer
variable {k κ F : Type} [Field k] [Field κ] [Field F] [Algebra κ F] {C : FieldCurve k}
  {i : F →+* C.Ω}

theorem geometric_apply_of_pow_eq_one (s : C.geometric) {z : C.Ω} {n : ℕ} (hn : n ≠ 0)
    (hz : z ^ n = 1) : s.1 z = z :=
  (C.mem_geometric s).1 s.2 z (.of_pow (Nat.pos_of_ne_zero hn) (hz ▸ isAlgebraic_one))

theorem exists_character_of_root {y : C.Ω} {n : ℕ} (hy : y ≠ 0) (hn : n ≠ 0)
    (hfix : ∀ s : C.geometric, s.1 (y ^ n) = y ^ n) :
    ∃ χ : C.geometric →* C.Ωˣ, IsOpen (χ.ker : Set C.geometric) ∧ ∀ s, s.1 y = χ s * y := by
  have key (s t : C.geometric) : s.1 (t.1 y / y) = t.1 y / y :=
    geometric_apply_of_pow_eq_one s hn (by rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero n hy)])
  let χ : C.geometric →* C.Ω :=
    { toFun s := s.1 y / y
      map_one' := div_self hy
      map_mul' s t := by
        rw [← key s t, map_div₀, mul_comm (s.1 y / y), div_mul_div_cancel₀ (by simpa using hy)]
        rfl }
  refine ⟨χ.toHomUnits, ?_, fun s => (div_mul_cancel₀ _ hy).symm⟩
  convert (stabilizer_isOpen_of_isIntegral (K := C.F) y).preimage
    (continuous_subtype_val (p := (· ∈ C.geometric))) using 1
  ext s
  exact Units.ext_iff.trans (div_eq_one_iff_eq hy)

variable [CharZero k]

theorem exists_root_of_character (χ : C.geometric →* C.Ωˣ) (hχ : IsOpen (χ.ker : Set C.geometric)) :
    ∃ (y : C.Ω) (n : ℕ), y ≠ 0 ∧ n ≠ 0 ∧ ∀ s, s.1 y = χ s * y ∧ s.1 (y ^ n) = y ^ n := by
  have : CompactSpace C.geometric := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  have := χ.ker.quotient_finite_of_isOpen hχ
  let := Fintype.ofFinite (C.geometric ⧸ χ.ker)
  let ψ : C.geometric ⧸ χ.ker →* C.Ω := (Units.coeHom _).comp (QuotientGroup.kerLift χ)
  have hψ (q) : ψ q ^ Fintype.card (C.geometric ⧸ χ.ker) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  let H : ClosedSubgroup (C.Ω ≃ₐ[C.F] C.Ω) := ⟨χ.ker.map C.geometric.subtype,
    C.isClosed_geometric.isClosedMap_subtype_val _ (χ.ker.isClosed_of_isOpen hχ)⟩
  let E := IntermediateField.fixedField H.toSubgroup
  have key (s t : C.geometric) : (s : C.geometric ⧸ χ.ker) = t ↔ ∀ z : E, t.1 z = s.1 z := by
    rw [QuotientGroup.eq, ← Subgroup.mem_map_iff_mem C.geometric.subtype_injective]
    exact (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField H) _).symm.trans
      (forall_congr' fun z => s.1.symm_apply_eq)
  let φ (q : C.geometric ⧸ χ.ker) : E →* C.Ω := (q.out.1.toAlgHom.comp E.val).toMonoidHom
  have hφ : Function.Injective φ := fun p q e => by
    simpa using (key p.out q.out).2 (DFunLike.congr_fun e.symm)
  obtain ⟨z, hz⟩ : ∃ z, ∑ q, ψ q⁻¹ * φ q z ≠ 0 := by
    by_contra! hz
    simpa using Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom E C.Ω).comp φ hφ)
      (fun q => ψ q⁻¹) (funext fun z => (Finset.sum_apply _ _ _).trans (hz z)) 1
  have hs (s : C.geometric) : s.1 (∑ q, ψ q⁻¹ * φ q z) = ψ s * ∑ q, ψ q⁻¹ * φ q z := by
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (.mulLeft (s : C.geometric ⧸ χ.ker)) _ _ fun q => ?_
    have e : s.1 (φ q z) = φ (s * q) z := (key (s * q : C.geometric ⧸ χ.ker).out (s * q.out)).1 (by simp) z
    rw [map_mul, geometric_apply_of_pow_eq_one s Fintype.card_ne_zero (hψ _), e, Equiv.coe_mulLeft,
      ← mul_assoc, mul_comm (ψ s), ← map_mul ψ, mul_inv_rev, inv_mul_cancel_right]
  exact ⟨_, Fintype.card (C.geometric ⧸ χ.ker), hz, Fintype.card_ne_zero, fun s =>
    ⟨hs s, by rw [map_pow, hs, mul_pow, hψ, one_mul]⟩⟩

variable [CharZero κ] (h : IsGeometricField C κ i)
include h

theorem Represents.eq_zero_iff_fixed {y : C.Ω} {x : To κ F} (hy : Represents i y x) :
    x = 0 ↔ ∀ s ∈ C.geometric, s y = y :=
  have := isAlgClosed h
  (hy.eq_zero_iff (fn h)).trans (fixed_iff h y).symm

theorem exists_character_of_class (x : To κ F) : ∃ χ : C.geometric →* C.Ωˣ, IsUnramified χ ∧
    ∀ y, Represents i y x → ∀ s, s.1 y = χ s * y := by
  obtain ⟨y, hy⟩ := exists_represents i x
  obtain ⟨n, f, -, hn, hf, ⟨hf₀, -⟩, -⟩ := id hy
  obtain ⟨χ, hopen, hχ⟩ := exists_character_of_root hy.ne_zero hn fun s =>
    hf ▸ (mem_geometric_iff h s).1 s.2 f
  refine ⟨χ, ⟨hopen, fun V hV s hs => ?_⟩, fun z hz s => ?_⟩
  · have e := (inertia_fixes_iff h hn hf₀ hf).2
      ((exists_represents_iff (fn h) hn hf₀ hf).1 ⟨x, hy⟩) V hV s hs
    rwa [hχ, mul_eq_right₀ hy.ne_zero, Units.val_eq_one] at e
  · have e := ((hz.mul hy.inv).eq_zero_iff_fixed h).1 (add_neg_cancel x) s s.2
    rw [← inv_mul_cancel_right₀ hy.ne_zero z, map_mul, e, hχ, mul_left_comm]

theorem exists_class_of_character {χ : C.geometric →* C.Ωˣ} (hχ : IsUnramified χ) :
    ∃ (x : To κ F) (y : C.Ω), Represents i y x ∧ ∀ s, s.1 y = χ s * y := by
  obtain ⟨y, n, hy, hn, hs⟩ := exists_root_of_character χ hχ.1
  obtain ⟨f, hf⟩ := (fixed_iff h (y ^ n)).1 fun s hg => (hs ⟨s, hg⟩).2
  have hf₀ : f ≠ 0 := (map_ne_zero i).1 (hf ▸ pow_ne_zero n hy)
  obtain ⟨x, hx⟩ := (exists_represents_iff (fn h) hn hf₀ hf.symm).2 <|
    (inertia_fixes_iff h hn hf₀ hf.symm).1 fun V hV s hI => by
      rw [(hs ⟨s, C.inertia_subset_geometric hV hI⟩).1, hχ.2 V hV _ hI, Units.val_one, one_mul]
  exact ⟨x, y, hx, fun s => (hs s).1⟩

end Kummer

open Kummer in
theorem kummer : Kummer := by
  intro k κ F _ _ _ _ _ C i ℓ N _ b h hker hrange
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap k C.Ω).injective
  have : CharZero κ := (i.comp (algebraMap κ F)).charZero
  choose c hunr hc using exists_character_of_class h
  choose r hr using exists_represents (κ := κ) i
  have huniq {x y} {χ : C.geometric →* C.Ωˣ} (hy : Represents i y x) (hχ : ∀ s, s.1 y = χ s * y) :
      c x = χ := MonoidHom.ext fun s =>
    Units.ext (mul_right_cancel₀ hy.ne_zero ((hc x y hy s).symm.trans (hχ s)))
  have hadd (x y) : c (x + y) = c x * c y := huniq ((hr x).mul (hr y)) fun s => by
    rw [map_mul, hc x _ (hr x), hc y _ (hr y), mul_mul_mul_comm]
    rfl
  have hinj (x) (hx : c x = 1) : x = 0 := ((hr x).eq_zero_iff_fixed h).2 fun s hs => by
    simpa [hx] using hc x _ (hr x) ⟨s, hs⟩
  obtain ⟨e, he⟩ := exists_equiv_cohomology b hker hrange c hadd hinj fun χ =>
    ⟨fun hχ => (exists_class_of_character h hχ).imp fun _ ⟨_, hy, hs⟩ => huniq hy hs,
      fun ⟨x, hx⟩ => hx ▸ hunr x⟩
  refine ⟨e, fun s t M hs hM v x y hxy => he s.toRingEquiv M x y (fun w => ?_) v⟩
  have ht (a : κ) : t (algebraMap κ F a) ∈ Set.range (algebraMap κ F) :=
    ((isAlgebraic_iff h _).1 (((isAlgebraic_iff h _).2 ⟨a, rfl⟩).algHom
      (s.restrictScalars k).toAlgHom)).imp fun _ e => i.injective (e.trans (hs _).symm)
  have hw : Represents i (s (r (b w))) _ := (hr (b w)).map (s : C.Ω →+* C.Ω) t hs ht (hM w)
  refine mul_right_cancel₀ hw.ne_zero ?_
  rw [← hc _ _ hw, hxy]
  simp [hc _ _ (hr (b w))]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
