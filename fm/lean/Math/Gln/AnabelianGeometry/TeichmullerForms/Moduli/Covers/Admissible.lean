import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace Covers
variable {W : Cover G n A} {Δ : A[X]} {f g h w : Series G n A}

omit [Fintype G] in
theorem poly_mem_invariants (p : A[X]) : poly p ∈ invariants G n A := fun γ => smul_poly γ p

omit [Fintype G] in
theorem mul_mem_invariants (hf : f ∈ invariants G n A) (hg : g ∈ invariants G n A) :
    f * g ∈ invariants G n A := (FixedPoints.subalgebra A (Series G n A) G).mul_mem hf hg

omit [Fintype G] in
theorem map_mem_invariants (φ : A →+* B) (hf : f ∈ invariants G n A) : Series.map φ f ∈ invariants G n B :=
  fun γ => congrArg (Series.map φ) (hf γ)

theorem sheetTrace_mem_invariants (f : Series G n A) : sheetTrace f ∈ invariants G n A := fun _ => rfl

theorem IsDual.sum_smul_mul {ι : Type} [Fintype ι] {e f : ι → Series G n A} (hd : IsDual e f) :
    ∑ l, (∑ γ : G, γ • e l) * f l = 1 := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact ext_sheet fun i => by simp [isDual_iff.1 hd, Prod.ext_iff]

variable [Algebra ℚ A]

def average : Series G n A →ₗ[A] Series G n A :=
  algebraMap ℚ A (Fintype.card G)⁻¹ • ∑ γ : G, (MulSemiringAction.toAlgHom A (Series G n A) γ).toLinearMap

theorem average_apply (f : Series G n A) :
    average f = algebraMap ℚ A (Fintype.card G)⁻¹ • ∑ γ : G, γ • f := by simp [average]

theorem inv_card_smul_sum {M : Type} [AddCommGroup M] [Module A M] (y : M) :
    algebraMap ℚ A (Fintype.card G)⁻¹ • ∑ _ : G, y = y := by
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul A, smul_smul, ← map_natCast (algebraMap ℚ A), ← map_mul]
  simp

theorem average_eq (hf : f ∈ invariants G n A) : average f = f := by
  simp only [average_apply, mem_invariants.1 hf, inv_card_smul_sum]

theorem average_mem_invariants (f : Series G n A) : average f ∈ invariants G n A :=
  average_apply f ▸ Submodule.smul_mem _ _ fun γ =>
    Finset.smul_sum.trans (Fintype.sum_equiv (.mulLeft γ) _ _ fun _ => smul_smul _ _ _)

theorem average_mul (f : Series G n A) (hg : g ∈ invariants G n A) : average (f * g) = average f * g := by
  simp only [average_apply, smul_mul', mem_invariants.1 hg, smul_mul_assoc, Finset.sum_mul]

theorem average_mem (hw : w ∈ W.ring) : average w ∈ W.ring :=
  average_apply w ▸ W.ring.smul_mem (sum_mem fun γ _ => W.smul_mem γ w hw) _

theorem average_dualizing (hf : f ∈ W.dualizing) : average f ∈ W.dualizing :=
  average_apply f ▸ Submodule.smul_mem _ _ (sum_mem fun γ _ => smul_dualizing γ hf)

theorem map_average [Algebra ℚ B] (φ : A →+* B) (f : Series G n A) :
    Series.map φ (average f) = average (Series.map φ f) := by simp [average_apply]

theorem tracePoly_average (f : Series G n A) : tracePoly (average f) = tracePoly f := by
  have (γ : G) : tracePoly (γ • f) = tracePoly f := by
    ext j
    simp only [coeff_tracePoly]
    exact ((Equiv.mulLeft γ⁻¹).prodCongr (.refl _)).sum_comp (coeff · (-j) f)
  simp only [average_apply, map_smul, map_sum, this, inv_card_smul_sum]

structure IsGenerator (W : Cover G n A) (Δ : A[X]) (h : Series G n A) : Prop where
  mem : h ∈ W.dualizing
  invariant : h ∈ invariants G n A
  dvd_iff : ∀ p, poly p * h ∈ W.ring ↔ Δ ∣ p
  cyclic : ∀ f ∈ W.dualizing, ∃ p, average f - poly p * h ∈ W.ring
  generates : ∀ f ∈ W.dualizing, ∃ w ∈ W.ring, f - w * h ∈ W.ring

theorem exists_isGenerator (H : W.IsAdmissible Δ) : ∃ h, IsGenerator W Δ h := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := H.exists_generator
  refine ⟨h, h1, h2, h3, fun f hf => ?_, h5⟩
  obtain ⟨w, hw, hf⟩ := h5 f hf
  obtain ⟨p, hp⟩ := h4 _ (average_mem hw) (average_mem_invariants w)
  exact ⟨p, by simpa [average_mul w h2, sub_mul] using add_mem (average_mem hf) hp⟩

variable (W h) in
def multiples (N : Submodule A (Series G n A)) : Submodule A (Series G n A) where
  carrier := {f | ∃ w ∈ N, f - w * h ∈ W.ring}
  zero_mem' := ⟨0, N.zero_mem, by simp⟩
  add_mem' := fun ⟨v, hv, h1⟩ ⟨w, hw, h2⟩ => ⟨v + w, add_mem hv hw, by
    rw [add_mul, add_sub_add_comm]; exact add_mem h1 h2⟩
  smul_mem' := fun a _ ⟨w, hw, h1⟩ => ⟨a • w, N.smul_mem a hw, by
    rw [smul_mul_assoc, ← smul_sub]; exact W.ring.smul_mem h1 a⟩

namespace IsGenerator
variable (H : IsGenerator W Δ h)
include H

theorem exists_sub_mul_mem (hw : w ∈ W.ring) (hi : w ∈ invariants G n A) :
    ∃ p, (w - poly p) * h ∈ W.ring := by
  simpa only [average_eq (mul_mem_invariants hi H.invariant), sub_mul] using
    H.cyclic _ (mul_dualizing hw H.mem)

theorem isAdmissible (hΔ : Δ.Monic) : W.IsAdmissible Δ :=
  ⟨hΔ, h, H.mem, H.invariant, H.dvd_iff, fun _ => H.exists_sub_mul_mem, H.generates⟩

theorem mul_mem_ring (hw : w ∈ W.ring) (hh : w * h ∈ W.ring) (hf : f ∈ W.dualizing) : w * f ∈ W.ring := by
  obtain ⟨v, hv, hf⟩ := H.generates f hf
  convert add_mem (mul_mem hw hf) (mul_mem hv hh) using 1
  ring

theorem poly_mul_mem (hf : f ∈ W.dualizing) : poly Δ * f ∈ W.ring :=
  H.mul_mem_ring (W.poly_mem Δ) ((H.dvd_iff Δ).2 dvd_rfl) hf

theorem exists_generators : ∃ (ι : Type) (_ : Fintype ι) (d f : ι → Series G n A) (v : Series G n A),
    (∀ l, d l ∈ W.ring) ∧ (∀ l, d l ∈ invariants G n A) ∧ (∀ l, d l * h ∈ W.ring) ∧
    (∀ l, f l ∈ W.dualizing) ∧ v ∈ W.ring ∧
    ∑ l, d l * f l + v = algebraMap ℚ A (Fintype.card G)⁻¹ • 1 ∧
    ∀ g ∈ invariants G n A, ∑ l, d l * sheetTrace (f l * g) + sheetTrace (v * g) = g := by
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  choose p hp using fun l => H.exists_sub_mul_mem (average_mem (he l)) (average_mem_invariants _)
  have hW (l) : average (e l) - poly (p l) ∈ W.ring := sub_mem (average_mem (he l)) (W.poly_mem _)
  have h1 : ∑ l, (average (e l) - poly (p l)) * f l + ∑ l, poly (p l) * f l =
      algebraMap ℚ A (Fintype.card G)⁻¹ • 1 := by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_add_cancel, average_apply, smul_mul_assoc,
      ← Finset.smul_sum, hd.sum_smul_mul]
  refine ⟨ι, _, _, f, _, hW, fun l => sub_mem (average_mem_invariants _) (poly_mem_invariants _), hp, hf,
    ?_, h1, fun g hg => ?_⟩
  · rw [eq_sub_of_add_eq' h1]
    exact sub_mem (W.ring.smul_mem (one_mem _) _) (sum_mem fun l _ => H.mul_mem_ring (hW l) (hp l) (hf l))
  · simpa only [map_sum, average_mul _ (sheetTrace_mem_invariants _), average_eq hg, Finset.sum_mul,
      mul_assoc, sheetTrace_poly_mul, sub_mul, Finset.sum_sub_distrib, sub_add_cancel] using
      congrArg average (hd g)

theorem sq_mem : poly Δ * h * h ∈ W.ring := by
  obtain ⟨ι, _, d, f, v, -, -, hd, hf, hv, -, key⟩ := H.exists_generators
  have hy := H.poly_mul_mem H.mem
  nth_rw 2 [← key h H.invariant]
  rw [mul_add, Finset.mul_sum]
  refine add_mem (sum_mem fun l _ => ?_) (mul_mem hy (sheetTrace_mem (mul_dualizing hv H.mem)))
  convert mul_mem (hd l) (sheetTrace_mem (dualizing_mul (hf l) hy)) using 1
  rw [mul_left_comm (f l), sheetTrace_poly_mul]
  ring

theorem isCoprime : IsCoprime Δ (tracePoly (poly Δ * h * h)) := by
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  obtain ⟨v, hv, key⟩ : ∃ v ∈ W.ring, ∀ g ∈ W.dualizing,
      average g - poly (tracePoly (g * v)) * h ∈ W.ring := by
    choose p hp using fun l => H.cyclic _ (hf l)
    have hv : ∑ l, poly (p l) * e l ∈ W.ring := sum_mem fun l _ => mul_mem (W.poly_mem _) (he l)
    refine ⟨_, hv, fun g hg => ?_⟩
    rw [← sheetTrace_dualizing (dualizing_mul hg hv), mul_comm g]
    nth_rw 1 [← hd.symm g]
    simp only [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun l _ => ?_
    rw [average_mul _ (sheetTrace_mem_invariants _), mul_assoc, sheetTrace_poly_mul, mul_right_comm,
      ← sub_mul]
    exact mul_mem (hp l) (sheetTrace_mem (mul_dualizing (he l) hg))
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ W.dualizing, v = poly Δ * g := by
    have dvd (l : ι) : Δ ∣ tracePoly (e l * v) := (H.dvd_iff _).1 (by
      simpa using sub_mem (average_mem (he l)) (key _ (W.ring_le_dualizing (he l))))
    choose q hq using dvd
    refine ⟨∑ l, f l * poly (q l), sum_mem fun l _ => dualizing_mul (hf l) (W.poly_mem _), ?_⟩
    simpa only [sheetTrace_dualizing (mul_dualizing (he _) (W.ring_le_dualizing hv)), hq, map_mul,
      Finset.mul_sum, mul_left_comm] using (hd.symm v).symm
  obtain ⟨q, hq⟩ : Δ ∣ 1 - tracePoly (h * (poly Δ * g)) := (H.dvd_iff _).1 (by
    simpa [sub_mul, average_eq H.invariant] using key h H.mem)
  obtain ⟨p, hp⟩ := H.cyclic g hg
  have e : average (h * (poly Δ * g)) =
      poly Δ * ((average g - poly p * h) * h) + poly p * (poly Δ * h * h) := by
    rw [← mul_assoc, mul_comm, average_mul _ (mul_mem_invariants H.invariant (poly_mem_invariants Δ))]
    ring
  rw [← tracePoly_average, e, map_add, tracePoly_poly_mul (mul_dualizing hp H.mem),
    tracePoly_poly_mul (W.ring_le_dualizing H.sq_mem)] at hq
  exact ⟨q + tracePoly ((average g - poly p * h) * h), p, by linear_combination -hq⟩

theorem ring_le_mul_div : W.ring.toSubmodule ≤ W.dualizing * (W.ring.toSubmodule / W.dualizing) := by
  set J := W.dualizing * (W.ring.toSubmodule / W.dualizing)
  have hJ {d f} (hd : d ∈ W.ring) (hh : d * h ∈ W.ring) (hf : f ∈ W.dualizing) : d * f ∈ J :=
    Submodule.mul_mem_mul_rev hf (Submodule.mem_div_iff_forall_mul_mem.2 fun _ => H.mul_mem_ring hd hh)
  have hmul {w j} (hw : w ∈ W.ring) (hj : j ∈ J) : w * j ∈ J :=
    Submodule.mul_le (P := J.comap (LinearMap.mulLeft A w)) |>.2 (fun f hf d hd => by
      simpa [mul_assoc] using Submodule.mul_mem_mul (mul_dualizing hw hf) hd) hj
  have tr {f w} (hf : f ∈ W.dualizing) (hw : w ∈ W.ring) : sheetTrace (f * w) ∈ W.ring :=
    sheetTrace_mem (dualizing_mul hf hw)
  have hy := H.poly_mul_mem H.mem
  have hz := H.sq_mem
  have hΔ {w} (hw : w ∈ W.ring) : poly Δ * w ∈ J := hJ (W.poly_mem Δ) hy (W.ring_le_dualizing hw)
  suffices hu : sheetTrace (poly Δ * h * h) ∈ J by
    obtain ⟨a, b, hab⟩ := H.isCoprime
    rw [sheetTrace_dualizing (W.ring_le_dualizing hz)] at hu
    intro w hw
    have := hmul hw (add_mem (hΔ (W.poly_mem a)) (hmul (W.poly_mem b) hu))
    rwa [← map_mul, ← map_mul, ← map_add, mul_comm Δ, hab, map_one, mul_one] at this
  obtain ⟨ι, _, d, f, v, hW, hi, hd, hf, hv, h1, key⟩ := H.exists_generators
  rw [← J.smul_mem_iff_of_isUnit ((IsUnit.mk0 (Fintype.card G : ℚ)⁻¹ (by simp)).map (algebraMap ℚ A)),
    ← map_smul, ← smul_one_mul, ← h1, add_mul, Finset.sum_mul, map_add, map_sum]
  refine add_mem (sum_mem fun l _ => ?_) ?_
  · obtain ⟨p, hp⟩ := H.exists_sub_mul_mem (hd l) (mul_mem_invariants (hi l) H.invariant)
    rw [show d l * f l * (poly Δ * h * h) =
      poly Δ * (f l * ((d l * h - poly p) * h)) + poly p * (f l * (poly Δ * h)) by ring,
      map_add, sheetTrace_poly_mul, sheetTrace_poly_mul, mul_comm (poly p)]
    refine add_mem (hΔ (tr (hf l) hp)) (hmul (tr (hf l) hy) ?_)
    simpa using sub_mem (hJ (hW l) (hd l) H.mem)
      (hJ (sub_mem (hd l) (W.poly_mem p)) hp (W.ring_le_dualizing W.ring.one_mem))
  · rw [eq_sub_of_add_eq' (key _
      (mul_mem_invariants (mul_mem_invariants (poly_mem_invariants Δ) H.invariant) H.invariant))]
    exact sub_mem (hJ hy hz H.mem)
      (sum_mem fun l _ => hJ (hW l) (hd l) (W.ring_le_dualizing (tr (hf l) hz)))

theorem map [Algebra ℚ B] (φ : A →+* B) : IsGenerator (W.map φ) (Δ.map φ) (Series.map φ h) where
  mem := map_dualizing φ H.mem
  invariant := map_mem_invariants φ H.invariant
  dvd_iff p := by
    constructor
    · refine fun hp => (H.isCoprime.map (mapRingHom φ)).dvd_of_dvd_mul_right
        ⟨tracePoly (poly p * Series.map φ h * Series.map φ h), ?_⟩
      rw [← tracePoly_poly_mul (mul_dualizing hp (map_dualizing φ H.mem)), coe_mapRingHom, ← tracePoly_map,
        ← tracePoly_poly_mul (map_dualizing φ (W.ring_le_dualizing H.sq_mem))]
      exact congrArg _ (by simp only [map_mul, map_poly]; ring)
    · rintro ⟨q, rfl⟩
      rw [map_mul, mul_right_comm, ← map_poly, ← map_mul]
      exact mul_mem (W.map_mem φ (H.poly_mul_mem H.mem)) (Cover.poly_mem _ q)
  cyclic f hf := by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := apply_mem (W.dualizing_map φ) average
      (multiples (W.map φ) (Series.map φ h) (LinearMap.range poly.toLinearMap)) (fun f hf =>
        let ⟨p, hp⟩ := H.cyclic f hf
        ⟨_, ⟨p.map φ, rfl⟩, by simpa [map_average, map_poly] using W.map_mem φ hp⟩) hf
    exact ⟨p, hp⟩
  generates _ := apply_mem (W.dualizing_map φ) .id
    (multiples (W.map φ) (Series.map φ h) (W.map φ).ring.toSubmodule) fun f hf =>
      let ⟨w, hw, hf⟩ := H.generates f hf
      ⟨_, W.map_mem φ hw, by simpa using W.map_mem φ hf⟩

end IsGenerator

omit [Algebra ℚ A] in
theorem map_span_derivatives (φ : A →+* B) (Δ : A[X]) :
    (Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative}).map (mapRingHom φ) =
      Ideal.span {Δ.map φ, (Δ.map φ).derivative, (Δ.map φ).derivative.derivative} := by
  simp [Ideal.map_span, Set.image_insert_eq]

end Covers

namespace Cover
open Covers
variable {W : Cover G n A} (φ : A →+* B) [Algebra ℚ A] {g : ℕ} {Δ : A[X]}

theorem IsAdmissible.map (h : W.IsAdmissible Δ) : (W.map φ).IsAdmissible (Δ.map φ) := by
  let _ := (φ.comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨_, H⟩ := exists_isGenerator h
  exact (H.map φ).isAdmissible (h.monic.map φ)

theorem IsAdmissible.unique {Δ' : A[X]} (h : W.IsAdmissible Δ) (h' : W.IsAdmissible Δ') : Δ = Δ' := by
  obtain ⟨_, H⟩ := exists_isGenerator h
  obtain ⟨_, H'⟩ := exists_isGenerator h'
  nontriviality A
  exact eq_of_monic_of_dvd_of_natDegree_le h'.monic h.monic ((H'.dvd_iff _).1 (H.poly_mul_mem H'.mem))
    (not_lt.1 fun hlt => h.monic.not_dvd_of_natDegree_lt h'.monic.ne_zero hlt
      ((H.dvd_iff _).1 (H'.poly_mul_mem H.mem)))

theorem IsAdmissible.dualizing_mul_div (h : W.IsAdmissible Δ) :
    W.dualizing * (W.ring.toSubmodule / W.dualizing) = W.ring.toSubmodule := by
  obtain ⟨_, H⟩ := exists_isGenerator h
  exact le_antisymm (by rw [mul_comm, ← Submodule.le_div_iff_mul_le]) H.ring_le_mul_div

theorem IsAdmissible.poly_mul_mem (h : W.IsAdmissible Δ) {q : Series G n A} (hq : q ∈ W.dualizing ^ 2) :
    poly Δ * q ∈ W.ring := by
  obtain ⟨_, H⟩ := exists_isGenerator h
  rw [pow_two] at hq
  refine Submodule.mul_induction_on hq (fun f hf f' hf' => ?_) fun _ _ h h' => by
    rw [mul_add]; exact add_mem h h'
  rw [← mul_assoc]
  refine H.mul_mem_ring (H.poly_mul_mem hf) ?_ hf'
  rw [mul_right_comm]
  exact H.mul_mem_ring (H.poly_mul_mem H.mem) H.sq_mem hf

theorem IsStable.map [Nontrivial B] (h : W.IsStable g Δ) : (W.map φ).IsStable g (Δ.map φ) where
  toIsAdmissible := h.toIsAdmissible.map φ
  natDegree := by rw [h.monic.natDegree_map, h.natDegree]
  nodal := by rw [← map_span_derivatives, h.nodal, Ideal.map_top]
  pos := h.pos
  connected K _ t := W.map_map φ t ▸ h.connected K _
  nonspecial K _ t := W.map_map φ t ▸ h.nonspecial K _
  vectorField K _ t := W.map_map φ t ▸ h.vectorField K _

theorem IsSmooth.map [Nontrivial B] (h : W.IsSmooth g) : (W.map φ).IsSmooth g :=
  let ⟨_, h, hs⟩ := h
  ⟨_, h.map φ, hs.map⟩

end Cover

end MainClauses.AnabelianReciprocity.Forms.Moduli
