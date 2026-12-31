import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing

theorem exists_derivation {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (h : A →+* R) (P : Ideal A) (ξ : Derivation ℤ A A) (hu : ∀ s ∉ P, IsUnit (h s))
    (hξ : ∀ (k : ℕ) (x : A), h x ∈ maximalIdeal R ^ (k + 1) → h (ξ x) ∈ maximalIdeal R ^ k)
    (dense : ∀ (r : R) (k : ℕ), ∃ s ∉ P, ∃ a, h s * r - h a ∈ maximalIdeal R ^ k) :
    ∃ D : Derivation ℤ R R, ∀ a, D (h a) = h (ξ a) := by
  classical
  set m := maximalIdeal R
  have cancel {s : A} (hs : s ∉ P) {x : R} {k : ℕ} (e : h s * x ∈ m ^ k) : x ∈ m ^ k :=
    (Ideal.unit_mul_mem_iff_mem _ (hu s hs)).1 e
  have indep {r d : R} {k : ℕ} {s a s' a' : A} (hs : s ∉ P) (ha : h s * r - h a ∈ m ^ (k + 1)) (ha' : h s' * r - h a' ∈ m ^ (k + 1))
      (hd : h s * d + h (ξ s) * r - h (ξ a) ∈ m ^ k) : h s' * d + h (ξ s') * r - h (ξ a') ∈ m ^ k := by
    have le : m ^ (k + 1) ≤ m ^ k := Ideal.pow_le_pow_right k.le_succ
    have e : h (s' * a - s * a') ∈ m ^ (k + 1) := by
      have := Ideal.sub_mem _ ((m ^ (k + 1)).mul_mem_left (h s) ha') ((m ^ (k + 1)).mul_mem_left (h s') ha)
      convert this using 1
      simp only [map_sub, map_mul]; ring
    have e' := hξ k _ e
    refine cancel hs ?_
    have := Ideal.add_mem _ (Ideal.add_mem _ ((m ^ k).mul_mem_left (h s') hd) e')
      (Ideal.sub_mem _ ((m ^ k).mul_mem_left (h (ξ s')) (le ha)) ((m ^ k).mul_mem_left (h (ξ s)) (le ha')))
    convert this using 1
    simp only [map_sub, map_mul, map_add, Derivation.map_sub, Derivation.leibniz, smul_eq_mul]; ring
  have exi (r : R) (k : ℕ) : ∃ d, ∀ s ∉ P, ∀ a, h s * r - h a ∈ m ^ (k + 1) → h s * d + h (ξ s) * r - h (ξ a) ∈ m ^ k := by
    obtain ⟨s, hs, a, ha⟩ := dense r (k + 1)
    refine ⟨↑(hu s hs).unit⁻¹ * (h (ξ a) - h (ξ s) * r), fun s' _ a' ha' => indep hs ha ha' ?_⟩
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]; simp
  choose d hd using exi
  have cauchy (r : R) {i j : ℕ} (hij : i ≤ j) : d r i - d r j ∈ m ^ i := by
    obtain ⟨s, hs, a, ha⟩ := dense r (j + 1)
    refine cancel hs ?_
    have := Ideal.sub_mem _ (hd r i s hs a (Ideal.pow_le_pow_right (by omega) ha)) (Ideal.pow_le_pow_right hij (hd r j s hs a ha))
    convert this using 1; ring
  have lim (r : R) : ∃ L, ∀ k, d r k - L ∈ m ^ k := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := m) inferInstance (f := d r) fun {i j} hij => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact cauchy r hij
    exact ⟨L, fun k => by simpa [SModEq.sub_mem] using hL k⟩
  choose D hD using lim
  have spec (r : R) (k : ℕ) {s : A} (hs : s ∉ P) {a : A} (ha : h s * r - h a ∈ m ^ (k + 1)) :
      h s * D r + h (ξ s) * r - h (ξ a) ∈ m ^ k := by
    have := Ideal.sub_mem _ (hd r k s hs a ha) ((m ^ k).mul_mem_left (h s) (hD r k))
    convert this using 1; ring
  have uniq {r e : R} (he : ∀ k, ∃ s ∉ P, ∃ a, h s * r - h a ∈ m ^ (k + 1) ∧ h s * e + h (ξ s) * r - h (ξ a) ∈ m ^ k) : e = D r := by
    refine sub_eq_zero.1 (IsHausdorff.haus (I := m) inferInstance _ fun k => ?_)
    obtain ⟨s, hs, a, ha, h'⟩ := he k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    refine cancel hs ?_
    have := Ideal.sub_mem _ h' (spec r k hs ha)
    convert this using 1; ring
  have unit2 {s s' : A} (hs : s ∉ P) (hs' : s' ∉ P) : IsUnit (h (s * s')) := by rw [map_mul]; exact (hu s hs).mul (hu s' hs')
  have addD (r r' : R) : D (r + r') = D r + D r' := by
    refine (uniq fun k => ?_).symm
    obtain ⟨t, ht, b, hb⟩ := dense (r + r') (k + 1)
    refine ⟨t, ht, b, hb, ?_⟩
    obtain ⟨s, hs, a, ha⟩ := dense r (k + 1)
    obtain ⟨s', hs', a', ha'⟩ := dense r' (k + 1)
    have h1 := spec r k hs ha
    have h2 := spec r' k hs' ha'
    refine (Ideal.unit_mul_mem_iff_mem _ (unit2 hs hs')).1 ?_
    have e : h (t * (a * s' + a' * s) - s * s' * b) ∈ m ^ (k + 1) := by
      have := Ideal.sub_mem _ ((m ^ (k + 1)).mul_mem_left (h (s * s')) hb)
        (Ideal.add_mem _ ((m ^ (k + 1)).mul_mem_left (h (t * s')) ha) ((m ^ (k + 1)).mul_mem_left (h (t * s)) ha'))
      convert this using 1
      simp only [map_sub, map_mul, map_add]; ring
    have le : m ^ (k + 1) ≤ m ^ k := Ideal.pow_le_pow_right k.le_succ
    have := Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ((m ^ k).mul_mem_left (h (t * s')) h1) ((m ^ k).mul_mem_left (h (t * s)) h2)) (hξ k _ e))
        (Ideal.add_mem _ ((m ^ k).mul_mem_left (h (ξ t * s' + t * ξ s')) (le ha)) ((m ^ k).mul_mem_left (h (ξ t * s + t * ξ s)) (le ha'))))
      ((m ^ k).mul_mem_left (h (ξ s * s' + s * ξ s')) (le hb))
    convert this using 1
    simp only [map_sub, map_mul, map_add, Derivation.map_sub, Derivation.map_add, Derivation.leibniz, smul_eq_mul]; ring
  have D1 : D 1 = 0 := by
    refine (uniq fun k => ?_).symm
    obtain ⟨s, hs, -⟩ := dense 1 0
    exact ⟨s, hs, s, by simp, by simp⟩
  refine ⟨.mk' (AddMonoidHom.mk' D addD).toIntLinearMap fun r r' => ?_, fun x => ?_⟩
  · show D (r * r') = r • D r' + r' • D r
    refine (uniq fun k => ?_).symm
    obtain ⟨s, hs, a, ha⟩ := dense r (k + 1)
    obtain ⟨s', hs', a', ha'⟩ := dense r' (k + 1)
    obtain ⟨t, ht, b, hb⟩ := dense (r * r') (k + 1)
    refine ⟨t, ht, b, hb, (Ideal.unit_mul_mem_iff_mem _ (unit2 hs hs')).1 ?_⟩
    have le : m ^ (k + 1) ≤ m ^ k := Ideal.pow_le_pow_right k.le_succ
    have h1 := spec r k hs ha
    have h2 := spec r' k hs' ha'
    have e : h (t * (a * a') - s * s' * b) ∈ m ^ (k + 1) := by
      have := Ideal.sub_mem _ ((m ^ (k + 1)).mul_mem_left (h (s * s')) hb)
        (Ideal.add_mem _ ((m ^ (k + 1)).mul_mem_left (h t * h s' * r') ha) ((m ^ (k + 1)).mul_mem_left (h t * h a) ha'))
      convert this using 1
      simp only [map_sub, map_mul, map_add]; ring
    have := Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hξ k _ e) (Ideal.add_mem _ ((m ^ k).mul_mem_left (h (t * a')) h1) ((m ^ k).mul_mem_left (h (t * a)) h2)))
        (Ideal.add_mem _ ((m ^ k).mul_mem_left (h t * h s * D r + h (ξ t) * h a + h t * h (ξ s) * r) (le ha'))
          ((m ^ k).mul_mem_left (h t * h s' * D r' + h (ξ t) * h s' * r' + h t * h (ξ s') * r') (le ha))))
      ((m ^ k).mul_mem_left (h (ξ s * s' + s * ξ s')) (le hb))
    convert this using 1
    simp only [map_sub, map_mul, map_add, Derivation.map_sub, Derivation.leibniz, smul_eq_mul]; ring
  · show D (h x) = h (ξ x)
    refine (uniq fun k => ?_).symm
    obtain ⟨s, hs, -⟩ := dense 1 0
    refine ⟨s, hs, s * x, by simp, ?_⟩
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul]
    ring_nf; simp

theorem der_eq_zero {A R R' : Type} [CommRing A] [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] [IsHausdorff (maximalIdeal R') R']
    (h : A →+* R) (P : Ideal A) (hu : ∀ s ∉ P, IsUnit (h s)) (dense : ∀ (r : R) (k : ℕ), ∃ s ∉ P, ∃ a, h s * r - h a ∈ maximalIdeal R ^ k)
    (π : R →+* R') [IsLocalHom π] (δ : R →+ R') (hδ : ∀ a b, δ (a * b) = π a * δ b + π b * δ a) (h0 : ∀ a, δ (h a) = 0) : δ = 0 := by
  have lp (k : ℕ) : ∀ r ∈ maximalIdeal R ^ k, π r ∈ maximalIdeal R' ^ k := fun r hr => by
    have := Ideal.mem_map_of_mem π hr
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_comap.2 <| (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit π a hu)) k this
  have low (k : ℕ) : ∀ r ∈ maximalIdeal R ^ (k + 1), δ r ∈ maximalIdeal R' ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun a b ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      rw [hδ]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (lp _ _ ha)) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (by simpa using lp 1 b (by simpa using hb)) (ih a ha)
  ext r
  refine IsHausdorff.haus (I := maximalIdeal R') inferInstance _ fun k => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨s, hs, a, ha⟩ := dense r (k + 1)
  have := low k _ ha
  rw [map_sub, hδ, h0, h0, mul_zero, add_zero, sub_zero] at this
  exact (Ideal.unit_mul_mem_iff_mem _ ((hu s hs).map π)).1 this

def graph {R : Type} [CommRing R] (D : Derivation ℤ R R) : R →+* TrivSqZeroExt R R where
  toFun r := .inl r + .inr (D r)
  map_one' := by simp
  map_mul' r s := by ext <;> simp [mul_comm]
  map_zero' := by simp
  map_add' r s := by ext <;> simp

theorem fst_graph {R : Type} [CommRing R] (D : Derivation ℤ R R) (r : R) : (graph D r).fst = r := by simp [graph]
theorem snd_graph {R : Type} [CommRing R] (D : Derivation ℤ R R) (r : R) : (graph D r).snd = D r := by simp [graph]

attribute [local simp] fst_graph snd_graph

theorem isLocalHom_graph {R : Type} [CommRing R] (D : Derivation ℤ R R) : IsLocalHom (graph D) :=
  ⟨fun r h => by simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 h⟩

theorem isCNL_trivSqZeroExt {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] : ArtinSoluble.CA.IsCNL (TrivSqZeroExt R R) := by
  have : IsLocalRing (TrivSqZeroExt R R) := IsLocalRing.of_nonunits_add fun a b ha hb h => by
    simp only [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha hb h
    rw [TrivSqZeroExt.fst_add] at h
    exact (IsLocalRing.nonunits_add (R := R) ha hb) h
  refine ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing (TrivSqZeroExt.inlHom R R) ?_
  refine RingHom.finite_algebraMap.2 ?_
  exact inferInstanceAs (Module.Finite R (R × R))

end ArtinAllFieldsProofs.DerivationDualNumbers
