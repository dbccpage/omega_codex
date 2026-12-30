import Gln.AnabelianGeometry.TeichmullerForms.Prym.FirstKind
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Projector
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalTangent
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.LocalTorelli
open Moduli Nodal Series WithZero MulAction

variable {k E G : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n : ℕ} {X : Gluing k E}
  {j : Coordinate k G n E} {W : Cover G n k} {Δ : Polynomial k} {Λ : Subgroup G}
  {c : Series G n k →ₗ[k] Series G n k}

theorem mittagLeffler_vectorField {x : E} (hx : IsNonconstant k x) (s : Finset (Point k E)) (a : E)
    (h : ∀ q ∈ firstKind k x 2, ∑ P ∈ s, P.residue x (a * q) = 0) :
    ∃ f, (∀ P ∈ s, f - a ∈ P.stalk (-P.ordDiff x)) ∧ ∀ P ∉ s, f ∈ P.stalk (-P.ordDiff x) := by
  classical
  have key (c : Component k E) := (Rigidity.mittagLeffler (hx c) (-Rigidity.canonicalDivisor k (c.restrict x))
    (.indicator (c.part s) fun _ _ => c.restrict a)).2 fun u hu => by
      obtain ⟨q, hq⟩ := exists_restrict_eq (Pi.single (M := fun c : Component k E => c.F) c u)
      have := h q (mem_firstKind_iff.2 fun ⟨c', v⟩ => by
        rcases eq_or_ne c' c with rfl | e
        · simpa [Point.mem_stalk, Point.valuation_apply, hq, Point.ordDiff, two_mul] using hu v
        · exact Point.mem_of_restrict_eq_zero (by simp [hq, e]))
      rw [← sum_part, Fintype.sum_eq_single c fun c' e => by simp [Point.residue, hq, e]] at this
      rw [Finset.sum_subset (Finsupp.support_indicator_subset _ _) fun v _ hv => by
        rw [Finsupp.notMem_support_iff.1 hv, zero_mul, map_zero], ← this]
      exact Finset.sum_congr rfl fun v hv => by simp [Finsupp.indicator_of_mem hv, Point.residue, hq]
  choose u hu using key
  obtain ⟨f, hf⟩ := exists_restrict_eq u
  refine ⟨f, fun ⟨c, v⟩ hP => ?_, fun ⟨c, v⟩ hP => ?_⟩ <;>
    simpa [Point.mem_stalk, Point.valuation_apply, hf, Point.ordDiff, hP] using hu c v

omit [CharZero k] [Fintype G] [SMulCommClass G k E] in
theorem expand_mem_ring (h : X.Presents j W) {w : E} (h₀ : ∀ P : Point k E, j.x ∈ P.stalk 0 → w ∈ P.stalk 0)
    (hb : ∀ b ∈ X.branches, w ∈ b.stalk (-1)) : j.expand w ∈ W.ring := by
  refine (h.mem_ring w).2 fun P hP => X.mem_regular.2 ⟨h₀ P hP, ?_⟩
  by_cases e : X.partner P = P
  · rw [e]
    exact ⟨h₀ P hP, rfl⟩
  have := hb _ ((X.mem_branches (X.partner P)).2 (by simpa using Ne.symm e))
  exact ⟨Point.mem_of_le this,
    (Point.coeff_eq_zero (l := 0) this).trans (Point.coeff_eq_zero (l := 0) (hb _ ((X.mem_branches P).2 e))).symm⟩

theorem exists_local_primitive {P : Point k E} {f : E} (hf : f ∈ P.stalk 0) (m : ℕ) :
    ∃ w ∈ P.stalk (-1), P.diff w - f ∈ P.stalk (-m) := by
  induction m with
  | zero => exact ⟨0, zero_mem _, by simpa using hf⟩
  | succ m ih =>
    obtain ⟨w, hw, h⟩ := ih
    have hm : (1 + m : k) ≠ 0 := by norm_cast; omega
    refine ⟨w - (P.coeff (-m) (P.diff w - f) / (1 + m)) • P.power (-m - 1),
      sub_mem hw (Submodule.smul_mem _ _ (Point.mem_of_le (P.power_mem _))), ?_⟩
    rw [map_sub, Derivation.map_smul, sub_right_comm]
    refine Point.mem_of_coeff (sub_mem h (Submodule.smul_mem _ _
      (Point.mem_of_le (Point.diff_mem (P.power_mem _))))) ?_
    rw [map_sub, map_smul, Point.coeff_diff (f := P.power _)]
    simp [hm]

theorem exists_primitive (h : X.Presents j W) (f : E) {β : E} (hβ : β ∈ firstKind k j.x 1) :
    ∃ w, j.expand w ∈ W.ring ∧
      residue (j.expand f * Series.deriv (j.expand w)) = residue (j.expand f * j.expand β) ∧
      ∀ b ∈ X.branches, b.coeff (-1) w = b.coeff 0 (β * b.diff j.x) := by
  classical
  have hx := j.isNonconstant
  have hβ' (P : Point k E) : β * P.diff j.x ∈ P.stalk 0 :=
    Point.mul_mem (mem_firstKind_one_iff.1 hβ P) (Point.mem_of_valuation (P.valuation_diff hx))
  choose m hm using fun P : Point k E => P.exists_mem_stalk f
  choose a ha ha' using fun P => exists_local_primitive (hβ' P) (m P + 1)
  let s := X.branches ∪ (Filter.eventually_cofinite.1 (eventually_mem_stalk k f)).toFinset
  obtain ⟨w, hw, hw'⟩ := hx.exists_approximation s a fun P => -m P - 2
  have h₁ {P : Point k E} (hP : j.x ∈ P.stalk 0) (hs : P ∈ s) : w ∈ P.stalk (-1) :=
    (Submodule.sub_mem_iff_left _ (ha P)).1 (Point.mem_of_le (hw P hs hP))
  have h₂ {P : Point k E} (hP : j.x ∈ P.stalk 0) (hs : P ∈ s) :
      P.diff w - β * P.diff j.x ∈ P.stalk (-(m P + 1 : ℕ)) := by
    rw [← sub_add_sub_cancel _ (P.diff (a P)), ← map_sub]
    exact add_mem (Point.mem_of_le (Point.diff_mem (hw P hs hP))) (ha' P)
  have h₀ {P : Point k E} (hP : j.x ∈ P.stalk 0) : w ∈ P.stalk 0 := by
    by_cases hs : P ∈ s
    exacts [Point.mem_of_le (h₁ hP hs), hw' P hs hP]
  refine ⟨w, expand_mem_ring h (fun _ => h₀) fun b hb => h₁ (h.finite b hb) (Finset.mem_union_left _ hb), ?_,
    fun b hb => ?_⟩
  · rw [← j.expand_derivation, ← sub_eq_zero, ← map_sub, ← mul_sub, ← map_sub, ← map_mul]
    refine j.residue_expand _ ∅ (by simp) fun P _ hP => ?_
    rw [Point.residue_eq, mul_assoc, sub_mul, P.derivation_mul_diff hx]
    refine Point.coeff_eq_zero (m := 0) ?_
    by_cases hs : P ∈ s
    · exact Point.mul_mem (hm P) (h₂ hP hs)
    · have : f ∈ P.stalk 0 := by_contra fun hf => hs (by simp [s, hf])
      exact Point.mul_mem this (sub_mem (Point.diff_mem_zero (h₀ hP)) (hβ' P))
  · rw [← Point.coeff_congr (l := 0) (h₂ (h.finite b hb) (Finset.mem_union_left _ hb)), Point.coeff_diff]
    simp

variable (W c) in
def stationary : Submodule k (Series G n k) where
  carrier := {α | ∃ f ∈ W.fractions, f ∈ degreeLE G n k 0 ∧
    ∀ w ∈ W.ring, residue (α * c w) = residue (f * Series.deriv w)}
  zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
  add_mem' := fun ⟨f, h₁, h₂, h₃⟩ ⟨f', h₁', h₂', h₃'⟩ =>
    ⟨f + f', add_mem h₁ h₁', add_mem h₂ h₂', fun w hw => by simp [add_mul, h₃ w hw, h₃' w hw]⟩
  smul_mem' a _ := fun ⟨f, h₁, h₂, h₃⟩ =>
    ⟨a • f, Subalgebra.smul_mem _ h₁ a, Submodule.smul_mem _ a h₂, fun w hw => by simp [h₃ w hw]⟩

theorem exists_residue_eq (h : X.Presents j W) {α β : E} (hα : j.expand α ∈ stationary W c)
    (hβ : β ∈ firstKind k j.x 1) (ξ : E) : ∃ w, j.expand w ∈ W.ring ∧
      (∀ b ∈ X.branches, b.coeff (-1) w = b.coeff 0 (β * b.diff j.x)) ∧
      residue (j.expand α * (c (j.expand w) - j.expand ξ * Series.deriv (j.expand w))) =
        -residue (j.expand (ξ * (α * β))) := by
  obtain ⟨f, hf, hd, e⟩ := hα
  obtain ⟨f, rfl⟩ : ∃ a, j.expand a = f := h.range_eq.ge hf
  obtain ⟨w, hw, e', hb⟩ := exists_primitive h (f - α * ξ) hβ
  refine ⟨w, hw, hb, ?_⟩
  have := residue_mul_eq_zero hd (expand_mem_differentials h le_rfl hβ).2 (by simp)
  simp only [map_sub, sub_mul, map_mul, this, mul_assoc] at e'
  rw [mul_sub, map_sub, e _ hw, e', zero_sub, mul_left_comm, map_mul j.expand, map_mul j.expand]

theorem coeff_mul_diff {x α : E} (hx : IsNonconstant k x) {P : Point k E} (hα : α ∈ P.stalk (P.ordDiff x)) :
    P.coeff 0 (α * P.diff x) = P.coeff (P.ordDiff x) α * P.coeff (-P.ordDiff x) (P.diff x) :=
  Point.coeff_mul hα (Point.mem_of_valuation (P.valuation_diff hx))

theorem residue_mul_eq {x α f : E} (hx : IsNonconstant k x) {P : Point k E} (hα : α ∈ P.stalk (P.ordDiff x))
    (hf : f ∈ P.stalk 1) : P.residue x (α * f) = P.coeff 0 (α * P.diff x) * P.coeff 1 f := by
  rw [Point.residue_eq, mul_right_comm]
  exact Point.coeff_mul (Point.mul_mem hα (Point.mem_of_valuation (P.valuation_diff hx))) hf

theorem smul_mem_stalk_ordDiff (γ : G) {α : E} {P : Point k E} {m : ℤ} (hα : α ∈ P.stalk (m * P.ordDiff j.x)) :
    γ • α ∈ (γ • P).stalk (m * (γ • P).ordDiff j.x) := by
  rwa [Point.smul_ordDiff _ _ j.isNonconstant, j.smul_x, Point.mem_smul_stalk, inv_smul_smul]

theorem smul_coeff_mul_diff (γ : G) {α : E} {P : Point k E} (hα : α ∈ P.stalk (P.ordDiff j.x)) :
    (γ • P).coeff ((γ • P).ordDiff j.x) (γ • α) * (γ • P).coeff (-(γ • P).ordDiff j.x) ((γ • P).diff j.x) =
      P.coeff (P.ordDiff j.x) α * P.coeff (-P.ordDiff j.x) (P.diff j.x) *
        (γ • P).coeff (-1) (γ • P.parameter.1) := by
  have hx := j.isNonconstant
  have hα' : γ • α ∈ (γ • P).stalk ((γ • P).ordDiff j.x) := by
    simpa only [one_mul] using smul_mem_stalk_ordDiff (j := j) γ (m := 1) (P := P) (α := α) (by simpa)
  have hp (m : ℤ) : γ • P.power m ∈ (γ • P).stalk m := by simpa using P.power_mem m
  have h₁ := residue_mul_eq hx hα' (hp 1)
  rw [← smul_mul', Point.smul_residue, j.smul_x, inv_smul_smul, residue_mul_eq hx hα (P.power_mem 1),
    Point.coeff_power, ite_eq_left rfl, mul_one] at h₁
  rw [← coeff_mul_diff hx hα, ← coeff_mul_diff hx hα', h₁, mul_assoc, ← Point.power_neg_one,
    ← Point.coeff_mul (r := 0) (hp 1) (hp (-1)), ← smul_mul', Point.power_mul_power]
  simp

theorem smoothing_eq_zero (h : X.Models j W Δ) {H : Subgroup G} {M : ℕ} {χ : H →* Multiplicative (ZMod M)}
    (hχ : IsTorelliCharacter X Λ χ) (hc : W.IsDeformation c) (hs : prymDifferentials Λ W ≤ stationary W c)
    (P : Point k E) : h.smoothing P c = 0 := by
  have hx := j.isNonconstant
  by_cases hP : P ∈ X.branches
  swap
  · simp [h.smoothing_of_notMem hP]
  let d (P : Point k E) := P.coeff (-P.ordDiff j.x) (P.diff j.x)
  have hd (P) : d P ≠ 0 := Point.coeff_ne_zero (P.valuation_diff hx)
  suffices h.smoothing P c * d P * d (X.partner P) = 0 by simpa [hd] using this
  refine hχ.eq_zero hx j.smul_x (fun P => h.smoothing P c * d P * d (X.partner P)) ?_ ?_ P hP
  · intro γ b _ α hα β hβ
    simp only [nodeProduct, h.admissible.partner_smul, d]
    rw [← h.smoothing_smul hc γ b]
    linear_combination h.smoothing (γ • b) c *
      congr($(smul_coeff_mul_diff γ hα) * $(smul_coeff_mul_diff γ hβ))
  intro α hα β hβ h₀
  obtain ⟨ξ, -, hξ⟩ := h.exists_polar hc
  rw [prymDifferentials_eq_map h.toPresents hχ.exists_notMem] at hs
  obtain ⟨w, hw, hb, e⟩ := exists_residue_eq h.toPresents (hs ⟨α, hα, rfl⟩) hβ.1 ξ
  obtain ⟨f, hf, hp⟩ := hξ w hw
  have key (Q : Point k E) (hQ : j.x ∈ Q.stalk 0) : Q.residue j.x (α * (f - ξ * derivation k j.x w)) =
      Q.coeff 0 (α * Q.diff j.x) * (h.smoothing Q c * (X.partner Q).coeff (-1) w) := by
    have := hp Q hQ
    rw [← Point.power_one] at this
    rw [residue_mul_eq hx (mem_firstKind_one_iff.1 hα.1 Q) ((Submodule.sub_mem_iff_left _
      (Submodule.smul_mem _ _ (Q.power_mem 1))).1 (Point.mem_of_le this)), Point.coeff_congr (l := 1) this]
    simp
  rw [h₀, mul_zero, map_zero, map_zero, neg_zero, ← hf, ← j.expand_derivation, ← map_mul, ← map_sub, ← map_mul,
    j.residue_expand _ X.branches h.finite fun Q hQ hQ' => by simp [key Q hQ', h.smoothing_of_notMem hQ]] at e
  refine (Finset.sum_congr rfl fun b hb' => ?_).trans e
  rw [key b (h.finite b hb'), hb _ ((X.mem_branches _).2 (by simpa using ((X.mem_branches b).1 hb').symm)),
    coeff_mul_diff hx (mem_firstKind_one_iff.1 hα.1 _), coeff_mul_diff hx (mem_firstKind_one_iff.1 hβ.1 _)]
  simp only [nodeProduct, d]
  ring

theorem mem_stalk_of_invariant (h : X.IsAdmissible G) {P : Point k E} (hP : j.x ∈ P.stalk 0) {γ : G}
    (hγ : γ ≠ 1) (hγP : γ • P = P) {η : E} (hη : γ • η = η) (h₀ : η ∈ P.stalk (-P.ordDiff j.x)) :
    η ∈ P.stalk (-P.ordDiff j.x - 1) := by
  by_contra hn
  have hv := Point.valuation_eq_of_notMem h₀ hn
  have hy := Point.valuation_sub_eval j.isNonconstant hP
  have hγy : γ • (j.x - algebraMap k E (P.eval j.x)) = j.x - algebraMap k E (P.eval j.x) := by
    rw [smul_sub, j.smul_x, smul_algebraMap]
  generalize j.x - algebraMap k E (P.eval j.x) = y at hy hγy
  have ht : P.parameter * η ∈ P.stalk (-(P.ordDiff j.x + 1)) :=
    Point.mul_mem (Point.mem_of_valuation P.valuation_parameter) h₀
  obtain ⟨a, ha⟩ : ∃ a : k, P.parameter * η - a • y ∈ P.stalk (-P.ordDiff j.x - 2) :=
    ⟨P.coeff (-(P.ordDiff j.x + 1)) (P.parameter * η) / P.coeff (-(P.ordDiff j.x + 1)) y,
      Point.mem_of_coeff (sub_mem ht (Submodule.smul_mem _ _ (Point.mem_of_valuation hy))) (by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (Point.coeff_ne_zero hy), sub_self])⟩
  have ha' : γ • (P.parameter * η - a • y) ∈ (γ • P).stalk (-P.ordDiff j.x - 2) := by
    rwa [Point.mem_smul_stalk, inv_smul_smul]
  rw [hγP, smul_sub, smul_mul', hη, smul_comm, hγy] at ha'
  have := sub_mem ha' ha
  rw [sub_sub_sub_cancel_right, ← sub_mul, Point.mul_mem_iff hv] at this
  exact hγ (h.faithful hγP P.valuation_parameter (Point.mem_of_le this))

theorem exists_vectorField (h : X.Models j W Δ) (hΛ : ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b) (p : Polynomial k)
    (hp : ∀ q ∈ firstKind k j.x 2, (∀ γ : G, γ • q = q) → residue (poly p * j.expand q) = 0) :
    ∃ ξ ∈ degreeLE G n k 2, ∀ w ∈ W.ring, (ξ - poly p) * Series.deriv w ∈ W.ring := by
  classical
  have hx := j.isNonconstant
  have hG : (Fintype.card G : k) ≠ 0 := by simp
  let a := Polynomial.aeval j.x p
  have ha : j.expand a = poly p := by rw [← Polynomial.aeval_algHom_apply, j.expand_x]
  have haG (γ : G) : γ • a = a := j.injective (by rw [j.expand_smul, ha, smul_poly])
  have sum_inv (f : E) (γ : G) : γ • ∑ δ : G, δ • f = ∑ δ : G, δ • f := by
    simp only [Finset.smul_sum, smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft γ) (· • f)
  have sum_mem' (f : E) (m : ℤ) (P : Point k E) (hf : ∀ γ : G, f ∈ (γ • P).stalk (m * (γ • P).ordDiff j.x)) :
      ∑ γ : G, γ • f ∈ P.stalk (m * P.ordDiff j.x) :=
    sum_mem fun γ _ => by simpa only [smul_inv_smul] using smul_mem_stalk_ordDiff γ (hf γ⁻¹)
  let s := {P ∈ (Filter.eventually_cofinite.1 (eventually_ordDiff k j.x)).toFinset | j.x ∈ P.stalk 0}
  have hs {P : Point k E} (hP : P ∉ s) (hP' : j.x ∈ P.stalk 0) : P.ordDiff j.x = 0 := by simpa [s, hP'] using hP
  obtain ⟨f, hf, hf'⟩ := mittagLeffler_vectorField hx s a fun q hq => by
    rw [mem_firstKind_iff] at hq
    rw [← j.residue_expand _ s (by simp [s]) fun P hP hP' => Point.residue_eq_zero hx
      (Point.mul_mem (Point.aeval_mem hP' p) (hq P) (by simp [hs hP hP'])), map_mul, ha]
    have e (γ : G) : residue (poly p * j.expand (γ • q)) = residue (poly p * j.expand q) := by
      rw [← residue_group_smul γ (poly p * j.expand q), smul_mul', smul_poly, j.expand_smul]
    simpa [Finset.mul_sum, e] using hp _ (mem_firstKind_iff.2 fun P => sum_mem' q _ P fun _ => hq _) (sum_inv q)
  let η := (Fintype.card G : k)⁻¹ • ∑ γ : G, γ • (f - a)
  have hη {P : Point k E} (hP : j.x ∈ P.stalk 0) : η ∈ P.stalk (-P.ordDiff j.x) := by
    rw [← neg_one_mul]
    refine Submodule.smul_mem _ _ (sum_mem' _ _ _ fun γ => ?_)
    have hQ : j.x ∈ (γ • P).stalk 0 := by rwa [Point.mem_smul_stalk, j.smul_x]
    rw [neg_one_mul]
    by_cases e : γ • P ∈ s
    exacts [hf _ e, sub_mem (hf' _ e) (Point.mem_of_le (Point.aeval_mem hQ p) (by simp [hs e hQ]))]
  have e : η + a = (Fintype.card G : k)⁻¹ • ∑ γ : G, γ • f := by
    simp only [η, smul_sub, haG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hG, sub_add_cancel]
  refine ⟨j.expand (η + a), fun i => (j.mem_stalk_pole i _ 2).1 ?_, fun w hw => ?_⟩
  · rw [e]
    refine Submodule.smul_mem _ _ (Point.mem_of_le (sum_mem' f (-1) _ fun γ => ?_) (by simp [j.ordDiff_pole]))
    rw [neg_one_mul]
    exact hf' _ (by simp [s, j.smul_pole, Point.mem_iff_le (j.valuation_pole _)])
  obtain ⟨w, rfl⟩ : ∃ a, j.expand a = w := h.range_eq.ge (W.dualizing_le_fractions (W.ring_le_dualizing hw))
  rw [map_add, ha, add_sub_cancel_right, ← j.expand_derivation, ← map_mul]
  have hw' {P : Point k E} (hP : j.x ∈ P.stalk 0) := Point.derivation_mem_ordDiff hx (j.mem_stalk_of_mem_ring hw hP)
  refine expand_mem_ring h.toPresents (fun P hP => Point.mul_mem (hη hP) (hw' hP)) fun b hb => ?_
  obtain ⟨γ, hγ, e⟩ := hΛ b hb
  have hP := h.finite b hb
  exact Point.mul_mem (mem_stalk_of_invariant h.admissible hP (ne_of_mem_of_not_mem Λ.one_mem hγ).symm e
    (by rw [smul_comm, sum_inv]) (hη hP)) (hw' hP)

theorem exists_trivialization (h : X.Models j W Δ) (hΛ : ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b)
    (hq : ∀ q ∈ firstKind k j.x 2, (∀ γ : G, γ • q = q) → j.expand q ∈ prymDifferentials Λ W ^ 2)
    (hc : W.IsDeformation c) (hs : prymDifferentials Λ W ≤ stationary W c) (h₀ : ∀ P, h.smoothing P c = 0) :
    ∃ ξ ∈ degreeLE G n k 2, ∀ w ∈ W.ring, c w + ξ * Series.deriv w ∈ W.ring := by
  obtain ⟨p, hp⟩ := (h.forall_smoothing_eq_zero_iff hc).1 h₀
  obtain ⟨ξ, hξ, e⟩ := exists_vectorField h hΛ p fun q h₁ h₂ => by
    refine (?_ : _ ≤ LinearMap.ker (residue ∘ₗ .mulLeft k (poly p))) (hq q h₁ h₂)
    rw [sq, Submodule.mul_le]
    intro α hα β hβ
    obtain ⟨α, -, rfl⟩ := (prymDifferentials_eq_map h.toPresents hΛ).le hα
    obtain ⟨β, hβ', rfl⟩ := (prymDifferentials_eq_map h.toPresents hΛ).le hβ
    obtain ⟨w, hw, -, e⟩ := exists_residue_eq h.toPresents (hs hα) hβ'.1 (Polynomial.aeval j.x p)
    have hd : j.expand α ∈ W.dualizing := by simpa using hα.1.1
    rw [map_mul j.expand, ← Polynomial.aeval_algHom_apply, j.expand_x, hd _ (hp _ hw)] at e
    simpa using e.symm
  refine ⟨-ξ, neg_mem hξ, fun w hw => ?_⟩
  convert sub_mem (hp w hw) (e w hw) using 1
  ring

omit [IsAlgClosed k] in
theorem le_stationary [Λ.Normal] {A : Type} [CommRing A] [Algebra ℚ A] {W : Cover G n A} {g : ℕ}
    {Δ : Polynomial A} (hW : W.IsStable g Δ) {t : A →+* k} {δ : A →+ k}
    (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b)
    (hc : ∀ w ∈ W.ring, mapCoeff δ w - c (Series.map t w) ∈ (W.map t).ring) (hs : IsStationary Λ W t δ) :
    prymDifferentials Λ (W.map t) ≤ stationary (W.map t) c := by
  have key (u) (hu : u ∈ prymDifferentials Λ W) : Series.map t u ∈ stationary (W.map t) c := by
    obtain ⟨f, hf, hv, -⟩ := hs u hu
    have hu' : u ∈ W.dualizing := by simpa using hu.1.1
    have hv' : mapCoeff δ u - Series.deriv f ∈ (W.map t).dualizing := by simpa using hv.1
    refine ⟨f, hf, fun i l hl => ?_, fun w hw => ?_⟩
    · have := (Submodule.sub_mem_iff_right _ (mapCoeff_mem_degreeLE δ hu.1.2)).1 hv.2 i (l + 1) (by omega)
      simpa [show l ≠ 0 by omega] using this
    refine LinearMap.eqOn_span' (f := residue ∘ₗ .mulLeft k (Series.map t u) ∘ₗ c)
      (g := residue ∘ₗ .mulLeft k f ∘ₗ Series.deriv) ?_ ((W.ring_map t).eq_span.le hw)
    rintro _ ⟨w, hw, rfl⟩
    have h₁ := (W.dualizing_map t).eq_span.ge (Submodule.subset_span ⟨u, hu', rfl⟩) _ (hc w hw)
    have h₂ := hv' _ (W.map_mem t hw)
    have h₃ := residue_mapCoeff δ (u * w)
    have h₄ := residue_deriv (f * Series.map t w)
    rw [hu' w hw, mapCoeff_mul t δ hδ] at h₃
    simp only [Series.deriv_mul, mul_sub, sub_mul, map_sub, map_add, map_zero] at h₁ h₂ h₃ h₄
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    linear_combination h₃ - h₁ - h₂ - h₄
  obtain ⟨a, ha⟩ := exists_isProjector Λ
  let e : Series G n k →ₗ[k] Series G n k := ∑ γ, a γ • DistribSMul.toLinearMap k _ γ
  have he (u) : e u = ∑ γ, a γ • γ • u := by simp only [e, LinearMap.sum_apply]; rfl
  have : (W.map t).differentials 1 ≤ (stationary (W.map t) c).comap e := by
    rw [(hW.differentials_one t).2.2.eq_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hγ (γ : G) : γ • u ∈ W.differentials 1 := by
      have hu' : u ∈ W.dualizing := by simpa using hu.1
      refine ⟨?_, fun i l hl => by simpa using hu.2 _ l hl⟩
      rw [pow_one]
      intro w hw
      rw [← residue_group_smul γ⁻¹, smul_mul', inv_smul_smul, hu' _ (W.smul_mem _ _ hw)]
    simpa [he] using key _ ⟨sum_mem fun γ _ => zsmul_mem (hγ γ) (a γ), ha.sum_mem A u⟩
  intro u hu
  have := this hu.1
  rwa [Submodule.mem_comap, he, (ha.mem_iff k _ u).1 hu.2, ← Nat.cast_smul_eq_nsmul k,
    Submodule.smul_mem_iff _ (by simp)] at this

end MainClauses.AnabelianReciprocity.Forms.Prym.LocalTorelli
