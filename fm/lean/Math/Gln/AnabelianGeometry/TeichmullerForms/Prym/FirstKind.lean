import Gln.AnabelianGeometry.TeichmullerForms.Prym.NodalTorelli
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Local

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Nodal Series WithZero

variable {k E G : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n : ℕ} {X : Gluing k E}
  {j : Coordinate k G n E} {W : Cover G n k} {Λ : Subgroup G} {f : E}

theorem mem_firstKind_iff {x : E} {m : ℕ} :
    f ∈ firstKind k x m ↔ ∀ P : Point k E, f ∈ P.stalk (m * P.ordDiff x) := Submodule.mem_iInf _

theorem mem_firstKind_one_iff {x : E} : f ∈ firstKind k x 1 ↔ ∀ P : Point k E, f ∈ P.stalk (P.ordDiff x) := by
  simp [mem_firstKind_iff]

theorem expand_mem_prymPart_iff : j.expand f ∈ prymPart Λ k _ ↔ f ∈ prymPart Λ k E := by
  simp only [mem_prymPart, ← j.expand_smul, ← map_sum, map_eq_zero_iff _ j.injective]

theorem expand_mem_differentials (h : X.Presents j W) {m : ℕ} (hm : 1 ≤ m) (hf : f ∈ firstKind k j.x m) :
    j.expand f ∈ W.differentials m := by
  rw [mem_firstKind_iff] at hf
  have h₀ (P : Point k E) : P.iteratedResidue j.x m f = 0 :=
    (Point.iteratedResidue_eq_zero_iff j.isNonconstant).2 (Point.coeff_eq_zero (hf P) (by linarith))
  refine (h.mem_differentials hm).2 fun P => ⟨Point.mem_of_le (hf P) ?_, fun _ => by simp [h₀]⟩
  unfold Gluing.canonical
  split_ifs <;> linarith

theorem residue_eq_zero_of_mem_prymPart (hf : f ∈ prymPart Λ k E) {P : Point k E} {γ : G} (hγ : γ ∉ Λ)
    (hP : γ • P = P) : P.residue j.x f = 0 := by
  have (i : ℕ) : P.residue j.x (γ ^ i • f) = P.residue j.x f := by
    have e : γ ^ i • P = P := (MulAction.stabilizer G P).pow_mem hP i
    conv_lhs => rw [← e, Point.smul_residue, j.smul_x, inv_smul_smul]
  simpa [this] using congrArg (P.residue j.x) ((mem_prymPart Λ).1 hf γ hγ)

theorem prymDifferentials_eq_map (h : X.Presents j W) (hΛ : ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b) :
    prymDifferentials Λ W = (firstKind k j.x 1 ⊓ prymPart Λ k E).map j.expand.toLinearMap := by
  refine le_antisymm (fun u hu => ?_) ?_
  · obtain ⟨f, rfl⟩ : ∃ f, j.expand f = u :=
      h.range_eq.ge (W.dualizing_le_fractions (by simpa using hu.1.1))
    have hf := expand_mem_prymPart_iff.1 hu.2
    refine ⟨f, ⟨mem_firstKind_one_iff.2 fun P => ?_, hf⟩, rfl⟩
    have := ((h.mem_differentials le_rfl).1 hu.1 P).1
    by_cases hP : P ∈ X.branches
    · obtain ⟨γ, hγ, e⟩ := hΛ P hP
      by_contra hn
      exact Point.residue_ne_zero j.isNonconstant (Point.valuation_eq_of_notMem
        (by simpa [Gluing.canonical, hP] using this) hn) (residue_eq_zero_of_mem_prymPart hf hγ e)
    · simpa [Gluing.canonical, hP] using this
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨expand_mem_differentials h le_rfl hf.1, expand_mem_prymPart_iff.2 hf.2⟩

theorem mem_stalk_of_isIntegral (hj : j.expand.range = W.fractions) (hf : IsIntegral W.ring (j.expand f))
    {P : Point k E} (hP : j.x ∈ P.stalk 0) : f ∈ P.stalk 0 := by
  let R := P.valuation.integer
  have hR {f : E} : f ∈ P.stalk 0 ↔ f ∈ R := by rw [Point.mem_stalk, exp_zero]; rfl
  obtain ⟨q, hq, e⟩ := hf
  let φ : R →+* Series G n k := (j.expand : E →+* _).comp R.subtype
  have : q.map (algebraMap W.ring (Series G n k)) ∈ Polynomial.lifts φ := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_
    obtain ⟨a, ha⟩ : ∃ a, j.expand a = (q.coeff i).1 :=
      hj.ge (W.dualizing_le_fractions (W.ring_le_dualizing (q.coeff i).2))
    exact ⟨⟨a, hR.1 (j.mem_stalk_of_mem_ring (W := W) (ha ▸ (q.coeff i).2) hP)⟩, by simpa [φ] using ha⟩
  obtain ⟨r, hr, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic this (hq.map _)
  refine hR.2 ((Valuation.integer.integers P.valuation).mem_of_integral ⟨r, hm, j.injective ?_⟩)
  rw [← Polynomial.eval_map, ← hr, Polynomial.eval_map] at e
  rw [map_zero, ← e]
  exact Polynomial.hom_eval₂ r _ (j.expand : E →+* Series G n k) f

theorem residue_mul_eq_zero_of_isIntegral (h : X.Presents j W) (hΛ : ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b) :
    ∀ u ∈ prymDifferentials Λ W, ∀ w ∈ W.fractions, IsIntegral W.ring w → residue (u * w) = 0 := by
  rw [prymDifferentials_eq_map h hΛ]
  rintro _ ⟨f, hf, rfl⟩ w hw hi
  obtain ⟨w, rfl⟩ : ∃ f, j.expand f = w := h.range_eq.ge hw
  simpa using j.residue_expand (f * w) ∅ (by simp) fun P _ hP => Point.residue_eq_zero j.isNonconstant
    (Point.mul_mem (mem_firstKind_one_iff.1 hf.1 P) (mem_stalk_of_isIntegral h.range_eq hi hP))

end MainClauses.AnabelianReciprocity.Forms.Prym
