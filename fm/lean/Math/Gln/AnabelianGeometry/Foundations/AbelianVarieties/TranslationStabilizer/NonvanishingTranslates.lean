import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.FieldEnlargement

noncomputable section

open Classical

namespace PadicSections.G.ThetaSectionTranslateProduct

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem exists_closed_extension_forall_isRationalPoint (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (F : Finset T.M) :
    ∃ L2 : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L2 ∧ L ≤ L2 ∧ ∀ X ∈ F, T.IsFixedOverSubfield L2 X := by
  refine Finset.induction_on F ⟨L, hL, le_rfl, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨L2, hL2, hle, hs⟩ := ih
  obtain ⟨L3, hL3, hle3, ha⟩ := ThetaSectionValuesAtFixedPoints.exists_closed_extension_isRationalPoint hp hU T hT L2 hL2 a
  refine ⟨L3, hL3, hle.trans hle3, ?_⟩
  intro X hX
  rcases Finset.mem_insert.1 hX with rfl | hX
  · exact ha
  · exact fun σ hσ => hs X hX σ (fun c hc => hσ c (hle3 hc))

theorem exists_prod_translates_mem_sections (hS0a : S0a) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω}
    (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L n A) (F : Finset T.M)
    (hF : ∀ X ∈ F, T.IsFixedOverSubfield L X) :
    ∃ (N : ℕ) (A2 : T.M), 2 ≤ N ∧ T.IsFixedOverSubfield L A2 ∧
      (fun Z => f Z * ∏ X ∈ F, f (Z + X)) ∈ T.Sec L N A2 := by
  have cS := hS0c p K k Ω hp hU h T hT L hL
  have aS := hS0a p K k Ω hp hU h T hT L hL
  have hfx : ∀ {X Y : T.M}, T.IsFixedOverSubfield L X → T.IsFixedOverSubfield L Y → T.IsFixedOverSubfield L (X + Y) :=
    fun hX hY σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]
  have hfs : ∀ {X : T.M}, T.IsFixedOverSubfield L X → ∀ m : ℕ, T.IsFixedOverSubfield L (m • X) :=
    fun hX m σ hσ => by rw [smul_comm, hX σ hσ]
  revert hF
  refine Finset.induction_on F ?_ ?_
  · intro _
    refine ⟨n, A, hn, hA, ?_⟩
    simp only [Finset.prod_empty, mul_one]
    exact hf
  · intro a s ha ih hF'
    obtain ⟨N, A2, hN, hA2, hs⟩ := ih (fun X hX => hF' X (Finset.mem_insert_of_mem hX))
    have ha' := hF' a (Finset.mem_insert_self a s)
    have tr := (cS.1 n A a f hn hA ha' hf).1
    have pr := aS.2.1 N n A2 (A + n • a) _ _ hN hn hA2 (hfx hA (hfs ha' n)) hs tr
    refine ⟨N + n, A2 + (A + n • a), by omega, hfx hA2 (hfx hA (hfs ha' n)), ?_⟩
    convert pr using 1
    funext Z
    simp only [Finset.prod_insert ha, Pi.mul_apply]
    ring

theorem exists_prod_translates_ne_zero (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω}
    (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L n A) (hf0 : f ≠ 0) (F : Finset T.M)
    (hF : ∀ X ∈ F, T.IsFixedOverSubfield L X) : ∃ Z, f Z * ∏ X ∈ F, f (Z + X) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := hT.o6c L hL
  obtain ⟨X0, hX0⟩ : ∃ X0, f X0 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf0 (funext hc)
  refine ⟨Z, mul_ne_zero ((hS0b p K k Ω hp hU h T hT L hL n A f hn hA hf).1 hf0 Z hZ) ?_⟩
  rw [Finset.prod_ne_zero_iff]
  intro X hX
  have tr := ((hS0c p K k Ω hp hU h T hT L hL).1 n A X f hn hA (hF X hX) hf).1
  have hA' : T.IsFixedOverSubfield L (A + n • X) := fun σ hσ => by rw [smul_add, smul_comm, hA σ hσ, hF X hX σ hσ]
  have hne : (fun Y => f (Y + X)) ≠ 0 := by
    intro h0
    have := congrFun h0 (X0 - X)
    simp only [sub_add_cancel, Pi.zero_apply] at this
    exact hX0 this
  exact (hS0b p K k Ω hp hU h T hT L hL n _ _ hn hA' tr).1 hne Z hZ

end PadicSections.G.ThetaSectionTranslateProduct
