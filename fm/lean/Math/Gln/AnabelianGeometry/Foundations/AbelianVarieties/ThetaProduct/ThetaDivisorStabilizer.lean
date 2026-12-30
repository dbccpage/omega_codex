import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductFixedPoints

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem fx_fst_of_fx_prod (T T' : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (X : (ThetaVarietyData.prod T T').M)
    (hX : (ThetaVarietyData.prod T T').IsFixedOverSubfield L X) : T.IsFixedOverSubfield L X.1 := fun σ hσ => congrArg Prod.fst (hX σ hσ)

theorem fx_snd_of_fx_prod (T T' : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (X : (ThetaVarietyData.prod T T').M)
    (hX : (ThetaVarietyData.prod T T').IsFixedOverSubfield L X) : T'.IsFixedOverSubfield L X.2 := fun σ hσ => congrArg Prod.snd (hX σ hσ)

theorem isRationalPoint_prod_mk (T T' : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (X : T.M) (X' : T'.M)
    (hX : T.IsFixedOverSubfield L X) (hX' : T'.IsFixedOverSubfield L X') : (ThetaVarietyData.prod T T').IsFixedOverSubfield L ((X, X') : T.M × T'.M) :=
  fun σ hσ => Prod.ext (hX σ hσ) (hX' σ hσ)

variable (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
include hT hT'

theorem o6a : ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (ThetaVarietyData.prod T T').IsFixedOverSubfield L X → (ThetaVarietyData.prod T T').ϑ X ∈ L ∧
    ∀ s : Sp Ω, s.IsSpecializationOver L → (ThetaVarietyData.prod T T').red s X = X := by
  intro L hL X hX
  obtain ⟨a1, b1⟩ := hT.o6a L hL X.1 (fx_fst_of_fx_prod T T' L X hX)
  obtain ⟨a2, b2⟩ := hT'.o6a L hL X.2 (fx_snd_of_fx_prod T T' L X hX)
  refine ⟨L.mul_mem a1 a2, fun s hs => ?_⟩
  show ((T.red s X.1, T'.red s X.2) : T.M × T'.M) = X
  rw [b1 s hs, b2 s hs]
  rfl

theorem o6b : ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (ThetaVarietyData.prod T T').fl X ≤ L → ∃ y ∈ (ThetaVarietyData.prod T T').Λ,
    (ThetaVarietyData.prod T T').IsFixedOverSubfield L (X + y) := by
  intro L hL X hX
  obtain ⟨y1, hy1, f1⟩ := hT.o6b L hL X.1 (le_sup_left.trans hX)
  obtain ⟨y2, hy2, f2⟩ := hT'.o6b L hL X.2 (le_sup_right.trans hX)
  exact ⟨((y1, y2) : T.M × T'.M), AddSubgroup.mem_prod.2 ⟨hy1, hy2⟩, isRationalPoint_prod_mk T T' L _ _ f1 f2⟩

theorem o8 : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → (∀ y ∈ (ThetaVarietyData.prod T T').Λ, (ThetaVarietyData.prod T T').red s y ∈ (ThetaVarietyData.prod T T').Λ) ∧
    ∀ X L, IsAlgClosedFiniteTrdeg L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) → (ThetaVarietyData.prod T T').IsFixedOverSubfield L ((ThetaVarietyData.prod T T').red s X) := by
  intro s hs
  obtain ⟨a1, b1⟩ := hT.o8 s hs
  obtain ⟨a2, b2⟩ := hT'.o8 s hs
  refine ⟨fun y hy => ?_, fun X L hL hb => ?_⟩
  · obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hy
    exact AddSubgroup.mem_prod.2 ⟨a1 _ h1, a2 _ h2⟩
  · exact isRationalPoint_prod_mk T T' L _ _ (b1 X.1 L hL hb) (b2 X.2 L hL hb)

theorem o11 : ∀ (F : Finset (ThetaVarietyData.prod T T').M) (N : Finset ℤ), (∀ n ∈ N, ¬ (p : ℤ) ∣ n) →
    ∃ A, (ThetaVarietyData.prod T T').IsFixedOverSubfield (k0 K k Ω) A ∧ ∀ X ∈ F, ∀ n ∈ N, (ThetaVarietyData.prod T T').ϑ (X + n • A) ≠ 0 := by
  intro F N hN
  obtain ⟨A1, f1, n1⟩ := hT.o11 (F.image Prod.fst) N hN
  obtain ⟨A2, f2, n2⟩ := hT'.o11 (F.image Prod.snd) N hN
  refine ⟨((A1, A2) : T.M × T'.M), isRationalPoint_prod_mk T T' _ _ _ f1 f2, fun X hX n hn => ?_⟩
  show T.ϑ (X.1 + n • A1) * T'.ϑ (X.2 + n • A2) ≠ 0
  exact mul_ne_zero (n1 _ (Finset.mem_image_of_mem _ hX) n hn) (n2 _ (Finset.mem_image_of_mem _ hX) n hn)

theorem o9 (hp : p.Prime) : ∀ A, (∀ X, (ThetaVarietyData.prod T T').ϑ (X + A) = 0 ↔ (ThetaVarietyData.prod T T').ϑ X = 0) →
    A ∈ (ThetaVarietyData.prod T T').Λ := by
  intro A hA
  have h1 : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn hd
    rw [Finset.mem_singleton] at hn
    subst hn
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
  obtain ⟨Z1, -, z1⟩ := hT.o11 {0, A.1} {1} h1
  obtain ⟨Z2, -, z2⟩ := hT'.o11 {0, A.2} {1} h1
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, one_smul, zero_add] at z1 z2
  refine AddSubgroup.mem_prod.2 ⟨hT.o9 A.1 fun X => ?_, hT'.o9 A.2 fun X => ?_⟩
  · have := hA ((X, Z2) : T.M × T'.M)
    change T.ϑ (X + A.1) * T'.ϑ (Z2 + A.2) = 0 ↔ T.ϑ X * T'.ϑ Z2 = 0 at this
    rw [add_comm Z2, mul_eq_zero, mul_eq_zero, or_iff_left z2.2, or_iff_left z2.1] at this
    exact this
  · have := hA ((Z1, X) : T.M × T'.M)
    change T.ϑ (Z1 + A.1) * T'.ϑ (X + A.2) = 0 ↔ T.ϑ Z1 * T'.ϑ X = 0 at this
    rw [add_comm Z1, mul_eq_zero, mul_eq_zero, or_iff_right z1.2, or_iff_right z1.1] at this
    exact this

end ThetaProductFixedPoints

end PadicSections.G.ThetaVarieties
