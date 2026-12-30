import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.NonspecialChain

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem isStrictTotalOrder_lex_comap {α β : Type} (rp : α → β) (lb : β → β → Prop) (la : α → α → Prop)
    [IsStrictTotalOrder β lb] [IsStrictTotalOrder α la] :
    IsStrictTotalOrder α (fun a b => lb (rp a) (rp b) ∨ (rp a = rp b ∧ la a b)) := by
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro a b h1 h2
    rcases trichotomous_of lb (rp a) (rp b) with h | h | h
    · exact absurd (Or.inl h) h1
    · rcases trichotomous_of la a b with h' | h' | h'
      · exact absurd (Or.inr ⟨h, h'⟩) h1
      · exact h'
      · exact absurd (Or.inr ⟨h.symm, h'⟩) h2
    · exact absurd (Or.inl h) h2
  · intro a h
    rcases h with h | ⟨-, h⟩
    · exact irrefl_of lb _ h
    · exact irrefl_of la _ h
  · intro a b c h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (trans_of lb h1 h2)
    · exact Or.inl (by rw [← e2]; exact h1)
    · exact Or.inl (by rw [e1]; exact h2)
    · exact Or.inr ⟨e1.trans e2, trans_of la h1 h2⟩

theorem exists_compatible_frames (hGn : PlaceDivisorTowerClause) (hCr : PlaceDivisorNinthStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Φ : C.Frm) (s : Sp Ω)
    (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hOv : s.IsSpecializationOver (k0 K k Ω))
    (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) :
    ∃ (T : C.CurvePlace₂ → C.F) (Ψ Φ₁ : C.Frm),
      (∀ y, T y ∈ C.F₀ ∧ T y ∈ y.1 ∧ B.IsUnif y (T y - algebraMap Ω C.F (C.vl y (T y)))) ∧
      (∀ y, Φ₁.t y = T y - algebraMap Ω C.F (C.vl y (T y))) ∧
      (∀ x, Ψ.t x = T (rp x) - algebraMap Ω C.F (C.vl x (T (rp x)))) ∧
      Ψ.D₀ = Φ.D₀ ∧ Φ₁.D₀ = Φ.D₀ ∧ (∀ a b, Φ₁.lt a b ↔ Φ.lt a b) ∧
      (∀ a b, Ψ.lt a b ↔ Φ.lt (rp a) (rp b) ∨ (rp a = rp b ∧ Φ.lt a b)) := by
  have hG := (hGn p K k Ω hp hU C hC).1
  choose T hT0 hT1 hT2 using hG
  have hcr := hCr p K k Ω hp hU C hC s u rd rp hOv hRj
  have hΨu : ∀ x, B.IsUnif x (T (rp x) - algebraMap Ω C.F (C.vl x (T (rp x)))) := fun x =>
    (hcr x (T (rp x)) (mem_functionsOver_of_mem_baseForm C _ (hT0 _)) (hT1 _) (hT2 _)).1.1
  have := Φ.strictTotalOrder
  exact ⟨T, ⟨fun x => T (rp x) - algebraMap Ω C.F (C.vl x (T (rp x))), hΨu,
      fun a b => Φ.lt (rp a) (rp b) ∨ (rp a = rp b ∧ Φ.lt a b), isStrictTotalOrder_lex_comap rp Φ.lt Φ.lt,
      Φ.D₀, Φ.hdeg, Φ.hℓ⟩,
    ⟨fun y => T y - algebraMap Ω C.F (C.vl y (T y)), hT2, Φ.lt, Φ.strictTotalOrder, Φ.D₀, Φ.hdeg, Φ.hℓ⟩,
    fun y => ⟨hT0 y, hT1 y, hT2 y⟩, fun y => rfl, fun x => rfl, rfl, rfl, fun a b => Iff.rfl,
    fun a b => Iff.rfl⟩

theorem exists_quadratic_of_symmetric_pair_values (hQb : Qb) {ι Ω : Type} [Field Ω] (b : ι → ι → Ωˣ)
    (hb : ∀ V W, b V W = b W V) (z : ι →₀ ℤ) :
    ∃ Q : (ι →₀ ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ Q z = 1 ∧
      ∀ (Z : ι →₀ ℤ) (V : ι), Q (Z - Finsupp.single V 1) * Z.prod (fun W n => b V W ^ n) = Q Z := by
  obtain ⟨Q₀, hQ₀, hr⟩ := hQb ι Ω b hb
  refine ⟨fun D => Q₀ D * (Q₀ z)⁻¹, qd_mul₂ hQ₀ (fun _ _ _ _ => rfl), mul_inv_cancel _,
    fun Z V => ?_⟩
  rw [mul_right_comm, hr]

end PadicSections.G.ThetaVarieties
