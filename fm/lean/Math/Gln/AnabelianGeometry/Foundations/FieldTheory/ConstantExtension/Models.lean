import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def IsModel : Prop :=
  IsAlgClosed k1 ∧ IsAlgClosed KK ∧ IsFunField k1 F1 ∧ IsFunField KK F ∧
    IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤ ∧
    ∃ t : F1, Transcendental KK (algebraMap F1 F t)

variable {k1 KK F1 F}

def Over (x : HPlace k1 F1) (V : HPlace KK F) : Prop := V.1.comap (algebraMap F1 F) = x.1

def Off (V : HPlace KK F) : Prop := ∀ a : F1, algebraMap F1 F a ∈ V.1

variable (k1 KK F1 F)

def C1 : Prop :=
  IsModel k1 KK F1 F → (∀ x : HPlace k1 F1, ∃! V : HPlace KK F, Over x V) ∧
    ∀ V : HPlace KK F, Off (F1 := F1) V ∨ ∃ x : HPlace k1 F1, Over x V

def C2 : Prop :=
  IsModel k1 KK F1 F → ∀ e : HPlace k1 F1 → HPlace KK F, (∀ x, Over x (e x)) →
    (∀ D : HDiv k1 F1, FiniteDimensional k1 (LSp D) →
      FiniteDimensional KK (LSp (D.mapDomain e)) ∧
        Module.finrank KK (LSp (D.mapDomain e)) = Module.finrank k1 (LSp D)) ∧
    ∀ g : ℤ, IsGenus k1 F1 g ↔ IsGenus KK F g

def GG : Set (F ≃ₐ[F1] F) :=
  {σ | Set.range (fun c : KK => σ (algebraMap KK F c)) = Set.range (algebraMap KK F)}

variable {k1 KK F1 F}

theorem exists_symm_algebraMap_eq_of_mem_gg {σ : F ≃ₐ[F1] F} (hσ : σ ∈ GG KK F1 F) (c : KK) :
    ∃ c' : KK, σ.symm (algebraMap KK F c) = algebraMap KK F c' := by
  have : algebraMap KK F c ∈ Set.range (fun c : KK => σ (algebraMap KK F c)) := by
    rw [show Set.range (fun c : KK => σ (algebraMap KK F c)) = Set.range (algebraMap KK F) from hσ]
    exact ⟨c, rfl⟩
  obtain ⟨c', hc'⟩ := this
  exact ⟨c', by rw [← hc']; simp⟩

def galoisActPlace (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) : HPlace KK F :=
  ⟨V.1.comap (σ.symm : F →+* F), fun c => by
      obtain ⟨c', hc'⟩ := exists_symm_algebraMap_eq_of_mem_gg hσ c
      show (σ.symm : F →+* F) (algebraMap KK F c) ∈ V.1
      rw [show (σ.symm : F →+* F) (algebraMap KK F c) = σ.symm (algebraMap KK F c) from rfl, hc']
      exact V.2.1 c',
    fun h => V.2.2 (by
      ext a
      simp only [ValuationSubring.mem_top, iff_true]
      have : σ a ∈ V.1.comap (σ.symm : F →+* F) := by rw [h]; exact ValuationSubring.mem_top _
      simpa using this)⟩

variable (k1 KK F1 F)

def C3 : Prop :=
  IsModel k1 KK F1 F → Countable k1 → Uncountable KK →
    (∀ V W : HPlace KK F, Off (F1 := F1) V → Off (F1 := F1) W → ∃ σ, ∃ hσ : σ ∈ GG KK F1 F, galoisActPlace σ hσ V = W) ∧
    ({V : HPlace KK F | Off (F1 := F1) V}.Infinite ∨ {V : HPlace KK F | Off (F1 := F1) V} = ∅)

def C4 : Prop :=
  IsModel k1 KK F1 F → Countable k1 → Uncountable KK →
  ∀ e : HPlace k1 F1 → HPlace KK F, (∀ x, Over x (e x)) →
  ∀ D : HDiv KK F,
    {c : Pic KK F | ∃ σ, ∃ hσ : σ ∈ GG KK F1 F,
      c = QuotientAddGroup.mk (D.mapDomain (galoisActPlace σ hσ))}.Finite →
    ∃ D1 : HDiv k1 F1, D - D1.mapDomain e ∈ Prin KK F

def C6 : Prop :=
  ∀ (k1' KK' F1' F' : Type) [Field k1'] [Field KK'] [Field F1'] [Field F']
    [Algebra k1' KK'] [Algebra k1' F1'] [Algebra KK' F'] [Algebra F1' F'] [Algebra k1' F']
    [IsScalarTower k1' KK' F'] [IsScalarTower k1' F1' F'],
    IsModel k1 KK F1 F → IsModel k1' KK' F1' F' → Countable k1 → Countable k1' →
    Uncountable KK → Cardinal.mk KK = Cardinal.mk KK' →
    ∀ th1 : F1 ≃+* F1',
      Set.range (fun c : k1 => th1 (algebraMap k1 F1 c)) = Set.range (algebraMap k1' F1') →
      ∃ th : F ≃+* F', (∀ a : F1, th (algebraMap F1 F a) = algebraMap F1' F' (th1 a)) ∧
        Set.range (fun c : KK => th (algebraMap KK F c)) = Set.range (algebraMap KK' F')

end UltralimitFunctionField
end G
end PadicSections
