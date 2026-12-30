import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def Api_Persist6 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (E' F' : Type u) [Field E'] [Field F'] [Algebra E E'] [Algebra E F'] [Algebra E' F']
    [Algebra F F'] [IsScalarTower E E' F'] [IsScalarTower E F F'] (O' : ValuationSubring E'),
    PerfectField (IsLocalRing.ResidueField O) → IsConstantFieldExtension E F E' F' →
    (∀ c : E, algebraMap E E' c ∈ O' ↔ c ∈ O) → ∀ G : GoodRed E O F Fb, G.NoDefect →
    ∃ (Fb' : Type u) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField O') Fb')
      (G' : GoodRed E' O' F' Fb') (ι : Fb →+* Fb'), G'.NoDefect ∧
      (∀ x : F, G.NoDefectBy x → G'.NoDefectBy (algebraMap F F' x)) ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField O') (Set.range ι) = ⊤ ∧
      (∀ f : F, algebraMap F F' f ∈ G'.A ↔ f ∈ G.A) ∧
      (∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f)) ∧
      G'.genus = G.genus ∧
      ((∀ c : O', ∃ p : Polynomial O, p.Monic ∧
          O'.valuation (p.eval₂ ((algebraMap E E').comp (algebraMap O E)) (c : E')) < 1) →
        ∀ B : ValuationSubring F', (∀ f : F, algebraMap F F' f ∈ B ↔ f ∈ G.A) →
          (∀ c : E', algebraMap E' F' c ∈ B ↔ c ∈ O') → B = G'.A) ∧
      ∀ (V : HPlace E F) (V' : HPlace E' F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O') Fb'), V.deg = 1 →
        V'.1.comap (algebraMap F F') = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1


def GoodReductionAlmostAllNumberField : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → (∃ V : HPlace L FL, V.deg = 1) → ∀ T : Finset FL, (0 : FL) ∉ T →
    {O : ValuationSubring L | O ≠ ⊤ ∧ ¬ ∃ (Fb : Type u) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed L O FL Fb),
        (∃ x : FL, G.NoDefectBy x) ∧ ∀ f ∈ T, f ∈ G.A ∧ G.A.valuation f = 1}.Finite

def ValuationComapNumberField : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (E : Type u) [Field E] [Algebra L E],
    Algebra.IsAlgebraic L E → ∀ O : ValuationSubring E, O ≠ ⊤ →
    O.comap (algebraMap L E) ≠ ⊤ ∧
    PerfectField (IsLocalRing.ResidueField (O.comap (algebraMap L E))) ∧
    ringChar (IsLocalRing.ResidueField (O.comap (algebraMap L E))) =
      ringChar (IsLocalRing.ResidueField O) ∧
    ∀ c : O, ∃ p : Polynomial (O.comap (algebraMap L E)), p.Monic ∧
      O.valuation (p.eval₂ ((algebraMap L E).comp (algebraMap (O.comap (algebraMap L E)) L))
        (c : E)) < 1

theorem almostAll_goodReduction_of_numberField (hP : Api_Persist6.{u}) (hB : GoodReductionAlmostAllNumberField.{u}) (hC : ValuationComapNumberField.{u}) :
    Api_AlmostAll6.{u} := by
  intro L _ _ FL _ _ E _ _ F _ _ _ _ halg hfun hext hagree hpt T hT
  let _ : Algebra L F := ((algebraMap E F).comp (algebraMap L E)).toAlgebra
  have : IsScalarTower L E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower L FL F := IsScalarTower.of_algebraMap_eq (fun c => (hagree c).symm)
  have hfin := hB L FL hfun hpt T hT
  refine ⟨hfin.toFinset.image (fun O : ValuationSubring L => ringChar (IsLocalRing.ResidueField O)), ?_⟩
  intro O hO hS
  obtain ⟨hOL, hperf, hchar, hres⟩ := hC L E halg O hO
  have hgood : ∃ (Fb : Type u) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField (O.comap (algebraMap L E))) Fb)
      (G : GoodRed L (O.comap (algebraMap L E)) FL Fb),
        (∃ x : FL, G.NoDefectBy x) ∧ ∀ f ∈ T, f ∈ G.A ∧ G.A.valuation f = 1 := by
    by_contra hn
    apply hS
    rw [Finset.mem_image]
    exact ⟨O.comap (algebraMap L E), (Set.Finite.mem_toFinset _).2 ⟨hOL, hn⟩, hchar⟩
  obtain ⟨Fb, _, _, G, ⟨x, hx⟩, hTu⟩ := hgood
  obtain ⟨Fb', _, _, G', ι, -, hwit, hgen, hA, hred, -, huniq, -⟩ :=
    hP L (O.comap (algebraMap L E)) FL Fb E F O hperf hext
      (fun _ => ValuationSubring.mem_comap.symm) G ⟨x, hx⟩
  refine ⟨Fb', ‹_›, ‹_›, G', ⟨x, hwit x hx⟩, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hfA, hfv⟩ := hTu f hf
    have hf0 : f ≠ 0 := fun h => hT (h ▸ hf)
    have h1 : algebraMap FL F f ∈ G'.A := (hA f).2 hfA
    have hinv : f⁻¹ ∈ G.A :=
      (G.A.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hfv, inv_one]))
    have h2 : (algebraMap FL F f)⁻¹ ∈ G'.A := by
      rw [← map_inv₀]
      exact (hA _).2 hinv
    have hne : algebraMap FL F f ≠ 0 := by simpa using (algebraMap FL F).injective.ne hf0
    have hu : IsUnit (⟨algebraMap FL F f, h1⟩ : G'.A) :=
      ⟨⟨_, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
    exact ⟨h1, (G'.A.valuation_eq_one_iff _).1 hu⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    obtain ⟨⟨f, hf⟩, rfl⟩ := G.res_surj b
    apply IntermediateField.subset_adjoin
    exact ⟨algebraMap FL F f, ⟨⟨f, rfl⟩, (hA f).2 hf⟩, by rw [hred f hf, Defs_red_mem G hf]⟩
  · intro B hBE hBF
    exact huniq hres B (fun f => (hBF f).trans (hA f)) hBE

end V
end PadicSections
