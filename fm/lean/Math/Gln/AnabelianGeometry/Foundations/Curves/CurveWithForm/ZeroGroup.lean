import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def ZeroGroupDatum : ThetaVarietyData K Ω where
  M := PUnit
  Λ := ⊤
  ϑ := fun _ => 1
  c := fun _ => 1
  χ := 0
  fl := fun _ => ⊥
  red := fun _ => 0

def TrivialPlace : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => IsUnit.of_mul_eq_one ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩
    (Subtype.ext (by
      change (a : Ω) * (a : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ ha.ne_zero))⟩

theorem trivialPlace_to (a : Ω) : (TrivialPlace : Sp Ω).SpecializesTo₂ a a := ⟨ValuationSubring.mem_top _, rfl⟩

theorem trdeg_bot : Algebra.trdeg K (⊥ : IntermediateField K Ω) = 0 :=
  trdeg_eq_zero


instance subsingleton_zeroGroupDatum : Subsingleton (ZeroGroupDatum : ThetaVarietyData K Ω).M := inferInstanceAs (Subsingleton PUnit)

theorem zero_group_datum_admissible (p : ℕ) (hp : p.Prime) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) : (ZeroGroupDatum : ThetaVarietyData K Ω).IsThetaVariety p k 0 := by
  have _hp : p.Prime := hp
  have : IsAlgClosed Ω := hU.2.2.1
  have hbot : ∀ (L : IntermediateField K Ω), ∀ a ∈ (⊥ : IntermediateField K Ω), a ∈ L :=
    fun L a ha => (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ha
  refine
    { o1 := ?_, o2 := ?_, o3 := ?_, o4 := ?_, o5a := ?_, o5b := ?_, o5c := ?_, o5d := ?_,
      o5e := ?_, o5f := ?_, o5g := ?_, o5h := ?_, o6a := ?_, o6b := ?_, o6c := ?_, o6d := ?_,
      o7 := ?_, o8 := ?_, o9 := ?_, o10 := ?_, o11 := ?_, o12 := ?_, o13 := ?_ }
  · intro X y; simp [ZeroGroupDatum, ThetaVarietyData.χv]; rfl
  · intro y y'; exact ⟨rfl, by simp [ZeroGroupDatum]; rfl⟩
  · exact ⟨1, fun X => by simp [ZeroGroupDatum]⟩
  · intro σ
    refine ⟨fun _ _ => trivial, fun X => ?_, 1, fun x a b c => by simp, fun X => by simp [ZeroGroupDatum]⟩
    simp [ZeroGroupDatum, IntermediateField.map_bot]
  · intro X; exact IntermediateField.fg_bot
  · intro X
    show Algebra.trdeg K (⊥ : IntermediateField K Ω) ≤ ((0 : ℕ) : Cardinal)
    rw [trdeg_bot]; simp
  · intro y _; rfl
  · intro X Y; exact bot_le
  · intro X σ _; trivial
  · intro X σ _ a ha
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 ha
    exact σ.commutes r
  · intro X L _; exact ⟨0, bot_le⟩
  · intro X
    refine ⟨algebraicClosure K Ω, ⟨?_, ?_⟩, fun σ _ => Subsingleton.elim _ _⟩
    · exact IsAlgClosure.isAlgClosed K
    · rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos
  · intro L _ X _
    exact ⟨L.one_mem, fun s _ => Subsingleton.elim _ _⟩
  · intro L _ X _; exact ⟨0, trivial, fun σ _ => Subsingleton.elim _ _⟩
  · intro L _
    refine ⟨PUnit.unit, ?_⟩
    show Algebra.trdeg L (IntermediateField.adjoin L ((⊥ : IntermediateField K Ω) : Set Ω)) =
      ((0 : ℕ) : Cardinal)
    rw [(IntermediateField.adjoin_eq_bot_iff).2 ?_, trdeg_bot]
    · simp
    · intro a ha
      exact IntermediateField.mem_bot.2 ⟨⟨a, hbot L a ha⟩, rfl⟩
  · intro L _ X _
    exact ⟨one_ne_zero, fun Y => ⟨TrivialPlace, fun c _ => trivialPlace_to c, trivial,
      fun _ => ⟨AlgEquiv.refl, fun _ _ => rfl, trivial⟩⟩⟩
  · intro r X
    have e : ∀ v : Fin r → ℤ, ((1 : (Fin r → ℤ) → Ωˣ) v : Ω) = 1 := fun _ => rfl
    refine ⟨⟨1, fun x a b c => by simp, fun v => ?_⟩, fun s _ => ⟨1, 1, fun x a b c => by simp,
      fun x a b c => by simp, fun v => ?_⟩⟩
    · rw [e, div_one]
      exact IntermediateField.one_mem _
    · rw [e, div_one, div_one]
      exact ⟨s.w.one_mem, map_one _⟩
  · intro s _
    exact ⟨fun _ _ => trivial, fun X L _ _ σ _ => Subsingleton.elim _ _⟩
  · intro A _; trivial
  · intro L A f _ _ hf
    have h2 := hf PUnit.unit (fun σ _ => Subsingleton.elim _ _) (fun _ => PUnit.unit)
      (fun _ => fun σ _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have h3 := (h2.1 PUnit.unit (by simp [ThetaVarietyData.ThetaTranslateProduct, ZeroGroupDatum])).1
    refine ⟨f PUnit.unit, ?_, fun X => by cases X; simp [ZeroGroupDatum]⟩
    simpa [ThetaVarietyData.ThetaTranslateProduct, ZeroGroupDatum] using h3
  · intro F N _
    exact ⟨0, fun σ _ => Subsingleton.elim _ _, fun X _ n _ => by simp [ZeroGroupDatum]⟩
  · intro m _ X a ha
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 ha
    show IsSeparable (⊥ : IntermediateField K Ω) (algebraMap K Ω r)
    rw [IsScalarTower.algebraMap_apply K (⊥ : IntermediateField K Ω) Ω]
    exact isSeparable_algebraMap _
  · refine ⟨1, fun L n A _ _ _ => ?_⟩
    have hle : Submodule.span L ((ZeroGroupDatum : ThetaVarietyData K Ω).Sec L n A) ≤
        Submodule.span L {fun _ => (1 : Ω)} := by
      rw [Submodule.span_le]
      intro f hf
      have h2 := hf (fun _ => PUnit.unit) (fun _ => fun σ _ => Subsingleton.elim _ _)
        (Subsingleton.elim _ _)
      have h3 := (h2.1 PUnit.unit (by simp [ThetaVarietyData.ThetaTranslateProduct, ZeroGroupDatum])).1
      have h4 : f PUnit.unit ∈ L := by simpa [ThetaVarietyData.ThetaTranslateProduct, ZeroGroupDatum] using h3
      refine Submodule.mem_span_singleton.2 ⟨⟨f PUnit.unit, h4⟩, funext fun x => ?_⟩
      cases x
      show (⟨f PUnit.unit, h4⟩ : L) • (1 : Ω) = f PUnit.unit
      simp [Algebra.smul_def]
    have : FiniteDimensional L (Submodule.span L ((ZeroGroupDatum : ThetaVarietyData K Ω).Sec L n A)) :=
      Submodule.finiteDimensional_of_le hle
    refine ⟨inferInstance, ?_⟩
    rw [pow_zero]
    refine (Submodule.finrank_mono hle).trans ?_
    refine (finrank_span_le_card _).trans ?_
    simp

end PadicSections.G.ThetaVarieties
