import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical SimpleTraceFormula
noncomputable section
namespace ArtinGaloisProofs.GlobalFubiniFactorization
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [-instance] ArtinGalois.AdelicMeasuresSpectralDensities.instMeasurableSpaceGT

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

def T (v : (places k).V) : Finset (RamanujanSelberg.Pl k) := {v.1, conjOf v.1}

theorem mem_placesAbove_self (v : (places k).V) : v.1 ∈ T v := Finset.mem_insert_self _ _
theorem conjOf_mem_placesAbove (v : (places k).V) : conjOf v.1 ∈ T v := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
theorem mem_T {v : (places k).V} {w : RamanujanSelberg.Pl k} : w ∈ T v ↔ w = v.1 ∨ w = conjOf v.1 := by
  simp [T]

instance lgW (w : RamanujanSelberg.Pl k) : SimpleTraceFormula.LG (GL (Fin N) (w.adicCompletion k)) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL w

theorem integralGL_isCompact (w : RamanujanSelberg.Pl k) : IsCompact (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
theorem integralGL_isOpen (w : RamanujanSelberg.Pl k) : IsOpen (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open

variable (N) in
def μW (w : RamanujanSelberg.Pl k) : Measure (GL (Fin N) (w.adicCompletion k)) := SymplecticTransfer.normalizedHaar _ (RamanujanSelberg.KO w N : Set _)

theorem μW_spec (w : RamanujanSelberg.Pl k) : (μW N w).IsHaarMeasure ∧ μW N w (RamanujanSelberg.KO w N : Set _) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen (integralGL_isCompact w) (integralGL_isOpen w) ⟨1, one_mem _⟩

instance haarW (w : RamanujanSelberg.Pl k) : (μW N w).IsHaarMeasure := (μW_spec w).1

theorem integral_indicator_integralGL (w : RamanujanSelberg.Pl k) :
    ∫ t, (if t ∈ (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) then (1 : ℂ) else 0) ∂(μW N w) = 1 := by
  have hm : MeasurableSet (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) := (integralGL_isOpen w).measurableSet
  have : (fun t => if t ∈ (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) then (1 : ℂ) else 0) =
      (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))).indicator (fun _ => 1) :=
    funext fun t => by simp [Set.indicator_apply]
  rw [this, integral_indicator hm, setIntegral_const]
  simp [Measure.real, (μW_spec w).2]

theorem integral_pi_placesAbove_split (v : (places k).V) (hs : conjOf v.1 ≠ v.1)
    (G : GL (Fin N) (v.1.adicCompletion k) → GL (Fin N) ((conjOf v.1).adicCompletion k) → ℂ) :
    ∫ b, G (b ⟨v.1, mem_placesAbove_self v⟩) (b ⟨conjOf v.1, conjOf_mem_placesAbove v⟩) ∂(Measure.pi fun w : T v => μW N w.1) =
      ∫ p, G p.1 p.2 ∂((μW N v.1).prod (μW N (conjOf v.1))) := by
  let p : T v → Prop := fun w => w.1 = v.1
  letI u1 : Unique {w : T v // p w} := ⟨⟨⟨⟨v.1, mem_placesAbove_self v⟩, rfl⟩⟩, fun x => Subtype.ext (Subtype.ext x.2)⟩
  letI u2 : Unique {w : T v // ¬ p w} := ⟨⟨⟨⟨conjOf v.1, conjOf_mem_placesAbove v⟩, hs⟩⟩, fun x => by
      apply Subtype.ext; apply Subtype.ext
      rcases mem_T.1 x.1.2 with h | h
      · exact absurd h x.2
      · exact h⟩
  let X : T v → Type := fun w => GL (Fin N) (w.1.adicCompletion k)
  let μ : ∀ w : T v, Measure (X w) := fun w => μW N w.1
  have h1 := measurePreserving_piEquivPiSubtypeProd μ p
  have h2 := (measurePreserving_piUnique (fun i : {w // p w} => μ i)).prod
    (measurePreserving_piUnique (fun i : {w // ¬ p w} => μ i))
  let Φ := (MeasurableEquiv.piEquivPiSubtypeProd X p).trans
    ((MeasurableEquiv.piUnique fun i : {w // p w} => X i).prodCongr (MeasurableEquiv.piUnique fun i : {w // ¬ p w} => X i))
  have h4 : MeasurePreserving Φ (Measure.pi μ) ((μW N v.1).prod (μW N (conjOf v.1))) := h2.comp h1
  exact h4.integral_comp' (fun q => G q.1 q.2)

theorem integral_pi_placesAbove_inert (v : (places k).V) (hs : conjOf v.1 = v.1) (G : GL (Fin N) (v.1.adicCompletion k) → ℂ) :
    ∫ b, G (b ⟨v.1, mem_placesAbove_self v⟩) ∂(Measure.pi fun w : T v => μW N w.1) = ∫ a, G a ∂(μW N v.1) := by
  letI : Unique (T v) := ⟨⟨⟨v.1, mem_placesAbove_self v⟩⟩, fun x => Subtype.ext (by
    rcases mem_T.1 x.2 with h | h
    · exact h
    · exact h.trans hs)⟩
  exact (measurePreserving_piUnique (fun w : T v => μW N w.1)).integral_comp' (f := MeasurableEquiv.piUnique _) G

end ArtinGaloisProofs.GlobalFubiniFactorization
