import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrumStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg MeasureTheory

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Spectrum
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem rep_iff (hn : 0 < n) (A : Set (G K n → ℂ)) : (A.Nonempty ∧ ∀ φ ∈ A, generated φ = A) ↔ ∃ φ, MultOne.Irr φ ∧ A = MultOne.generatedCuspForms φ := by
  simp only [(s_form K).gen]
  refine ⟨fun ⟨⟨φ, h⟩, g⟩ => ⟨φ, ⟨((g φ h).ge h).1, fun ψ a => (g ψ ((g φ h).le a)).trans (g φ h).symm⟩, (g φ h).symm⟩, ?_⟩
  rintro ⟨φ, h, rfl⟩
  exact ⟨⟨φ, ((MultOne.multiplicityOne K n hn).2.1 φ h.1).1⟩, h.2⟩
def reps (hn : 0 < n) (η : (Ad K)ˣ →* ℂ) : Reps n η ≃ GeneralLinearForms.Spectrum.Reps n η :=
  ⟨fun π => ⟨⟨π.1, (rep_iff hn _).1 π.2.1⟩, π.2.2⟩, fun π => ⟨π.1.1, (rep_iff hn _).2 π.1.2, π.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem decomposes {Γ H ι κ : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Γ →* H ≃ₗᵢ[ℂ] H} {S : ι → Submodule ℂ H} (e : κ ≃ ι)
    (h : GeneralLinearForms.Spectrum.Decomposes U S) : Decomposes U fun i => S (e i) :=
  ⟨have := h.countable; e.countable_iff.2 this, ⟨h.hilbertSum.1.comp_of_injective e.injective, by rw [e.iSup_comp]; exact h.hilbertSum.2⟩,
    ⟨h.irreducible.1.comp e.injective, fun W => (h.irreducible.2 W).trans e.surjective.exists⟩,
    fun W w => by rw [e.iSup_comp (g := fun i => ⨆ _ : S i ≤ W, S i)]; exact h.subrep W w, fun i => h.once (e i)⟩

theorem aut_iff (η : (Ad K)ˣ →* ℂ) (φ : G K n → ℂ) : IsAutomorphicCusp η φ ↔ BorelJacquet.IsAutomorphicCusp η φ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩
theorem mod_iff (η : (Ad K)ˣ →* ℂ) (N : Submodule ℂ (G K n → ℂ)) : IsModule η N ↔ BorelJacquet.IsModule η N :=
  forall₂_congr fun φ _ => and_congr (aut_iff η φ) .rfl
theorem simple_iff (η : (Ad K)ˣ →* ℂ) (N : Submodule ℂ (G K n → ℂ)) : IsSimple η N ↔ BorelJacquet.IsSimple η N := by
  simp only [IsSimple, BorelJacquet.IsSimple, mod_iff]

theorem free : Free where
  measure K _ _ n hn := (MultOne.multiplicityOne K n hn).1
  strong K _ _ n φ ψ hn a b c d := by
    simp only [(s_form K).gen]
    exact (((MultOne.multiplicityOne K n hn).2.1 φ a).2.2.2 ⟨a, c⟩).2 ψ ⟨b, d⟩
  uniform K _ _ f ψ h C c δ p := by
    obtain ⟨w, a, b⟩ := ((MultOne.multiplicityOne K f.n f.pos).2.1 f.φ f.cusp).2.2.1 ψ ((s_form K).gen _ _ ▸ h) C c δ p
    refine ⟨w, Submodule.span_mono ?_ a, b⟩
    rintro _ ⟨_, rfl, y, rfl⟩
    exact ⟨y, rfl⟩
  character K _ _ π := (GeneralLinearForms.Spectrum.spectrum K π.n π.pos).2.1 ⟨π.vectors, (rep_iff π.pos _).1 ⟨π.nonempty, π.generates⟩⟩
  spectrum K _ _ n μ η hn i u := by
    obtain ⟨s, H, _, _, _, U, J, c, a, d, e⟩ := (GeneralLinearForms.Spectrum.spectrum K n hn).2.2 μ η i u
    exact ⟨⟨s.1, s.2, s.3, s.4⟩, H, _, _, ‹_›, U, J, ⟨c.1, c.2, c.3, c.4, c.5⟩, a, decomposes (reps hn η) d, fun π => e (reps hn η π)⟩
  borelJacquet K _ _ n η hn u := by
    obtain ⟨a, S, m⟩ := BorelJacquet.borelJacquet K n η hn u
    let e := reps hn η
    exact ⟨fun φ h => a φ ((aut_iff η φ).1 h), fun π => S (e π), fun π => m.vectors (e π),
      ⟨m.directSum.1.comp e.injective, fun φ => by rw [e.iSup_comp, aut_iff]; exact m.directSum.2 φ⟩,
      ⟨m.simple.1.comp e.injective, fun N => (simple_iff η N).trans ((m.simple.2 N).trans e.surjective.exists)⟩,
      fun N h => by rw [e.iSup_comp (g := fun i => ⨆ _ : S i ≤ N, S i)]; exact m.submodule N ((mod_iff η N).1 h), fun π => m.admissible (e π)⟩

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K :=
  ⟨GeneralLinearForms.Spectrum.tempered K (KunzeStein.plain_of KunzeStein.formItself K (Footing.fields.1.2.2.2.2 K g).1.ramanujan.1.1)⟩

end GeneralLinearForms.MainStatements₂.Spectrum
