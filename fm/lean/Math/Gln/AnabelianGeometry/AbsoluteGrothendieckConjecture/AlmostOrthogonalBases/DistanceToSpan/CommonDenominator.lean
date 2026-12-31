import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.BorderedMinors

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def commonDenominatorSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q k m : ℕ) (b : Fin k → Fin q → S.Ainf) (R : Fin k → Fin q) (ws : Fin m → Fin q → S.Ainf),
      (∀ j a, b j a ∈ S.A n ⊤) → (∀ l a, ws l a ∈ S.A n ⊤) →
      (Matrix.of fun (a j : Fin k) => b j (R a)).det ≠ 0 →
      (∀ l, ∀ a : Fin q, (Matrix.of fun (r c : Fin (k + 1)) =>
        (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (ws l) c)
          (Fin.snoc (α := fun _ => Fin q) R a r)).det = 0) →
      ∀ h : Fin m → S.Ainf, (∀ l, h l ∈ S.A n ⊤) →
        ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
          (Matrix.of fun (a j : Fin k) => b j (R a)).det • ∑ l, h l • ws l = ∑ j, g j • b j

theorem commonDenominatorSpan_holds : commonDenominatorSpan := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW n hT q k m b R ws hb hws hΔ hdep h hh
  have hsp : ∀ l, (Matrix.of fun (a j : Fin k) => b j (R a)).det • ws l =
      ∑ j, Matrix.cramer (Matrix.of fun (a j : Fin k) => b j (R a)) (fun a => ws l (R a)) j • b j :=
    fun l => AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.mem_span_of_bordered_minors_eq_zero S hW n hT b R (ws l) hb (hws l) hΔ (hdep l)
  refine ⟨fun j => ∑ l, h l *
    Matrix.cramer (Matrix.of fun (a j : Fin k) => b j (R a)) (fun a => ws l (R a)) j,
    fun j => Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hh l)
      (AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.cramer_mem S n _ (fun a j => hb j (R a)) _ (fun a => hws l (R a)) j), ?_⟩
  rw [Finset.smul_sum]
  calc ∑ l, (Matrix.of fun (a j : Fin k) => b j (R a)).det • h l • ws l
      = ∑ l, h l • ((Matrix.of fun (a j : Fin k) => b j (R a)).det • ws l) :=
        Finset.sum_congr rfl fun l _ => smul_comm _ _ _
    _ = ∑ l, h l • ∑ j, Matrix.cramer (Matrix.of fun (a j : Fin k) => b j (R a))
          (fun a => ws l (R a)) j • b j := Finset.sum_congr rfl fun l _ => by rw [hsp l]
    _ = _ := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
