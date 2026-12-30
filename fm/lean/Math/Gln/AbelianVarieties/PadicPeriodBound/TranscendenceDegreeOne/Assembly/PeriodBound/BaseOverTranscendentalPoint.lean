import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.LegendreFamily.LevelThree

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
theorem lemmaOne_eight [Fact l.Prime] (s : Bse c p) (χ : s.Cut) {ϱ : ℕ} (T : Trn s.π s.lam ϱ) :
    s.Kf ∧ χ.Nea χ.Λ ∧ T.Spt χ ∧ T.Low χ ∧ T.ChangesOneShortColumn χ ∧ (T.One χ.Λ → T.Eq χ) := by
  have kf := hull_points_on_cover_holds _ _ _ _ _ _ _ _ _ _ c p s
  have nea := change_of_centres _ _ _ _ _ _ _ _ _ _ c p s χ (nearness_holds periodBound_input_holds.sec.2.2.2 _ _ _ _ _ _ _ _ _ _ c p s kf (two_sources_holds _ _ _ _ _ _ _ _ _ _ c p s) χ)
  have spt := turnedReadingsStatement_holds _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf
  exact ⟨kf, nea, spt, turned_reading_lower_bound _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt, turned_reading_moves _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt nea, mean_isometric_relation _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf spt⟩
end
theorem exists_base_over_transcendental_point : ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → 0 < g → ∃ C : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p δ : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (m' : ℕ), MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → Φ.PeriodBoundDef1 l K z e →
      Φ.Good io z → Φ.Near io z x → (∀ i, x i ∈ closure (io '' K)) ∧ Φ.OnEtaleSheet io z → Algebra.trdeg ℚ (Φ.Kx io K z x) ≠ 0 →
      ∃ (k : ℕ) (A : Arith) (m : ℕ) (c : Cx A Φ K l k δ (Fin m ⊕ Fin m')) (s : Bse c p),
        k = C * (δ + 1) ^ 1 ∧ s.π.Over io z x ∧ 0 < 2 * k * s.h.s2 ∧ 4 * s.η ^ 2 ≤ 2 * k * s.h.s2 := by
  intro K₀ n g l _ Φ fam g0
  obtain ⟨C, h⟩ := bse_exists periodBound_input_holds rows _ 1 Three.ties K₀ n g l Φ fam g0
  exact ⟨C, fun K _ p δ _ io z x e m' ee S a b d t => h K p δ io z x e m' ee S.1.1 S.1.2.1 (fun {_} => S) ⟨a, b, d, t⟩⟩

end TranscendenceDegreeOne.E
