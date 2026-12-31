import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

open GaussianFoundations.Motives (GalQ)
namespace GeneralLinearForms.Unique.Image

theorem s_canon (h45 : St_centre) (h46 : St_s) (h49 : St_cut) (h52 : St_abel) (h61 : St_flat) (h77 : St_good) (h78 : St_conj) : St_canon := by
  intro ι G G' Γ F F' γ γ' gen sa ty hi d ρ
  obtain ⟨n1, n2, -⟩ := h45.2 G
  refine ⟨fun i => (h77 G d ρ i).1, fun c ρ' tw => ?_⟩
  have := gen.td
  obtain ⟨S, Φ, sub, s, a⟩ := sa.aligned
  obtain ⟨X, gX, aX⟩ := h52 G ty
  obtain ⟨Y, gY, aY⟩ : ∃ Y : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good Y ∧ ann Y ≤ componentMapKernel ρ :=
    c.elim (fun l => (h61 G hi).imp fun _ y => ⟨y.1, y.2.le.trans l⟩) fun c => (h77 G d ρ c.1).2 hi c.2
  obtain ⟨Q, q⟩ := (h46 G G' Γ γ γ' S s Φ a).1
  obtain ⟨Q, q⟩ := h49 G G' Γ γ γ' S s Φ a Q _ X q gX
  obtain ⟨Q, q⟩ := h49 G G' Γ γ γ' S s Φ a Q _ Y (by rwa [aX] at q) gY
  obtain ⟨B, e, k⟩ := h78 G G' Γ γ γ' S s Φ Q _ d ρ ρ' a q aY fun g g' r => by simpa using sub g g' r _ _ (isCh_tr_rep ρ) (isCh_tr_rep ρ') tw 1
  refine ⟨B, e, ?_⟩
  filter_upwards [sa.classes.2.2 _ ρ'] with v p u u' f f'
  obtain ⟨g', r, e⟩ := k u
  exact e ▸ p u u' g' f f' (sub _ _ r)

theorem image_of (j : JoinUnique) (h8 : St_kummer) (h9 : St_generic) (h70 : St_feed) (h79 : St_canon) : JoinImage := fun c M M' γ γ' g g' =>
  h79 _ ⟨M.Z.ker⟩ ⟨M'.Z.ker⟩ ⟨GalQ⟩ _ _ γ γ' (h9 ⟨GalQ⟩ h8) ((j M M').2.2 (c ℚ) γ γ' g g') (h70 c M).1 (h70 c M).2

end GeneralLinearForms.Unique.Image
