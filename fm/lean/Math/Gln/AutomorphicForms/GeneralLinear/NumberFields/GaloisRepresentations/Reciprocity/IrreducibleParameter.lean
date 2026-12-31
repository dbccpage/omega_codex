import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlmostAllPlaces

open Filter RamanujanSelberg
open scoped Classical
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Descent

theorem s_par (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : St_par K := by
  intro f α a hs hi
  obtain ⟨-, -, An, R, A, P⟩ := MainTheorems₃.partial_all_number_fields_of_transfers t
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := P.group
  obtain ⟨-, hr, hw, hc⟩ := P.covers K
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  let Y : RealIsobaricSum K := ⟨1, fun _ => f, fun _ => 0⟩
  have sat : ∀ v x, Sat v f.φ x → Y.HasIsobaricSatakeParameters v x := fun v x h => ⟨fun _ => x, fun _ => h, by simp [Y]⟩
  have al : Algebraic α f.n a := ⟨Y, fun _ => rfl, by simp [RealIsobaricSum.rank, Y], hs.mono fun v => sat v _, fun τ =>
    let ⟨l, h, w⟩ := hi τ; ⟨l, ⟨fun _ => l, fun _ => h, by simp [Y]⟩, w⟩⟩
  refine ⟨al, fun ℓ _ j => ?_⟩
  obtain ⟨ρ₀, w₀, e₀⟩ := ((hw hE hA hI Λ).2 α f.n a).2 al
  obtain ⟨S, c, pc, cc⟩ := (was K).eig (fl K) f (hs.mono fun v h => ⟨_, h⟩)
  have lr := ((An.systems K).sat Y α ⟨fun _ => rfl, hs.mono fun v => sat v _⟩).2
  let c' : Sys K := fun v => if v ∈ S then Multiset.replicate f.n 1 else c v
  have e1 : c =ᶠ[cofinite] c' := S.eventually_cofinite_notMem.mono fun v h => by simp [c', h]
  have e2 : c =ᶠ[cofinite] α := by
    filter_upwards [S.eventually_cofinite_notMem, hs] with v h h'
    exact (lr v _ (sat v _ (pc v h))).symm.trans (lr v _ (sat v _ h'))
  obtain ⟨wc, ip⟩ := (was K).cuspCondition₂ S c cc
  have rc := (hr L Θ hE c').2 (wc.congr e1)
  obtain ⟨ρ, e, ir⟩ := FormsAsCovers.Close.exists_irreducible (n := f.n) ((rc.absolute hA).2 Λ) (fun β γ hβ hγ h => by
    rcases Part.two ((hr L Θ hE β).1 hβ) ((hr L Θ hE γ).1 hγ) (e1.trans (h.mono fun v hv => hv.2.2)) ip with z | z
    all_goals obtain ⟨v, -, x, x'⟩ := ((degs K).inf.and_eventually (h.and z)).exists
    exacts [x.1 x', x.2.1 x']) fun v => by
      by_cases h : v ∈ S
      · simp [c', h]
      · simpa [c', h] using (pc v h).1
  have e' : FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α := by
    filter_upwards [e, e1, e2] with v h h1 h2 u hu
    rw [h.2 u hu, ← h1, h2]
  refine (FiniteCoverTheory.Main.motivic hE hA hI K Λ f.n a ρ α ℓ j e' ⟨f.pos, ir⟩).1 fun g => ?_
  obtain ⟨h, h1, h2⟩ := w₀ g
  refine ⟨h, h1, fun u => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h2 u
  exact ⟨x, hx, by rw [FiniteCoverTheory.Join.trace_eq e' e₀ x]; exact hx'⟩

end GeneralLinearForms.Reciprocity
