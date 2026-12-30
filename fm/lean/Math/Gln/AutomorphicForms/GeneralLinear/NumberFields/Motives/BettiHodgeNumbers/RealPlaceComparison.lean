import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ClassFields

open Filter Complex ComplexConjugate Arakelov.Statement GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Setting

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers

theorem s_scene : SettingExists := by
  intro h H pts
  obtain ⟨_, Y, N, e, pl, hE, hA, bij, fx, cf⟩ := GroundWithClassFields.ground
  obtain ⟨v, hv, alg, cls⟩ := h.1 pl
  obtain ⟨K, _, β, φ, ι, k, ⟨Fr, hFr, hc⟩, inj, cj⟩ := VH.exists_infinity hE hA
  have top : Arakelov.Places.periods v = ⊤ := eq_top_iff.2 fun t _ => let ⟨z, a, b⟩ := hv _ (Real.exp_pos t); Real.exp_injective a ▸ b.period
  obtain ⟨o, -, oD, oI⟩ := Arakelov.Places.exists_below k (top ▸ top_ne_bot : Arakelov.Places.periods v ≠ ⊥)
  obtain ⟨g, hg⟩ := cj o ((oI none).2 top)
  let ψ (u : Y) : Z := (.ofAdd (Y.pos u), (e u)⁻¹)
  have ψm (u v) : ψ (u * v) = ψ v * ψ u := Prod.ext (by simp [ψ, Y.pos_mul, mul_comm]) (by simp [ψ])
  let a (w) := ψ (g * ι w * g⁻¹)
  have am (x y) : a (x * y) = a y * a x := by simp only [a, ← ψm, map_mul]; congr 1; group
  have ps (w) : Y.pos (g * ι w * g⁻¹) = Real.log (‖w.1.val‖ ^ 2) := by simpa [Y.pos_mul, QuaternionForms.WeilReal.pos] using hc.pos w
  obtain ⟨turn, Φ, hΦ⟩ := cls _ _ (VH.isWeil a (((continuous_ofAdd.comp Y.continuous_pos).prodMk e.continuous.inv).comp (by fun_prop)) am
    (fun x y h => inj (by simpa using bij.1 h)) (fun u => (congrArg Real.exp (ps _)).trans (by rw [VH.nz, Real.exp_log (by simp)])) fun z => by
      obtain ⟨u, rfl⟩ := bij.2 z
      rw [← fx, ← oD]
      exact (hg u).trans (exists_congr fun w => bij.1.eq_iff.symm))
  exact ⟨_, ⟨{
    Y, N, e, ψ, ι, g
    emb := algebraMap Qbar ℂ
    ψ_eq _ := rfl
    equipped := hE
    absolute := hA
    infinite := ⟨Fr, hFr, hc⟩
    fixes v u := (fx v u).1
    onto := GroundWithClassFields.gal_surjective.comp bij.2
    fields := cf
    turn
    compares := hΦ.imp (h.2 H pts _ Φ) (h.2 H pts _ Φ) }⟩⟩

end GeneralLinearForms.Link.BettiHodgeNumbers
