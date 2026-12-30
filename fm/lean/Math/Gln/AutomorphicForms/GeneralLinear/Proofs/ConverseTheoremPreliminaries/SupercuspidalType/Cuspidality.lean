import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.UltrametricCuspidality

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

namespace GeneralLinearForms.Proofs₂.TypeCuspidality

theorem ev_add {k : Type} [Field k] [NumberField k] (v : Pl k) (x y : v.adicCompletion k) :
    ev v (x + y) = ev v x + ev v y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

theorem psi_small {k : Type} [Field k] [NumberField k] (v : Pl k) {δ : (v.adicCompletion k)ˣ} (hL : HasAddCharConductorMaximalIdeal v δ)
    {z : v.adicCompletion k} (hz : ‖z‖ < ‖δ.val‖) : psi (ev v z) = 1 := by
  have hd : (δ.val) ≠ 0 := δ.ne_zero
  have := hL.1 (z / δ.val) (by rw [norm_div, div_lt_one (norm_pos_iff.2 hd)]; exact hz)
  have e : δ.val * (z / δ.val) = z := by field_simp
  rwa [e] at this

theorem main : St_base → UltrametricEchelonForm → SimpleTypeUnipotentRadicalConj := by
  intro B hech k _ _ m v δ ϖ hL hU h i hi0 him
  have hB := B.bas k
  have : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (fun x y => ((hB.nrm v x).2.2 y).2)
  have hQ : 1 < q v := by
    have := HeightOneSpectrum.one_lt_absNorm v
    simp only [q]; exact_mod_cast this
  have hval : ∀ x : v.adicCompletion k, x ≠ 0 → ∃ j : ℤ, ‖x‖ = q v ^ j := by
    intro x hx
    have hv0 : Valued.v x ≠ 0 := by simpa using hx
    refine ⟨-(-WithZero.log (Valued.v x)), ((hB.nrm v x).2.1 _).1 ?_⟩
    rw [neg_neg, WithZero.exp_log hv0]
  have hϖ : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((hB.nrm v ϖ.val).2.1 1).1 hU
    rw [this, _root_.zpow_neg, zpow_one]
  obtain ⟨z, hz, hΨ⟩ := hL.2
  obtain ⟨X, h1, h2⟩ := pure hech hQ hval δ ϖ hϖ (fun x => psi (ev v x))
    (fun x y => by rw [ev_add, (B.psi k).1]) (fun x hx => psi_small v hL hx) z hz hΨ h i hi0 him
  exact ⟨X, ⟨norm_one, h1⟩, h2⟩

end GeneralLinearForms.Proofs₂.TypeCuspidality
