import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.LandauExtension

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LandauLemma

theorem main : GeneralLinearForms.DirichletAnalysis.St_landau := by
  intro ι Q f g σ hQ hf hg hev
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ x ≥ N, Summable fun p => f p * Q p ^ (-x) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    exact ⟨N, fun x hx => Complex.summable_ofReal.1 (hN x hx).summable⟩
  let B : Set ℝ := {c | σ ≤ c ∧ ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)}
  have hBne : max σ N ∈ B := ⟨le_max_left _ _, fun x hx =>
    hN x (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))⟩
  have hBbdd : BddBelow B := ⟨σ, fun c hc => hc.1⟩
  have hcsσ : σ ≤ sInf B := le_csInf ⟨_, hBne⟩ fun c hc => hc.1
  have hcsB : ∀ x : ℝ, sInf B < x → Summable fun p => f p * Q p ^ (-x) := by
    intro x hx
    obtain ⟨b, hbB, hbx⟩ := exists_lt_of_csInf_lt ⟨_, hBne⟩ hx
    exact hbB.2 x hbx
  have hcs : sInf B ≤ σ := by
    by_contra hne
    have hlt : σ < sInf B := lt_of_not_ge hne
    obtain ⟨c', hc', hsc'⟩ := extend hQ hf hlt hcsB hg (ident hQ hf hcsσ hcsB hg hev)
    have hm : max σ c' ∈ B := ⟨le_max_left _ _, fun x hx =>
      summable_mono hQ hf hsc' (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))⟩
    have h1 := csInf_le hBbdd hm
    have h2 : max σ c' < sInf B := max_lt hlt hc'
    linarith
  intro x hx
  have hxs : sInf B < x := lt_of_le_of_lt hcs hx
  rw [(ident hQ hf hcsσ hcsB hg hev x hxs).eq_of_nhds]
  exact hasSum_D hQ (hcsB x hxs)

end GeneralLinearForms.Proofs₂.LandauLemma
