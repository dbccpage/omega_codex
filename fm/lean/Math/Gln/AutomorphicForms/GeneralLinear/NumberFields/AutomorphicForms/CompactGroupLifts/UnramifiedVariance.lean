import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem s_const : St_const := fun tr K _ _ R Λ v X gv api pr f γ φ a hf hφ ha j => by
  have T := tr K R Λ
  have sum : ∀ (Y : RealIsobaricSum K) ψ δ b, Y.Unitary → (∀ᶠ w in cofinite, Y.HasIsobaricSatakeParameters w (δ w)) → Tr Λ ψ δ → Y.HasIsobaricSatakeParameters v b → X.E j ψ = ps j b := fun Y ψ δ b u h t s => by
    rw [gv ψ δ t (api.sat Y δ ⟨u, h⟩).1, (api.sat Y δ ⟨u, h⟩).2 v b s]
  have one : ∀ (g : Form K) ψ δ b, (∀ᶠ w in cofinite, Sat w g.φ (δ w)) → Tr Λ ψ δ → Sat v g.φ b → X.E j ψ = ps j b := fun g ψ δ b h t s =>
    have y : ∀ w c, Sat w g.φ c → (⟨1, fun _ => g, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters w c := fun w c h => ⟨fun _ => c, fun _ => h, by simp⟩
    sum _ ψ δ b (fun _ => rfl) (h.mono fun w => y w _) t (y v b s)
  obtain ⟨o, ho⟩ := (s_chr K).one
  obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation K f
  obtain ⟨Y, -, u, hY, -⟩ := pr f g
  have e0 := one o 1 _ _ (.of_forall fun w => ho w (by simp)) T.one (ho v (by simp))
  have e1 := one f φ γ a hf hφ ha
  have e2 := one g _ _ _ (hf.mono fun w => hg w _) (T.star φ γ hφ) (hg v a ha)
  have e3 := sum Y _ _ _ u (hf.mono fun w h => hY w _ _ h (hg w _ h)) (T.mul _ _ _ _ hφ (T.star φ γ hφ)) (hY v _ _ ha (hg v a ha))
  rw [FunctorialLifts₂.powerSum_tensor₅, FunctorialLifts₂.ps_conj] at e3
  rw [FunctorialLifts₂.ps_conj] at e2
  replace e0 : X.E j 1 = 1 := by simpa [FunctorialLifts₂.ps, ch] using e0
  generalize ps j a = c at *
  have : (φ - c • 1) * star (φ - c • 1) = φ * star φ - conj c • φ - c • star φ + (c * conj c) • 1 := by
    ext x; simp; ring
  intro w hw
  have z := X.faith j (φ - c • 1) (by rw [this]; simp only [map_add, map_sub, map_smul, e0, e1, e2, e3, smul_eq_mul]; ring) w hw
  simpa [sub_eq_zero] using z

end GeneralLinearForms.Local
