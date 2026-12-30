import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem profiniteActionLemma2_holds : ProfiniteActionLemma2 := by
  intro G X R _ _ _ _ _ _ _ _ _ φ hφ
  let Φ : X → (G → R) := fun t g => φ (g • t)
  have hΦ : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have h := (isCompact_univ (X := G)).eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun s g => φ (g • s) = φ (g • t)) (fun g _ => by
        have h1 : IsLocallyConstant fun z : X × G => φ (z.2 • z.1) := hφ.comp_continuous (by fun_prop)
        have h2 : IsLocallyConstant fun z : X × G => φ (z.2 • t) := hφ.comp_continuous (by fun_prop)
        filter_upwards [h1.eventually_eq (t, g), h2.eventually_eq (t, g)] with z a b
        exact a.trans b.symm)
    filter_upwards [h] with s hs
    funext g
    exact hs g trivial
  letI A : MulAction G (Set.range Φ) :=
    { smul := fun x f => ⟨fun g => f.1 (g * x), by
        obtain ⟨t, ht⟩ := f.2
        exact ⟨x • t, by rw [← ht]; funext g; simp [Φ, mul_smul]⟩⟩
      one_smul := fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
      mul_smul := fun x y f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g x y).symm) }
  refine ⟨Set.range Φ, hΦ.range_finite.to_subtype, A, fun t => ⟨Φ t, t, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hΦ.eventually_eq t] with s hs
    exact Subtype.ext hs
  · rintro ⟨_, t, rfl⟩
    exact ⟨t, rfl⟩
  · intro x t
    refine Subtype.ext (funext fun g => ?_)
    change φ (g • x • t) = φ ((g * x) • t)
    rw [mul_smul]
  · intro t t' h
    have := congrFun (congrArg Subtype.val h) 1
    simpa [Φ] using this
end ProPGrothendieck.CuspidalExtension
