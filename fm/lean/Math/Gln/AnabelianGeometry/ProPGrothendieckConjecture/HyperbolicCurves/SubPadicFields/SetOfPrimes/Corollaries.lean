import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

namespace ProPGrothendieck.HyperbolicCurves
theorem av_mono₂ {T T' : ℕ → Set ℕ → (_ _ _ _ _ _ : Prop) → Prop} (h : ∀ p P u c t i m g, T p P u c t i m g → T' p P u c t i m g) (a : AV' T) : AV' T' := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact h _ _ _ _ _ _ _ _ (a p P K Ω Ω' E L L' C' A e φ j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
theorem setOfPrimes_corollary_of_fieldClass (_gs : SubPadicGaloisFieldClass) (npg : NPg) (n0 : N0) : NP := av_mono₂ (fun _ _ _ _ _ _ _ _ h u => h (.inl ⟨n0, u⟩)) npg
theorem subPadic_prime_set_corollary_one (_gs : SubPadicGaloisFieldClass) (npg : NPg) (n0a : N0a) : NPa := av_mono₂ (fun _ _ _ _ _ _ _ _ h u => h (.inr (.inl ⟨n0a, u⟩))) npg
theorem subPadic_prime_set_corollary_two (_gs : SubPadicGaloisFieldClass) (npg : NPg) (n0p : N0p) : NPn := av_mono₂ (fun _ _ _ _ _ _ _ _ h => h (.inr (.inr n0p))) npg
end ProPGrothendieck.HyperbolicCurves
